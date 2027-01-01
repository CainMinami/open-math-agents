import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction H3.R1.H2.R1 for F3-A b4_c3

Flips (3,4) with a degree-2 element into b4_c3 and runs s5_F3A_b4_c3_finish, discharging terminals via universal H1 (high-regime), H2 (Dm2 core), H3 (box certificate), and H4 (theta realization).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1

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


private def s5ArgMinBy {α : Type*} (f : α → ℕ) : (L : List α) → L ≠ [] → α
  | [x], _ => x
  | x :: y :: rest, _ =>
    let m := s5ArgMinBy f (y :: rest) (by simp)
    if f x ≤ f m then x else m


private lemma s5ArgMinBy_props {α : Type*} (f : α → ℕ) :
    ∀ (L : List α) (hne : L ≠ []),
      s5ArgMinBy f L hne ∈ L ∧ ∀ x ∈ L, f (s5ArgMinBy f L hne) ≤ f x := by
  intro L
  induction L with
  | nil => intro hne; exact (hne rfl).elim
  | cons a rest ih =>
    intro hne
    cases rest with
    | nil => simp [s5ArgMinBy]
    | cons b tl =>
      rcases ih (by simp) with ⟨hm_mem, hm_le⟩
      simp only [s5ArgMinBy]
      split_ifs with hle
      · refine ⟨by simp, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact le_rfl
        · exact hle.trans (hm_le x hxr)
      · refine ⟨List.mem_cons_of_mem _ hm_mem, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · omega
        · exact hm_le x hxr


private lemma s5_lt0 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 0 < n := by omega


private lemma s5_succ_lt {M n i : ℕ} (h1 : n = M) (hi : i < M - 1) : i + 1 < n := by omega


private def s5ItemU1 (it : S5Item) : ℕ :=
  (it.ops.filter (fun op => decide (s5OpDF op = 1))).length


private def s5ItemsU1 (L : List S5Item) : ℕ :=
  (L.map s5ItemU1).sum


private lemma s5g_lt0_ge4 {M n : ℕ} (h1 : n = M) (h2 : 4 ≤ M) : 0 < n := by omega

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


private lemma s5_b4_c3_step_wk {M hb jb : ℕ} (b bn : List S5Item) (bh' w_k : S5Item)
    (hM4 : 4 ≤ M) (hbl : b.length = M) (hbnl : bn.length = M - 1)
    (hblex : List.Pairwise s5LexItems b) (hbnlex : List.Pairwise s5LexItems bn)
    (hbn_r : ∀ it ∈ bn, 2 ≤ it.deg ∧ it.deg ≤ 4)
    (hhbM : hb < M) (hjbM : jb < M)
    (_hhb_deg : (b[hb]'(by clear * - hhbM hbl; omega)).deg = 4)
    (hhb_O0 : s5ItemO (b[hb]'(by clear * - hhbM hbl; omega)) = 0)
    (hjb_deg : (b[jb]'(by clear * - hjbM hbl; omega)).deg = 2)
    (hbh'_deg : bh'.deg = 3)
    (hbn_eq : (b[jb]'(by clear * - hjbM hbl; omega)) ::ₘ (b[hb]'(by clear * - hhbM hbl; omega)) ::ₘ (bn : Multiset S5Item) =
      bh' ::ₘ (b : Multiset S5Item))
    (hb0_4 : (b[0]'(by clear * - hM4 hbl; omega)).deg = 4)
    (hbn4_pos : 1 ≤ (bn.filter (fun z => decide (z.deg = 4))).length)
    (hb4inv : ∀ it ∈ b, it.deg = 4 → (∀ op ∈ it.ops, s5OpDF op = 1) ∨
      ∃ op0 rest, it.ops = op0 :: rest ∧ s5OpDF op0 = 2 ∧ ∀ q ∈ rest, s5OpDF q = 1)
    (hwk_in : w_k ∈ b) (hwk4 : w_k.deg = 4)
    (hwk_prop : 0 < s5ItemO w_k ∨ ∀ u ∈ b, u.deg = 4 → s5ItemO u = 0 ∧ u.u1 ≤ w_k.u1)
    (hwk_d2 : ∀ z ∈ b, z.deg = 2 → z.ops ≠ [] → z.u1 ≤ w_k.u1 + 1)
    (hhb_ne_keep : hb ≠ 0 ∨ 0 < s5ItemO w_k) :
    ∃ w ∈ bn, w.deg = 4 ∧ (0 < s5ItemO w ∨ ∀ u ∈ bn, u.deg = 4 → s5ItemO u = 0 ∧ u.u1 ≤ w.u1) ∧
      (∀ z ∈ bn, z.deg = 2 → z.ops ≠ [] → z.u1 ≤ w.u1 + 1) ∧
      (0 < (b[jb]'(by clear * - hjbM hbl; omega)).u1 → (b[jb]'(by clear * - hjbM hbl; omega)).u1 ≤ w.u1 + 1) := by
  let bh := b[hb]'(by clear * - hhbM hbl; omega)
  let bj := b[jb]'(by clear * - hjbM hbl; omega)
  have hbn2_sub : ∀ z ∈ bn, z.deg = 2 → z ∈ b := fun z hz hz2 => by
    have hm : z ∈ (bj ::ₘ bh ::ₘ (bn : Multiset S5Item)) := by simp [hz]
    rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
    · exfalso; clear * - hz2 hbh'_deg; omega
    · exact Multiset.mem_coe.mp hcur
  have hbn4_sub : ∀ z ∈ bn, z.deg = 4 → z ∈ b := fun z hz hz4 => by
    have hm : z ∈ (bj ::ₘ bh ::ₘ (bn : Multiset S5Item)) := by simp [hz]
    rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
    · exfalso; clear * - hz4 hbh'_deg; omega
    · exact Multiset.mem_coe.mp hcur
  have hbj_le_wk : 0 < bj.u1 → bj.u1 ≤ w_k.u1 + 1 := fun hpos => by
    have hne : bj.ops ≠ [] := fun hnil => by simp [S5Item.u1, s5ItemU1, hnil] at hpos
    exact hwk_d2 bj (List.getElem_mem _) hjb_deg hne
  by_cases hO_wk : 0 < s5ItemO w_k
  · have hm : w_k ∈ bn := by
      have hm1 : w_k ∈ (bj ::ₘ bh ::ₘ (bn : Multiset S5Item)) := by rw [hbn_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hwk_in)
      rcases Multiset.mem_cons.mp hm1 with h1 | hm2
      · exfalso; have := congrArg S5Item.deg h1; dsimp only [bj] at this; clear * - this hwk4 hjb_deg; omega
      · rcases Multiset.mem_cons.mp hm2 with h2 | h3
        · exfalso; have := congrArg s5ItemO h2; dsimp only [bh] at this; clear * - this hO_wk hhb_O0; omega
        · exact Multiset.mem_coe.mp h3
    exact ⟨w_k, hm, hwk4, Or.inl hO_wk, fun z hz hz2 hne => hwk_d2 z (hbn2_sub z hz hz2) hz2 hne, hbj_le_wk⟩
  · have hall0 := hwk_prop.resolve_left hO_wk
    have hsp_of_b4 : ∀ z ∈ b, z.deg = 4 → z.dF = z.u1 + s5ItemO z := fun z hz hz4 =>
      s5Item_dF_eq_u1_add_O z (fun q hq => by
        rcases hb4inv z hz hz4 with h1 | ⟨op0, rest, hops, h2, _⟩
        · rw [h1 q hq]
        · exfalso; have hOz := (hall0 z hz hz4).1
          have : 2 ≤ s5ItemO z := by dsimp only [s5ItemO]; rw [hops, List.filter_cons, if_pos (by simp [h2])]; simp [h2]
          clear * - this hOz; omega)
    have hwk_u1_eq : (b[0]'(by clear * - hM4 hbl; omega)).u1 = w_k.u1 := by
      have hle1 := (hall0 _ (List.getElem_mem _) hb0_4).2
      rcases List.getElem_of_mem hwk_in with ⟨iw, hiw, hiw_eq⟩
      have hle2 : w_k.u1 ≤ (b[0]'(by clear * - hM4 hbl; omega)).u1 := by
        have h0O := (hall0 _ (List.getElem_mem _) hb0_4).1
        have hwO := (hall0 w_k hwk_in hwk4).1
        have hsp0 := hsp_of_b4 _ (List.getElem_mem _) hb0_4
        have hspw := hsp_of_b4 w_k hwk_in hwk4
        by_cases hiw0 : iw = 0
        · subst hiw0; rw [← hiw_eq]
        · have hrel' := List.pairwise_iff_getElem.mp hblex 0 iw (by clear * - hM4 hbl; omega) hiw (by clear * - hiw0; omega)
          rw [hiw_eq] at hrel'; dsimp only [s5LexItems] at hrel'; clear * - hrel' hsp0 hspw h0O hwO hb0_4 hwk4; omega
      clear * - hle1 hle2; omega
    have hbn_pw : List.Pairwise (fun x y => x.deg ≥ y.deg) bn := hbnlex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
    have hbn0_4 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 4 := by
      rcases s5_list_432_counts hbn_pw hbn_r with ⟨_, _, h4, _, _⟩
      exact h4 0 (by clear * - hM4 hbnl; omega) hbn4_pos
    have hbn0_u1 : (bn[0]'(by clear * - hM4 hbnl; omega)).u1 = w_k.u1 := by
      have hle1 : (bn[0]'(by clear * - hM4 hbnl; omega)).u1 ≤ w_k.u1 :=
        (hall0 _ (hbn4_sub _ (List.getElem_mem _) hbn0_4) hbn0_4).2
      have hge1 : w_k.u1 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).u1 := by
        have hb0_in : b[0]'(by clear * - hM4 hbl; omega) ∈ bn := by
          have hne_hb : hb ≠ 0 := hhb_ne_keep.resolve_right hO_wk
          have hb0_eq_or : b[0]'(by clear * - hM4 hbl; omega) ∈ bn ∨ b[0]'(by clear * - hM4 hbl; omega) = bh := by
            have hm1 : b[0]'(by clear * - hM4 hbl; omega) ∈ (bj ::ₘ bh ::ₘ (bn : Multiset S5Item)) := by
              rw [hbn_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr (List.getElem_mem _))
            rcases Multiset.mem_cons.mp hm1 with h1' | hm2
            · exfalso; have := congrArg S5Item.deg h1'; dsimp only [bj] at this; clear * - this hb0_4 hjb_deg; omega
            · rcases Multiset.mem_cons.mp hm2 with h2' | h3'
              · exact Or.inr h2'
              · exact Or.inl (Multiset.mem_coe.mp h3')
          rcases hb0_eq_or with hb0m | hbh0
          · exact hb0m
          · let b0 := b[0]'(by clear * - hM4 hbl; omega)
            have hcnt : 2 ≤ b.count b0 := by
              rw [List.count_eq_countP, List.countP_eq_length_filter]
              let P : Fin M → Bool := fun j => b[j.val]'(by clear * - j hbl; omega) == b0
              have hmap : ((List.finRange M).filter P).map (fun j : Fin M => b[j.val]'(by clear * - j hbl; omega)) =
                  b.filter (fun x => x == b0) := by
                have hof : b = (List.finRange M).map (fun j : Fin M => b[j.val]'(by clear * - j hbl; omega)) := by
                  apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
                conv_rhs => rw [hof, List.filter_map]
                rfl
              rw [← hmap, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
              have hsub : ({⟨0, by clear * - hM4; omega⟩, ⟨hb, hhbM⟩} : Finset (Fin M)) ⊆ ((List.finRange M).filter P).toFinset := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, P, beq_iff_eq]
                rcases hx with rfl | rfl
                · rfl
                · exact hbh0.symm
              have := Finset.card_le_card hsub
              rw [Finset.card_pair (by intro h; exact hne_hb (congrArg Fin.val h).symm)] at this; exact this
            have h1' := congrArg (Multiset.count b0) hbn_eq
            have hne_bj : b0 ≠ bj := fun h => by
              have := congrArg S5Item.deg h; dsimp only [b0, bj] at this; clear * - this hb0_4 hjb_deg; omega
            have hne_bh' : b0 ≠ bh' := fun h => by
              have := congrArg S5Item.deg h; dsimp only [b0] at this; clear * - this hb0_4 hbh'_deg; omega
            have hbh0' : b0 = b[hb]'(by clear * - hhbM hbl; omega) := hbh0
            rw [Multiset.count_cons_of_ne hne_bj, ← hbh0', Multiset.count_cons_self,
              Multiset.count_cons_of_ne hne_bh', Multiset.coe_count, Multiset.coe_count] at h1'
            have hpos : 0 < bn.count b0 := by clear * - h1' hcnt; omega
            exact List.count_pos_iff.mp hpos
        rcases List.getElem_of_mem hb0_in with ⟨r, hr, hr_eq⟩
        have hsp0 := hsp_of_b4 _ (hbn4_sub _ (List.getElem_mem _) hbn0_4) hbn0_4
        have hsp_r := hsp_of_b4 _ (List.getElem_mem _) hb0_4
        have hO_0 := (hall0 _ (hbn4_sub _ (List.getElem_mem _) hbn0_4) hbn0_4).1
        have hO_r := (hall0 _ (List.getElem_mem _) hb0_4).1
        by_cases hr0 : r = 0
        · subst hr0; rw [hr_eq, hwk_u1_eq]
        · have hrel' := List.pairwise_iff_getElem.mp hbnlex 0 r (by clear * - hM4 hbnl; omega) hr (by clear * - hr0; omega)
          rw [hr_eq] at hrel'; dsimp only [s5LexItems] at hrel'
          clear * - hrel' hsp0 hsp_r hO_0 hO_r hbn0_4 hb0_4 hwk_u1_eq; omega
      clear * - hle1 hge1; omega
    refine ⟨bn[0]'(by clear * - hM4 hbnl; omega), List.getElem_mem _, hbn0_4,
      Or.inr (fun u hu hu4 => by rw [hbn0_u1]; exact hall0 u (hbn4_sub u hu hu4) hu4),
      fun z hz hz2 hne => by rw [hbn0_u1]; exact hwk_d2 z (hbn2_sub z hz hz2) hz2 hne,
      fun hpos => by rw [hbn0_u1]; exact hbj_le_wk hpos⟩


private lemma s5_b4_c3_step_counts (b bn c cn : List S5Item) (bh bj bh' cj : S5Item)
    (hhb_deg : bh.deg = 4) (hhb_O0 : s5ItemO bh = 0) (hjb_deg : bj.deg = 2)
    (hbh'_deg : bh'.deg = 3) (hbh'_O : s5ItemO bh' = 2 + bj.u1 + cj.u1)
    (hbh'_u1 : bh'.u1 = bh.u1) (hbh'_df : bh'.dF = (2 + bj.u1 + cj.u1) + bh.dF)
    (hbj_u1 : bj.u1 = bj.dF) (hjc_pr : cj.deg = 3 ∧ s5ItemO cj = 0)
    (hbn_eq : bj ::ₘ bh ::ₘ (bn : Multiset S5Item) = bh' ::ₘ (b : Multiset S5Item))
    (hcn_eq : cj ::ₘ (cn : Multiset S5Item) = (c : Multiset S5Item))
    (hb4O : (b.filter (fun z => decide (z.deg = 4 ∧ 0 < s5ItemO z))).length ≤ 1)
    (hcu1lb : 1 ≤ (c.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length) :
    (∀ D, (bn.filter (fun z => decide (z.deg = D))).length + (if D = 2 then 1 else 0) + (if D = 4 then 1 else 0) =
        (b.filter (fun z => decide (z.deg = D))).length + (if D = 3 then 1 else 0)) ∧
    (∀ D, (cn.filter (fun z => decide (z.deg = D))).length + (if D = 3 then 1 else 0) =
        (c.filter (fun z => decide (z.deg = D))).length) ∧
    (bn.filter (fun z => decide (z.deg = 4 ∧ 0 < s5ItemO z))).length ≤ 1 ∧
    (bn.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length =
        (b.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + 1 ∧
    (bn.filter (fun z => decide (z.deg = 3 ∧ 3 ≤ s5ItemO z))).length ≤
        (b.filter (fun z => decide (z.deg = 3 ∧ 3 ≤ s5ItemO z))).length + 1 ∧
    (cn.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length =
        (c.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length - 1 ∧
    (cn.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length =
        (c.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length ∧
    (cn.filter (fun z => decide (0 < s5ItemO z))).length =
        (c.filter (fun z => decide (0 < s5ItemO z))).length ∧
    s5ItemsU1 bn + bj.u1 = s5ItemsU1 b ∧
    s5ItemsU1 cn + cj.u1 = s5ItemsU1 c ∧
    s5ItemsDF bn = s5ItemsDF b + 2 + cj.u1 := by
  have hbn_flt : ∀ D, (bn.filter (fun z => decide (z.deg = D))).length + (if D = 2 then 1 else 0) + (if D = 4 then 1 else 0) =
      (b.filter (fun z => decide (z.deg = D))).length + (if D = 3 then 1 else 0) := fun D => by
    let P : S5Item → Prop := fun z => z.deg = D
    have h1 := congrArg (fun m : Multiset S5Item => (m.filter P).card) hbn_eq
    have hbjD : P bj ↔ D = 2 := by dsimp only [P]; rw [hjb_deg]; exact eq_comm
    have hbhD : P bh ↔ D = 4 := by dsimp only [P]; rw [hhb_deg]; exact eq_comm
    have hbh'D : P bh' ↔ D = 3 := by dsimp only [P]; rw [hbh'_deg]; exact eq_comm
    by_cases h2 : D = 2
    · rw [Multiset.filter_cons_of_pos _ (hbjD.mpr h2), Multiset.filter_cons_of_neg _ (mt hbhD.mp (by omega)),
        Multiset.filter_cons_of_neg _ (mt hbh'D.mp (by omega)), Multiset.card_cons, Multiset.filter_coe, Multiset.filter_coe,
        Multiset.coe_card, Multiset.coe_card] at h1
      dsimp only [P] at h1; rw [if_pos h2, if_neg (by omega), if_neg (by omega)]; clear * - h1; omega
    · by_cases h4 : D = 4
      · rw [Multiset.filter_cons_of_neg _ (mt hbjD.mp h2), Multiset.filter_cons_of_pos _ (hbhD.mpr h4),
          Multiset.filter_cons_of_neg _ (mt hbh'D.mp (by omega)), Multiset.card_cons, Multiset.filter_coe, Multiset.filter_coe,
          Multiset.coe_card, Multiset.coe_card] at h1
        dsimp only [P] at h1; rw [if_neg h2, if_pos h4, if_neg (by omega)]; clear * - h1; omega
      · by_cases h3 : D = 3
        · rw [Multiset.filter_cons_of_neg _ (mt hbjD.mp h2), Multiset.filter_cons_of_neg _ (mt hbhD.mp h4),
            Multiset.filter_cons_of_pos _ (hbh'D.mpr h3), Multiset.card_cons, Multiset.filter_coe, Multiset.filter_coe,
            Multiset.coe_card, Multiset.coe_card] at h1
          dsimp only [P] at h1; rw [if_neg h2, if_neg h4, if_pos h3]; clear * - h1; omega
        · rw [Multiset.filter_cons_of_neg _ (mt hbjD.mp h2), Multiset.filter_cons_of_neg _ (mt hbhD.mp h4),
            Multiset.filter_cons_of_neg _ (mt hbh'D.mp h3), Multiset.filter_coe, Multiset.filter_coe,
            Multiset.coe_card, Multiset.coe_card] at h1
          dsimp only [P] at h1; rw [if_neg h2, if_neg h4, if_neg h3]; clear * - h1; omega
  have hcn_flt : ∀ D, (cn.filter (fun z => decide (z.deg = D))).length + (if D = 3 then 1 else 0) =
      (c.filter (fun z => decide (z.deg = D))).length := fun D => by
    let P : S5Item → Prop := fun z => z.deg = D
    have h1 := congrArg (fun m : Multiset S5Item => (m.filter P).card) hcn_eq
    have hcjD : P cj ↔ D = 3 := by dsimp only [P]; rw [hjc_pr.1]; exact eq_comm
    by_cases h3 : D = 3
    · rw [Multiset.filter_cons_of_pos _ (hcjD.mpr h3), Multiset.card_cons, Multiset.filter_coe, Multiset.filter_coe,
        Multiset.coe_card, Multiset.coe_card] at h1
      dsimp only [P] at h1; rw [if_pos h3]; clear * - h1; omega
    · rw [Multiset.filter_cons_of_neg _ (mt hcjD.mp h3), Multiset.filter_coe, Multiset.filter_coe,
        Multiset.coe_card, Multiset.coe_card] at h1
      dsimp only [P] at h1; rw [if_neg h3]; clear * - h1; omega
  have hbn4O : (bn.filter (fun z => decide (z.deg = 4 ∧ 0 < s5ItemO z))).length ≤ 1 := by
    let P : S5Item → Prop := fun z => z.deg = 4 ∧ 0 < s5ItemO z
    have h1 := congrArg (fun m : Multiset S5Item => (m.filter P).card) hbn_eq
    have hbjP : ¬ P bj := fun h => by dsimp only [P] at h; rw [hjb_deg] at h; omega
    have hbhP : ¬ P bh := fun h => by dsimp only [P] at h; rw [hhb_O0] at h; omega
    have hbh'P : ¬ P bh' := fun h => by dsimp only [P] at h; rw [hbh'_deg] at h; omega
    rw [Multiset.filter_cons_of_neg _ hbjP, Multiset.filter_cons_of_neg _ hbhP, Multiset.filter_cons_of_neg _ hbh'P,
      Multiset.filter_coe, Multiset.filter_coe, Multiset.coe_card, Multiset.coe_card] at h1
    dsimp only [P] at h1; clear * - h1 hb4O; omega
  have hbn3O : (bn.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length =
      (b.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + 1 := by
    let P : S5Item → Prop := fun z => z.deg = 3 ∧ 0 < s5ItemO z
    have h1 := congrArg (fun m : Multiset S5Item => (m.filter P).card) hbn_eq
    have hbjP : ¬ P bj := fun h => by dsimp only [P] at h; rw [hjb_deg] at h; omega
    have hbhP : ¬ P bh := fun h => by dsimp only [P] at h; rw [hhb_deg] at h; omega
    have hbh'P : P bh' := ⟨hbh'_deg, by rw [hbh'_O]; omega⟩
    rw [Multiset.filter_cons_of_neg _ hbjP, Multiset.filter_cons_of_neg _ hbhP, Multiset.filter_cons_of_pos _ hbh'P,
      Multiset.card_cons, Multiset.filter_coe, Multiset.filter_coe, Multiset.coe_card, Multiset.coe_card] at h1
    dsimp only [P] at h1; clear * - h1; omega
  have hbn3O3 : (bn.filter (fun z => decide (z.deg = 3 ∧ 3 ≤ s5ItemO z))).length ≤
      (b.filter (fun z => decide (z.deg = 3 ∧ 3 ≤ s5ItemO z))).length + 1 := by
    let P : S5Item → Prop := fun z => z.deg = 3 ∧ 3 ≤ s5ItemO z
    have h1 := congrArg (fun m : Multiset S5Item => (m.filter P).card) hbn_eq
    have hbjP : ¬ P bj := fun h => by dsimp only [P] at h; rw [hjb_deg] at h; omega
    have hbhP : ¬ P bh := fun h => by dsimp only [P] at h; rw [hhb_deg] at h; omega
    by_cases h3 : P bh'
    · rw [Multiset.filter_cons_of_neg _ hbjP, Multiset.filter_cons_of_neg _ hbhP, Multiset.filter_cons_of_pos _ h3,
        Multiset.card_cons, Multiset.filter_coe, Multiset.filter_coe, Multiset.coe_card, Multiset.coe_card] at h1
      dsimp only [P] at h1; clear * - h1; omega
    · rw [Multiset.filter_cons_of_neg _ hbjP, Multiset.filter_cons_of_neg _ hbhP, Multiset.filter_cons_of_neg _ h3,
        Multiset.filter_coe, Multiset.filter_coe, Multiset.coe_card, Multiset.coe_card] at h1
      dsimp only [P] at h1; clear * - h1; omega
  have hcn3u1 : (cn.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length =
      (c.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length - 1 := by
    let P : S5Item → Prop := fun z => z.deg = 3 ∧ s5ItemO z = 0
    have h1 := congrArg (fun m : Multiset S5Item => (m.filter P).card) hcn_eq
    have hcjP : P cj := hjc_pr
    rw [Multiset.filter_cons_of_pos _ hcjP, Multiset.card_cons, Multiset.filter_coe, Multiset.filter_coe,
      Multiset.coe_card, Multiset.coe_card] at h1
    dsimp only [P] at h1; clear * - h1 hcu1lb; omega
  have hcn3O : (cn.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length =
      (c.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length := by
    let P : S5Item → Prop := fun z => z.deg = 3 ∧ 0 < s5ItemO z
    have h1 := congrArg (fun m : Multiset S5Item => (m.filter P).card) hcn_eq
    have hcjP : ¬ P cj := fun h => by dsimp only [P] at h; rw [hjc_pr.2] at h; omega
    rw [Multiset.filter_cons_of_neg _ hcjP, Multiset.filter_coe, Multiset.filter_coe,
      Multiset.coe_card, Multiset.coe_card] at h1
    exact h1
  have hcnO : (cn.filter (fun z => decide (0 < s5ItemO z))).length =
      (c.filter (fun z => decide (0 < s5ItemO z))).length := by
    let P : S5Item → Prop := fun z => 0 < s5ItemO z
    have h1 := congrArg (fun m : Multiset S5Item => (m.filter P).card) hcn_eq
    have hcjP : ¬ P cj := fun h => by dsimp only [P] at h; rw [hjc_pr.2] at h; omega
    rw [Multiset.filter_cons_of_neg _ hcjP, Multiset.filter_coe, Multiset.filter_coe,
      Multiset.coe_card, Multiset.coe_card] at h1
    exact h1
  have hbn_u1 : s5ItemsU1 bn + bj.u1 = s5ItemsU1 b := by
    have h1 := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hbn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    change (bn.map s5ItemU1).sum + s5ItemU1 bj = (b.map s5ItemU1).sum
    change s5ItemU1 bh' = s5ItemU1 bh at hbh'_u1; clear * - h1 hbh'_u1; omega
  have hcn_u1 : s5ItemsU1 cn + cj.u1 = s5ItemsU1 c := by
    have h1 := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    change (cn.map s5ItemU1).sum + s5ItemU1 cj = (c.map s5ItemU1).sum; clear * - h1; omega
  have hbn_df : s5ItemsDF bn = s5ItemsDF b + 2 + cj.u1 := by
    have h1 := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    dsimp only [s5ItemsDF]; clear * - h1 hbh'_df hbj_u1; omega
  exact ⟨hbn_flt, hcn_flt, hbn4O, hbn3O, hbn3O3, hcn3u1, hcn3O, hcnO, hbn_u1, hcn_u1, hbn_df⟩


private lemma s5_F3A_b4_c3_loop :
    ∀ (k_rem : ℕ) {M b₁ c₁ sr h a3 a2 r c2 Dm_in B_hi C_hi : ℕ} (b c : List S5Item),
      3 ≤ M → 1 ≤ b₁ → 1 ≤ c₁ → 1 ≤ Dm_in →
      b.length = M → c.length = M →
      List.Pairwise s5LexItems b → List.Pairwise s5LexItems c →
      (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
      (∀ it ∈ b, 2 ≤ it.deg ∧ it.deg ≤ 4) → (∀ it ∈ c, 2 ≤ it.deg ∧ it.deg ≤ 3) →
      (b.filter (fun z => decide (z.deg = 4))).length = h →
      (b.filter (fun z => decide (z.deg = 3))).length = a3 →
      (b.filter (fun z => decide (z.deg = 2))).length = a2 →
      (c.filter (fun z => decide (z.deg = 3))).length = r →
      (c.filter (fun z => decide (z.deg = 2))).length = c2 →
      c₁ + k_rem = h →
      k_rem + b₁ ≤ a2 →
      k_rem + 2 ≤ (c.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length →
      k_rem ≤ sr →
      (b.filter (fun z => decide (z.deg = 4 ∧ 0 < s5ItemO z))).length ≤ 1 →
      (∀ it ∈ b, it.deg = 4 → (∀ op ∈ it.ops, s5OpDF op = 1) ∨
        ∃ op0 rest, it.ops = op0 :: rest ∧ s5OpDF op0 = 2 ∧ ∀ q ∈ rest, s5OpDF q = 1) →
      (∀ it ∈ b, it.deg = 2 → ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ b, it.deg = 3 → (∀ op ∈ it.ops, s5OpDF op = 1) ∨
        ∃ op0 rest, it.ops = op0 :: rest ∧ 2 ≤ s5OpDF op0 ∧ s5OpDF op0 ≤ 2 + B_hi + C_hi ∧
          ∀ q ∈ rest, s5OpDF q = 1) →
      (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm_in) →
      (∀ it ∈ b, it.deg = 2 → B_hi ≤ it.u1) →
      (∀ it ∈ c, it.deg = 3 → s5ItemO it = 0 → C_hi ≤ it.u1) →
      (∃ w ∈ b, w.deg = 4 ∧ (0 < s5ItemO w ∨ ∀ u ∈ b, u.deg = 4 → s5ItemO u = 0 ∧ u.u1 ≤ w.u1) ∧
        (∀ z ∈ b, z.deg = 2 → z.ops ≠ [] → z.u1 ≤ w.u1 + 1) ∧
        (0 < B_hi → B_hi ≤ w.u1 + 1)) →
      (∀ it ∈ b, it.deg = 4 → Dm_in - 2 ≤ it.u1) →
      (∀ it ∈ b, it.deg = 3 → 0 < s5ItemO it → Dm_in - 2 ≤ it.u1) →
      (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsU1 b ≤ M + b₁ →
      3 + sr + s5ItemsU1 c ≤ M + c₁ →
      ∃ (bf cf : List S5Item) (Bf Cf : ℕ),
        bf.length = M - k_rem ∧ cf.length = M - k_rem ∧
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ 4) ∧ (∀ it ∈ cf, 2 ≤ it.deg ∧ it.deg ≤ 3) ∧
        (bf.filter (fun z => decide (z.deg = 4))).length = c₁ ∧
        (bf.filter (fun z => decide (z.deg = 3))).length = a3 + k_rem ∧
        (bf.filter (fun z => decide (z.deg = 2))).length = a2 - k_rem ∧
        (cf.filter (fun z => decide (z.deg = 3))).length = r - k_rem ∧
        (cf.filter (fun z => decide (z.deg = 2))).length = c2 ∧
        (bf.filter (fun z => decide (z.deg = 4 ∧ 0 < s5ItemO z))).length ≤ 1 ∧
        (bf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length =
          (b.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + k_rem ∧
        (bf.filter (fun z => decide (z.deg = 3 ∧ 3 ≤ s5ItemO z))).length ≤
          (b.filter (fun z => decide (z.deg = 3 ∧ 3 ≤ s5ItemO z))).length + k_rem ∧
        (cf.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length =
          (c.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length - k_rem ∧
        (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length =
          (c.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length ∧
        (cf.filter (fun z => decide (0 < s5ItemO z))).length =
          (c.filter (fun z => decide (0 < s5ItemO z))).length ∧
        s5ItemsU1 cf ≤ s5ItemsU1 c ∧
        (∀ it ∈ bf, it.deg = 4 → (∀ op ∈ it.ops, s5OpDF op = 1) ∨
          ∃ op0 rest, it.ops = op0 :: rest ∧ s5OpDF op0 = 2 ∧ ∀ q ∈ rest, s5OpDF q = 1) ∧
        (∀ it ∈ bf, it.deg = 2 → ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ bf, it.deg = 3 → (∀ op ∈ it.ops, s5OpDF op = 1) ∨
          ∃ op0 rest, it.ops = op0 :: rest ∧ 2 ≤ s5OpDF op0 ∧ s5OpDF op0 ≤ 2 + Bf + Cf ∧
            ∀ q ∈ rest, s5OpDF q = 1) ∧
        (∀ it ∈ cf, it ∈ c) ∧
        (∀ it ∈ bf, it.deg = 2 → Bf ≤ it.u1) ∧
        (∀ it ∈ cf, it.deg = 3 → s5ItemO it = 0 → Cf ≤ it.u1) ∧
        (∃ w ∈ bf, w.deg = 4 ∧ (∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] → z.u1 ≤ w.u1 + 1) ∧
          (0 < Bf → Bf ≤ w.u1 + 1)) ∧
        (∀ it ∈ bf, it.deg = 4 → Dm_in - 2 ≤ it.u1) ∧
        (∀ it ∈ bf, it.deg = 3 → 0 < s5ItemO it → Dm_in - 2 ≤ it.u1) ∧
        (bf.map S5Item.deg).sum = (2 * (M - k_rem) + 1) + (sr - k_rem) + c₁ ∧
        (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
        s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
        (sr - k_rem) + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
        (2 * (M - k_rem) + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
        (sr - k_rem) + 3 ≤ (M - k_rem) + c₁ ∧ (sr - k_rem) + 3 ≤ (M - k_rem) + b₁ ∧
        3 + (sr - k_rem) + s5ItemsU1 bf ≤ (M - k_rem) + b₁ ∧
        3 + (sr - k_rem) + s5ItemsU1 cf ≤ (M - k_rem) + c₁ ∧
        s5ItemsDF b + 2 * k_rem ≤ s5ItemsDF bf := by
  intro k_rem
  induction k_rem with
  | zero =>
    intro M b₁ c₁ sr h a3 a2 r c2 Dm_in B_hi C_hi b c hM3 hb1 hc1 hDm1 hbl hcl hblex hclex
      hball hcall hbr hcr hhe ha3e ha2e hre hc2e hrel ha2lb hcu1lb hsrlb hb4O hb4inv hb2inv hb3inv
      hcops hBhi hChi hw_keep hDm_b4 hDm_b3 hs1 hs2 hsrc hsrb hubb hubc
    rcases hw_keep with ⟨w, hw_in, hw4, _, hwd2, hwB⟩
    refine ⟨b, c, B_hi, C_hi, by simpa using hbl, by simpa using hcl, hblex, hclex, hball, hcall,
      hbr, hcr, by clear * - hhe hrel; omega, by simpa using ha3e, by simpa using ha2e,
      by simpa using hre, hc2e, hb4O, by simp, by simp, by simp, rfl, rfl, le_rfl, hb4inv, hb2inv, hb3inv,
      fun _ h => h, hBhi, hChi, ⟨w, hw_in, hw4, hwd2, hwB⟩, hDm_b4, hDm_b3,
      by simpa using hs1, hs2, rfl, rfl, by simp, by simp, by simpa using hsrc, by simpa using hsrb,
      by simpa using hubb, by simpa using hubc, by omega⟩
  | succ k ih =>
    intro M b₁ c₁ sr h a3 a2 r c2 Dm_in B_hi C_hi b c hM3 hb1 hc1 hDm1 hbl hcl hblex hclex
      hball hcall hbr hcr hhe ha3e ha2e hre hc2e hrel ha2lb hcu1lb hsrlb hb4O hb4inv hb2inv hb3inv
      hcops hBhi hChi hw_keep hDm_b4 hDm_b3 hs1 hs2 hsrc hsrb hubb hubc
    have hbpw : List.Pairwise (fun x y => x.deg ≥ y.deg) b := hblex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
    have hcpw : List.Pairwise (fun x y => x.deg ≥ y.deg) c := hclex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
    rcases s5_list_432_counts hbpw hbr with ⟨hb_tot, _, hb_4, hb_3, hb_2⟩
    rcases s5_list_32_counts hcpw hcr with ⟨hc_tot, _, hc_3, hc_2⟩
    rw [hhe, ha3e, ha2e, hbl] at hb_tot; rw [hre, hc2e, hcl] at hc_tot
    have hM4 : 4 ≤ M := by clear * - hb_tot hrel hc1 ha2lb hb1; omega
    have hr_ge : k + 3 ≤ r := by
      have hsub := List.length_filter_le (p := fun z : S5Item => decide (s5ItemO z = 0)) (c.filter (fun z => decide (z.deg = 3)))
      have hfeq : (c.filter (fun z => decide (z.deg = 3))).filter (fun z => decide (s5ItemO z = 0)) =
          c.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0)) := by
        rw [List.filter_filter]; exact List.filter_congr (fun z _ => by simp [Bool.and_comm])
      rw [hfeq] at hsub; clear * - hsub hcu1lb hre; omega
    let jb := M - 1
    have hjbM : jb < M := by dsimp only [jb]; clear * - hM4; omega
    have hjb_deg : (b[jb]'(by clear * - hjbM hbl; omega)).deg = 2 :=
      hb_2 jb (by clear * - hjbM hbl; omega) (by rw [hhe, ha3e]; dsimp only [jb]; clear * - hb_tot ha2lb hb1; omega)
    have hjb_min : ∀ i (hi : i < M), (b[i]'(by clear * - hi hbl; omega)).deg = 2 →
        (b[jb]'(by clear * - hjbM hbl; omega)).u1 ≤ (b[i]'(by clear * - hi hbl; omega)).u1 := fun i hi hd2 => by
      have h1 := (s5Item_u1_only_O0 _ (hb2inv _ (List.getElem_mem (n := jb) (by clear * - hjbM hbl; omega)) hjb_deg)).2
      have h2 := (s5Item_u1_only_O0 _ (hb2inv _ (List.getElem_mem (n := i) (by clear * - hi hbl; omega)) hd2)).2
      rw [h1, h2]
      by_cases he : i = jb; subst he; exact le_rfl
      have hrel' := List.pairwise_iff_getElem.mp hblex i jb (by clear * - hi hbl; omega) (by clear * - hjbM hbl; omega) (by dsimp only [jb] at he ⊢; clear * - hi he; omega)
      dsimp only [s5LexItems] at hrel'; clear * - hrel' hd2 hjb_deg; omega
    let c3_u1_idxs := (List.finRange M).filter (fun i : Fin M => decide (((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 ∧ s5ItemO ((c)[i.val]'(by clear * - i hcl; omega)) = 0))
    have hc3_u1_ne : c3_u1_idxs ≠ [] := by
      intro hnil
      have hex : ∃ z ∈ c, z.deg = 3 ∧ s5ItemO z = 0 := by
        have hpos : 0 < (c.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length := by clear * - hcu1lb; omega
        rcases List.exists_mem_of_length_pos hpos with ⟨z, hz⟩
        rcases List.mem_filter.mp hz with ⟨hzm, hzp⟩; exact ⟨z, hzm, by simpa using hzp⟩
      rcases hex with ⟨z, hzm, hz3, hzO⟩
      rcases List.getElem_of_mem hzm with ⟨i, hi, rfl⟩
      have hm : (⟨i, by clear * - hi hcl; omega⟩ : Fin M) ∈ c3_u1_idxs :=
        List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hz3, hzO]⟩
      rw [hnil] at hm; simp at hm
    let jc_fin := s5ArgMinBy (fun i : Fin M => ((c)[i.val]'(by clear * - i hcl; omega)).u1) c3_u1_idxs hc3_u1_ne
    rcases s5ArgMinBy_props (fun i : Fin M => ((c)[i.val]'(by clear * - i hcl; omega)).u1) c3_u1_idxs hc3_u1_ne with ⟨hjc_mem, hjc_opt⟩
    let jc := jc_fin.val
    have hjcM : jc < M := jc_fin.isLt
    have hjc_pr : ((c)[jc]'(by clear * - hjcM hcl; omega)).deg = 3 ∧ s5ItemO ((c)[jc]'(by clear * - hjcM hcl; omega)) = 0 := by
      have := (List.mem_filter.mp hjc_mem).2; simpa [jc] using this
    have hjc_min : ∀ i (hi : i < M), ((c)[i]'(by clear * - hi hcl; omega)).deg = 3 → s5ItemO ((c)[i]'(by clear * - hi hcl; omega)) = 0 →
        ((c)[jc]'(by clear * - hjcM hcl; omega)).u1 ≤ ((c)[i]'(by clear * - hi hcl; omega)).u1 := fun i hi hd3 hO0 =>
      hjc_opt ⟨i, hi⟩ (List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hd3, hO0]⟩)
    rcases hw_keep with ⟨w_k, hwk_in, hwk4, hwk_prop, hwk_d2, hwk_B⟩
    have hex_hb : ∃ hb : Fin M, (b[hb.val]'(by clear * - hb hbl; omega)).deg = 4 ∧
        s5ItemO (b[hb.val]'(by clear * - hb hbl; omega)) = 0 ∧
        (hb.val ≠ 0 ∨ 0 < s5ItemO w_k) := by
      by_cases hO_wk : 0 < s5ItemO w_k
      · have hne_u1 : (b.filter (fun z => decide (z.deg = 4 ∧ s5ItemO z = 0))).length ≥ 1 := by
          have hsp : (b.filter (fun z => decide (z.deg = 4))).length =
              (b.filter (fun z => decide (z.deg = 4 ∧ 0 < s5ItemO z))).length +
              (b.filter (fun z => decide (z.deg = 4 ∧ s5ItemO z = 0))).length := by
            clear * - ; induction b with | nil => simp | cons a tl ih =>
              by_cases h4 : a.deg = 4
              · by_cases hO : 0 < s5ItemO a
                · rw [List.filter_cons_of_pos (by simp [h4]),
                    List.filter_cons_of_pos (by simp [h4, hO]),
                    List.filter_cons_of_neg (by simp; intro _; clear * - hO; omega)]
                  simp only [List.length_cons]; clear * - ih; omega
                · rw [List.filter_cons_of_pos (by simp [h4]),
                    List.filter_cons_of_neg (by simp [h4, hO]),
                    List.filter_cons_of_pos (by simp [h4]; clear * - hO; omega)]
                  simp only [List.length_cons]; clear * - ih; omega
              · rw [List.filter_cons_of_neg (by simp [h4]),
                  List.filter_cons_of_neg (by simp [h4]),
                  List.filter_cons_of_neg (by simp [h4])]
                exact ih
          clear * - hsp hhe hrel hc1 hb4O; omega
        have hne_pos : 0 < (b.filter (fun z => decide (z.deg = 4 ∧ s5ItemO z = 0))).length := by clear * - hne_u1; omega
        rcases List.exists_mem_of_length_pos hne_pos with ⟨z, hz⟩
        rcases List.mem_filter.mp hz with ⟨hzm, hzp⟩
        rcases List.getElem_of_mem hzm with ⟨i, hi, rfl⟩
        have hp : (b[i]'hi).deg = 4 ∧ s5ItemO (b[i]'hi) = 0 := by simpa using hzp
        exact ⟨⟨i, by clear * - hi hbl; omega⟩, hp.1, hp.2, Or.inr hO_wk⟩
      · have hall0 := hwk_prop.resolve_left hO_wk
        have h1M : 1 < M := by clear * - hM4; omega
        have hb1_4 : (b[1]'(by clear * - h1M hbl; omega)).deg = 4 :=
          hb_4 1 (by clear * - h1M hbl; omega) (by rw [hhe]; clear * - hrel hc1; omega)
        exact ⟨⟨1, h1M⟩, hb1_4, (hall0 _ (List.getElem_mem _) hb1_4).1, Or.inl Nat.one_ne_zero⟩
    rcases hex_hb with ⟨hb_fin, hhb_deg, hhb_O0, hhb_ne_keep⟩
    let hb := hb_fin.val
    have hhbM : hb < M := hb_fin.isLt
    change (b[hb]'(by clear * - hhbM hbl; omega)).deg = 4 at hhb_deg
    change s5ItemO (b[hb]'(by clear * - hhbM hbl; omega)) = 0 at hhb_O0
    have hjb_ne_hb : jb ≠ hb := by
      intro heq
      have hdeg : (b[jb]'(by clear * - hjbM hbl; omega)).deg = (b[hb]'(by clear * - hhbM hbl; omega)).deg := by simp only [heq]
      clear * - hdeg hhb_deg hjb_deg; omega
    have hother_c3 : ∃ k, ∃ hk : k < M, k ≠ jc ∧ 3 ≤ ((c)[k]'(hcl.symm ▸ hk)).deg := by
      by_cases h0 : jc = 0
      · exact ⟨1, by clear * - hM4; omega, by clear * - h0; omega, by rw [hc_3 1 (by clear * - hM4 hcl; omega) (by rw [hre]; clear * - hr_ge; omega)]⟩
      · exact ⟨0, by clear * - hM4; omega, by clear * - h0; omega, by rw [hc_3 0 (by clear * - hM4 hcl; omega) (by rw [hre]; clear * - hr_ge; omega)]⟩
    rcases s5_pk_step_pairW_host b c hM4 hbl hcl hball hcall hhbM hjbM hjb_ne_hb hjcM
        (Or.inl (by clear * - hhb_deg hjc_pr hjb_deg; omega))
        hother_c3 (by clear * - hjb_deg hjc_pr; omega) (by clear * - hhb_deg hjc_pr hjb_deg; omega)
        (by clear * - hjc_pr hsrlb; omega) hs1 hs2 hsrc hsrb with
      ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, _, hcnlex, hcn_all, _, hb_host_in,
       hbn_eq, hcn_eq, hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb'⟩
    let bh := b[hb]'(by clear * - hhbM hbl; omega)
    let bj := b[jb]'(by clear * - hjbM hbl; omega)
    let cj := (c)[jc]'(by clear * - hjcM hcl; omega)
    let op : S5Op := S5Op.pairW bj.deg cj.deg bj.ops cj.ops
    let bh' : S5Item := ⟨bh.deg - (cj.deg - bj.deg), op :: bh.ops⟩
    change bh' ∈ bn at hb_host_in
    change bj ::ₘ bh ::ₘ (bn : Multiset S5Item) = bh' ::ₘ (b : Multiset S5Item) at hbn_eq
    change cj ::ₘ (cn : Multiset S5Item) = (c : Multiset S5Item) at hcn_eq
    have hbh'_deg : bh'.deg = 3 := by dsimp only [bh', bh, bj, cj]; clear * - hhb_deg hjc_pr hjb_deg; omega
    have hbj_u1 : bj.u1 = bj.dF := (s5Item_u1_only_O0 bj (hb2inv bj (List.getElem_mem _) hjb_deg)).2
    have hcj_u1 : cj.u1 = cj.dF := by
      have hsp := s5Item_dF_eq_u1_add_O cj (fun q hq => (hcops cj (List.getElem_mem _) q hq).1)
      have hO : s5ItemO cj = 0 := hjc_pr.2
      clear * - hsp hO; omega
    have hop_df : s5OpDF op = 2 + bj.u1 + cj.u1 := by
      change 2 + bj.dF + cj.dF = 2 + bj.u1 + cj.u1; rw [hbj_u1, hcj_u1]
    have hbh_op1 : ∀ q ∈ bh.ops, s5OpDF q = 1 := by
      rcases hb4inv bh (List.getElem_mem _) hhb_deg with h1 | ⟨op0, rest, hops, h2, _⟩
      · exact h1
      · exfalso; have hO : 2 ≤ s5ItemO bh := by
          dsimp only [s5ItemO]; rw [hops, List.filter_cons, if_pos (by simp [h2])]; simp [h2]
        dsimp only [bh] at hO; clear * - hO hhb_O0; omega
    have hbh'_O : s5ItemO bh' = 2 + bj.u1 + cj.u1 := by
      dsimp only [bh', s5ItemO]
      have hflt_r : bh.ops.filter (fun q => decide (2 ≤ s5OpDF q)) = [] :=
        List.filter_eq_nil_iff.mpr (fun q hq => by simp [hbh_op1 q hq])
      rw [List.filter_cons_of_pos (by simp; clear * - hop_df; omega), hflt_r]; simp [hop_df]
    have hbh'_u1 : bh'.u1 = bh.u1 := by
      dsimp only [bh', S5Item.u1, s5ItemU1]
      rw [List.filter_cons_of_neg (by simp; clear * - hop_df; omega)]
    have hsr_sub : sr - (((c)[jc]'(by clear * - hjcM hcl; omega)).deg - 2) = sr - 1 := by clear * - hjc_pr; omega
    rw [hsr_sub] at hs1' hds' hsrc' hsrb'
    have hcn_sub : ∀ it ∈ cn, it ∈ c := fun it hit => by
      have hm : it ∈ (cj ::ₘ (cn : Multiset S5Item)) := by simp [hit]
      rw [hcn_eq] at hm; exact Multiset.mem_coe.mp hm
    have hbn_r : ∀ it ∈ bn, 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => by
      have hm : it ∈ (bj ::ₘ bh ::ₘ (bn : Multiset S5Item)) := by simp [hit]
      rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
      · clear * - hbh'_deg; omega
      · exact hbr it (Multiset.mem_coe.mp hcur)
    have hcn_r : ∀ it ∈ cn, 2 ≤ it.deg ∧ it.deg ≤ 3 := fun it hit => hcr it (hcn_sub it hit)
    have hbh'_df : bh'.dF = (2 + bj.u1 + cj.u1) + bh.dF := by dsimp only [bh', S5Item.dF, s5OpsDF]; rw [hop_df]
    rcases s5_b4_c3_step_counts b bn c cn bh bj bh' cj hhb_deg hhb_O0 hjb_deg hbh'_deg hbh'_O hbh'_u1 hbh'_df
        hbj_u1 hjc_pr hbn_eq hcn_eq hb4O (by clear * - hcu1lb; omega) with
      ⟨hbn_flt, hcn_flt, hbn4O, hbn3O, hbn3O3, hcn3u1, hcn3O, hcnO, hbn_u1, hcn_u1, hbn_df⟩
    have hB_le : B_hi ≤ bj.u1 := hBhi bj (List.getElem_mem _) hjb_deg
    have hC_le : C_hi ≤ cj.u1 := hChi cj (List.getElem_mem _) hjc_pr.1 hjc_pr.2
    have hwk_in_bn := s5_b4_c3_step_wk b bn bh' w_k hM4 hbl hbnl hblex hbnlex hbn_r hhbM hjbM
      hhb_deg hhb_O0 hjb_deg hbh'_deg hbn_eq
      (hb_4 0 (by clear * - hM4 hbl; omega) (by rw [hhe]; clear * - hrel hc1; omega))
      (by have := hbn_flt 4; simp [hhe] at this; clear * - this hrel hc1; omega)
      hb4inv hwk_in hwk4 hwk_prop hwk_d2 hhb_ne_keep
    rcases ih (M := M - 1) (b₁ := b₁) (c₁ := c₁) (sr := sr - 1) (h := h - 1) (a3 := a3 + 1) (a2 := a2 - 1)
        (r := r - 1) (c2 := c2) (Dm_in := Dm_in) (B_hi := bj.u1) (C_hi := cj.u1) bn cn
        (by clear * - hM4; omega) hb1 hc1 hDm1 hbnl hcnl hbnlex hcnlex hbn_all hcn_all hbn_r hcn_r
        (by have := hbn_flt 4; simp [hhe] at this; clear * - this hrel hc1; omega)
        (by have := hbn_flt 3; simp [ha3e] at this; exact this)
        (by have := hbn_flt 2; simp [ha2e] at this; clear * - this ha2lb hb1; omega)
        (by have := hcn_flt 3; simp [hre] at this; clear * - this hr_ge; omega)
        (by have := hcn_flt 2; simp [hc2e] at this; exact this)
        (by clear * - hrel; omega) (by clear * - ha2lb; omega) (by rw [hcn3u1]; clear * - hcu1lb; omega)
        (by clear * - hsrlb; omega) hbn4O
        (fun it hit hd4 => by
          have hm : it ∈ (bj ::ₘ bh ::ₘ (bn : Multiset S5Item)) := by simp [hit]
          rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
          · exfalso; clear * - hd4 hbh'_deg; omega
          · exact hb4inv it (Multiset.mem_coe.mp hcur) hd4)
        (fun it hit hd2 => by
          have hm : it ∈ (bj ::ₘ bh ::ₘ (bn : Multiset S5Item)) := by simp [hit]
          rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
          · exfalso; clear * - hd2 hbh'_deg; omega
          · exact hb2inv it (Multiset.mem_coe.mp hcur) hd2)
        (fun it hit hd3 => by
          have hm : it ∈ (bj ::ₘ bh ::ₘ (bn : Multiset S5Item)) := by simp [hit]
          rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
          · exact Or.inr ⟨op, bh.ops, rfl, by clear * - hop_df; omega, by clear * - hop_df; omega, hbh_op1⟩
          · rcases hb3inv it (Multiset.mem_coe.mp hcur) hd3 with h1 | ⟨op0, rest, hops, h2, hub, hr1⟩
            · exact Or.inl h1
            · exact Or.inr ⟨op0, rest, hops, h2, by clear * - hub hB_le hC_le; omega, hr1⟩)
        (fun it hit => hcops it (hcn_sub it hit))
        (fun it hit hd2 => by
          have hm : it ∈ (bj ::ₘ bh ::ₘ (bn : Multiset S5Item)) := by simp [hit]
          rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
          · exfalso; clear * - hd2 hbh'_deg; omega
          · rcases List.getElem_of_mem (Multiset.mem_coe.mp hcur) with ⟨j, hj, rfl⟩
            exact hjb_min j (by clear * - hj hbl; omega) hd2)
        (fun it hit hd3 hO0 => by
          rcases List.getElem_of_mem (hcn_sub it hit) with ⟨j, hj, rfl⟩
          exact hjc_min j (by clear * - hj hcl; omega) hd3 hO0)
        hwk_in_bn
        (fun it hit hd4 => by
          have hm : it ∈ (bj ::ₘ bh ::ₘ (bn : Multiset S5Item)) := by simp [hit]
          rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
          · exfalso; clear * - hd4 hbh'_deg; omega
          · exact hDm_b4 it (Multiset.mem_coe.mp hcur) hd4)
        (fun it hit hd3 hO => by
          have hm : it ∈ (bj ::ₘ bh ::ₘ (bn : Multiset S5Item)) := by simp [hit]
          rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
          · rw [hbh'_u1]; exact hDm_b4 bh (List.getElem_mem _) hhb_deg
          · exact hDm_b3 it (Multiset.mem_coe.mp hcur) hd3 hO)
        hs1' hs2' hsrc' hsrb'
        (by clear * - hubb hbn_u1 hM4 hsrlb; omega)
        (by clear * - hubc hcn_u1 hM4 hsrlb; omega) with
      ⟨bf, cf, Bf, Cf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h15b, h16, h17, h17b, h17c,
       h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37⟩
    have hMs : M - 1 - k = M - (k + 1) := by clear * - ; omega
    have hsrs : sr - 1 - k = sr - (k + 1) := by clear * - ; omega
    have ha2s : a2 - 1 - k = a2 - (k + 1) := by clear * - ; omega
    have hrs : r - 1 - k = r - (k + 1) := by clear * - ; omega
    have ha3s : a3 + 1 + k = a3 + (k + 1) := by clear * - ; omega
    rw [hMs] at h1 h2 h27 h32 h33 h34 h35 h36
    rw [hsrs] at h27 h31 h33 h34 h35 h36
    rw [ha3s] at h10; rw [ha2s] at h11; rw [hrs] at h12
    refine ⟨bf, cf, Bf, Cf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      by rw [h15, hbn3O]; omega, by clear * - h15b hbn3O3; omega,
      by rw [h16, hcn3u1]; omega, by rw [h17, hcn3O], by rw [h17b, hcnO], by clear * - h17c hcn_u1; omega,
      h18, h19, h20, fun it hit => hcn_sub it (h21 it hit), h22, h23, h24, h25, h26,
      h27, h28, by rw [h29, hwm'], by rw [h30, hcm'],
      by clear * - h31 hds'; omega, by clear * - h32 hdf'; omega, h33, h34, h35, h36,
      by clear * - h37 hbn_df; omega⟩


private lemma s5_b4c3_build_b_sw {M' c₁ need a3 a2' Bf Cf : ℕ} (bf : List S5Item)
    (hc1 : 1 ≤ c₁) (_hneed : 1 ≤ need) (hbfl : bf.length = M')
    (hbr : ∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ 4)
    (hbtot : c₁ + (need + a3) + a2' = M')
    (hf4 : (bf.filter (fun z => decide (z.deg = 4))).length = c₁)
    (hf3 : (bf.filter (fun z => decide (z.deg = 3))).length = a3 + need)
    (_hf2 : (bf.filter (fun z => decide (z.deg = 2))).length = a2')
    (hf3O_ge : need ≤ (bf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length)
    (hf3O3_le : (bf.filter (fun z => decide (z.deg = 3 ∧ 3 ≤ s5ItemO z))).length ≤ need)
    (hb3_inv : ∀ it ∈ bf, it.deg = 3 → (∀ op ∈ it.ops, s5OpDF op = 1) ∨
      ∃ op0 rest, it.ops = op0 :: rest ∧ 2 ≤ s5OpDF op0 ∧ s5OpDF op0 ≤ 2 + Bf + Cf ∧ ∀ q ∈ rest, s5OpDF q = 1)
    (hw_keep : ∃ w ∈ bf, w.deg = 4 ∧ (∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] → z.u1 ≤ w.u1 + 1) ∧
      (0 < Bf → Bf ≤ w.u1 + 1)) :
    ∃ (b_sw : List S5Item) (hbswl : b_sw.length = M'),
      (b_sw : Multiset S5Item) = (bf : Multiset S5Item) ∧
      (∀ k (hk : k < M'),
        (k < c₁ → (b_sw[k]'(by clear * - hk hbswl; omega)).deg = 4) ∧
        (c₁ ≤ k → k < c₁ + need + a3 → (b_sw[k]'(by clear * - hk hbswl; omega)).deg = 3) ∧
        (c₁ + need + a3 ≤ k → (b_sw[k]'(by clear * - hk hbswl; omega)).deg = 2)) ∧
      (∀ k (hk : k < M'), c₁ ≤ k → k < c₁ + need → 2 ≤ s5ItemO (b_sw[k]'(by clear * - hk hbswl; omega))) ∧
      (∀ k (hk : k < M'), c₁ + need ≤ k → k < c₁ + need + a3 →
        s5ItemO (b_sw[k]'(by clear * - hk hbswl; omega)) = 0 ∨
        (s5ItemO (b_sw[k]'(by clear * - hk hbswl; omega)) = 2 ∧ ∃ op ∈ (b_sw[k]'(by clear * - hk hbswl; omega)).ops, s5OpDF op = 2)) ∧
      (∀ it ∈ b_sw, it.deg = 4 → it.u1 ≤ (b_sw[0]'(by clear * - hc1 hbtot hbswl; omega)).u1) ∧
      (∀ z ∈ b_sw, z.deg = 2 → z.ops ≠ [] → z.u1 ≤ (b_sw[0]'(by clear * - hc1 hbtot hbswl; omega)).u1 + 1) ∧
      (0 < Bf → Bf ≤ (b_sw[0]'(by clear * - hc1 hbtot hbswl; omega)).u1 + 1) := by
  let b4 := bf.filter (fun z => decide (z.deg = 4))
  let b3_gt2 := bf.filter (fun z => decide (z.deg = 3 ∧ 3 ≤ s5ItemO z))
  let b3_eq2 := bf.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 2))
  let b3_u1 := bf.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))
  let b2 := bf.filter (fun z => decide (z.deg = 2))
  have hb4_ne : b4 ≠ [] := fun h => by have := congrArg List.length h; simp [b4, hf4] at this; clear * - this hc1; omega
  let b0 := s5ArgMinBy (fun z : S5Item => s5ItemsU1 bf - z.u1) b4 hb4_ne
  rcases s5ArgMinBy_props (fun z : S5Item => s5ItemsU1 bf - z.u1) b4 hb4_ne with ⟨hb0_mem, hb0_opt⟩
  let b4_sw := b0 :: b4.erase b0
  have hb4_sw_ms : (b4_sw : Multiset S5Item) = (b4 : Multiset S5Item) := by
    dsimp only [b4_sw]; rw [← Multiset.cons_coe, ← Multiset.coe_erase, Multiset.cons_erase (Multiset.mem_coe.mpr hb0_mem)]
  have hb4_sw_len : b4_sw.length = c₁ := by
    have := congrArg Multiset.card hb4_sw_ms; simpa [b4, hf4] using this
  have hb3_O_val : ∀ z ∈ bf, z.deg = 3 → s5ItemO z = 0 ∨ (s5ItemO z = 2 ∧ ∃ op ∈ z.ops, s5OpDF op = 2) ∨ 3 ≤ s5ItemO z := by
    intro z hz h3
    rcases hb3_inv z hz h3 with h1 | ⟨op0, rest, hops, h2, _, hr1⟩
    · exact Or.inl (s5Item_u1_only_O0 z h1).1
    · have hOeq : s5ItemO z = s5OpDF op0 := by
        dsimp only [s5ItemO]; rw [hops, List.filter_cons, if_pos (by simp [h2])]
        have hfr : rest.filter (fun q => decide (2 ≤ s5OpDF q)) = [] := List.filter_eq_nil_iff.mpr (fun q hq => by simp [hr1 q hq])
        rw [hfr]; simp
      by_cases he2 : s5OpDF op0 = 2
      · exact Or.inr (Or.inl ⟨by rw [hOeq, he2], op0, by rw [hops]; simp, he2⟩)
      · exact Or.inr (Or.inr (by clear * - hOeq h2 he2; omega))
  have hb3_ms : (b3_gt2 : Multiset S5Item) + (b3_eq2 : Multiset S5Item) + (b3_u1 : Multiset S5Item) =
      (bf.filter (fun z => decide (z.deg = 3)) : Multiset S5Item) := by
    have haux : ∀ L : List S5Item, (∀ z ∈ L, z.deg = 3 → s5ItemO z = 0 ∨ s5ItemO z = 2 ∨ 3 ≤ s5ItemO z) →
        ((L.filter (fun z => decide (z.deg = 3 ∧ 3 ≤ s5ItemO z)) : Multiset S5Item) +
         (L.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 2)) : Multiset S5Item) +
         (L.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0)) : Multiset S5Item)) =
        (L.filter (fun z => decide (z.deg = 3)) : Multiset S5Item) := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hL
        have iht := ih (fun z hz => hL z (by simp [hz]))
        by_cases h3 : a.deg = 3
        · rcases hL a (by simp) h3 with h0 | h2 | hge3
          · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h h0; omega),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h h0; omega),
              List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact ⟨h3, h0⟩),
              List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact h3)]
            simp only [← Multiset.cons_coe, Multiset.add_cons, iht]
          · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h h2; omega),
              List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact ⟨h3, h2⟩),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h h2; omega),
              List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact h3)]
            simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons, iht]
          · rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact ⟨h3, hge3⟩),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h hge3; omega),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h hge3; omega),
              List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact h3)]
            simp only [← Multiset.cons_coe, Multiset.cons_add, iht]
        · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; exact h3 h.1),
            List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; exact h3 h.1),
            List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; exact h3 h.1),
            List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact h3)]
          exact iht
    exact haux bf (fun z hz h3 => by rcases hb3_O_val z hz h3 with h | ⟨h, _⟩ | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
  have hb3O_ms : (b3_gt2 : Multiset S5Item) + (b3_eq2 : Multiset S5Item) =
      (bf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z)) : Multiset S5Item) := by
    have haux : ∀ L : List S5Item, (∀ z ∈ L, z.deg = 3 → s5ItemO z = 0 ∨ s5ItemO z = 2 ∨ 3 ≤ s5ItemO z) →
        ((L.filter (fun z => decide (z.deg = 3 ∧ 3 ≤ s5ItemO z)) : Multiset S5Item) +
         (L.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 2)) : Multiset S5Item)) =
        (L.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z)) : Multiset S5Item) := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hL
        have iht := ih (fun z hz => hL z (by simp [hz]))
        by_cases h3 : a.deg = 3
        · rcases hL a (by simp) h3 with h0 | h2 | hge3
          · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h h0; omega),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h h0; omega),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h h0; omega)]
            exact iht
          · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h h2; omega),
              List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact ⟨h3, h2⟩),
              List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact ⟨h3, by clear * - h2; omega⟩)]
            simp only [← Multiset.cons_coe, Multiset.add_cons, iht]
          · rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact ⟨h3, hge3⟩),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h hge3; omega),
              List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact ⟨h3, by clear * - hge3; omega⟩)]
            simp only [← Multiset.cons_coe, Multiset.cons_add, iht]
        · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; exact h3 h.1),
            List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; exact h3 h.1),
            List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; exact h3 h.1)]
          exact iht
    exact haux bf (fun z hz h3 => by rcases hb3_O_val z hz h3 with h | ⟨h, _⟩ | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
  have hb3O_len : b3_gt2.length + b3_eq2.length = (bf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length := by
    have := congrArg Multiset.card hb3O_ms; simpa using this
  have hb3_len_tot : b3_gt2.length + b3_eq2.length + b3_u1.length = a3 + need := by
    have := congrArg Multiset.card hb3_ms; simp only [Multiset.card_add, Multiset.coe_card, hf3] at this; clear * - this; omega
  change b3_gt2.length ≤ need at hf3O3_le
  let k_take := need - b3_gt2.length
  let b3_new := b3_gt2 ++ b3_eq2.take k_take
  let b3_old := b3_eq2.drop k_take ++ b3_u1
  have hb3_new_len : b3_new.length = need := by
    dsimp only [b3_new, k_take]; rw [List.length_append, List.length_take]
    clear * - hb3O_len hf3O_ge hf3O3_le; omega
  have hb3_old_len : b3_old.length = a3 := by
    dsimp only [b3_old, k_take]; rw [List.length_append, List.length_drop]
    clear * - hb3_len_tot hb3O_len hf3O_ge hf3O3_le; omega
  let b_sw := b4_sw ++ b3_new ++ b3_old ++ b2
  have hb_sw_ms : (b_sw : Multiset S5Item) = (bf : Multiset S5Item) := by
    have htd : (b3_new : Multiset S5Item) + (b3_old : Multiset S5Item) =
        (bf.filter (fun z => decide (z.deg = 3)) : Multiset S5Item) := by
      have heq : (b3_eq2.take k_take : Multiset S5Item) + (b3_eq2.drop k_take : Multiset S5Item) = (b3_eq2 : Multiset S5Item) := by
        rw [Multiset.coe_add, List.take_append_drop]
      dsimp only [b3_new, b3_old]
      rw [← hb3_ms, ← heq]; simp only [← Multiset.coe_add]; abel
    have hall : (b4 : Multiset S5Item) + (bf.filter (fun z => decide (z.deg = 3)) : Multiset S5Item) + (b2 : Multiset S5Item) = (bf : Multiset S5Item) := by
      dsimp only [b4, b2]; clear * - hbr; induction bf with
      | nil => simp
      | cons a tl ih =>
        have iht := ih (fun z hz => hbr z (by simp [hz]))
        have ha := hbr a (by simp)
        rcases (show a.deg = 4 ∨ a.deg = 3 ∨ a.deg = 2 by clear * - ha; omega) with h4 | h3 | h2
        · rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact h4),
            List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega),
            List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega)]
          simp only [← Multiset.cons_coe, Multiset.cons_add, iht]
        · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega),
            List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact h3),
            List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega)]
          simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons, iht]
        · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega),
            List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega),
            List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact h2)]
          simp only [← Multiset.cons_coe, Multiset.add_cons, iht]
    dsimp only [b_sw]; simp only [← Multiset.coe_add]
    rw [hb4_sw_ms, add_assoc (b4 : Multiset S5Item), htd, hall]
  have hb_sw_len : b_sw.length = M' := by
    have := congrArg Multiset.card hb_sw_ms; simpa [hbfl] using this
  have hb_sw_mem : ∀ z ∈ b_sw, z ∈ bf := fun z hz => Multiset.mem_coe.mp (hb_sw_ms ▸ Multiset.mem_coe.mpr hz)
  have hb_sw0 : b_sw[0]'(by clear * - hb_sw_len hc1 hbtot; omega) = b0 := by
    dsimp only [b_sw, b4_sw]; simp [List.append_assoc]
  have hb0_max : ∀ it ∈ b_sw, it.deg = 4 → it.u1 ≤ b0.u1 := fun it hit h4 => by
    have hmem : it ∈ b4 := List.mem_filter.mpr ⟨hb_sw_mem it hit, by simp [h4]⟩
    have hopt := hb0_opt it hmem
    have hle1 : s5ItemU1 it ≤ s5ItemsU1 bf := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) (hb_sw_mem it hit))
    have hle2 : s5ItemU1 b0 ≤ s5ItemsU1 bf := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) (List.mem_filter.mp hb0_mem).1)
    change s5ItemU1 it ≤ s5ItemU1 b0; change s5ItemsU1 bf - s5ItemU1 b0 ≤ s5ItemsU1 bf - s5ItemU1 it at hopt
    clear * - hopt hle1 hle2; omega
  rcases hw_keep with ⟨w, hwin, hw4, hwd2, hwBf⟩
  have hwu1_le : w.u1 ≤ b0.u1 := hb0_max w (Multiset.mem_coe.mp (hb_sw_ms.symm ▸ Multiset.mem_coe.mpr hwin)) hw4
  have hget_piece : ∀ k (hk : k < M'),
      (k < c₁ → b_sw[k]'(by clear * - hk hb_sw_len; omega) ∈ b4_sw) ∧
      (c₁ ≤ k → k < c₁ + need → b_sw[k]'(by clear * - hk hb_sw_len; omega) ∈ b3_new) ∧
      (c₁ + need ≤ k → k < c₁ + need + a3 → b_sw[k]'(by clear * - hk hb_sw_len; omega) ∈ b3_old) ∧
      (c₁ + need + a3 ≤ k → b_sw[k]'(by clear * - hk hb_sw_len; omega) ∈ b2) := fun k hk => by
    dsimp only [b_sw]
    refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
    · rw [List.getElem_append_left (by rw [List.length_append, List.length_append, hb4_sw_len, hb3_new_len, hb3_old_len]; clear * - h1; omega),
        List.getElem_append_left (by rw [List.length_append, hb4_sw_len, hb3_new_len]; clear * - h1; omega),
        List.getElem_append_left (by rw [hb4_sw_len]; exact h1)]
      exact List.getElem_mem _
    · rw [List.getElem_append_left (by rw [List.length_append, List.length_append, hb4_sw_len, hb3_new_len, hb3_old_len]; clear * - h2; omega),
        List.getElem_append_left (by rw [List.length_append, hb4_sw_len, hb3_new_len]; exact h2),
        List.getElem_append_right (by rw [hb4_sw_len]; exact h1)]
      exact List.getElem_mem _
    · rw [List.getElem_append_left (by rw [List.length_append, List.length_append, hb4_sw_len, hb3_new_len, hb3_old_len]; clear * - h2; omega),
        List.getElem_append_right (by rw [List.length_append, hb4_sw_len, hb3_new_len]; exact h1)]
      exact List.getElem_mem _
    · rw [List.getElem_append_right (by rw [List.length_append, List.length_append, hb4_sw_len, hb3_new_len, hb3_old_len]; exact h1)]
      exact List.getElem_mem _
  refine ⟨b_sw, hb_sw_len, hb_sw_ms, fun k hk => ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩,
    fun k hk h1 h2 => ?_, fun k hk h1 h2 => ?_,
    fun it hit h4 => by rw [hb_sw0]; exact hb0_max it hit h4,
    fun z hz hz2 hne => by rw [hb_sw0]; have := hwd2 z (hb_sw_mem z hz) hz2 hne; clear * - this hwu1_le; omega,
    fun hpos => by rw [hb_sw0]; have := hwBf hpos; clear * - this hwu1_le; omega⟩
  · have hm : b_sw[k]'(by clear * - hk hb_sw_len; omega) ∈ b4 := Multiset.mem_coe.mp (hb4_sw_ms ▸ Multiset.mem_coe.mpr ((hget_piece k hk).1 h1))
    simpa [b4] using (List.mem_filter.mp hm).2
  · by_cases hn : k < c₁ + need
    · rcases List.mem_append.mp ((hget_piece k hk).2.1 h1 hn) with hm | hm
      · exact (by simpa [b3_gt2] using (List.mem_filter.mp hm).2 : _ ∧ _).1
      · exact (by simpa [b3_eq2] using (List.mem_filter.mp (List.mem_of_mem_take hm)).2 : _ ∧ _).1
    · rcases List.mem_append.mp ((hget_piece k hk).2.2.1 (by clear * - hn; omega) h2) with hm | hm
      · exact (by simpa [b3_eq2] using (List.mem_filter.mp (List.mem_of_mem_drop hm)).2 : _ ∧ _).1
      · exact (by simpa [b3_u1] using (List.mem_filter.mp hm).2 : _ ∧ _).1
  · exact by simpa [b2] using (List.mem_filter.mp ((hget_piece k hk).2.2.2 h1)).2
  · rcases List.mem_append.mp ((hget_piece k hk).2.1 h1 h2) with hm | hm
    · have := (by simpa [b3_gt2] using (List.mem_filter.mp hm).2 : _ ∧ _).2; clear * - this; omega
    · have := (by simpa [b3_eq2] using (List.mem_filter.mp (List.mem_of_mem_take hm)).2 : _ ∧ _).2; clear * - this; omega
  · rcases List.mem_append.mp ((hget_piece k hk).2.2.1 h1 h2) with hm | hm
    · have hm' := List.mem_filter.mp (List.mem_of_mem_drop hm)
      have hp : (b_sw[k]'(by clear * - hk hb_sw_len; omega)).deg = 3 ∧ s5ItemO (b_sw[k]'(by clear * - hk hb_sw_len; omega)) = 2 := by simpa [b3_eq2] using hm'.2
      rcases hb3_O_val _ hm'.1 hp.1 with h0 | h2 | h3
      · exfalso; clear * - h0 hp; omega
      · exact Or.inr h2
      · exfalso; clear * - h3 hp; omega
    · exact Or.inl (by simpa [b3_u1] using (List.mem_filter.mp hm).2 : _ ∧ _).2


private lemma s5ItemFlip_valid (it : S5Item) (side : Bool) (hv : it.valid side) (hsym : s5OpsSym it.ops) :
    (s5ItemFlip it).valid (!side) :=
  (s5ItemFlip_props it hsym).2.2.2.2.2.2.2.2.2.1 side hv


private lemma s5_item_op1_u1_eq_dF (it : S5Item) (h1 : ∀ op ∈ it.ops, s5OpDF op = 1) :
    it.u1 = it.dF :=
  (s5Item_u1_only_O0 it h1).2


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

/-- Universal F3-A low-regime Dm <= 2 fixed-allocation theta-certificate producer. -/
def H2 : Prop :=
  ∀ (n p q t sr b₁ c₁ d0 : ℕ) (e0 k0 : Bool → ℕ) (j : Bool → Fin (n + 2))
    (di : Fin (n + 2) → ℕ) (ek : Bool → Fin (n + 2) → ℕ) (O : Bool → Fin (n + 3) → List ℕ),
  let M := n + 3
  2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → M + 1 ≤ t → M ≤ p + q - 2 → 1 ≤ b₁ → 1 ≤ c₁ →
  (∀ s i, ∀ x ∈ O s i, 1 ≤ x ∧ x ≤ 2) →
  d0 + e0 true + e0 false + (∑ u, di u) = sr →
  k0 true + (∑ u, ek true u) = c₁ → k0 false + (∑ u, ek false u) = b₁ →
  (0 < e0 true → 0 < e0 false → j true ≠ j false) →
  p + q + t = 2 * M + 1 + (∑ s, ∑ i, (O s i).sum) + b₁ + c₁ →
  (∀ u : Fin (n + 2), 1 + (O true u.succ).sum + (O false u.succ).sum + ek true u + ek false u ≤ (t - M) + q - 1) →
  1 ≤ k0 true + k0 false + (O true 0).count 1 + (O false 0).count 1 → d0 = 0 →
  ∃ (m : Fin 3 → ℕ) (P : Fin (n + 2) → Fin 3) (tg : Bool → Fin M → List (Fin 3)),
    let U k := univ.filter (P · = k)
    let F k := (U k).card + (U (k + 2)).card + 1 + (∑ s, ∑ i, (((O s i).zip (tg s i)).map (fun z => if z.2 = k then z.1 else 0)).sum) + m k
    (∀ s i, (tg s i).length = (O s i).length) ∧ ((U 0).card = 0 ∨ (U 1).card = 0 ∨ (U 2).card = 0 ∨ d0 = 0) ∧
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

omit [Fact H1] [Fact H3] in
private lemma s5_originA1_Dm2_core {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by clear * - hebl hi; omega) =
        (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg ∧
      2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by clear * - hecl hi; omega) =
        (c_in[i + 1]'(by clear * - hclen hi; omega)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(by clear * - hblen; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (hW_sep : 1 ≤ (eb0 + ec0) + (((b_cur[0]'(by clear * - hblen hM3; omega)).ops ++ (c_in[0]'(by clear * - hclen hM3; omega)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length ∨ False)
    (hd00_ok : d_00 = 0 ∨ False)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hH2 : H2 := Fact.out
  dsimp only [H2] at hH2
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
  specialize hH2 n p q t sr b₁ c₁ d_00 e0 k0 j di ek O
  simp only [hn3] at hH2
  rcases hH2 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1
      (fun s i x hx => by
        rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩
        cases s
        · exact ⟨s5Op_df_ge1_4 op, h2_c _ (List.getElem_mem _) op hop⟩
        · exact ⟨s5Op_df_ge1_4 op, h2_b _ (List.getElem_mem _) op hop⟩)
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
      (by
        have h1 := hW_sep.elim id False.elim
        have hu := s5_box_u1_eq (b_cur[0]'(by clear * - hblen hM3; omega)).ops (c_in[0]'(by clear * - hclen hM3; omega)).ops
        rw [hu] at h1
        simpa [k0, O, B, C, add_assoc] using h1)
      (hd00_ok.elim id False.elim) with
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


omit [Fact H1] in
private lemma s5_F3A_b4_c3_alloc_close {d M' p q t sr' b₁ c₁ need a3 a2' c2 Dm_in Bf Cf : ℕ}
    (hM3 : 3 ≤ M') (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M' + 1 ≤ t) (hMpq : M' ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hneed : 1 ≤ need) (_hDm1 : 1 ≤ Dm_in)
    (b_sw c_sw : List S5Item) (hbl : b_sw.length = M') (hcl : c_sw.length = M')
    (hball : ∀ it ∈ b_sw, it.valid true) (hcall : ∀ it ∈ c_sw, it.valid false)
    (hbr : ∀ it ∈ b_sw, 2 ≤ it.deg ∧ it.deg ≤ 4) (_hcr : ∀ it ∈ c_sw, 2 ≤ it.deg ∧ it.deg ≤ 3)
    (hbtot : c₁ + (need + a3) + a2' = M') (hctot : (c₁ + need + a3 + b₁) + c2 = M')
    (hsr_eq : sr' = c₁ + need + a3 - 1)
    (hb_deg : ∀ k (hk : k < M'),
      (k < c₁ → (b_sw[k]'(by clear * - hk hbl; omega)).deg = 4) ∧
      (c₁ ≤ k → k < c₁ + need + a3 → (b_sw[k]'(by clear * - hk hbl; omega)).deg = 3) ∧
      (c₁ + need + a3 ≤ k → (b_sw[k]'(by clear * - hk hbl; omega)).deg = 2))
    (hc_deg : ∀ k (hk : k < M'),
      (k < c₁ + need + a3 + b₁ → (c_sw[k]'(by clear * - hk hcl; omega)).deg = 3) ∧
      (c₁ + need + a3 + b₁ ≤ k → (c_sw[k]'(by clear * - hk hcl; omega)).deg = 2))
    (hb4_inv : ∀ it ∈ b_sw, it.deg = 4 → (∀ op ∈ it.ops, s5OpDF op = 1) ∨
      ∃ op0 rest, it.ops = op0 :: rest ∧ s5OpDF op0 = 2 ∧ ∀ q ∈ rest, s5OpDF q = 1)
    (hb2_inv : ∀ it ∈ b_sw, it.deg = 2 → ∀ op ∈ it.ops, s5OpDF op = 1)
    (hb3_inv : ∀ it ∈ b_sw, it.deg = 3 → (∀ op ∈ it.ops, s5OpDF op = 1) ∨
      ∃ op0 rest, it.ops = op0 :: rest ∧ 2 ≤ s5OpDF op0 ∧ s5OpDF op0 ≤ 2 + Bf + Cf ∧ ∀ q ∈ rest, s5OpDF q = 1)
    (hb3_new_ge2 : ∀ k (hk : k < M'), c₁ ≤ k → k < c₁ + need → 2 ≤ s5ItemO (b_sw[k]'(by clear * - hk hbl; omega)))
    (hb3_old_O : ∀ k (hk : k < M'), c₁ + need ≤ k → k < c₁ + need + a3 →
      s5ItemO (b_sw[k]'(by clear * - hk hbl; omega)) = 0 ∨
      (s5ItemO (b_sw[k]'(by clear * - hk hbl; omega)) = 2 ∧ ∃ op ∈ (b_sw[k]'(by clear * - hk hbl; omega)).ops, s5OpDF op = 2))
    (hc_ops : ∀ it ∈ c_sw, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm_in)
    (hc_pair_O0 : ∀ k (hk : k < M'), c₁ ≤ k → k < c₁ + need → s5ItemO (c_sw[k]'(by clear * - hk hcl; omega)) = 0)
    (hc_df_bound : ∀ k (hk : k < M'), 1 ≤ k →
      (k < c₁ + need + a3 + b₁ → (c_sw[k]'(by clear * - hk hcl; omega)).dF ≤ (c_sw[0]'(by clear * - hM3 hcl; omega)).dF ∨
        (s5ItemO (c_sw[k]'(by clear * - hk hcl; omega)) ≤ Dm_in ∧ c₁ + need + a3 ≤ k ∧ 3 ≤ b₁)) ∧
      (c₁ + need + a3 + b₁ ≤ k → s5ItemO (c_sw[k]'(by clear * - hk hcl; omega)) ≤ Dm_in))
    (hBf_lb : ∀ it ∈ b_sw, it.deg = 2 → Bf ≤ it.u1)
    (hCf_lb : ∀ it ∈ c_sw, it.deg = 3 → s5ItemO it = 0 → Cf ≤ it.u1)
    (hcu1_ge3 : 3 ≤ (c_sw.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length)
    (hb0_maxu1 : ∀ it ∈ b_sw, it.deg = 4 → it.u1 ≤ (b_sw[0]'(by clear * - hM3 hbl; omega)).u1)
    (hbd2t : ∀ z ∈ b_sw, z.deg = 2 → z.ops ≠ [] → z.u1 ≤ (b_sw[0]'(by clear * - hM3 hbl; omega)).u1 + 1)
    (hBf_top : 0 < Bf → Bf ≤ (b_sw[0]'(by clear * - hM3 hbl; omega)).u1 + 1)
    (hDm_b4 : ∀ it ∈ b_sw, it.deg = 4 → Dm_in - 2 ≤ it.u1)
    (hDm_b3O : ∀ it ∈ b_sw, it.deg = 3 → 0 < s5ItemO it → Dm_in - 2 ≤ it.u1)
    (hW0_dm : max Dm_in (2 + Bf + Cf) - 2 ≤ 1 + (b_sw[0]'(by clear * - hM3 hbl; omega)).u1 + (c_sw[0]'(by clear * - hM3 hcl; omega)).u1)
    (hsum_f : p + q + t = (2 * M' + 1) + s5ItemsDF b_sw + s5ItemsDF c_sw + b₁ + c₁)
    (hub_b : 3 + sr' + s5ItemsU1 b_sw ≤ M' + b₁)
    (hub_c : 3 + sr' + s5ItemsU1 c_sw ≤ M' + c₁)
    (hd : d = p + q + t + sr' + s5ItemsDS b_sw + s5ItemsDS c_sw) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr' + s5ItemsDS b_sw + s5ItemsDS c_sw) 1 ∧
      fullCycleType y = s5ItemsWMs b_sw + s5ItemsBExt b_sw + s5ItemsBExt c_sw + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_sw + s5ItemsCExt b_sw + s5ItemsCExt c_sw + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let Dm := max Dm_in (2 + Bf + Cf)
  have hDm2 : 2 ≤ Dm := by dsimp only [Dm]; clear * - ; omega
  let d_int : List ℕ := List.ofFn (fun i : Fin (M' - 1) => if i.val + 1 < c₁ + need + a3 then 1 else 0)
  let eb_int : List ℕ := List.ofFn (fun i : Fin (M' - 1) => if i.val + 1 < c₁ then 1 else 0)
  let ec_int : List ℕ := List.ofFn (fun i : Fin (M' - 1) => if c₁ + need + a3 ≤ i.val + 1 ∧ i.val + 1 < c₁ + need + a3 + b₁ then 1 else 0)
  have hdil : d_int.length = M' - 1 := by simp [d_int]
  have hebl : eb_int.length = M' - 1 := by simp [eb_int]
  have hecl : ec_int.length = M' - 1 := by simp [ec_int]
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
    have heq : (∑ i : Fin (M' - 1), if i.val + 1 < c₁ + need + a3 then (1 : ℕ) else 0) =
        ∑ i : Fin (M' - 1), if 1 ≤ i.val + 1 ∧ i.val + 1 < c₁ + need + a3 then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl (fun i _ => by clear * - ; split_ifs <;> omega)
    rw [heq, hsum_range 1 (c₁ + need + a3) le_rfl (by clear * - hc1 hneed; omega) (by clear * - hbtot; omega)]
    clear * - hsr_eq; omega
  have hebtot : 1 + eb_int.sum = c₁ := by
    simp only [eb_int, List.sum_ofFn]
    have heq : (∑ i : Fin (M' - 1), if i.val + 1 < c₁ then (1 : ℕ) else 0) =
        ∑ i : Fin (M' - 1), if 1 ≤ i.val + 1 ∧ i.val + 1 < c₁ then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl (fun i _ => by clear * - ; split_ifs <;> omega)
    rw [heq, hsum_range 1 c₁ le_rfl hc1 (by clear * - hbtot; omega)]
    clear * - hc1; omega
  have hectot : 0 + ec_int.sum = b₁ := by
    simp only [zero_add, ec_int, List.sum_ofFn]
    rw [hsum_range (c₁ + need + a3) (c₁ + need + a3 + b₁) (by clear * - hc1 hneed; omega) (by omega) (by clear * - hctot; omega)]
    clear * - ; omega
  have hb0_deg : (b_sw[0]'(by clear * - hM3 hbl; omega)).deg = 4 := (hb_deg 0 (by clear * - hM3; omega)).1 hc1
  have hc0_deg : (c_sw[0]'(by clear * - hM3 hcl; omega)).deg = 3 := (hc_deg 0 (by clear * - hM3; omega)).1 (by clear * - hc1 hneed hb1; omega)
  have hpt : ∀ i (hi : i < M' - 1),
      2 + d_int[i]'(by clear * - hi hdil; omega) + (if i = (⟨0, by clear * - hM3; omega⟩ : Fin (M' - 1)).val then 0 else 0) +
        eb_int[i]'(by clear * - hi hebl; omega) = (b_sw[i + 1]'(by clear * - hi hbl; omega)).deg ∧
      2 + d_int[i]'(by clear * - hi hdil; omega) + (if i = (⟨0, by clear * - hM3; omega⟩ : Fin (M' - 1)).val then 0 else 0) +
        ec_int[i]'(by clear * - hi hecl; omega) = (c_sw[i + 1]'(by clear * - hi hcl; omega)).deg := fun i hi => by
    simp only [d_int, eb_int, ec_int, List.getElem_ofFn, ite_self, add_zero]
    rcases hb_deg (i + 1) (by clear * - hi hM3; omega) with ⟨hb4, hb3, hb2⟩
    rcases hc_deg (i + 1) (by clear * - hi hM3; omega) with ⟨hc3, hc2⟩
    constructor
    · by_cases h1 : i + 1 < c₁
      · rw [if_pos (by clear * - h1 hneed; omega), if_pos h1, hb4 h1]
      · by_cases h2 : i + 1 < c₁ + need + a3
        · rw [if_pos h2, if_neg h1, hb3 (by clear * - h1; omega) h2]
        · rw [if_neg h2, if_neg h1, hb2 (by clear * - h2; omega)]
    · by_cases h2 : i + 1 < c₁ + need + a3
      · rw [if_pos h2, if_neg (by clear * - h2; omega), hc3 (by clear * - h2 hb1; omega)]
      · by_cases h3 : i + 1 < c₁ + need + a3 + b₁
        · rw [if_neg h2, if_pos ⟨by clear * - h2; omega, h3⟩, hc3 h3]
        · rw [if_neg h2, if_neg (by clear * - h3; omega), hc2 (by clear * - h3; omega)]
  have hb_op_ge1 : ∀ it ∈ b_sw, ∀ op ∈ it.ops, 1 ≤ s5OpDF op := fun it hit op hop => by
    rcases (show it.deg = 4 ∨ it.deg = 3 ∨ it.deg = 2 by have := hbr it hit; clear * - this; omega) with h4 | h3 | h2
    · rcases hb4_inv it hit h4 with h1 | ⟨op0, rest, hops, h2', hr1⟩
      · rw [h1 op hop]
      · rw [hops] at hop; rcases List.mem_cons.mp hop with rfl | hr; clear * - h2'; omega; rw [hr1 op hr]
    · rcases hb3_inv it hit h3 with h1 | ⟨op0, rest, hops, h2', _, hr1⟩
      · rw [h1 op hop]
      · rw [hops] at hop; rcases List.mem_cons.mp hop with rfl | hr; clear * - h2'; omega; rw [hr1 op hr]
    · rw [hb2_inv it hit h2 op hop]
  have hb_O_val : ∀ it ∈ b_sw, (it.deg = 4 → s5ItemO it = 0 ∨ (s5ItemO it = 2 ∧ ∃ op ∈ it.ops, s5OpDF op = 2)) ∧
      (it.deg = 2 → s5ItemO it = 0) ∧ (it.deg = 3 → s5ItemO it ≤ 2 + Bf + Cf) := fun it hit => by
    refine ⟨fun h4 => ?_, fun h2 => (s5Item_u1_only_O0 it (hb2_inv it hit h2)).1, fun h3 => ?_⟩
    · rcases hb4_inv it hit h4 with h1 | ⟨op0, rest, hops, h2', hr1⟩
      · exact Or.inl (s5Item_u1_only_O0 it h1).1
      · right; refine ⟨?_, op0, by rw [hops]; simp, h2'⟩
        dsimp only [s5ItemO]; rw [hops, List.filter_cons, if_pos (by simp [h2'])]
        have hfr : rest.filter (fun q => decide (2 ≤ s5OpDF q)) = [] := List.filter_eq_nil_iff.mpr (fun q hq => by simp [hr1 q hq])
        rw [hfr]; simp [h2']
    · rcases hb3_inv it hit h3 with h1 | ⟨op0, rest, hops, h2', hub, hr1⟩
      · rw [(s5Item_u1_only_O0 it h1).1]; exact Nat.zero_le _
      · dsimp only [s5ItemO]; rw [hops, List.filter_cons, if_pos (by simp [h2'])]
        have hfr : rest.filter (fun q => decide (2 ≤ s5OpDF q)) = [] := List.filter_eq_nil_iff.mpr (fun q hq => by simp [hr1 q hq])
        rw [hfr]; simp [hub]
  have hcost_leB : ∀ u : Fin (M' - 1),
      1 + ((b_sw[u.val + 1]'(by clear * - u hbl; omega)).dF + (c_sw[u.val + 1]'(by clear * - u hcl; omega)).dF) +
        (eb_int[u.val]'(by clear * - u hebl; omega) + ec_int[u.val]'(by clear * - u hecl; omega)) ≤ (t - M') + q - 1 := by
    have h3B : M' - 1 + 2 * s5ItemsDF b_sw + 2 * s5ItemsDF c_sw + 2 * b₁ + 2 * c₁ ≤ 3 * ((t - M') + q - 1) := by
      have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
      clear * - h3pq hsum_f hp2 hpq hq3 hqt hMt1 hM3; omega
    have h2B : s5ItemsDF b_sw + s5ItemsDF c_sw + b₁ + c₁ + 2 ≤ 2 * ((t - M') + q - 1) := by
      clear * - hsum_f hp2 hpq hq3 hqt hMt1 hM3; omega
    have hsum_b_of : s5ItemsDF b_sw = ∑ j : Fin M', (b_sw[j.val]'(by clear * - j hbl; omega)).dF := by
      dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro j hj _; simp
    have hsum_c_of : s5ItemsDF c_sw = ∑ j : Fin M', (c_sw[j.val]'(by clear * - j hcl; omega)).dF := by
      dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro j hj _; simp
    have hsr'_ge1 : 1 ≤ sr' := by clear * - hsr_eq hc1 hneed; omega
    have hnew0_lt : c₁ < M' := by clear * - hbtot hneed; omega
    have hnew0_ge2 : 2 ≤ (b_sw[c₁]'(by clear * - hnew0_lt hbl; omega)).dF := by
      have hO := hb3_new_ge2 c₁ hnew0_lt le_rfl (by clear * - hneed; omega)
      have hsp := s5Item_dF_eq_u1_add_O (b_sw[c₁]'(by clear * - hnew0_lt hbl; omega)) (hb_op_ge1 _ (List.getElem_mem _))
      clear * - hO hsp; omega
    have hb0_u1_le : (b_sw[0]'(by clear * - hM3 hbl; omega)).u1 ≤ (b_sw[0]'(by clear * - hM3 hbl; omega)).dF := by
      have := s5Item_dF_eq_u1_add_O (b_sw[0]'(by clear * - hM3 hbl; omega)) (hb_op_ge1 _ (List.getElem_mem _)); clear * - this; omega
    have hDm_le_b0 : Dm_in ≤ 2 + (b_sw[0]'(by clear * - hM3 hbl; omega)).u1 := by
      have := hDm_b4 _ (List.getElem_mem _) hb0_deg; clear * - this; omega
    intro u
    let k := u.val + 1
    have hkM : k < M' := by dsimp only [k]; clear * - u hM3; omega
    have hk1 : 1 ≤ k := Nat.succ_pos u.val
    have hbu_le : (b_sw[k]'(by clear * - hkM hbl; omega)).dF ≤ s5ItemsDF b_sw :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem _))
    have hcu_le : (c_sw[k]'(by clear * - hkM hcl; omega)).dF ≤ s5ItemsDF c_sw :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem _))
    have hcu_u1 : (c_sw[k]'(by clear * - hkM hcl; omega)).u1 ≤ s5ItemsU1 c_sw :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.u1) (List.getElem_mem _))
    have hbu_u1 : (b_sw[k]'(by clear * - hkM hbl; omega)).u1 ≤ s5ItemsU1 b_sw :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.u1) (List.getElem_mem _))
    have hwe_val : eb_int[u.val]'(by clear * - u hebl; omega) = (if k < c₁ then 1 else 0) ∧
        ec_int[u.val]'(by clear * - u hecl; omega) = (if c₁ + need + a3 ≤ k ∧ k < c₁ + need + a3 + b₁ then 1 else 0) := by
      simp [eb_int, ec_int, k]
    have h2cu_of_le0 : (c_sw[k]'(by clear * - hkM hcl; omega)).dF ≤ (c_sw[0]'(by clear * - hM3 hcl; omega)).dF →
        2 * (c_sw[k]'(by clear * - hkM hcl; omega)).dF ≤ s5ItemsDF c_sw := fun hle0 => by
      have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (c_sw[j.val]'(by clear * - j hcl; omega)).dF)
        (Finset.subset_univ ({⟨0, by clear * - hM3; omega⟩, ⟨k, hkM⟩} : Finset (Fin M')))
      rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp only [k] at this; clear * - this; omega), ← hsum_c_of] at hsub
      dsimp only at hsub; clear * - hsub hle0; omega
    change 1 + ((b_sw[k]'(by clear * - hkM hbl; omega)).dF + (c_sw[k]'(by clear * - hkM hcl; omega)).dF) +
      (eb_int[u.val]'(by clear * - u hebl; omega) + ec_int[u.val]'(by clear * - u hecl; omega)) ≤ (t - M') + q - 1
    by_cases hk_c1 : k < c₁
    · have heb1 : eb_int[u.val]'(by clear * - u hebl; omega) = 1 := by rw [hwe_val.1, if_pos hk_c1]
      have hec0 : ec_int[u.val]'(by clear * - u hecl; omega) = 0 := by rw [hwe_val.2, if_neg (by clear * - hk_c1 hneed; omega)]
      have hbk4 : (b_sw[k]'(by clear * - hkM hbl; omega)).deg = 4 := (hb_deg k hkM).1 hk_c1
      have h2bu : 2 * (b_sw[k]'(by clear * - hkM hbl; omega)).dF ≤ s5ItemsDF b_sw := by
        have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (b_sw[j.val]'(by clear * - j hbl; omega)).dF)
          (Finset.subset_univ ({⟨0, by clear * - hM3; omega⟩, ⟨k, hkM⟩, ⟨c₁, hnew0_lt⟩} : Finset (Fin M')))
        have hne1 : (⟨0, by clear * - hM3; omega⟩ : Fin M') ≠ ⟨k, hkM⟩ := by intro h; have := congrArg Fin.val h; dsimp only [k] at this; omega
        have hne2 : (⟨0, by clear * - hM3; omega⟩ : Fin M') ≠ ⟨c₁, hnew0_lt⟩ := by intro h; have := congrArg Fin.val h; simp at this; clear * - this hc1; omega
        have hne3 : (⟨k, hkM⟩ : Fin M') ≠ ⟨c₁, hnew0_lt⟩ := by intro h; have := congrArg Fin.val h; simp at this; clear * - this hk_c1; omega
        rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3, ← hsum_b_of] at hsub
        dsimp only at hsub
        have hsp := s5Item_dF_eq_u1_add_O _ (hb_op_ge1 _ (List.getElem_mem (n := k) (by clear * - hkM hbl; omega)))
        have hO_le2 : s5ItemO (b_sw[k]'(by clear * - hkM hbl; omega)) ≤ 2 := by
          rcases (hb_O_val _ (List.getElem_mem _)).1 hbk4 with h0 | ⟨h2, _⟩
          · clear * - h0; omega
          · clear * - h2; omega
        have hu1_le := hb0_maxu1 _ (List.getElem_mem _) hbk4
        clear * - hsub hsp hO_le2 hu1_le hb0_u1_le hnew0_ge2; omega
      rcases (hc_df_bound k hkM hk1).1 (by clear * - hk_c1 hneed hb1; omega) with hle0 | ⟨_, hge, _⟩
      · have h2cu := h2cu_of_le0 hle0
        rw [heb1, hec0]; clear * - h2B h2bu h2cu hc1 hb1 hk_c1 hk1; omega
      · exfalso; clear * - hk_c1 hge hneed; omega
    · by_cases hk_new : k < c₁ + need
      · have heb0 : eb_int[u.val]'(by clear * - u hebl; omega) = 0 := by rw [hwe_val.1, if_neg hk_c1]
        have hec0 : ec_int[u.val]'(by clear * - u hecl; omega) = 0 := by rw [hwe_val.2, if_neg (by clear * - hk_new; omega)]
        have hbk3 : (b_sw[k]'(by clear * - hkM hbl; omega)).deg = 3 := (hb_deg k hkM).2.1 (by clear * - hk_c1; omega) (by clear * - hk_new; omega)
        have hO_b : s5ItemO (b_sw[k]'(by clear * - hkM hbl; omega)) ≤ 2 + Bf + Cf := (hb_O_val _ (List.getElem_mem _)).2.2 hbk3
        have hsp_b := s5Item_dF_eq_u1_add_O _ (hb_op_ge1 _ (List.getElem_mem (n := k) (by clear * - hkM hbl; omega)))
        have hlast_b2 : (b_sw[M' - 1]'(by clear * - hM3 hbl; omega)).deg = 2 :=
          (hb_deg (M' - 1) (by clear * - hM3; omega)).2.2 (by clear * - hbtot hb1 hctot; omega)
        have hBf_last : Bf ≤ (b_sw[M' - 1]'(by clear * - hM3 hbl; omega)).dF := by
          have h1 := hBf_lb _ (List.getElem_mem _) hlast_b2
          have h2 := (s5Item_u1_only_O0 _ (hb2_inv _ (List.getElem_mem _) hlast_b2)).2
          clear * - h1 h2; omega
        have hbk_last_sum : (b_sw[k]'(by clear * - hkM hbl; omega)).dF + (b_sw[M' - 1]'(by clear * - hM3 hbl; omega)).dF ≤ s5ItemsDF b_sw := by
          have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (b_sw[j.val]'(by clear * - j hbl; omega)).dF)
            (Finset.subset_univ ({⟨k, hkM⟩, ⟨M' - 1, by clear * - hM3; omega⟩} : Finset (Fin M')))
          have hne : (⟨k, hkM⟩ : Fin M') ≠ ⟨M' - 1, by clear * - hM3; omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; clear * - this hk_new hbtot hb1 hctot; omega
          rw [Finset.sum_pair hne, ← hsum_b_of] at hsub; exact hsub
        rcases (hc_df_bound k hkM hk1).1 (by clear * - hk_new hb1; omega) with hle0 | ⟨_, hge, _⟩
        · have h3cu_Cf : 3 * (c_sw[k]'(by clear * - hkM hcl; omega)).dF + Cf ≤ 2 * s5ItemsDF c_sw := by
            have hex3 : ∃ j3 : Fin M', j3.val ≠ 0 ∧ j3.val ≠ k ∧ (c_sw[j3.val]'(by clear * - j3 hcl; omega)).deg = 3 ∧
                s5ItemO (c_sw[j3.val]'(by clear * - j3 hcl; omega)) = 0 := by
              let P : Fin M' → Bool := fun j => decide ((c_sw[j.val]'(by clear * - j hcl; omega)).deg = 3 ∧ s5ItemO (c_sw[j.val]'(by clear * - j hcl; omega)) = 0)
              have hlen3 : 3 ≤ ((List.finRange M').filter P).length := by
                have hmap : ((List.finRange M').filter P).map (fun j : Fin M' => c_sw[j.val]'(by clear * - j hcl; omega)) =
                    c_sw.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0)) := by
                  have hof : c_sw = (List.finRange M').map (fun j : Fin M' => c_sw[j.val]'(by clear * - j hcl; omega)) := by
                    apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
                  conv_rhs => rw [hof, List.filter_map]
                  rfl
                rw [← hmap, List.length_map] at hcu1_ge3; exact hcu1_ge3
              have hcard3 : 3 ≤ (((List.finRange M').filter P).toFinset).card := by
                rw [List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]; exact hlen3
              have hdiff : 1 ≤ ((((List.finRange M').filter P).toFinset) \ ({⟨0, by clear * - hM3; omega⟩, ⟨k, hkM⟩} : Finset (Fin M'))).card := by
                have h1 := Finset.card_sdiff_add_card_inter (((List.finRange M').filter P).toFinset) ({⟨0, by clear * - hM3; omega⟩, ⟨k, hkM⟩} : Finset (Fin M'))
                have h2 : ((((List.finRange M').filter P).toFinset) ∩ ({⟨0, by clear * - hM3; omega⟩, ⟨k, hkM⟩} : Finset (Fin M'))).card ≤ 2 :=
                  le_trans (Finset.card_le_card Finset.inter_subset_right) (by exact Finset.card_le_two)
                clear * - h1 h2 hcard3; omega
              have hdiff_pos : 0 < ((((List.finRange M').filter P).toFinset) \ ({⟨0, by clear * - hM3; omega⟩, ⟨k, hkM⟩} : Finset (Fin M'))).card := by clear * - hdiff; omega
              rcases Finset.card_pos.mp hdiff_pos with ⟨j3, hj3⟩
              simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                Finset.mem_insert, Finset.mem_singleton, P, decide_eq_true_eq, not_or] at hj3
              exact ⟨j3, fun h => hj3.2.1 (Fin.ext h), fun h => hj3.2.2 (Fin.ext h), hj3.1.1, hj3.1.2⟩
            rcases hex3 with ⟨j3, hj3_0, hj3_k, hj3_deg, hj3_O0⟩
            have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (c_sw[j.val]'(by clear * - j hcl; omega)).dF)
              (Finset.subset_univ ({⟨0, by clear * - hM3; omega⟩, ⟨k, hkM⟩, j3} : Finset (Fin M')))
            have hne1 : (⟨0, by clear * - hM3; omega⟩ : Fin M') ≠ ⟨k, hkM⟩ := by intro h; have := congrArg Fin.val h; dsimp only [k] at this; omega
            have hne2 : (⟨0, by clear * - hM3; omega⟩ : Fin M') ≠ j3 := fun h => hj3_0 (congrArg Fin.val h).symm
            have hne3 : (⟨k, hkM⟩ : Fin M') ≠ j3 := fun h => hj3_k (congrArg Fin.val h).symm
            rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3, ← hsum_c_of] at hsub
            dsimp only at hsub
            have hCf_j3 : Cf ≤ (c_sw[j3.val]'(by clear * - j3 hcl; omega)).dF := by
              have h1 := hCf_lb (c_sw[j3.val]'(by clear * - j3 hcl; omega)) (List.getElem_mem _) hj3_deg hj3_O0
              have hsp := s5Item_dF_eq_u1_add_O (c_sw[j3.val]'(by clear * - j3 hcl; omega)) (fun q hq => (hc_ops _ (List.getElem_mem _) q hq).1)
              clear * - h1 hsp; omega
            clear * - hsub hle0 hCf_j3; omega
          rw [heb0, hec0]; clear * - h3B hsp_b hO_b hbu_u1 hBf_last hbk_last_sum h3cu_Cf hub_b hsr'_ge1 hb1 hc1; omega
        · exfalso; clear * - hk_new hge; omega
      · by_cases hk_old : k < c₁ + need + a3
        · have heb0 : eb_int[u.val]'(by clear * - u hebl; omega) = 0 := by rw [hwe_val.1, if_neg hk_c1]
          have hec0 : ec_int[u.val]'(by clear * - u hecl; omega) = 0 := by rw [hwe_val.2, if_neg (by clear * - hk_old; omega)]
          have hbk_sp := s5Item_dF_eq_u1_add_O _ (hb_op_ge1 _ (List.getElem_mem (n := k) (by clear * - hkM hbl; omega)))
          have hbk_O_le2 : s5ItemO (b_sw[k]'(by clear * - hkM hbl; omega)) ≤ 2 := by
            rcases hb3_old_O k hkM (by clear * - hk_new; omega) hk_old with h0 | ⟨h2, _⟩ <;> omega
          have hbk_add : (b_sw[k]'(by clear * - hkM hbl; omega)).dF + (b_sw[c₁]'(by clear * - hnew0_lt hbl; omega)).dF ≤ s5ItemsDF b_sw := by
            have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (b_sw[j.val]'(by clear * - j hbl; omega)).dF)
              (Finset.subset_univ ({⟨k, hkM⟩, ⟨c₁, hnew0_lt⟩} : Finset (Fin M')))
            rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hk_new hneed; omega), ← hsum_b_of] at hsub
            exact hsub
          rcases (hc_df_bound k hkM hk1).1 (by clear * - hk_old hb1; omega) with hle0 | ⟨_, hge, _⟩
          · have h2cu := h2cu_of_le0 hle0
            rw [heb0, hec0]; clear * - h3B hbk_add hnew0_ge2 hbk_sp hbk_O_le2 hbu_u1 h2cu hub_b hsr'_ge1 hb1 hc1; omega
          · exfalso; clear * - hk_old hge; omega
        · have hbk2 : (b_sw[k]'(by clear * - hkM hbl; omega)).deg = 2 := (hb_deg k hkM).2.2 (by clear * - hk_old; omega)
          have h2bu : 2 * (b_sw[k]'(by clear * - hkM hbl; omega)).dF ≤ s5ItemsDF b_sw ∧
              3 * (b_sw[k]'(by clear * - hkM hbl; omega)).dF + (2 + (b_sw[0]'(by clear * - hM3 hbl; omega)).u1) ≤ 2 * s5ItemsDF b_sw := by
            have hbk_u1_eq := (s5Item_u1_only_O0 _ (hb2_inv _ (List.getElem_mem (n := k) (by clear * - hkM hbl; omega)) hbk2)).2
            by_cases hnil : (b_sw[k]'(by clear * - hkM hbl; omega)).ops = []
            · have hz : (b_sw[k]'(by clear * - hkM hbl; omega)).dF = 0 := by simp [S5Item.dF, hnil, s5OpsDF]
              have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (b_sw[j.val]'(by clear * - j hbl; omega)).dF)
                (Finset.subset_univ ({⟨0, by clear * - hM3; omega⟩, ⟨c₁, hnew0_lt⟩} : Finset (Fin M')))
              have hne : (⟨0, by clear * - hM3; omega⟩ : Fin M') ≠ ⟨c₁, hnew0_lt⟩ := by intro h; have := congrArg Fin.val h; simp at this; clear * - this hc1; omega
              rw [Finset.sum_pair hne, ← hsum_b_of] at hsub
              dsimp only at hsub
              rw [hz]; exact ⟨by omega, by clear * - hsub hb0_u1_le hnew0_ge2; omega⟩
            · have hle := hbd2t _ (List.getElem_mem _) hbk2 hnil
              have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (b_sw[j.val]'(by clear * - j hbl; omega)).dF)
                (Finset.subset_univ ({⟨0, by clear * - hM3; omega⟩, ⟨k, hkM⟩, ⟨c₁, hnew0_lt⟩} : Finset (Fin M')))
              have hne1 : (⟨0, by clear * - hM3; omega⟩ : Fin M') ≠ ⟨k, hkM⟩ := by intro h; have := congrArg Fin.val h; dsimp only [k] at this; omega
              have hne2 : (⟨0, by clear * - hM3; omega⟩ : Fin M') ≠ ⟨c₁, hnew0_lt⟩ := by intro h; have := congrArg Fin.val h; simp at this; clear * - this hc1; omega
              have hne3 : (⟨k, hkM⟩ : Fin M') ≠ ⟨c₁, hnew0_lt⟩ := by intro h; have := congrArg Fin.val h; simp at this; clear * - this hk_old hneed; omega
              rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3, ← hsum_b_of] at hsub
              dsimp only at hsub
              exact ⟨by clear * - hsub hle hbk_u1_eq hb0_u1_le hnew0_ge2; omega,
                by clear * - hsub hle hbk_u1_eq hb0_u1_le hnew0_ge2; omega⟩
          have heb0 : eb_int[u.val]'(by clear * - u hebl; omega) = 0 := by rw [hwe_val.1, if_neg hk_c1]
          by_cases hk_c3 : k < c₁ + need + a3 + b₁
          · have hec1 : ec_int[u.val]'(by clear * - u hecl; omega) = 1 := by rw [hwe_val.2, if_pos ⟨by clear * - hk_old; omega, hk_c3⟩]
            rcases (hc_df_bound k hkM hk1).1 hk_c3 with hle0 | ⟨hO_dm, _, hb1_3⟩
            · have h2cu := h2cu_of_le0 hle0
              rw [heb0, hec1]; clear * - h2B h2bu h2cu hb1 hc1; omega
            · have hsp_c := s5Item_dF_eq_u1_add_O _ (fun q hq => (hc_ops _ (List.getElem_mem (n := k) (by clear * - hkM hcl; omega)) q hq).1)
              rw [heb0, hec1]; clear * - h3B h2bu hsp_c hO_dm hDm_le_b0 hcu_le hcu_u1 hub_c hsr'_ge1 hb1_3 hc1; omega
          · have hec0 : ec_int[u.val]'(by clear * - u hecl; omega) = 0 := by rw [hwe_val.2, if_neg (by clear * - hk_c3; omega)]
            have hO_dm := (hc_df_bound k hkM hk1).2 (by clear * - hk_c3; omega)
            have hsp_c := s5Item_dF_eq_u1_add_O _ (fun q hq => (hc_ops _ (List.getElem_mem (n := k) (by clear * - hkM hcl; omega)) q hq).1)
            rw [heb0, hec0]; clear * - h3B h2bu hsp_c hO_dm hDm_le_b0 hcu_le hcu_u1 hub_c hsr'_ge1 hb1 hc1; omega
  let j0 : Fin (M' - 1) := ⟨0, by clear * - hM3; omega⟩
  by_cases hDm_eq2 : Dm = 2
  · have h2_b : ∀ it ∈ b_sw, ∀ op ∈ it.ops, s5OpDF op ≤ 2 := fun it hit op hop => by
      rcases (show it.deg = 4 ∨ it.deg = 3 ∨ it.deg = 2 by have := hbr it hit; clear * - this; omega) with h4 | h3 | h2
      · rcases hb4_inv it hit h4 with h1 | ⟨op0, rest, hops, h2', hr1⟩
        · rw [h1 op hop]; decide
        · rw [hops] at hop; rcases List.mem_cons.mp hop with rfl | hr; rw [h2']; rw [hr1 op hr]; decide
      · rcases hb3_inv it hit h3 with h1 | ⟨op0, rest, hops, _, hub, hr1⟩
        · rw [h1 op hop]; decide
        · rw [hops] at hop; rcases List.mem_cons.mp hop with rfl | hr
          · dsimp only [Dm] at hDm_eq2; clear * - hub hDm_eq2; omega
          · rw [hr1 op hr]; decide
      · rw [hb2_inv it hit h2 op hop]; decide
    have h2_c : ∀ it ∈ c_sw, ∀ op ∈ it.ops, s5OpDF op ≤ 2 := fun it hit op hop => by
      have := (hc_ops it hit op hop).2; dsimp only [Dm] at hDm_eq2; clear * - this hDm_eq2; omega
    exact s5_originA1_Dm2_core (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_sw c_sw hbl hcl hball hcall
      h2_b h2_c j0 j0 d_int eb_int ec_int hdil hebl hecl hdtot
      (by clear * - hb0_deg; omega) (by clear * - hc0_deg; omega) hpt hebtot hectot
      (fun h => by clear * - h; omega) hsum_f hcost_leB (Or.inl (by omega)) (Or.inl rfl) hd
  · have hDm3 : 3 ≤ Dm := by clear * - hDm2 hDm_eq2; omega
    have hbd_b : ∀ it ∈ b_sw, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun it hit op hop => by
      refine ⟨hb_op_ge1 it hit op hop, ?_⟩
      rcases (show it.deg = 4 ∨ it.deg = 3 ∨ it.deg = 2 by have := hbr it hit; clear * - this; omega) with h4 | h3 | h2
      · rcases hb4_inv it hit h4 with h1 | ⟨op0, rest, hops, h2', hr1⟩
        · rw [h1 op hop]; clear * - hDm3; omega
        · rw [hops] at hop; rcases List.mem_cons.mp hop with rfl | hr; clear * - h2' hDm3; omega; rw [hr1 op hr]; clear * - hDm3; omega
      · rcases hb3_inv it hit h3 with h1 | ⟨op0, rest, hops, _, hub, hr1⟩
        · rw [h1 op hop]; clear * - hDm3; omega
        · rw [hops] at hop; rcases List.mem_cons.mp hop with rfl | hr
          · dsimp only [Dm]; clear * - hub; omega
          · rw [hr1 op hr]; clear * - hDm3; omega
      · rw [hb2_inv it hit h2 op hop]; clear * - hDm3; omega
    have hbd_c : ∀ it ∈ c_sw, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun it hit op hop => by
      have := hc_ops it hit op hop; dsimp only [Dm]; clear * - this; omega
    have hW0u0 : Dm - 2 ≤ (1 + 0) +
        (((b_sw[0]'(by clear * - hM3 hbl; omega)).ops ++ (c_sw[0]'(by clear * - hM3 hcl; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length := by
      rw [List.filter_append, List.length_append]
      change Dm - 2 ≤ (1 + 0) + ((b_sw[0]'(by clear * - hM3 hbl; omega)).u1 + (c_sw[0]'(by clear * - hM3 hcl; omega)).u1)
      dsimp only [Dm]; clear * - hW0_dm; omega
    have hCap0_ge : Dm + max (Dm - 2)
        (((b_sw[0]'(by clear * - hM3 hbl; omega)).ops ++ (c_sw[0]'(by clear * - hM3 hcl; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
        (1 + 0) +
        (((b_sw[0]'(by clear * - hM3 hbl; omega)).ops ++ (c_sw[0]'(by clear * - hM3 hcl; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
        ((List.finRange (M' - 1)).map (fun u : Fin (M' - 1) =>
          (eb_int[u.val]'(by clear * - u hebl; omega) + ec_int[u.val]'(by clear * - u hecl; omega)) +
          (((b_sw[u.val + 1]'(by clear * - u hbl; omega)).ops ++ (c_sw[u.val + 1]'(by clear * - u hcl; omega)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length)).sum := by
      have htot_eq : (1 + 0) + (((b_sw[0]'(by clear * - hM3 hbl; omega)).ops ++ (c_sw[0]'(by clear * - hM3 hcl; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
          ((List.finRange (M' - 1)).map (fun u : Fin (M' - 1) =>
            (eb_int[u.val]'(by clear * - u hebl; omega) + ec_int[u.val]'(by clear * - u hecl; omega)) +
            (((b_sw[u.val + 1]'(by clear * - u hbl; omega)).ops ++ (c_sw[u.val + 1]'(by clear * - u hcl; omega)).ops).filter
              (fun op => decide (s5OpDF op = 1))).length)).sum =
          b₁ + c₁ + s5ItemsU1 b_sw + s5ItemsU1 c_sw := by
        have hLsum : ∀ (L : List ℕ) (hL : L.length = M' - 1), L.sum = ((List.finRange (M' - 1)).map (fun u : Fin (M' - 1) => L[u.val]'(by clear * - u hL; omega))).sum := by
          intro L hL; rw [← List.ofFn_eq_map]; congr 1; apply List.ext_getElem (by simp [hL]); intro i hi _; simp
        have hsp_b : (b_sw[0]'(by clear * - hM3 hbl; omega)).u1 +
            ((List.finRange (M' - 1)).map (fun u : Fin (M' - 1) => (b_sw[u.val + 1]'(by clear * - u hbl; omega)).u1)).sum = s5ItemsU1 b_sw :=
          (s5_list_sum_head_tail s5ItemU1 (by clear * - hM3; omega) b_sw hbl).symm
        have hsp_c : (c_sw[0]'(by clear * - hM3 hcl; omega)).u1 +
            ((List.finRange (M' - 1)).map (fun u : Fin (M' - 1) => (c_sw[u.val + 1]'(by clear * - u hcl; omega)).u1)).sum = s5ItemsU1 c_sw :=
          (s5_list_sum_head_tail s5ItemU1 (by clear * - hM3; omega) c_sw hcl).symm
        have hmp : ((List.finRange (M' - 1)).map (fun u : Fin (M' - 1) =>
            (eb_int[u.val]'(by clear * - u hebl; omega) + ec_int[u.val]'(by clear * - u hecl; omega)) +
            (((b_sw[u.val + 1]'(by clear * - u hbl; omega)).ops ++ (c_sw[u.val + 1]'(by clear * - u hcl; omega)).ops).filter
              (fun op => decide (s5OpDF op = 1))).length)).sum =
            eb_int.sum + ec_int.sum +
            ((List.finRange (M' - 1)).map (fun u : Fin (M' - 1) => (b_sw[u.val + 1]'(by clear * - u hbl; omega)).u1)).sum +
            ((List.finRange (M' - 1)).map (fun u : Fin (M' - 1) => (c_sw[u.val + 1]'(by clear * - u hcl; omega)).u1)).sum := by
          rw [hLsum eb_int hebl, hLsum ec_int hecl,
            ← List.ofFn_eq_map, ← List.ofFn_eq_map, ← List.ofFn_eq_map, ← List.ofFn_eq_map, ← List.ofFn_eq_map,
            List.sum_ofFn, List.sum_ofFn, List.sum_ofFn, List.sum_ofFn, List.sum_ofFn]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun u _ => by simp only [List.filter_append, List.length_append, S5Item.u1, s5ItemU1]; clear * - ; omega)
        rw [List.filter_append, List.length_append, hmp]
        change (1 + 0) + ((b_sw[0]'(by clear * - hM3 hbl; omega)).u1 + (c_sw[0]'(by clear * - hM3 hcl; omega)).u1) + _ = _
        clear * - hsp_b hsp_c hebtot hectot; omega
      rw [htot_eq, List.filter_append, List.length_append]
      change Dm + max (Dm - 2) ((b_sw[0]'(by clear * - hM3 hbl; omega)).u1 + (c_sw[0]'(by clear * - hM3 hcl; omega)).u1) ≤ _
      have hsum_bu1 : s5ItemsU1 b_sw = ∑ j : Fin M', (b_sw[j.val]'(by clear * - j hbl; omega)).u1 := by
        dsimp only [s5ItemsU1]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro j hj _; simp
      have hsum_cu1 : s5ItemsU1 c_sw = ∑ j : Fin M', (c_sw[j.val]'(by clear * - j hcl; omega)).u1 := by
        dsimp only [s5ItemsU1]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro j hj _; simp
      have hDmin_pair : (b_sw[0]'(by clear * - hM3 hbl; omega)).u1 + (Dm_in - 2) ≤ s5ItemsU1 b_sw ∧
          2 * (Dm_in - 2) ≤ s5ItemsU1 b_sw := by
        have hlt : c₁ < M' := by clear * - hbtot hneed; omega
        have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (b_sw[j.val]'(by clear * - j hbl; omega)).u1)
          (Finset.subset_univ ({⟨0, by clear * - hM3; omega⟩, ⟨c₁, hlt⟩} : Finset (Fin M')))
        rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hc1; omega), ← hsum_bu1] at hsub
        dsimp only at hsub
        have h1 := hDm_b4 _ (List.getElem_mem _) hb0_deg
        have h2 := hDm_b3O _ (List.getElem_mem (n := c₁) (by clear * - hlt hbl; omega))
          ((hb_deg c₁ hlt).2.1 le_rfl (by clear * - hneed; omega))
          (by have := hb3_new_ge2 c₁ hlt le_rfl (by clear * - hneed; omega); clear * - this; omega)
        exact ⟨by clear * - hsub h2; omega, by clear * - hsub h1 h2; omega⟩
      have hBf_pair : (b_sw[0]'(by clear * - hM3 hbl; omega)).u1 + Bf ≤ s5ItemsU1 b_sw ∧
          2 * Bf ≤ s5ItemsU1 b_sw + (if b₁ + c₁ = 2 then 0 else 1) := by
        have hlast_b2 : (b_sw[M' - 1]'(by clear * - hM3 hbl; omega)).deg = 2 :=
          (hb_deg (M' - 1) (by clear * - hM3; omega)).2.2 (by clear * - hbtot hb1 hctot; omega)
        have h2 := hBf_lb _ (List.getElem_mem _) hlast_b2
        have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (b_sw[j.val]'(by clear * - j hbl; omega)).u1)
          (Finset.subset_univ ({⟨0, by clear * - hM3; omega⟩, ⟨M' - 1, by clear * - hM3; omega⟩} : Finset (Fin M')))
        rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hM3; omega), ← hsum_bu1] at hsub
        dsimp only at hsub
        refine ⟨by clear * - hsub h2; omega, ?_⟩
        by_cases hB0 : Bf = 0; rw [hB0]; exact Nat.zero_le _
        by_cases hbc2 : b₁ + c₁ = 2
        · rw [if_pos hbc2]
          have ha2_2 : 2 ≤ a2' := by clear * - hub_b hsr_eq hbtot hsub h2 hB0 hbc2 hb1 hc1; omega
          have hsub2 := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (b_sw[j.val]'(by clear * - j hbl; omega)).u1)
            (Finset.subset_univ ({⟨M' - 2, by clear * - hM3; omega⟩, ⟨M' - 1, by clear * - hM3; omega⟩} : Finset (Fin M')))
          rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hM3; omega), ← hsum_bu1] at hsub2
          dsimp only at hsub2
          have hd1 : (b_sw[M' - 2]'(by clear * - hM3 hbl; omega)).deg = 2 :=
            (hb_deg (M' - 2) (by clear * - hM3; omega)).2.2 (by clear * - hbtot ha2_2 hM3; omega)
          have h1 := hBf_lb _ (List.getElem_mem _) hd1
          clear * - hsub2 h1 h2; omega
        · rw [if_neg hbc2]
          have h1 := hBf_top (by clear * - hB0; omega)
          clear * - hsub h1 h2; omega
      have hCf_pair : (c_sw[0]'(by clear * - hM3 hcl; omega)).u1 + Cf ≤ s5ItemsU1 c_sw ∧
          2 * Cf ≤ s5ItemsU1 c_sw := by
        have hex2 : ∃ j1 j2 : Fin M', j1 ≠ j2 ∧
            (c_sw[j1.val]'(by clear * - j1 hcl; omega)).deg = 3 ∧ s5ItemO (c_sw[j1.val]'(by clear * - j1 hcl; omega)) = 0 ∧
            (c_sw[j2.val]'(by clear * - j2 hcl; omega)).deg = 3 ∧ s5ItemO (c_sw[j2.val]'(by clear * - j2 hcl; omega)) = 0 := by
          let P : Fin M' → Bool := fun j => decide ((c_sw[j.val]'(by clear * - j hcl; omega)).deg = 3 ∧ s5ItemO (c_sw[j.val]'(by clear * - j hcl; omega)) = 0)
          have hlen3 : 3 ≤ ((List.finRange M').filter P).length := by
            have hmap : ((List.finRange M').filter P).map (fun j : Fin M' => c_sw[j.val]'(by clear * - j hcl; omega)) =
                c_sw.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0)) := by
              have hof : c_sw = (List.finRange M').map (fun j : Fin M' => c_sw[j.val]'(by clear * - j hcl; omega)) := by
                apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
              conv_rhs => rw [hof, List.filter_map]
              rfl
            rw [← hmap, List.length_map] at hcu1_ge3; exact hcu1_ge3
          have hcard2 : 1 < (((List.finRange M').filter P).toFinset).card := by
            rw [List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]; clear * - hlen3; omega
          rcases Finset.one_lt_card.mp hcard2 with ⟨j1, hj1, j2, hj2, hne⟩
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, P, decide_eq_true_eq] at hj1 hj2
          exact ⟨j1, j2, hne, hj1.1, hj1.2, hj2.1, hj2.2⟩
        rcases hex2 with ⟨j1, j2, hne, h1d, h1O, h2d, h2O⟩
        have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (c_sw[j.val]'(by clear * - j hcl; omega)).u1)
          (Finset.subset_univ ({j1, j2} : Finset (Fin M')))
        rw [Finset.sum_pair hne, ← hsum_cu1] at hsub
        have h1 := hCf_lb _ (List.getElem_mem _) h1d h1O
        have h2 := hCf_lb _ (List.getElem_mem _) h2d h2O
        refine ⟨?_, by clear * - hsub h1 h2; omega⟩
        by_cases hj10 : j1 = ⟨0, by clear * - hM3; omega⟩
        · have hj20 : (⟨0, by clear * - hM3; omega⟩ : Fin M') ≠ j2 := by rwa [← hj10]
          have hsub0 := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (c_sw[j.val]'(by clear * - j hcl; omega)).u1)
            (Finset.subset_univ ({⟨0, by clear * - hM3; omega⟩, j2} : Finset (Fin M')))
          rw [Finset.sum_pair hj20, ← hsum_cu1] at hsub0
          dsimp only at hsub0; clear * - hsub0 h2; omega
        · have hsub0 := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (c_sw[j.val]'(by clear * - j hcl; omega)).u1)
            (Finset.subset_univ ({⟨0, by clear * - hM3; omega⟩, j1} : Finset (Fin M')))
          rw [Finset.sum_pair (Ne.symm hj10), ← hsum_cu1] at hsub0
          dsimp only at hsub0; clear * - hsub0 h1; omega
      have hc0_le : (c_sw[0]'(by clear * - hM3 hcl; omega)).u1 ≤ s5ItemsU1 c_sw :=
        List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) (List.getElem_mem _))
      dsimp only [Dm] at hDm3 ⊢; split_ifs at hBf_pair with hbc2 <;> (clear * - hbc2 hDmin_pair hBf_pair hCf_pair hc0_le hb1 hc1 hDm3; omega)
    have hO_ub : ∀ u : Fin (M' - 1),
        let ops0 := ((b_sw[0]'(by clear * - hM3 hbl; omega)).ops ++ (c_sw[0]'(by clear * - hM3 hcl; omega)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
        let u0_raw := (((b_sw[0]'(by clear * - hM3 hbl; omega)).ops ++ (c_sw[0]'(by clear * - hM3 hcl; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length
        let O0_eff := (ops0.map s5OpDF).sum + (max (Dm - 2) u0_raw - (Dm - 2))
        let opsu := ((b_sw[u.val + 1]'(by clear * - u hbl; omega)).ops ++ (c_sw[u.val + 1]'(by clear * - u hcl; omega)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
        (opsu.map s5OpDF).sum ≤ O0_eff + Dm ∨ ((opsu.map s5OpDF).sum ≤ O0_eff + Dm + 2 ∧ ∃ op ∈ opsu, s5OpDF op = 2) := by
      intro u ops0 u0_raw O0_eff opsu
      have hc0_df_le : (c_sw[0]'(by clear * - hM3 hcl; omega)).dF ≤ O0_eff + Dm := by
        have hsp0 := s5Item_dF_eq_u1_add_O (c_sw[0]'(by clear * - hM3 hcl; omega)) (fun q hq => (hc_ops _ (List.getElem_mem _) q hq).1)
        have hO0_eq : (ops0.map s5OpDF).sum = s5ItemO (b_sw[0]'(by clear * - hM3 hbl; omega)) + s5ItemO (c_sw[0]'(by clear * - hM3 hcl; omega)) := by
          dsimp only [ops0]; rw [List.filter_append, List.map_append, List.sum_append]; rfl
        have hu0_eq : u0_raw = (b_sw[0]'(by clear * - hM3 hbl; omega)).u1 + (c_sw[0]'(by clear * - hM3 hcl; omega)).u1 := by
          dsimp only [u0_raw]; rw [List.filter_append, List.length_append]; rfl
        dsimp only [O0_eff]; rw [hO0_eq, hu0_eq]
        dsimp only [Dm] at hW0_dm ⊢; clear * - hsp0 hW0_dm hDm3; omega
      have hOu_eq : (opsu.map s5OpDF).sum = s5ItemO (b_sw[u.val + 1]'(by clear * - u hbl; omega)) + s5ItemO (c_sw[u.val + 1]'(by clear * - u hcl; omega)) := by
        dsimp only [opsu]; rw [List.filter_append, List.map_append, List.sum_append]; rfl
      let k := u.val + 1
      have hkM : k < M' := by dsimp only [k]; clear * - u hM3; omega
      have hk1 : 1 ≤ k := Nat.succ_pos u.val
      have hO_le_dF_c : s5ItemO (c_sw[k]'(by clear * - hkM hcl; omega)) ≤ (c_sw[k]'(by clear * - hkM hcl; omega)).dF := by
        have := s5Item_dF_eq_u1_add_O _ (fun q hq => (hc_ops _ (List.getElem_mem (n := k) (by clear * - hkM hcl; omega)) q hq).1)
        clear * - this; omega
      by_cases hk_c1 : k < c₁
      · have hbk4 := (hb_deg k hkM).1 hk_c1
        rcases (hc_df_bound k hkM hk1).1 (by clear * - hk_c1 hneed hb1; omega) with hcle | ⟨_, hge, _⟩
        · rcases (hb_O_val _ (List.getElem_mem (n := k) (by clear * - hkM hbl; omega))).1 hbk4 with h0 | ⟨h2, op0, hop0, hop2⟩
          · left; rw [hOu_eq]; change s5ItemO (b_sw[k]'(by clear * - hkM hbl; omega)) + s5ItemO (c_sw[k]'(by clear * - hkM hcl; omega)) ≤ _
            clear * - h0 hcle hO_le_dF_c hc0_df_le; omega
          · right; refine ⟨?_, op0, List.mem_filter.mpr ⟨List.mem_append_left _ hop0, by simp [hop2]⟩, hop2⟩
            rw [hOu_eq]; change s5ItemO (b_sw[k]'(by clear * - hkM hbl; omega)) + s5ItemO (c_sw[k]'(by clear * - hkM hcl; omega)) ≤ _
            clear * - h2 hcle hO_le_dF_c hc0_df_le; omega
        · exfalso; clear * - hk_c1 hge hneed; omega
      · by_cases hk_new : k < c₁ + need
        · left
          have hbk3 := (hb_deg k hkM).2.1 (by clear * - hk_c1; omega) (by clear * - hk_new; omega)
          have hOb := (hb_O_val _ (List.getElem_mem (n := k) (by clear * - hkM hbl; omega))).2.2 hbk3
          have hOc := hc_pair_O0 k hkM (by clear * - hk_c1; omega) hk_new
          rw [hOu_eq]; change s5ItemO (b_sw[k]'(by clear * - hkM hbl; omega)) + s5ItemO (c_sw[k]'(by clear * - hkM hcl; omega)) ≤ _
          dsimp only [Dm]; clear * - hOb hOc; omega
        · have hOc_le : s5ItemO (c_sw[k]'(by clear * - hkM hcl; omega)) ≤ O0_eff + Dm := by
            by_cases hk_c3 : k < c₁ + need + a3 + b₁
            · rcases (hc_df_bound k hkM hk1).1 hk_c3 with hle | ⟨hdm, _, _⟩
              · clear * - hle hO_le_dF_c hc0_df_le; omega
              · dsimp only [Dm]; clear * - hdm; omega
            · have hdm := (hc_df_bound k hkM hk1).2 (by clear * - hk_c3; omega)
              dsimp only [Dm]; clear * - hdm; omega
          by_cases hk_old : k < c₁ + need + a3
          · rcases hb3_old_O k hkM (by clear * - hk_new; omega) hk_old with h0 | ⟨h2, op0, hop0, hop2⟩
            · left; rw [hOu_eq]; change s5ItemO (b_sw[k]'(by clear * - hkM hbl; omega)) + s5ItemO (c_sw[k]'(by clear * - hkM hcl; omega)) ≤ _
              clear * - h0 hOc_le; omega
            · right; refine ⟨?_, op0, List.mem_filter.mpr ⟨List.mem_append_left _ hop0, by simp [hop2]⟩, hop2⟩
              rw [hOu_eq]; change s5ItemO (b_sw[k]'(by clear * - hkM hbl; omega)) + s5ItemO (c_sw[k]'(by clear * - hkM hcl; omega)) ≤ _
              clear * - h2 hOc_le; omega
          · left
            have hOb0 := (hb_O_val _ (List.getElem_mem (n := k) (by clear * - hkM hbl; omega))).2.1 ((hb_deg k hkM).2.2 (by clear * - hk_old; omega))
            rw [hOu_eq]; change s5ItemO (b_sw[k]'(by clear * - hkM hbl; omega)) + s5ItemO (c_sw[k]'(by clear * - hkM hcl; omega)) ≤ _
            clear * - hOb0 hOc_le; omega
    have h2wu_if_tight : (1 + 0) + (((b_sw[0]'(by clear * - hM3 hbl; omega)).ops ++ (c_sw[0]'(by clear * - hM3 hcl; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
        max (Dm - 2) (((b_sw[0]'(by clear * - hM3 hbl; omega)).ops ++ (c_sw[0]'(by clear * - hM3 hcl; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length →
        2 ≤ ((List.finRange (M' - 1)).filter (fun u : Fin (M' - 1) =>
          decide (1 ≤ (eb_int[u.val]'(by clear * - u hebl; omega) + ec_int[u.val]'(by clear * - u hecl; omega)) +
            (((b_sw[u.val + 1]'(by clear * - u hbl; omega)).ops ++ (c_sw[u.val + 1]'(by clear * - u hcl; omega)).ops).filter
              (fun op => decide (s5OpDF op = 1))).length))).length := by
      intro htight_le
      rw [List.filter_append, List.length_append] at htight_le
      change (1 + 0) + ((b_sw[0]'(by clear * - hM3 hbl; omega)).u1 + (c_sw[0]'(by clear * - hM3 hcl; omega)).u1) ≤
        max (Dm - 2) ((b_sw[0]'(by clear * - hM3 hbl; omega)).u1 + (c_sw[0]'(by clear * - hM3 hcl; omega)).u1) at htight_le
      have htight : (1 + 0) + ((b_sw[0]'(by clear * - hM3 hbl; omega)).u1 + (c_sw[0]'(by clear * - hM3 hcl; omega)).u1) = Dm - 2 := by
        dsimp only [Dm] at hW0_dm ⊢; clear * - htight_le hW0_dm; omega
      let pred : Fin (M' - 1) → Bool := fun u =>
        decide (1 ≤ (eb_int[u.val]'(by clear * - u hebl; omega) + ec_int[u.val]'(by clear * - u hecl; omega)) +
          (((b_sw[u.val + 1]'(by clear * - u hbl; omega)).ops ++ (c_sw[u.val + 1]'(by clear * - u hcl; omega)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length)
      have hnd : ((List.finRange (M' - 1)).filter pred).Nodup := (List.nodup_finRange _).filter _
      have hfrom2 : ∀ u1 u2 : Fin (M' - 1), u1 ≠ u2 → pred u1 = true → pred u2 = true →
          2 ≤ ((List.finRange (M' - 1)).filter pred).length := fun u1 u2 hne h1 h2 => by
        rw [← List.toFinset_card_of_nodup hnd]
        have hsub : ({u1, u2} : Finset (Fin (M' - 1))) ⊆ ((List.finRange (M' - 1)).filter pred).toFinset := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and]
          rcases hx with rfl | rfl; exact h1; exact h2
        have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
      let u_ec : Fin (M' - 1) := ⟨c₁ + need + a3 - 1, by clear * - hctot hb1 hM3; omega⟩
      have hu_ec_p : pred u_ec = true := by
        simp only [pred, decide_eq_true_eq, ec_int, List.getElem_ofFn, u_ec]
        rw [if_pos (by clear * - hc1 hneed hb1; omega)]; omega
      by_cases hc1_2 : 2 ≤ c₁
      · let u_eb : Fin (M' - 1) := ⟨0, by clear * - hM3; omega⟩
        have hu_eb_p : pred u_eb = true := by
          simp only [pred, decide_eq_true_eq, eb_int, List.getElem_ofFn, u_eb]
          rw [if_pos (by clear * - hc1_2; omega)]; omega
        exact hfrom2 u_eb u_ec (by intro h; have := congrArg Fin.val h; dsimp only [u_eb, u_ec] at this; clear * - this hc1_2 hneed; omega) hu_eb_p hu_ec_p
      · by_cases hb1_2 : 2 ≤ b₁
        · let u_ec2 : Fin (M' - 1) := ⟨c₁ + need + a3, by clear * - hctot hb1_2 hM3; omega⟩
          have hu_ec2_p : pred u_ec2 = true := by
            simp only [pred, decide_eq_true_eq, ec_int, List.getElem_ofFn, u_ec2]
            rw [if_pos (by clear * - hc1 hneed hb1_2; omega)]; omega
          exact hfrom2 u_ec u_ec2 (by intro h; have := congrArg Fin.val h; dsimp only [u_ec, u_ec2] at this; clear * - this hc1 hneed; omega) hu_ec_p hu_ec2_p
        · have hb0_dm : Dm_in - 2 ≤ (b_sw[0]'(by clear * - hM3 hbl; omega)).u1 := hDm_b4 _ (List.getElem_mem _) hb0_deg
          have hDm_eq_BC : Dm = 2 + Bf + Cf := by dsimp only [Dm] at htight ⊢; clear * - htight hb0_dm; omega
          by_cases hCf_pos : 1 ≤ Cf
          · have hex_cu : ∃ u2 : Fin (M' - 1), u2 ≠ u_ec ∧
                (c_sw[u2.val + 1]'(by clear * - u2 hcl; omega)).deg = 3 ∧
                s5ItemO (c_sw[u2.val + 1]'(by clear * - u2 hcl; omega)) = 0 := by
              let P : Fin M' → Bool := fun j => decide ((c_sw[j.val]'(by clear * - j hcl; omega)).deg = 3 ∧ s5ItemO (c_sw[j.val]'(by clear * - j hcl; omega)) = 0)
              have hlen3 : 3 ≤ ((List.finRange M').filter P).length := by
                have hmap : ((List.finRange M').filter P).map (fun j : Fin M' => c_sw[j.val]'(by clear * - j hcl; omega)) =
                    c_sw.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0)) := by
                  have hof : c_sw = (List.finRange M').map (fun j : Fin M' => c_sw[j.val]'(by clear * - j hcl; omega)) := by
                    apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
                  conv_rhs => rw [hof, List.filter_map]
                  rfl
                rw [← hmap, List.length_map] at hcu1_ge3; exact hcu1_ge3
              have hcard3 : 3 ≤ (((List.finRange M').filter P).toFinset).card := by
                rw [List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]; exact hlen3
              have hdiff : 1 ≤ ((((List.finRange M').filter P).toFinset) \ ({⟨0, by clear * - hM3; omega⟩, ⟨u_ec.val + 1, by clear * - u_ec hM3; omega⟩} : Finset (Fin M'))).card := by
                have h1 := Finset.card_sdiff_add_card_inter (((List.finRange M').filter P).toFinset) ({⟨0, by clear * - hM3; omega⟩, ⟨u_ec.val + 1, by clear * - u_ec hM3; omega⟩} : Finset (Fin M'))
                have h2 : ((((List.finRange M').filter P).toFinset) ∩ ({⟨0, by clear * - hM3; omega⟩, ⟨u_ec.val + 1, by clear * - u_ec hM3; omega⟩} : Finset (Fin M'))).card ≤ 2 :=
                  le_trans (Finset.card_le_card Finset.inter_subset_right) Finset.card_le_two
                clear * - h1 h2 hcard3; omega
              have hdiff_pos : 0 < ((((List.finRange M').filter P).toFinset) \ ({⟨0, by clear * - hM3; omega⟩, ⟨u_ec.val + 1, by clear * - u_ec hM3; omega⟩} : Finset (Fin M'))).card := by clear * - hdiff; omega
              rcases Finset.card_pos.mp hdiff_pos with ⟨j, hj⟩
              simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                Finset.mem_insert, Finset.mem_singleton, P, decide_eq_true_eq, not_or] at hj
              have hjpos : 0 < j.val := by by_contra h0; exact hj.2.1 (Fin.ext (Nat.eq_zero_of_not_pos h0))
              let u2 : Fin (M' - 1) := ⟨j.val - 1, by clear * - j hjpos; omega⟩
              have hu2_eq : u2.val + 1 = j.val := by dsimp only [u2]; clear * - hjpos; omega
              refine ⟨u2, fun heq => hj.2.2 (Fin.ext (by rw [← hu2_eq, heq])), by simpa [hu2_eq] using hj.1.1, by simpa [hu2_eq] using hj.1.2⟩
            rcases hex_cu with ⟨u2, hne, hu2d, hu2O⟩
            have hu2_p : pred u2 = true := by
              simp only [pred, decide_eq_true_eq, List.filter_append, List.length_append]
              change 1 ≤ _ + ((b_sw[u2.val + 1]'(by clear * - u2 hbl; omega)).u1 + (c_sw[u2.val + 1]'(by clear * - u2 hcl; omega)).u1)
              have := hCf_lb _ (List.getElem_mem _) hu2d hu2O; clear * - this hCf_pos; omega
            exact hfrom2 u_ec u2 hne.symm hu_ec_p hu2_p
          · have hCf0 : Cf = 0 := by clear * - hCf_pos; omega
            have hBf_pos : 1 ≤ Bf := by clear * - hDm_eq_BC hCf0 hDm3; omega
            by_cases ha2_2 : 2 ≤ a2'
            · let u_last : Fin (M' - 1) := ⟨M' - 2, by clear * - hM3; omega⟩
              have hne_l : u_ec ≠ u_last := by
                intro h; have := congrArg Fin.val h; dsimp only [u_ec, u_last] at this
                clear * - this hbtot ha2_2 hc1 hneed; omega
              have hu_last_p : pred u_last = true := by
                simp only [pred, decide_eq_true_eq, List.filter_append, List.length_append]
                change 1 ≤ _ + ((b_sw[u_last.val + 1]'(by clear * - u_last hbl; omega)).u1 + (c_sw[u_last.val + 1]'(by clear * - u_last hcl; omega)).u1)
                have hd2 : (b_sw[u_last.val + 1]'(by clear * - u_last hbl; omega)).deg = 2 :=
                  (hb_deg (u_last.val + 1) (by clear * - u_last hM3; omega)).2.2 (by dsimp only [u_last]; clear * - hbtot ha2_2 hM3; omega)
                have := hBf_lb _ (List.getElem_mem _) hd2; clear * - this hBf_pos; omega
              exact hfrom2 u_ec u_last hne_l hu_ec_p hu_last_p
            · exfalso
              have ha2_1 : a2' = 1 := by clear * - hbtot hctot hb1 ha2_2; omega
              have hbf_le_u1 : Bf ≤ s5ItemsU1 b_sw := by
                have hd2 : (b_sw[M' - 1]'(by clear * - hM3 hbl; omega)).deg = 2 :=
                  (hb_deg (M' - 1) (by clear * - hM3; omega)).2.2 (by clear * - hbtot ha2_1 hM3; omega)
                have h1 := hBf_lb _ (List.getElem_mem _) hd2
                have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) (List.getElem_mem (l := b_sw) (n := M' - 1) (by clear * - hM3 hbl; omega)))
                change Bf ≤ (b_sw.map s5ItemU1).sum; change Bf ≤ s5ItemU1 _ at h1; clear * - h1 h2; omega
              clear * - hub_b hsr_eq hbtot ha2_1 hc1_2 hb1_2 hc1 hb1 hbf_le_u1 hBf_pos; omega
    exact s5_originA1_F3_box_core (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3 b_sw c_sw hbl hcl hball hcall
      hbd_b hbd_c j0 j0 d_int eb_int ec_int hdil hebl hecl hdtot
      (by clear * - hb0_deg; omega) (by clear * - hc0_deg; omega) hpt hebtot hectot
      (fun h => by clear * - h; omega) hsum_f hW0u0 hCap0_ge hO_ub hcost_leB h2wu_if_tight hd


private lemma s5_F3A_b4_c3_finish {d M p q t sr b₁ c₁ Dm_in : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm1 : 1 ≤ Dm_in)
    (b c : List S5Item) (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hball : ∀ it ∈ b, it.valid true) (hcall : ∀ it ∈ c, it.valid false)
    (hb0 : (b[0]'(s5g_lt0_ge4 hbl hM4)).deg = 4)
    (hc0 : ((c)[0]'(s5g_lt0_ge4 hcl hM4)).deg = 3)
    (hsr_gt : s5DcapAll b c < sr)
    (hb4O : (b.filter (fun z => decide (z.deg = 4 ∧ 0 < s5ItemO z))).length ≤ 1)
    (hb4inv : ∀ it ∈ b, it.deg = 4 → (∀ op ∈ it.ops, s5OpDF op = 1) ∨
      ∃ op0 rest, it.ops = op0 :: rest ∧ s5OpDF op0 = 2 ∧ ∀ q ∈ rest, s5OpDF q = 1)
    (hb2inv : ∀ it ∈ b, it.deg = 2 → ∀ op ∈ it.ops, s5OpDF op = 1)
    (hb3inv : ∀ it ∈ b, it.deg = 3 → (∀ op ∈ it.ops, s5OpDF op = 1) ∨
      ∃ op0 rest, it.ops = op0 :: rest ∧ s5OpDF op0 = 2 ∧ ∀ q ∈ rest, s5OpDF q = 1)
    (hcops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm_in)
    (hc2O : ∀ z ∈ c, z.deg = 2 → s5ItemO z ≤ Dm_in)
    (hw_keep : ∃ w ∈ b, w.deg = 4 ∧ (0 < s5ItemO w ∨ ∀ u ∈ b, u.deg = 4 → s5ItemO u = 0 ∧ u.u1 ≤ w.u1) ∧
      (∀ z ∈ b, z.deg = 2 → z.ops ≠ [] → z.u1 ≤ w.u1 + 1))
    (hDm_b4 : ∀ it ∈ b, it.deg = 4 → Dm_in - 2 ≤ it.u1)
    (hDm_b3 : ∀ it ∈ b, it.deg = 3 → 0 < s5ItemO it → Dm_in - 2 ≤ it.u1)
    (h_nO_ok :
      ((c.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length = 0) ∨
      ((c.filter (fun z => decide (z.deg = 2 ∧ s5ItemO z = 0))).length = 0 ∧
        3 + sr + (c.filter (fun z => decide (0 < s5ItemO z))).length + s5ItemsU1 c ≤ M + c₁) ∨
      (3 + sr + (c.filter (fun z => decide (0 < s5ItemO z))).length + s5ItemsU1 b ≤ M + b₁ ∧
        (b.filter (fun z => decide (z.deg = 2))).length ≤ s5ItemsU1 b ∧
        ((∃ z ∈ c, z.deg = 3 ∧ s5ItemO z = 0 ∧ 0 < z.u1) → ∀ z ∈ c, s5ItemO z ≤ Dm_in)))
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hubb : 3 + sr + s5ItemsU1 b ≤ M + b₁) (hubc : 3 + sr + s5ItemsU1 c ≤ M + c₁)
    (hd : d = p + q + t + sr + s5ItemsDS b + s5ItemsDS c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS b + s5ItemsDS c) 1 ∧
      fullCycleType y = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbpw : List.Pairwise (fun x y => x.deg ≥ y.deg) b := hblex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
  have hcpw : List.Pairwise (fun x y => x.deg ≥ y.deg) c := hclex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
  have hbr : ∀ it ∈ b, 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => by
    refine ⟨(hball it hit).1, ?_⟩
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => clear * - hb0; omega | succ j =>
      have := list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hb0; omega
  have hcr : ∀ it ∈ c, 2 ≤ it.deg ∧ it.deg ≤ 3 := fun it hit => by
    refine ⟨(hcall it hit).1, ?_⟩
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => clear * - hc0; omega | succ j =>
      have := list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hc0; omega
  let h := (b.filter (fun z => decide (z.deg = 4))).length
  let a3 := (b.filter (fun z => decide (z.deg = 3))).length
  let a2 := (b.filter (fun z => decide (z.deg = 2))).length
  let r := (c.filter (fun z => decide (z.deg = 3))).length
  let c2 := (c.filter (fun z => decide (z.deg = 2))).length
  rcases s5_list_432_counts hbpw hbr with ⟨hb_tot, hb_s2, hb_4, hb_3, hb_2⟩
  rcases s5_list_32_counts hcpw hcr with ⟨hc_tot, hc_s2, hc_3, hc_2⟩
  change h + a3 + a2 = b.length at hb_tot; rw [hbl] at hb_tot
  have hb_sum : (b.map S5Item.deg).sum = 2 * M + 2 * h + a3 := by
    have h1 := list_sum_sub2_items b (fun it hit => (hbr it hit).1)
    change (b.map (fun z => z.deg - 2)).sum = 2 * h + a3 at hb_s2
    clear * - h1 hb_s2 hbl; omega
  change r + c2 = c.length at hc_tot; rw [hcl] at hc_tot
  have hc_sum : (c.map S5Item.deg).sum = 2 * M + r := by
    have h1 := list_sum_sub2_items c (fun it hit => (hcr it hit).1)
    change (c.map (fun z => z.deg - 2)).sum = r at hc_s2
    clear * - h1 hc_s2 hcl; omega
  have hdcap_eq : s5DcapAll b c + 1 = min (h + a3) r := by
    have h1 := s5DcapAll_add_one_eq (M := M) b c (by clear * - hM4; omega) hbl hcl (by clear * - hb0; omega) (by clear * - hc0; omega)
    have hzip_sum : ((List.zip (b.map (fun it => it.deg - 2)) (c.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
        ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
    rw [hzip_sum] at h1
    have hterm : ∀ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) =
        if i.val < min (h + a3) r then 1 else 0 := fun i => by
      by_cases hlt : i.val < min (h + a3) r
      · have hbi : 3 ≤ (b[i.val]'(by clear * - i hbl; omega)).deg := by
          by_cases h4 : i.val < h
          · rw [hb_4 i.val (by clear * - i hbl; omega) h4]; omega
          · rw [hb_3 i.val (by clear * - i hbl; omega) (by clear * - h4; omega) (by clear * - hlt; omega)]
        have hci : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 := hc_3 i.val (by clear * - i hcl; omega) (by clear * - hlt; omega)
        rw [if_pos hlt, hci]; clear * - hbi; omega
      · rw [if_neg hlt]
        by_cases hba : h + a3 ≤ i.val
        · rw [hb_2 i.val (by clear * - i hbl; omega) hba]; simp
        · rw [hc_2 i.val (by clear * - i hcl; omega) (by clear * - hlt hba; omega)]; simp
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_boole, Nat.cast_id] at h1
    have hcard : (Finset.univ.filter (fun i : Fin M => i.val < min (h + a3) r)).card = min (h + a3) r := by
      have hle : min (h + a3) r ≤ M := by clear * - hc_tot; omega
      rw [← Finset.card_range (min (h + a3) r)]
      exact Finset.card_bij (fun i _ => i.val) (fun i hi => by simp at hi ⊢; exact hi)
        (fun i₁ _ i₂ _ heq => Fin.ext heq)
        (fun n hn => ⟨⟨n, by simp at hn; clear * - hn hle; omega⟩, by simp at hn ⊢; exact hn, rfl⟩)
    rw [hcard] at h1; exact h1
  have hneed_pos : c₁ < h := by clear * - hdcap_eq hsr_gt hb_sum hc_sum hs1 hs2 hb1 hc1; omega
  let need := h - c₁
  have hneed1 : 1 ≤ need := by dsimp only [need]; clear * - hneed_pos; omega
  have hsr_eq : sr = c₁ + 2 * need + a3 - 1 := by dsimp only [need]; clear * - hb_sum hs1 hneed_pos; omega
  have hr_eq : r = c₁ + 2 * need + a3 + b₁ := by dsimp only [need]; clear * - hb_sum hc_sum hs1 hs2 hneed_pos; omega
  have ha2_eq : a2 = need + b₁ + c2 := by dsimp only [need]; clear * - hb_tot hc_tot hr_eq hneed_pos; omega
  let n_O3 := (c.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length
  let n_O2 := (c.filter (fun z => decide (z.deg = 2 ∧ 0 < s5ItemO z))).length
  let n_O := (c.filter (fun z => decide (0 < s5ItemO z))).length
  let r_u1 := (c.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length
  have hnO_split : n_O = n_O3 + n_O2 ∧ r = r_u1 + n_O3 ∧
      c2 = (c.filter (fun z => decide (z.deg = 2 ∧ s5ItemO z = 0))).length + n_O2 := by
    have haux : ∀ L : List S5Item, (∀ z ∈ L, 2 ≤ z.deg ∧ z.deg ≤ 3) →
        (L.filter (fun z => decide (0 < s5ItemO z))).length =
          (L.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length +
          (L.filter (fun z => decide (z.deg = 2 ∧ 0 < s5ItemO z))).length ∧
        (L.filter (fun z => decide (z.deg = 3))).length =
          (L.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length +
          (L.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length ∧
        (L.filter (fun z => decide (z.deg = 2))).length =
          (L.filter (fun z => decide (z.deg = 2 ∧ s5ItemO z = 0))).length +
          (L.filter (fun z => decide (z.deg = 2 ∧ 0 < s5ItemO z))).length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hL
        rcases ih (fun z hz => hL z (by simp [hz])) with ⟨i1, i2, i3⟩
        have ha := hL a (by simp)
        rcases (show a.deg = 3 ∨ a.deg = 2 by clear * - ha; omega) with h3 | h2
        · by_cases hO : 0 < s5ItemO a
          · rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact hO),
              List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact ⟨h3, hO⟩),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h h3; omega),
              List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact h3),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h hO; omega),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; clear * - h3; omega),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h h3; omega)]
            simp only [List.length_cons]; clear * - i1 i2 i3; omega
          · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact hO),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; exact hO h.2),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; exact hO h.2),
              List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact h3),
              List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact ⟨h3, by clear * - hO; omega⟩),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; clear * - h3; omega),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h h3; omega)]
            simp only [List.length_cons]; clear * - i1 i2 i3; omega
        · by_cases hO : 0 < s5ItemO a
          · rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact hO),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h h2; omega),
              List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact ⟨h2, hO⟩),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; clear * - h2; omega),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h h2; omega),
              List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact h2),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h hO; omega)]
            simp only [List.length_cons]; clear * - i1 i2 i3; omega
          · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact hO),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; exact hO h.2),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; exact hO h.2),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; clear * - h2; omega),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h h2; omega),
              List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact h2),
              List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact ⟨h2, by clear * - hO; omega⟩)]
            simp only [List.length_cons]; clear * - i1 i2 i3; omega
    exact haux c hcr
  have hru1_lb : need + 3 ≤ r_u1 ∧ 2 * need + 1 ≤ r_u1 := by
    rcases h_nO_ok with h0 | ⟨hc2_0, hnOc⟩ | ⟨hnOb, ha2u, _⟩
    · change n_O3 = 0 at h0; clear * - hnO_split h0 hr_eq hc1 hb1 hneed1; omega
    · have h2 : n_O2 = c2 := by clear * - hnO_split hc2_0; omega
      change 3 + sr + n_O + s5ItemsU1 c ≤ M + c₁ at hnOc
      clear * - hnO_split h2 hnOc hsr_eq hr_eq hc_tot hc1 hb1 hneed1; omega
    · change 3 + sr + n_O + s5ItemsU1 b ≤ M + b₁ at hnOb
      change a2 ≤ s5ItemsU1 b at ha2u
      clear * - hnO_split hnOb ha2u ha2_eq hsr_eq hr_eq hc_tot hc1 hb1 hneed1; omega
  have hb3O3_zero : (b.filter (fun z => decide (z.deg = 3 ∧ 3 ≤ s5ItemO z))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro z hz; simp only [decide_eq_true_eq, not_and, not_le]
    intro h3
    rcases hb3inv z hz h3 with h1 | ⟨op0, rest, hops, h2, hr1⟩
    · rw [(s5Item_u1_only_O0 z h1).1]; decide
    · have hOeq : s5ItemO z = 2 := by
        dsimp only [s5ItemO]; rw [hops, List.filter_cons, if_pos (by simp [h2])]
        have hfr : rest.filter (fun q => decide (2 ≤ s5OpDF q)) = [] := List.filter_eq_nil_iff.mpr (fun q hq => by simp [hr1 q hq])
        rw [hfr]; simp [h2]
      clear * - hOeq; omega
  rcases hw_keep with ⟨wk, hwk_in, hwk4, hwk_prop, hwk_d2⟩
  rcases s5_F3A_b4_c3_loop need (M := M) (b₁ := b₁) (c₁ := c₁) (sr := sr) (h := h) (a3 := a3) (a2 := a2)
      (r := r) (c2 := c2) (Dm_in := Dm_in) (B_hi := 0) (C_hi := 0) b c
      (by clear * - hM4; omega) hb1 hc1 hDm1 hbl hcl hblex hclex hball hcall hbr hcr rfl rfl rfl rfl rfl
      (by dsimp only [need]; clear * - hneed_pos; omega)
      (by clear * - ha2_eq; omega) (by change need + 2 ≤ r_u1; clear * - hru1_lb; omega)
      (by clear * - hsr_eq hc1 hneed1; omega) hb4O hb4inv hb2inv
      (fun it hit h3 => by
        rcases hb3inv it hit h3 with h1 | ⟨op0, rest, hops, h2, hr1⟩
        · exact Or.inl h1
        · exact Or.inr ⟨op0, rest, hops, by clear * - h2; omega, by clear * - h2; omega, hr1⟩)
      hcops (fun _ _ _ => Nat.zero_le _) (fun _ _ _ _ => Nat.zero_le _)
      ⟨wk, hwk_in, hwk4, hwk_prop, hwk_d2, fun h0 => by clear * - h0; omega⟩
      hDm_b4 hDm_b3 hs1 hs2 hsrc hsrb hubb hubc with
    ⟨bf, cf, Bf, Cf, hbfl, hcfl, hbflex, hcflex, hbfall, hcfall, hbfr, hcfr, hbf4, hbf3, hbf2, hcf3, hcf2,
     _, hbf3O, hbf3O3, hcf3u1, hcf3O, hcfO, hcfu1_le, hbf4inv, hbf2inv, hbf3inv, hcf_sub,
     hBf_lb, hCf_lb, hwk_f, hDm_b4f, hDm_b3f, hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hubbf, hubcf, _⟩
  let M' := M - need
  let sr' := sr - need
  let a2' := a2 - need
  have hM'3 : 3 ≤ M' := by dsimp only [M']; clear * - hc_tot hr_eq hc1 hb1 hneed1; omega
  have hbtot' : c₁ + (need + a3) + a2' = M' := by dsimp only [M', a2']; clear * - hb_tot hneed_pos ha2_eq; omega
  have hctot' : (c₁ + need + a3 + b₁) + c2 = M' := by dsimp only [M']; clear * - hc_tot hr_eq hneed_pos; omega
  have hsr'_eq : sr' = c₁ + need + a3 - 1 := by dsimp only [sr']; clear * - hsr_eq hc1 hneed1; omega
  have hsum_f' : p + q + t = (2 * M' + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁ := by
    dsimp only [M']; clear * - hsum_f hdff; omega
  have hd' : d = p + q + t + sr' + s5ItemsDS bf + s5ItemsDS cf := by
    dsimp only [sr']; clear * - hd hdsf; omega
  by_cases hlow : M' + 1 ≤ t ∧ M' ≤ p + q - 2
  swap
  · have hbf_pw' : List.Pairwise (fun x y => x.deg ≥ y.deg) bf := hbflex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
    have hcf_pw' : List.Pairwise (fun x y => x.deg ≥ y.deg) cf := hcflex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
    rcases s5_list_432_counts hbf_pw' hbfr with ⟨_, _, hbf_4', hbf_3', _⟩
    rcases s5_list_32_counts hcf_pw' hcfr with ⟨_, _, hcf_3', _⟩
    have hbf0_4 : (bf[0]'(by clear * - hM'3 hbfl; omega)).deg = 4 := hbf_4' 0 (by clear * - hM'3 hbfl; omega) (by rw [hbf4]; exact hc1)
    have hcf0_3 : (cf[0]'(by clear * - hM'3 hcfl; omega)).deg = 3 := hcf_3' 0 (by clear * - hM'3 hcfl; omega) (by rw [hcf3, hr_eq]; clear * - hc1 hneed1 hb1; omega)
    have hsr'_le : sr' ≤ s5DcapAll bf cf := by
      have h1 := s5DcapAll_add_one_eq (M := M') bf cf (by clear * - hM'3; omega) hbfl hcfl (by clear * - hbf0_4; omega) (by clear * - hcf0_3; omega)
      have hof : ((List.zip (bf.map (fun it => it.deg - 2)) (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
          ∑ i : Fin M', min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl, hcfl]; rfl); intro i hi _; simp
      rw [hof] at h1
      have hle_sub := Finset.sum_le_sum_of_subset
        (f := fun i : Fin M' => min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2))
        (Finset.subset_univ (Finset.univ.filter (fun i : Fin M' => i.val < c₁ + need + a3)))
      have hpt : ∀ i ∈ Finset.univ.filter (fun i : Fin M' => i.val < c₁ + need + a3),
          1 ≤ min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) := fun i hi => by
        have hlt : i.val < c₁ + need + a3 := (Finset.mem_filter.mp hi).2
        have hbi : 3 ≤ (bf[i.val]'(by clear * - i hbfl; omega)).deg := by
          by_cases h4 : i.val < c₁
          · rw [hbf_4' i.val (by clear * - i hbfl; omega) (by rw [hbf4]; exact h4)]; omega
          · rw [hbf_3' i.val (by clear * - i hbfl; omega) (by rw [hbf4]; clear * - h4; omega) (by rw [hbf4, hbf3]; clear * - hlt; omega)]
        have hci : (cf[i.val]'(by clear * - i hcfl; omega)).deg = 3 :=
          hcf_3' i.val (by clear * - i hcfl; omega) (by rw [hcf3, hr_eq]; clear * - hlt hb1 hneed_pos; omega)
        clear * - hbi hci; omega
      have hsum_ge := Finset.sum_le_sum hpt
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum_ge
      have hcard : (Finset.univ.filter (fun i : Fin M' => i.val < c₁ + need + a3)).card = c₁ + need + a3 := by
        rw [← Finset.card_range (c₁ + need + a3)]
        exact Finset.card_bij (fun i _ => i.val) (fun i hi => by simp at hi ⊢; exact hi)
          (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, by simp at hn; clear * - hn hbtot'; omega⟩, by simp at hn ⊢; exact hn, rfl⟩)
      rw [hcard] at hsum_ge; clear * - h1 hle_sub hsum_ge hsr'_eq; omega
    rcases s5_originA_hi_regime_close (d := d) hM'3 hp2 hpq hq3 hqt hlow hb1 hc1 bf cf hbfl hcfl
        hbflex hcflex hbfall (by clear * - hbf0_4; omega) hcfall (by clear * - hcf0_3; omega)
        (fun _ ⟨hb3, _⟩ => by clear * - hb3 hbf0_4; omega)
        hs1f hs2f hsum_f' hsrcf hsrbf (Or.inl hsr'_le) hd' with
      ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hx, hdsf], by rw [hy, hwmf], by rw [hz, hcmf], hxyz, htr⟩
  rcases hlow with ⟨hMt1', hMpq'⟩
  have hru1'_eq : (cf.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length = r_u1 - need := hcf3u1
  have hru1'_ge3 : 3 ≤ (cf.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length := by
    rw [hru1'_eq]; clear * - hru1_lb; omega
  have hru1'_ge_need1 : need + 1 ≤ (cf.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length := by
    rw [hru1'_eq]; clear * - hru1_lb; omega
  rcases s5_b4c3_build_b_sw bf hc1 hneed1 hbfl hbfr hbtot' hbf4 hbf3 hbf2
      (by clear * - hbf3O; omega) (by rw [hb3O3_zero] at hbf3O3; clear * - hbf3O3; omega)
      hbf3inv hwk_f with
    ⟨b_sw, hbswl, hbswms, hb_deg, hb3_new, hb3_old, hb0_max, hbd2t, hBf_top⟩
  have hms_b_agg : s5ItemsWMs b_sw = s5ItemsWMs bf ∧ s5ItemsBExt b_sw = s5ItemsBExt bf ∧
      s5ItemsCExt b_sw = s5ItemsCExt bf ∧ s5ItemsDF b_sw = s5ItemsDF bf ∧
      s5ItemsDS b_sw = s5ItemsDS bf ∧ s5ItemsU1 b_sw = s5ItemsU1 bf :=
    ⟨by simpa only [s5ItemsWMs, Multiset.map_coe] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hbswms,
     by simpa only [s5ItemsBExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hbswms,
     by simpa only [s5ItemsCExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hbswms,
     by simpa only [s5ItemsDF, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbswms,
     by simpa only [s5ItemsDS, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hbswms,
     by simpa only [s5ItemsU1, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.u1).sum) hbswms⟩
  have hbsw_mem : ∀ z ∈ b_sw, z ∈ bf := fun z hz => Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hz)
  have hcf_pw : List.Pairwise (fun x y => x.deg ≥ y.deg) cf := hcflex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
  rcases s5_list_32_counts hcf_pw hcfr with ⟨_, _, hcf_3, hcf_2⟩
  let r' := c₁ + need + a3 + b₁
  have hr'_eq : (cf.filter (fun z => decide (z.deg = 3))).length = r' := by
    rw [hcf3, hr_eq]; dsimp only [r']; clear * - hneed_pos; omega
  have hcf3_take : cf.filter (fun z => decide (z.deg = 3)) = cf.take r' := by
    rw [← hr'_eq]; exact s5_list_deg_count_take hcf_pw (fun z hz => (hcfr z hz).2)
  have hcf2_drop : cf.filter (fun z => decide (z.deg = 2)) = cf.drop r' := by
    have h1 : ∀ (L : List S5Item), List.Pairwise (fun a b => a.deg ≥ b.deg) L → (∀ z ∈ L, 2 ≤ z.deg ∧ z.deg ≤ 3) →
        L.filter (fun z => decide (z.deg = 2)) = L.drop (L.filter (fun z => decide (z.deg = 3))).length := by
      intro L; induction L with | nil => intro _ _; simp | cons a tl ih =>
        intro hp hlr; rcases List.pairwise_cons.mp hp with ⟨ha, htp⟩
        rcases (show a.deg = 3 ∨ a.deg = 2 by have := hlr a (by simp); clear * - this; omega) with h3 | h2
        · simp [h3, ih htp (fun z hz => hlr z (by simp [hz]))]
        · have hall2 : ∀ z ∈ tl, z.deg = 2 := fun z hz => by have h1 := ha z hz; have h2' := (hlr z (by simp [hz])).1; clear * - h1 h2' h2; omega
          have hf30 : tl.filter (fun z => decide (z.deg = 3)) = [] := List.filter_eq_nil_iff.mpr (fun z hz => by simp [hall2 z hz])
          have hf2s : tl.filter (fun z => decide (z.deg = 2)) = tl := List.filter_eq_self.mpr (fun z hz => by simp [hall2 z hz])
          simp [h2, hf30, hf2s]
    rw [← hr'_eq]; exact h1 cf hcf_pw hcfr
  have hclose_from_csw : ∀ (c_sw : List S5Item) (hcswl : c_sw.length = M'),
      (c_sw : Multiset S5Item) = (cf : Multiset S5Item) →
      (∀ k (hk : k < M'),
        (k < c₁ + need + a3 + b₁ → (c_sw[k]'(by clear * - hk hcswl; omega)).deg = 3) ∧
        (c₁ + need + a3 + b₁ ≤ k → (c_sw[k]'(by clear * - hk hcswl; omega)).deg = 2)) →
      (∀ k (hk : k < M'), c₁ ≤ k → k < c₁ + need → s5ItemO (c_sw[k]'(by clear * - hk hcswl; omega)) = 0) →
      (∀ k (hk : k < M'), 1 ≤ k →
        (k < c₁ + need + a3 + b₁ → (c_sw[k]'(by clear * - hk hcswl; omega)).dF ≤ (c_sw[0]'(by clear * - hM'3 hcswl; omega)).dF ∨
          (s5ItemO (c_sw[k]'(by clear * - hk hcswl; omega)) ≤ Dm_in ∧ c₁ + need + a3 ≤ k ∧ 3 ≤ b₁)) ∧
        (c₁ + need + a3 + b₁ ≤ k → s5ItemO (c_sw[k]'(by clear * - hk hcswl; omega)) ≤ Dm_in)) →
      max Dm_in (2 + Bf + Cf) - 2 ≤ 1 + (b_sw[0]'(by clear * - hM'3 hbswl; omega)).u1 + (c_sw[0]'(by clear * - hM'3 hcswl; omega)).u1 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS b + s5ItemsDS c) 1 ∧
        fullCycleType y = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c + Multiset.replicate b₁ 1 ∧
        fullCycleType z = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c + Multiset.replicate c₁ 1 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro c_sw hcswl hcswms hc_deg hc_pair hc_dfb hW0dm
    have hms_c_agg : s5ItemsCMs c_sw = s5ItemsCMs cf ∧ s5ItemsBExt c_sw = s5ItemsBExt cf ∧
        s5ItemsCExt c_sw = s5ItemsCExt cf ∧ s5ItemsDF c_sw = s5ItemsDF cf ∧
        s5ItemsDS c_sw = s5ItemsDS cf ∧ s5ItemsU1 c_sw = s5ItemsU1 cf :=
      ⟨by simpa only [s5ItemsCMs, Multiset.map_coe] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbc)) hcswms,
       by simpa only [s5ItemsBExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hcswms,
       by simpa only [s5ItemsCExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hcswms,
       by simpa only [s5ItemsDF, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcswms,
       by simpa only [s5ItemsDS, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hcswms,
       by simpa only [s5ItemsU1, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.u1).sum) hcswms⟩
    have hcsw_mem : ∀ z ∈ c_sw, z ∈ cf := fun z hz => Multiset.mem_coe.mp (hcswms ▸ Multiset.mem_coe.mpr hz)
    have hcu1_sw : 3 ≤ (c_sw.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length := by
      let P : S5Item → Prop := fun z => z.deg = 3 ∧ s5ItemO z = 0
      have h1 := congrArg (fun m : Multiset S5Item => (m.filter P).card) hcswms
      rw [Multiset.filter_coe, Multiset.filter_coe, Multiset.coe_card, Multiset.coe_card] at h1
      dsimp only [P] at h1; rw [h1]; exact hru1'_ge3
    rcases s5_F3A_b4_c3_alloc_close (d := d) hM'3 hp2 hpq hq3 hqt hMt1'
        hMpq' hb1 hc1 hneed1 hDm1 b_sw c_sw hbswl hcswl
        (fun it hit => hbfall it (hbsw_mem it hit)) (fun it hit => hcfall it (hcsw_mem it hit))
        (fun it hit => hbfr it (hbsw_mem it hit)) (fun it hit => hcfr it (hcsw_mem it hit))
        hbtot' hctot' hsr'_eq hb_deg hc_deg
        (fun it hit => hbf4inv it (hbsw_mem it hit)) (fun it hit => hbf2inv it (hbsw_mem it hit))
        (fun it hit => hbf3inv it (hbsw_mem it hit)) hb3_new hb3_old
        (fun it hit => hcops it (hcf_sub it (hcsw_mem it hit))) hc_pair hc_dfb
        (fun it hit => hBf_lb it (hbsw_mem it hit)) (fun it hit => hCf_lb it (hcsw_mem it hit))
        hcu1_sw hb0_max hbd2t hBf_top
        (fun it hit => hDm_b4f it (hbsw_mem it hit)) (fun it hit => hDm_b3f it (hbsw_mem it hit))
        hW0dm (by rw [hms_b_agg.2.2.2.1, hms_c_agg.2.2.2.1]; exact hsum_f')
        (by rw [hms_b_agg.2.2.2.2.2]; exact hubbf) (by rw [hms_c_agg.2.2.2.2.2]; exact hubcf)
        (by rw [hms_b_agg.2.2.2.2.1, hms_c_agg.2.2.2.2.1]; exact hd') with
      ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    exact ⟨x, y, z,
      by rw [hx, hms_b_agg.2.2.2.2.1, hms_c_agg.2.2.2.2.1, hdsf],
      by rw [hy, hms_b_agg.1, hms_b_agg.2.1, hms_c_agg.2.1, hwmf],
      by rw [hz, hms_c_agg.1, hms_b_agg.2.2.1, hms_c_agg.2.2.1, hcmf], hxyz, htr⟩
  let c3 := cf.filter (fun z => decide (z.deg = 3))
  let c2_l := cf.filter (fun z => decide (z.deg = 2))
  have hc3_len : c3.length = r' := hr'_eq
  have hc2_len : c2_l.length = c2 := hcf2
  have hc_hub_mem : cf[0]'(by clear * - hM'3 hcfl; omega) ∈ cf := List.getElem_mem _
  have hc_hub_deg : (cf[0]'(by clear * - hM'3 hcfl; omega)).deg = 3 := hcf_3 0 (by clear * - hM'3 hcfl; omega) (by rw [hr'_eq]; dsimp only [r']; clear * - hc1 hneed1 hb1; omega)
  have hc_hub_max : ∀ z ∈ cf, z.deg = 3 → z.dF ≤ (cf[0]'(by clear * - hM'3 hcfl; omega)).dF := fun z hz hz3 => by
    rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j =>
      have hrel := List.pairwise_iff_getElem.mp hcflex 0 (j + 1) (by clear * - hM'3 hcfl; omega) hi (by omega)
      dsimp only [s5LexItems] at hrel; clear * - hrel hc_hub_deg hz3; omega
  by_cases hcase1 : (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length = 0 ∨
      max Dm_in (2 + Bf + Cf) - 2 ≤ 1 + (b_sw[0]'(by clear * - hM'3 hbswl; omega)).u1 + (cf[0]'(by clear * - hM'3 hcfl; omega)).u1
  · have hW0_c1 : max Dm_in (2 + Bf + Cf) - 2 ≤ 1 + (b_sw[0]'(by clear * - hM'3 hbswl; omega)).u1 + (cf[0]'(by clear * - hM'3 hcfl; omega)).u1 := by
      rcases hcase1 with h0 | hle
      · have hO0 : s5ItemO (cf[0]'(by clear * - hM'3 hcfl; omega)) = 0 := by
          by_contra hne
          have hm : cf[0]'(by clear * - hM'3 hcfl; omega) ∈ cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z)) :=
            List.mem_filter.mpr ⟨hc_hub_mem, by simp [hc_hub_deg]; clear * - hne; omega⟩
          have := List.length_pos_of_mem hm; clear * - this h0; omega
        have h1 := hDm_b4f _ (hbsw_mem _ (List.getElem_mem (n := 0) (by clear * - hM'3 hbswl; omega))) ((hb_deg 0 (by clear * - hM'3; omega)).1 hc1)
        have h2 : Bf ≤ (b_sw[0]'(by clear * - hM'3 hbswl; omega)).u1 + 1 := by
          by_cases hB0 : Bf = 0; rw [hB0]; omega; exact hBf_top (by clear * - hB0; omega)
        have h3 := hCf_lb _ hc_hub_mem hc_hub_deg hO0
        clear * - h1 h2 h3; omega
      · exact hle
    have hc3_cons : c3 = cf[0]'(by clear * - hM'3 hcfl; omega) :: c3.tail := by
      have hne : c3 ≠ [] := fun h => by
        have hlen := congrArg List.length h
        simp only [hc3_len, List.length_nil] at hlen; dsimp only [r'] at hlen
        clear * - hlen hc1 hneed1 hb1; omega
      have hhd : c3.head hne = cf[0]'(by clear * - hM'3 hcfl; omega) := by
        rw [List.head_eq_getElem_zero]; simp only [c3, hcf3_take, List.getElem_take]
      rw [← hhd, List.cons_head_tail]
    let c3_tl := c3.tail
    have hc3_tl_len : c3_tl.length = r' - 1 := by
      have := congrArg List.length hc3_cons; simp only [hc3_len, List.length_cons] at this; dsimp only [c3_tl]; clear * - this; omega
    let c3_tl_u1 := c3_tl.filter (fun z => decide (s5ItemO z = 0))
    let c3_tl_O := c3_tl.filter (fun z => decide (0 < s5ItemO z))
    have hc3_tl_ms : (c3_tl_u1 : Multiset S5Item) + (c3_tl_O : Multiset S5Item) = (c3_tl : Multiset S5Item) := by
      have haux : ∀ L : List S5Item,
          ((L.filter (fun z => decide (s5ItemO z = 0)) : Multiset S5Item) +
           (L.filter (fun z => decide (0 < s5ItemO z)) : Multiset S5Item)) = (L : Multiset S5Item) := by
        intro L; induction L with | nil => simp | cons a r ih =>
          by_cases h0 : s5ItemO a = 0
          · rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact h0),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; clear * - h0; omega)]
            simp only [← Multiset.cons_coe, Multiset.cons_add, ih]
          · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact h0),
              List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; clear * - h0; omega)]
            simp only [← Multiset.cons_coe, Multiset.add_cons, ih]
      exact haux c3_tl
    have hc3_tl_u1_ge : need ≤ c3_tl_u1.length := by
      have hflt_eq : c3.filter (fun z => decide (s5ItemO z = 0)) = cf.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0)) := by
        dsimp only [c3]; rw [List.filter_filter]; exact List.filter_congr (fun z _ => by simp [Bool.and_comm])
      rw [hc3_cons] at hflt_eq
      by_cases h0 : s5ItemO (cf[0]'(by clear * - hM'3 hcfl; omega)) = 0
      · rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact h0)] at hflt_eq
        have hl := congrArg List.length hflt_eq; simp only [List.length_cons] at hl
        change need ≤ (c3.tail.filter (fun z => decide (s5ItemO z = 0))).length; clear * - hl hru1'_ge_need1; omega
      · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact h0)] at hflt_eq
        have hl := congrArg List.length hflt_eq
        change need ≤ (c3.tail.filter (fun z => decide (s5ItemO z = 0))).length; clear * - hl hru1'_ge_need1; omega
    let c3_pair := c3_tl_u1.take need
    let c3_rem := c3_tl_u1.drop need ++ c3_tl_O
    have hc3_pair_len : c3_pair.length = need := by simp [c3_pair, hc3_tl_u1_ge]
    have hc3_rem_len : c3_rem.length = r' - 1 - need := by
      have hsum : c3_tl_u1.length + c3_tl_O.length = r' - 1 := by
        have := congrArg Multiset.card hc3_tl_ms; simpa [hc3_tl_len] using this
      dsimp only [c3_rem]; rw [List.length_append, List.length_drop]
      clear * - hsum hc3_tl_u1_ge; omega
    have hc3_rem_ge : c₁ - 1 ≤ c3_rem.length := by rw [hc3_rem_len]; dsimp only [r']; clear * - hc1 hneed1 hb1; omega
    let c_sw := [cf[0]'(by clear * - hM'3 hcfl; omega)] ++ c3_rem.take (c₁ - 1) ++ c3_pair ++ c3_rem.drop (c₁ - 1) ++ c2_l
    have hc_sw_ms : (c_sw : Multiset S5Item) = (cf : Multiset S5Item) := by
      have h1 : (c3_pair : Multiset S5Item) + (c3_rem : Multiset S5Item) = (c3_tl : Multiset S5Item) := by
        have htd : (c3_tl_u1.take need : Multiset S5Item) + (c3_tl_u1.drop need : Multiset S5Item) = (c3_tl_u1 : Multiset S5Item) := by
          rw [Multiset.coe_add, List.take_append_drop]
        dsimp only [c3_pair, c3_rem]; rw [← hc3_tl_ms, ← htd]; simp only [← Multiset.coe_add]; abel
      have h2 : (c3_rem.take (c₁ - 1) : Multiset S5Item) + (c3_rem.drop (c₁ - 1) : Multiset S5Item) = (c3_rem : Multiset S5Item) := by
        rw [Multiset.coe_add, List.take_append_drop]
      have h3 : (c3 : Multiset S5Item) + (c2_l : Multiset S5Item) = (cf : Multiset S5Item) := by
        dsimp only [c3, c2_l]; rw [hcf3_take, hcf2_drop, Multiset.coe_add, List.take_append_drop]
      have h4 : (([cf[0]'(by clear * - hM'3 hcfl; omega)] : List S5Item) : Multiset S5Item) + (c3_tl : Multiset S5Item) = (c3 : Multiset S5Item) := by
        rw [Multiset.coe_add]; exact congrArg (fun l : List S5Item => (l : Multiset S5Item)) hc3_cons.symm
      dsimp only [c_sw]; simp only [← Multiset.coe_add]
      rw [← h3, ← h4, ← h1, ← h2]; abel
    have hc_sw_len : c_sw.length = M' := by have := congrArg Multiset.card hc_sw_ms; simpa [hcfl] using this
    have hc_sw0 : c_sw[0]'(by clear * - hM'3 hc_sw_len; omega) = cf[0]'(by clear * - hM'3 hcfl; omega) := by
      dsimp only [c_sw]; simp [List.append_assoc]
    have hc3_tl_mem : ∀ z ∈ c3_tl, z ∈ c3 := fun z hz => by rw [hc3_cons]; exact List.mem_cons_of_mem _ hz
    have hc3_rem_mem : ∀ z ∈ c3_rem, z ∈ c3 := fun z hz => by
      rcases List.mem_append.mp hz with h | h
      · exact hc3_tl_mem z (List.mem_filter.mp (List.mem_of_mem_drop h)).1
      · exact hc3_tl_mem z (List.mem_filter.mp h).1
    have hget_c : ∀ k (hk : k < M'),
        (k < r' → c_sw[k]'(by clear * - hk hc_sw_len; omega) ∈ c3) ∧
        (c₁ ≤ k → k < c₁ + need → c_sw[k]'(by clear * - hk hc_sw_len; omega) ∈ c3_pair) ∧
        (r' ≤ k → c_sw[k]'(by clear * - hk hc_sw_len; omega) ∈ c2_l) := fun k hk => by
      have hpref_len : ([cf[0]'(by clear * - hM'3 hcfl; omega)] ++ c3_rem.take (c₁ - 1) ++ c3_pair ++ c3_rem.drop (c₁ - 1)).length = r' := by
        simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop, hc3_pair_len, hc3_rem_len]
        dsimp only [r']; clear * - hc1 hneed1 hb1; omega
      have hlen12 : ([cf[0]'(by clear * - hM'3 hcfl; omega)] ++ c3_rem.take (c₁ - 1)).length = c₁ := by
        simp only [List.length_append, List.length_singleton, List.length_take]
        clear * - hc3_rem_ge hc1; omega
      refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
      · have hm : c_sw[k]'(by clear * - hk hc_sw_len; omega) ∈ [cf[0]'(by clear * - hM'3 hcfl; omega)] ++ c3_rem.take (c₁ - 1) ++ c3_pair ++ c3_rem.drop (c₁ - 1) := by
          dsimp only [c_sw]; rw [List.getElem_append_left (by rw [hpref_len]; exact h1)]; exact List.getElem_mem _
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with (((heq | h) | h) | h)
        · rw [heq, hc3_cons]; simp
        · exact hc3_rem_mem _ (List.mem_of_mem_take h)
        · exact hc3_tl_mem _ (List.mem_filter.mp (List.mem_of_mem_take h)).1
        · exact hc3_rem_mem _ (List.mem_of_mem_drop h)
      · dsimp only [c_sw]
        rw [List.getElem_append_left (by rw [hpref_len]; dsimp only [r']; clear * - h2 hb1; omega),
            List.getElem_append_left (by rw [List.length_append, hlen12, hc3_pair_len]; exact h2),
            List.getElem_append_right (by rw [hlen12]; exact h1)]
        exact List.getElem_mem _
      · dsimp only [c_sw]; rw [List.getElem_append_right (by rw [hpref_len]; exact h1)]; exact List.getElem_mem _
    exact hclose_from_csw c_sw hc_sw_len hc_sw_ms
      (fun k hk => ⟨fun h1 => by simpa [c3] using (List.mem_filter.mp ((hget_c k hk).1 h1)).2,
        fun h1 => by simpa [c2_l] using (List.mem_filter.mp ((hget_c k hk).2.2 h1)).2⟩)
      (fun k hk h1 h2 => by simpa [c3_tl_u1] using (List.mem_filter.mp (List.mem_of_mem_take ((hget_c k hk).2.1 h1 h2))).2)
      (fun k hk _ => ⟨fun h1 => Or.inl (by
          rw [hc_sw0]; have hm := List.mem_filter.mp ((hget_c k hk).1 h1)
          exact hc_hub_max _ hm.1 (by simpa using hm.2)),
        fun h1 => by
          have hm := List.mem_filter.mp ((hget_c k hk).2.2 h1)
          exact hc2O _ (hcf_sub _ hm.1) (by simpa using hm.2)⟩)
      (by rw [hc_sw0]; exact hW0_c1)
  · push Not at hcase1
    rcases hcase1 with ⟨hnO3_pos, hW0_lt⟩
    have hCf_pos : 1 ≤ Cf := by
      have h1 := hDm_b4f _ (hbsw_mem _ (List.getElem_mem (n := 0) (by clear * - hM'3 hbswl; omega))) ((hb_deg 0 (by clear * - hM'3; omega)).1 hc1)
      have h2 : Bf ≤ (b_sw[0]'(by clear * - hM'3 hbswl; omega)).u1 + 1 := by
        by_cases hB0 : Bf = 0; rw [hB0]; omega; exact hBf_top (by clear * - hB0; omega)
      clear * - hW0_lt h1 h2; omega
    have hcf_u1_ge : (cf.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length ≤ s5ItemsU1 cf := by
      have h1 : ∀ L : List S5Item, (∀ z ∈ L, z.deg = 3 → s5ItemO z = 0 → 1 ≤ s5ItemU1 z) →
          (L.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length ≤ s5ItemsU1 L := by
        intro L; induction L with | nil => intro _; simp [s5ItemsU1] | cons a tl ih =>
          intro hL; have iht := ih (fun z hz => hL z (by simp [hz]))
          by_cases hp : a.deg = 3 ∧ s5ItemO a = 0
          · rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact hp)]
            simp only [List.length_cons, s5ItemsU1, List.map_cons, List.sum_cons] at iht ⊢
            have := hL a (by simp) hp.1 hp.2; clear * - this iht; omega
          · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact hp)]
            simp only [s5ItemsU1, List.map_cons, List.sum_cons] at iht ⊢; clear * - iht; omega
      exact h1 cf (fun z hz h3 hO0 => by have := hCf_lb z hz h3 hO0; change Cf ≤ s5ItemU1 z at this; clear * - this hCf_pos; omega)
    have hcase3 : 3 + sr + n_O + s5ItemsU1 b ≤ M + b₁ ∧ a2 ≤ s5ItemsU1 b ∧
        ((∃ z ∈ c, z.deg = 3 ∧ s5ItemO z = 0 ∧ 0 < z.u1) → ∀ z ∈ c, s5ItemO z ≤ Dm_in) := by
      rcases h_nO_ok with h0 | ⟨hc2_0, hnOc⟩ | h3
      · exfalso; rw [hcf3O] at hnO3_pos; clear * - h0 hnO3_pos; omega
      · exfalso
        have h2 : n_O2 = c2 := by clear * - hnO_split hc2_0; omega
        change 3 + sr + n_O + s5ItemsU1 c ≤ M + c₁ at hnOc
        have hu1_cf_le : s5ItemsU1 cf ≤ s5ItemsU1 c := hcfu1_le
        clear * - hnO_split h2 hnOc hu1_cf_le hcf_u1_ge hru1'_eq hsr_eq hr_eq hc_tot hneed1; omega
      · exact h3
    rcases hcase3 with ⟨hc3_1, hc3_2, hc3_3⟩
    have hnO_lt_b1 : 2 + need + n_O ≤ b₁ := by
      clear * - hc3_1 hc3_2 ha2_eq hsr_eq hr_eq hc_tot; omega
    have hb1_ge3 : 3 ≤ b₁ := by clear * - hnO_lt_b1 hneed1; omega
    have hall_O_dm : ∀ z ∈ c, s5ItemO z ≤ Dm_in := by
      have h3pos : 0 < (cf.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length := by clear * - hru1'_ge3; omega
      rcases List.exists_mem_of_length_pos h3pos with ⟨z0, hz0⟩
      rcases List.mem_filter.mp hz0 with ⟨hz0m, hz0p⟩
      have hp : z0.deg = 3 ∧ s5ItemO z0 = 0 := by simpa using hz0p
      exact hc3_3 ⟨z0, hcf_sub z0 hz0m, hp.1, hp.2, by have := hCf_lb z0 hz0m hp.1 hp.2; clear * - this hCf_pos; omega⟩
    let c3_u1 := cf.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))
    let c3_O := cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))
    have hc3_split : (c3_u1 : Multiset S5Item) + (c3_O : Multiset S5Item) = (c3 : Multiset S5Item) := by
      have haux : ∀ L : List S5Item,
          ((L.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0)) : Multiset S5Item) +
           (L.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z)) : Multiset S5Item)) =
          (L.filter (fun z => decide (z.deg = 3)) : Multiset S5Item) := by
        intro L; induction L with | nil => simp | cons a tl ih =>
          by_cases h3 : a.deg = 3
          · by_cases h0 : s5ItemO a = 0
            · rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact ⟨h3, h0⟩),
                List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; clear * - h h0; omega),
                List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact h3)]
              simp only [← Multiset.cons_coe, Multiset.cons_add, ih]
            · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; exact h0 h.2),
                List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact ⟨h3, by clear * - h0; omega⟩),
                List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact h3)]
              simp only [← Multiset.cons_coe, Multiset.add_cons, ih]
          · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; exact h3 h.1),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; intro h; exact h3 h.1),
              List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact h3)]
            exact ih
      exact haux cf
    have hc3_u1_lex : List.Pairwise s5LexItems c3_u1 := hcflex.filter _
    have hc3_O_len : c3_O.length = n_O3 := hcf3O
    have hc3_u1_len : c3_u1.length = r' - n_O3 := by
      have := congrArg Multiset.card hc3_split; simp [hc3_len, hc3_O_len] at this; clear * - this; omega
    have hc3_u1_gt : c₁ + need + a3 < c3_u1.length := by
      rw [hc3_u1_len]; dsimp only [r']; clear * - hnO_lt_b1 hnO_split hneed1; omega
    let c_sw := c3_u1 ++ c3_O ++ c2_l
    have hc_sw_ms : (c_sw : Multiset S5Item) = (cf : Multiset S5Item) := by
      have h3 : (c3 : Multiset S5Item) + (c2_l : Multiset S5Item) = (cf : Multiset S5Item) := by
        dsimp only [c3, c2_l]; rw [hcf3_take, hcf2_drop, Multiset.coe_add, List.take_append_drop]
      dsimp only [c_sw]; simp only [← Multiset.coe_add]; rw [hc3_split, h3]
    have hc_sw_len : c_sw.length = M' := by have := congrArg Multiset.card hc_sw_ms; simpa [hcfl] using this
    have hc_sw0_mem : c_sw[0]'(by clear * - hM'3 hc_sw_len; omega) = c3_u1[0]'(by clear * - hc3_u1_gt; omega) := by
      dsimp only [c_sw]
      rw [List.getElem_append_left (by rw [List.length_append]; clear * - hc3_u1_gt; omega),
        List.getElem_append_left (by clear * - hc3_u1_gt; omega)]
    have hc_sw0_pr : (c_sw[0]'(by clear * - hM'3 hc_sw_len; omega)).deg = 3 ∧ s5ItemO (c_sw[0]'(by clear * - hM'3 hc_sw_len; omega)) = 0 := by
      rw [hc_sw0_mem]; simpa [c3_u1] using (List.mem_filter.mp (List.getElem_mem (l := c3_u1) (n := 0) (by clear * - hc3_u1_gt; omega))).2
    have hW0_c2 : max Dm_in (2 + Bf + Cf) - 2 ≤ 1 + (b_sw[0]'(by clear * - hM'3 hbswl; omega)).u1 + (c_sw[0]'(by clear * - hM'3 hc_sw_len; omega)).u1 := by
      have h1 := hDm_b4f _ (hbsw_mem _ (List.getElem_mem (n := 0) (by clear * - hM'3 hbswl; omega))) ((hb_deg 0 (by clear * - hM'3; omega)).1 hc1)
      have h2 : Bf ≤ (b_sw[0]'(by clear * - hM'3 hbswl; omega)).u1 + 1 := by
        by_cases hB0 : Bf = 0; rw [hB0]; omega; exact hBf_top (by clear * - hB0; omega)
      have h3 := hCf_lb _ (Multiset.mem_coe.mp (hc_sw_ms ▸ Multiset.mem_coe.mpr (List.getElem_mem _))) hc_sw0_pr.1 hc_sw0_pr.2
      clear * - h1 h2 h3; omega
    have hget_c2 : ∀ k (hk : k < M'),
        (∀ h1 : k < c3_u1.length, c_sw[k]'(by clear * - hk hc_sw_len; omega) = c3_u1[k]'h1) ∧
        (c3_u1.length ≤ k → k < r' → c_sw[k]'(by clear * - hk hc_sw_len; omega) ∈ c3_O) ∧
        (r' ≤ k → c_sw[k]'(by clear * - hk hc_sw_len; omega) ∈ c2_l) := fun k hk => by
      have h33_len : (c3_u1 ++ c3_O).length = r' := by
        rw [List.length_append, hc3_u1_len, hc3_O_len]; dsimp only [r']; clear * - hnO_lt_b1 hnO_split; omega
      refine ⟨fun h1 => by
          dsimp only [c_sw]
          rw [List.getElem_append_left (by rw [List.length_append]; clear * - h1; omega), List.getElem_append_left h1],
        fun h1 h2 => by dsimp only [c_sw]; rw [List.getElem_append_left (by rw [h33_len]; exact h2), List.getElem_append_right h1]; exact List.getElem_mem _,
        fun h1 => by dsimp only [c_sw]; rw [List.getElem_append_right (by rw [h33_len]; exact h1)]; exact List.getElem_mem _⟩
    exact hclose_from_csw c_sw hc_sw_len hc_sw_ms
      (fun k hk => ⟨fun h1 => by
          by_cases hu : k < c3_u1.length
          · rw [(hget_c2 k hk).1 hu]
            have hm := List.mem_filter.mp (List.getElem_mem (l := c3_u1) (n := k) hu)
            exact (by simpa only [decide_eq_true_eq] using hm.2 : _ ∧ _).1
          · exact (by simpa [c3_O] using (List.mem_filter.mp ((hget_c2 k hk).2.1 (by clear * - hu; omega) h1)).2 : _ ∧ _).1,
        fun h1 => by simpa [c2_l] using (List.mem_filter.mp ((hget_c2 k hk).2.2 h1)).2⟩)
      (fun k hk h1 h2 => by
        have hu : k < c3_u1.length := by clear * - h2 hc3_u1_gt; omega
        rw [(hget_c2 k hk).1 hu]
        have hm := List.mem_filter.mp (List.getElem_mem (l := c3_u1) (n := k) hu)
        exact (by simpa only [decide_eq_true_eq] using hm.2 : _ ∧ _).2)
      (fun k hk hk1 => ⟨fun h1 => by
          by_cases hu : k < c3_u1.length
          · left; rw [(hget_c2 k hk).1 hu, hc_sw0_mem]
            have hrel := List.pairwise_iff_getElem.mp hc3_u1_lex 0 k (by clear * - hc3_u1_gt; omega) hu (by clear * - hk1; omega)
            have h0m := List.mem_filter.mp (List.getElem_mem (l := c3_u1) (n := 0) (by clear * - hc3_u1_gt; omega))
            have hkm := List.mem_filter.mp (List.getElem_mem (l := c3_u1) (n := k) hu)
            have hd0 : (c3_u1[0]'(by clear * - hc3_u1_gt; omega)).deg = 3 := (by simpa only [decide_eq_true_eq] using h0m.2 : _ ∧ _).1
            have hdk : (c3_u1[k]'hu).deg = 3 := (by simpa only [decide_eq_true_eq] using hkm.2 : _ ∧ _).1
            dsimp only [s5LexItems] at hrel; clear * - hrel hd0 hdk; omega
          · right
            have hm := List.mem_filter.mp ((hget_c2 k hk).2.1 (by clear * - hu; omega) h1)
            exact ⟨hall_O_dm _ (hcf_sub _ hm.1), by clear * - hu hc3_u1_gt; omega, hb1_ge3⟩,
        fun h1 => by
          have hm := List.mem_filter.mp ((hget_c2 k hk).2.2 h1)
          exact hc2O _ (hcf_sub _ hm.1) (by simpa using hm.2)⟩)
      hW0_c2


/-! ###### Part 5g.4e: `F3-A` Remaining Finishers (`ext_small_tail_drain`, `head_le4`, `ge5`) & Master `s5_originA1_F3A_finish` -/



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


theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro hH1 hH2 hH3 hH4 p q t sr b₁ c₁ bF cF
  dsimp only
  intro hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
    _ _ hone2 hbd2t hcd2t _ _ _ hcase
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
  rcases hcase with ⟨hb3_f, hc4_f, ⟨r2, hr2_in, hr2_eq⟩⟩
  have hB3 : (bf[0]'(by clear * - hbfl hM4; omega)).deg = 3 := by rw [hbH_eq] at hb3_f; simpa [bf, f3aFlatToItem] using hb3_f
  have hC4 : (cf[0]'(by clear * - hcfl hM4; omega)).deg = 4 := by rw [hcH_eq] at hc4_f; simpa [cf, f3aFlatToItem] using hc4_f
  have hBpw := s5Lex_to_deg_pw hbflex
  have hBlast2 : (bf[M - 1]'(by clear * - hbfl hM4; omega)).deg = 2 := by
    have hge2 := (hbf_all _ (List.getElem_mem (l := bf) (n := M - 1) (by clear * - hbfl hM4; omega))).1
    have hle2 : (bf[M - 1]'(by clear * - hbfl hM4; omega)).deg ≤ 2 := by
      rcases List.getElem_of_mem (List.mem_map_of_mem (f := f3aFlatToItem true) hr2_in) with ⟨i, hi, heq⟩
      have hi' : i < bf.length := hi
      have hid : (bf[i]'hi').deg = 2 := by rw [heq]; exact hr2_eq
      by_cases hil : i = M - 1
      · subst hil; exact le_of_eq hid
      · have hle := list_pairwise_ge_getElem hBpw (i := i) (j := M - 1) (by clear * - hi' hil hbfl; omega) (by clear * - hbfl hM4; omega)
        clear * - hle hid; omega
    clear * - hge2 hle2; omega
  have hres : ∃ x y z : Perm (Fin (p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    refine s5_F3A_flip_sol bf cf hBp.1 hCp.1 ?_
    let Bf := cf.map s5ItemFlip; let Cf := bf.map s5ItemFlip
    have hBfl : Bf.length = M := by simp [Bf, hcfl]
    have hCfl : Cf.length = M := by simp [Cf, hbfl]
    have hBfag := s5_items_flip_agg cf hCp.1; have hCfag := s5_items_flip_agg bf hBp.1
    have hBflex : List.Pairwise s5LexItems Bf := s5_flip_lex_pw cf hcflex hCp.1
    have hCflex : List.Pairwise s5LexItems Cf := s5_flip_lex_pw bf hbflex hBp.1
    have hBfall : ∀ it ∈ Bf, it.valid true := fun it hit => by
      rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact s5ItemFlip_valid a false (hcf_all a ha) (hCp.1 a ha)
    have hCfall : ∀ it ∈ Cf, it.valid false := fun it hit => by
      rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact s5ItemFlip_valid a true (hbf_all a ha) (hBp.1 a ha)
    have hBf0 : (Bf[0]'(by clear * - hM4 hBfl; omega)).deg = 4 := by
      simp only [Bf, List.getElem_map]; rw [(s5ItemFlip_props _ (hCp.1 _ (List.getElem_mem _))).1]; exact hC4
    have hCf0 : (Cf[0]'(by clear * - hM4 hCfl; omega)).deg = 3 := by
      simp only [Cf, List.getElem_map]; rw [(s5ItemFlip_props _ (hBp.1 _ (List.getElem_mem _))).1]; exact hB3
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
    have hBfO0 : ∀ it ∈ Bf, s5ItemO it = 0 := fun it hit => by
      dsimp only [s5ItemO]; have hf : it.ops.filter (fun op => decide (2 ≤ s5OpDF op)) = [] := by
        rw [List.filter_eq_nil_iff]; intro op hop; simp [hBfop1 it hit op hop]
      simp [hf]
    have hCfO0 : ∀ it ∈ Cf, s5ItemO it = 0 := fun it hit => by
      dsimp only [s5ItemO]; have hf : it.ops.filter (fun op => decide (2 ≤ s5OpDF op)) = [] := by
        rw [List.filter_eq_nil_iff]; intro op hop; simp [hCfop1 it hit op hop]
      simp [hf]
    have hBfu1 : ∀ it ∈ Bf, it.u1 = it.dF := fun it hit => s5_item_op1_u1_eq_dF it (hBfop1 it hit)
    exact s5_F3A_b4_c3_finish hM4 hp2 hpq hq3 hqt hc1 hb1 le_rfl Bf Cf hBfl hCfl
      hBflex hCflex hBfall hCfall hBf0 hCf0 hov'
      (by have hf : Bf.filter (fun z => decide (z.deg = 4 ∧ 0 < s5ItemO z)) = [] := by
            rw [List.filter_eq_nil_iff]; intro z hz; simp [hBfO0 z hz]
          rw [hf]; simp)
      (fun it hit _ => Or.inl (hBfop1 it hit)) (fun it hit _ => hBfop1 it hit)
      (fun it hit _ => Or.inl (hBfop1 it hit))
      (fun it hit op hop => by have := hCfop1 it hit op hop; omega)
      (fun z hz _ => by rw [hCfO0 z hz]; omega)
      ⟨Bf[0]'(by clear * - hM4 hBfl; omega), List.getElem_mem _, hBf0,
        Or.inr (fun u hu hu4 => ⟨hBfO0 u hu, by
          rw [hBfu1 u hu, hBfu1 _ (List.getElem_mem _)]
          rcases List.getElem_of_mem hu with ⟨k, hk, rfl⟩
          cases k with | zero => exact le_rfl | succ m =>
            have hlex := List.pairwise_iff_getElem.mp hBflex 0 (m + 1) (by clear * - hM4 hBfl; omega) hk (by omega)
            dsimp only [s5LexItems] at hlex; clear * - hlex hBf0 hu4; omega⟩),
        fun z hz h2 hne => by
          rw [hBfu1 z hz, hBfu1 _ (List.getElem_mem _)]
          rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
          have hpa := s5ItemFlip_props a (hCp.1 a ha)
          have hne_a : a.ops ≠ [] := fun hnil => hne (by simp [s5ItemFlip, hnil, s5OpsFlip])
          have hle := hcf_d2t a ha (by rw [← hpa.1]; exact h2) hne_a (by rw [hC4, hBlast2])
          rw [hpa.2.1]; simp only [Bf, List.getElem_map]
          rw [(s5ItemFlip_props _ (hCp.1 _ (List.getElem_mem _))).2.1]; exact hle⟩
      (fun _ _ _ => Nat.zero_le _) (fun it hit _ hOp => by have := hBfO0 it hit; clear * - this hOp; omega)
      (Or.inl (by have hf : Cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z)) = [] := by
                    rw [List.filter_eq_nil_iff]; intro z hz; simp [hCfO0 z hz]
                  rw [hf]; simp))
      hS1' hS2' (by rw [hBfag.2.2.2.1, hCfag.2.2.2.1]; clear * - hsumf'; omega) hsrb' hsrc'
      (by rw [hBfag.2.2.2.2.2]; exact hub_c') (by rw [hCfag.2.2.2.2.2]; exact hub_b')
      (by rw [hBfag.2.2.2.2.1, hCfag.2.2.2.2.1]; omega)
  rw [hbfds, hcfds, hbfwms, hbfbext0, add_zero, hcfbext, hcfcms, hbfcext, hcfcext0, add_zero] at hres
  exact hres


end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
