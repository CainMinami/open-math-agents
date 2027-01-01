import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1
-- Credit: @pokemonlover1234

/-!
# F3-A H4.R1.H4 (Family III) 3-Way Oriented Flat Split

Orients Family III (`3 <= bL, 3 <= cL`) via `s5_fam3_cap_dichotomy`, `s5_fam3_cap_dichotomy_c`,
and `s5_fam3_AB_sums`, partitioning into three oriented flat subgoals:
1. `H1`: `fam3_33` / `fam3_33_43_bgt6` / `fam3_33_43_cgt6` (pure `Dm <= 2`).
2. `H2`: `fam3_46` / `fam3_53`.
3. `H3`: `fam3_O1` Modes 0-4.
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1

open Equiv Equiv.Perm
open Multiset (replicate)
open Finset (univ)
open OMA.S_aist_zieve_conjecture_three_branch_points


/-- F3-A Family III branch 1: fam3_33 / fam3_33_43_bgt6 / fam3_33_43_cgt6 (pure Dm <= 2). -/
def H1 : Prop :=
 ∀ (p q t sr b₁ c₁ : ℕ) (bF cF : List (ℕ × List ℕ)),
 let M := bF.length; let T := List (ℕ × List ℕ)
 let ds (L : T) := (L.map (fun r => (r.2.map (· - 1)).sum)).sum; let df (L : T) := (L.map (·.2.length)).sum
 let ok3 (L : T) := List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L ∧
  (∀ r ∈ L, 3 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x)
 let ms (L : T) := ((L.map (fun r => r.1 + r.2.sum) : Multiset ℕ), (L.map (fun r => (r.2 : Multiset ℕ))).sum)
 let bs := (bF.map (·.1)).sum; let bH := bF.headD (0, []); let cH := cF.headD (0, [])
 let bL := bF.getLastD (0, []); let cL := cF.getLastD (0, [])
 let dc := (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1
 4 ≤ M → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 4 ≤ b₁ → 4 ≤ c₁ → cF.length = M → ok3 bF → ok3 cF → 5 ≤ bH.1 →
 (∀ r ∈ bF, r.2 ≠ [] → bH.1 ≤ r.1 + cL.1) → (∀ r ∈ cF, r.2 ≠ [] → cH.1 ≤ r.1 + bL.1) →
 bs = 2 * M + 1 + sr + c₁ → bs + b₁ = (cF.map (·.1)).sum + c₁ → p + q + t = 2 * M + 1 + df bF + df cF + b₁ + c₁ →
 3 + sr + df bF ≤ M + b₁ → 3 + sr + df cF ≤ M + c₁ → dc < sr →
 ((bH.1 ≤ 6 ∧ cH.1 ≤ 6 ∧ b₁ ≤ c₁) ∨
  (cH.1 ≤ 6 ∧ bF.countP (·.1 == 3) + cF.countP (fun z => decide (4 ≤ z.1)) ≤ M ∧
    (bF.map (·.1 - 6)).sum ≤ cF.countP (fun z => z.1 == 5 || z.1 == 6)) ∨
  (bH.1 ≤ 6 ∧ bF.countP (·.1 == 3) + cF.countP (fun z => decide (4 ≤ z.1)) ≤ M ∧
    (cF.map (·.1 - 6)).sum < sr - dc)) →
 ∃ x y z : Perm (Fin (p + q + t + sr + ds bF + ds cF)),
  fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds bF + ds cF) 1 ∧
  fullCycleType y = (ms bF).1 + (ms cF).2 + replicate b₁ 1 ∧
  fullCycleType z = (ms cF).1 + (ms bF).2 + replicate c₁ 1 ∧ x * y * z = 1 ∧ Transitive x y z

/-- F3-A Family III branch 2: fam3_46 or fam3_53 (oriented). -/
def H2 : Prop :=
 ∀ (p q t sr b₁ c₁ : ℕ) (bF cF : List (ℕ × List ℕ)),
 let M := bF.length; let T := List (ℕ × List ℕ)
 let ds (L : T) := (L.map (fun r => (r.2.map (· - 1)).sum)).sum; let df (L : T) := (L.map (·.2.length)).sum
 let ok3 (L : T) := List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L ∧
  (∀ r ∈ L, 3 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x)
 let ms (L : T) := ((L.map (fun r => r.1 + r.2.sum) : Multiset ℕ), (L.map (fun r => (r.2 : Multiset ℕ))).sum)
 let bs := (bF.map (·.1)).sum; let bH := bF.headD (0, []); let cH := cF.headD (0, [])
 let bL := bF.getLastD (0, []); let cL := cF.getLastD (0, [])
 let dc := (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1
 4 ≤ M → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 4 ≤ b₁ → 4 ≤ c₁ → cF.length = M → ok3 bF → ok3 cF → 5 ≤ bH.1 →
 (∀ r ∈ bF, r.2 ≠ [] → bH.1 ≤ r.1 + cL.1) → (∀ r ∈ cF, r.2 ≠ [] → cH.1 ≤ r.1 + bL.1) →
 bs = 2 * M + 1 + sr + c₁ → bs + b₁ = (cF.map (·.1)).sum + c₁ → p + q + t = 2 * M + 1 + df bF + df cF + b₁ + c₁ →
 3 + sr + df bF ≤ M + b₁ → 3 + sr + df cF ≤ M + c₁ → dc < sr →
 (((bL.1 = 4 ∧ cL.1 = 3 ∨ bL.1 = 6 ∧ cL.1 = 4) ∧ bH.1 ≤ bL.1 + cL.1 ∧ cH.1 ≤ bL.1 + cL.1) ∨
  (5 ≤ bL.1 ∧ cL.1 = 3 ∧ cH.1 ≤ 8 ∧ 13 ≤ b₁ + c₁ ∧ sr - dc + 3 + df cF ≤ 2 * cF.countP (·.1 == 3))) →
 ∃ x y z : Perm (Fin (p + q + t + sr + ds bF + ds cF)),
  fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds bF + ds cF) 1 ∧
  fullCycleType y = (ms bF).1 + (ms cF).2 + replicate b₁ 1 ∧
  fullCycleType z = (ms cF).1 + (ms bF).2 + replicate c₁ 1 ∧ x * y * z = 1 ∧ Transitive x y z

/-- F3-A Family III branch 3: fam3_O1 Modes 0-4 (oriented). -/
def H3 : Prop :=
 ∀ (p q t sr b₁ c₁ : ℕ) (bF cF : List (ℕ × List ℕ)),
 let M := bF.length; let T := List (ℕ × List ℕ)
 let ds (L : T) := (L.map (fun r => (r.2.map (· - 1)).sum)).sum; let df (L : T) := (L.map (·.2.length)).sum
 let ok3 (L : T) := List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L ∧
  (∀ r ∈ L, 3 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x)
 let ms (L : T) := ((L.map (fun r => r.1 + r.2.sum) : Multiset ℕ), (L.map (fun r => (r.2 : Multiset ℕ))).sum)
 let bs := (bF.map (·.1)).sum; let bH := bF.headD (0, []); let cH := cF.headD (0, [])
 let bL := bF.getLastD (0, []); let cL := cF.getLastD (0, [])
 let dc := (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1
 4 ≤ M → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 4 ≤ b₁ → 4 ≤ c₁ → cF.length = M → ok3 bF → ok3 cF → 5 ≤ bH.1 →
 (∀ r ∈ bF, r.2 ≠ [] → bH.1 ≤ r.1 + cL.1) → (∀ r ∈ cF, r.2 ≠ [] → cH.1 ≤ r.1 + bL.1) →
 bs = 2 * M + 1 + sr + c₁ → bs + b₁ = (cF.map (·.1)).sum + c₁ → p + q + t = 2 * M + 1 + df bF + df cF + b₁ + c₁ →
 3 + sr + df bF ≤ M + b₁ → 3 + sr + df cF ≤ M + c₁ → dc < sr →
 (bH.1 ≤ bL.1 + cL.1 ∧ bL.1 + cL.1 < cH.1 ∧
  ((bL.1 < cL.1 ∧ sr - dc ≤ (cF.map (·.1 - bH.1)).sum) ∨
   (cL.1 < bL.1 ∧ sr - dc ≤ (cF.map (·.1 - bH.1)).sum) ∨
   (4 ≤ bL.1 ∧ bL.1 = cL.1) ∨
   (bL.1 = 3 ∧ cL.1 = 3 ∧ 2 * (sr - dc) ≤ (cF.map (·.1 - 7)).sum) ∨
   (bL.1 = 3 ∧ cL.1 = 3 ∧ sr - dc ≤ (cF.map (·.1 - 6)).sum ∧
    sr - dc + 1 + cF.countP (fun z => decide (4 ≤ z.1)) ≤ bF.countP (fun z => decide (4 ≤ z.1))))) →
 ∃ x y z : Perm (Fin (p + q + t + sr + ds bF + ds cF)),
  fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds bF + ds cF) 1 ∧
  fullCycleType y = (ms bF).1 + (ms cF).2 + replicate b₁ 1 ∧
  fullCycleType z = (ms cF).1 + (ms bF).2 + replicate c₁ 1 ∧ x * y * z = 1 ∧ Transitive x y z

section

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


private lemma s5g_lt_pred {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : M - 1 < n := by omega

private abbrev S5Item.u1 (it : S5Item) : ℕ := s5ItemU1 it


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


private lemma s5Lex_to_deg_pw {L : List S5Item} (h : List.Pairwise s5LexItems L) :
    List.Pairwise (fun a b => a.deg ≥ b.deg) L :=
  h.imp (fun hab => by dsimp only [s5LexItems] at hab; omega)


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


private lemma s5_fam3_sorted_imp3 {M : ℕ} (L1 L2 : List S5Item)
    (hL1 : L1.length = M) (hL2 : L2.length = M)
    (hp1 : List.Pairwise (fun a x => a.deg ≥ x.deg) L1)
    (hp2 : List.Pairwise (fun a x => a.deg ≥ x.deg) L2)
    (h13 : ∀ it ∈ L1, 3 ≤ it.deg)
    (hle_cnt : (L1.filter (fun z => decide (4 ≤ z.deg))).length ≤
      (L2.filter (fun z => decide (4 ≤ z.deg))).length)
    (i : Fin M) (hi2 : (L2[i.val]'(by clear * - i hL2; omega)).deg = 3) :
    (L1[i.val]'(by clear * - i hL1; omega)).deg = 3 := by
  by_contra hne
  have hi1 : 4 ≤ (L1[i.val]'(by clear * - i hL1; omega)).deg := by
    have := h13 _ (List.getElem_mem (l := L1) (n := i.val) (by clear * - i hL1; omega)); omega
  have h1 : i.val + 1 ≤ (L1.filter (fun z => decide (4 ≤ z.deg))).length := by
    have htake : (L1.take (i.val + 1)).Sublist (L1.filter (fun z => decide (4 ≤ z.deg))) := by
      have : L1.take (i.val + 1) = (L1.take (i.val + 1)).filter (fun z => decide (4 ≤ z.deg)) := by
        symm; rw [List.filter_eq_self]; intro x hx
        rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
        simp only [List.length_take] at hj; simp only [List.getElem_take, decide_eq_true_eq]
        have hge := s5h_getElem_deg_le_of_le hp1 (i := j) (j := i.val) (by omega) (by omega) (by clear * - i hL1; omega)
        clear * - hge hi1; omega
      rw [this]; exact List.Sublist.filter _ (List.take_sublist _ _)
    have := htake.length_le; simp [List.length_take, Nat.min_eq_left (by clear * - i hL1; omega : i.val + 1 ≤ L1.length)] at this; exact this
  have h2 : (L2.filter (fun z => decide (4 ≤ z.deg))).length ≤ i.val := by
    have hsub : (L2.filter (fun z => decide (4 ≤ z.deg))).Sublist (L2.take i.val) := by
      have hsp := List.take_append_drop i.val L2
      have hnil : (L2.drop i.val).filter (fun z => decide (4 ≤ z.deg)) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx
        rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
        simp only [List.getElem_drop, decide_eq_true_eq]
        have hle := s5h_getElem_deg_le_of_le hp2 (i := i.val) (j := i.val + j) (by omega) (by clear * - i hL2; omega) (by simp at hj; omega)
        clear * - hle hi2; omega
      conv_lhs => rw [← hsp, List.filter_append, hnil, List.append_nil]
      exact List.filter_sublist
    have := hsub.length_le; simp [List.length_take, Nat.min_eq_left (by clear * - i hL2; omega : i.val ≤ L2.length)] at this; exact this
  clear * - h1 h2 hle_cnt; omega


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


private lemma s5_fam3_cap_dichotomy {M sr b₁ c₁ xb yc K : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hxb3 : 3 ≤ xb) (hyc3 : 3 ≤ yc) (hyx : yc ≤ xb)
    (hb_ge : ∀ it ∈ b, xb ≤ it.deg) (hc_rng : ∀ it ∈ c, yc ≤ it.deg ∧ it.deg ≤ xb + yc)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁) (hub_cK : 3 + sr + K ≤ M + c₁)
    (hover : s5DcapAll b c < sr)
    (hex_lt : (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - (xb + yc))) < sr - s5DcapAll b c) :
    (xb = 3 ∧ yc = 3) ∨
    (xb = 4 ∧ yc = 3 ∧ 6 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg ∧
      (sr - s5DcapAll b c) + 3 + K ≤ (c.filter (fun z => decide (z.deg = 3))).length ∧
      2 ≤ (b.filter (fun z => decide (z.deg = 4))).length ∧
      c₁ + 1 ≤ M) ∨
    (xb = 5 ∧ yc = 3 ∧ ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 8 ∧
      (sr - s5DcapAll b c) + 3 + K ≤ 2 * (c.filter (fun z => decide (z.deg = 3))).length ∧
      s5ItemsDF b + 4 ≤ (b.filter (fun z => decide (z.deg = 5))).length ∧
      13 ≤ b₁ + c₁ ∧
      ∃ i2 : Fin M, (b[i2.val]'(by clear * - i2 hbl; omega)).deg = 5 ∧ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg = 8) ∨
    (xb = 6 ∧ yc = 4 ∧ ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 10 ∧
      (sr - s5DcapAll b c) + 3 + K ≤ (c.filter (fun z => decide (z.deg = 4))).length ∧
      2 ≤ (b.filter (fun z => decide (z.deg = 6))).length ∧
      c₁ + 1 ≤ M + (c.filter (fun z => decide (z.deg = 4))).length) := by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := hb_ge it hit; clear * - this hxb3; omega
  have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => by have := (hc_rng it hit).1; clear * - this hyc3; omega
  rcases s5_fam3_AB_sums b c hM4 hbl hcl hb2 hc2
      (by have := hb_ge _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega)); clear * - this hxb3; omega)
      (by have := (hc_rng _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))).1; clear * - this hyc3; omega)
      hs1 hs2 with ⟨hAsum, hBsum, hSsum, _⟩
  let bcap : Fin M → ℕ := fun i => min (b[i.val]'(by clear * - i hbl; omega)).deg (xb + yc)
  have hcap_split : ∀ i : Fin M,
      ((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
        2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1 =
      (((bcap i : ℤ) - 2) - 2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) +
        (((b[i.val]'(by clear * - i hbl; omega)).deg - (xb + yc) : ℕ) : ℤ) := fun i => by
    have hci := (hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))).2
    dsimp only [bcap]; clear * - hci; omega
  have hAcap_ge : ((sr - s5DcapAll b c : ℕ) : ℤ) + 3 + (K : ℤ) ≤
      ∑ i : Fin M, (((bcap i : ℤ) - 2) -
        2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) := by
    have hsp := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hcap_split i)
    rw [hAsum, Finset.sum_add_distrib] at hsp
    have hex_z : (∑ i : Fin M, (((b[i.val]'(by clear * - i hbl; omega)).deg - (xb + yc) : ℕ) : ℤ)) =
        ((∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - (xb + yc)) : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hex_z] at hsp; clear * - hsp hub_cK hover hex_lt; omega
  have hBcap_ge : (4 : ℤ) + (s5ItemsDF b : ℤ) ≤
      ∑ i : Fin M, ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
        2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) := by
    have hEq : ∑ i : Fin M, ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
        2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) =
        ∑ i : Fin M, ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
        2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) := by
      apply Finset.sum_congr rfl; intro i _
      have hci := (hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))).2
      dsimp only [bcap]; clear * - hci; omega
    rw [hEq, hBsum]; clear * - hub_b hover; omega
  rcases s5_fam3_exists_pos_int _ (lt_of_lt_of_le (by clear * -; omega) hAcap_ge) with ⟨i1, hi1⟩
  have hBpos : (0 : ℤ) < ∑ i : Fin M, ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
      2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) := by
    clear * - hBcap_ge; omega
  rcases s5_fam3_exists_pos_int _ hBpos with ⟨i2, hi2⟩
  have hbx1 : xb ≤ bcap i1 ∧ bcap i1 ≤ xb + yc := by
    have := hb_ge _ (List.getElem_mem (l := b) (n := i1.val) (by clear * - i1 hbl; omega)); dsimp only [bcap]; omega
  have hbx2 : xb ≤ bcap i2 ∧ bcap i2 ≤ xb + yc := by
    have := hb_ge _ (List.getElem_mem (l := b) (n := i2.val) (by clear * - i2 hbl; omega)); dsimp only [bcap]; omega
  have hcy1 := hc_rng _ (List.getElem_mem (l := c) (n := i1.val) (by clear * - i1 hcl; omega))
  have hcy2 := hc_rng _ (List.getElem_mem (l := c) (n := i2.val) (by clear * - i2 hcl; omega))
  have hmono : (bcap i2 ≤ bcap i1 ∧ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg ≤ ((c)[i1.val]'(by clear * - i1 hcl; omega)).deg) ∨
      (bcap i1 ≤ bcap i2 ∧ ((c)[i1.val]'(by clear * - i1 hcl; omega)).deg ≤ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg) := by
    by_cases hle : i1.val ≤ i2.val
    · left; refine ⟨?_, s5h_getElem_deg_le_of_le hcpw hle (by clear * - i1 hcl; omega) (by clear * - i2 hcl; omega)⟩
      have := s5h_getElem_deg_le_of_le hbpw hle (by clear * - i1 hbl; omega) (by clear * - i2 hbl; omega)
      dsimp only [bcap]; omega
    · right; refine ⟨?_, s5h_getElem_deg_le_of_le hcpw (i := i2.val) (j := i1.val) (by clear * - hle; omega) (by clear * - i2 hcl; omega) (by clear * - i1 hcl; omega)⟩
      have := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i1.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i1 hbl; omega)
      dsimp only [bcap]; omega
  have hi1_lin : ((c)[i1.val]'(by clear * - i1 hcl; omega)).deg < bcap i1 ∧
      2 * ((c)[i1.val]'(by clear * - i1 hcl; omega)).deg ≤ bcap i1 + 2 := by
    clear * - hxb3 hyc3 hbx1 hcy1 hi1; omega
  have hi2_lin : bcap i2 < ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg ∧
      2 * bcap i2 ≤ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg + 2 := by
    clear * - hxb3 hyc3 hbx2 hcy2 hi2; omega
  have hcases : (xb = 3 ∧ yc = 3) ∨
      (xb = 4 ∧ yc = 3 ∧ bcap i2 = 4 ∧ 6 ≤ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg) ∨
      (xb = 5 ∧ yc = 3 ∧ bcap i2 = 5 ∧ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg = 8) ∨
      (xb = 6 ∧ yc = 4 ∧ bcap i2 = 6 ∧ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg = 10) := by
    rcases hmono with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ <;> (clear * - hxb3 hyc3 hyx hbx1 hbx2 hcy1 hcy2 hi1_lin hi2_lin hm1 hm2; omega)
  have hc0_ge : ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg :=
    s5h_getElem_deg_le_zero hcpw (i := i2.val) (by clear * - i2 hcl; omega) (by clear * - hM4 hcl; omega)
  rcases hcases with h33 | ⟨hxb4, hyc3', hbi2, hci2⟩ | ⟨hxb5, hyc3', hbi2, hci2⟩ | ⟨hxb6, hyc4, hbi2, hci2⟩
  · exact Or.inl h33
  · right; left
    refine ⟨hxb4, hyc3', by clear * - hci2 hc0_ge; omega, ?_, ?_, ?_⟩
    · have hptA : ∀ i : Fin M,
          (((bcap i : ℤ) - 2) - 2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
          (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℤ) else 0) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        by_cases hle : i.val ≤ i2.val
        · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
          dsimp only [bcap] at *; clear * - hxb4 hyc3' hbi hci hge hci2; split_ifs <;> omega
        · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
          dsimp only [bcap] at *; clear * - hxb4 hyc3' hbi hci hleb hbi2; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptA i)
      have hcnt : (∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℤ) else 0) =
          ((c.filter (fun z => decide (z.deg = 3))).length : ℤ) := by
        rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 3)]; push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
      rw [hcnt] at hs; clear * - hAcap_ge hs; omega
    · have hptB : ∀ i : Fin M,
          ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
            2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
          (if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 then (2 : ℤ) else 0) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        dsimp only [bcap]; clear * - hxb4 hyc3' hbi hci; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptB i)
      have hcnt : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 then (2 : ℤ) else 0) =
          2 * ((b.filter (fun z => decide (z.deg = 4))).length : ℤ) := by
        rw [s5_fam3_filter_len_eq_sum b hbl (fun z => z.deg = 4)]; push_cast; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> omega
      rw [hcnt] at hs; clear * - hBcap_ge hs; omega
    · have hptS : ∀ i : Fin M,
          ((b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg) ≤
          ((b[i.val]'(by clear * - i hbl; omega)).deg - (xb + yc)) + 1 := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        by_cases hle : i.val ≤ i2.val
        · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
          clear * - hxb4 hyc3' hbi hci hge hci2; omega
        · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
          dsimp only [bcap] at hbi2; clear * - hxb4 hyc3' hbi hci hleb hbi2; omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptS i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
      clear * - hs hSsum hex_lt hover; omega
  · right; right; left
    have h58_cnt : 4 ≤ (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 8 then (1 : ℕ) else 0) := by
      have hptB : ∀ i : Fin M,
          ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
            2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
          (if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 8 then (1 : ℤ) else 0) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        dsimp only [bcap]; clear * - hxb5 hyc3' hbi hci; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptB i)
      have hcast : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 8 then (1 : ℤ) else 0) =
          ((∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 8 then (1 : ℕ) else 0 : ℕ) : ℤ) := by
        push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
      rw [hcast] at hs; clear * - hBcap_ge hs; omega
    have h13 : 13 ≤ b₁ + c₁ := by
      have hdc := s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl
        (by have := hb_ge _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega)); clear * - this hxb5; omega)
        (by have := (hc_rng _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))).1; clear * - this hyc3'; omega)
      have hzip : (∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2)
          (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) = s5DcapAll b c + 1 := by
        rw [hdc, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
      have hpt : ∀ i : Fin M, (1 + if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 8 then 2 else 0) ≤
          min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        clear * - hxb5 hyc3' hbi hci; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hzip] at hs
      have h2 : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 8 then 2 else 0) =
          2 * ∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 8 then (1 : ℕ) else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> omega
      rw [h2] at hs; clear * - hs h58_cnt hover hub_b hub_cK; omega
    refine ⟨hxb5, hyc3', by have := (hc_rng _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))).2; clear * - hxb5 hyc3' hci2 hc0_ge this; omega, ?_, ?_, h13, i2, ?_, hci2⟩
    · have hptA : ∀ i : Fin M,
          (((bcap i : ℤ) - 2) - 2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
          (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (2 : ℤ) else 0) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        by_cases hle : i.val ≤ i2.val
        · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
          dsimp only [bcap] at *; clear * - hxb5 hyc3' hbi hci hge hci2; split_ifs <;> omega
        · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
          dsimp only [bcap] at *; clear * - hxb5 hyc3' hbi hci hleb hbi2; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptA i)
      have hcnt : (∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (2 : ℤ) else 0) =
          2 * ((c.filter (fun z => decide (z.deg = 3))).length : ℤ) := by
        rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 3)]; push_cast; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> omega
      rw [hcnt] at hs; clear * - hAcap_ge hs; omega
    · have hptB : ∀ i : Fin M,
          ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
            2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
          (if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 then (1 : ℤ) else 0) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        dsimp only [bcap]; clear * - hxb5 hyc3' hbi hci; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptB i)
      have hcnt : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 then (1 : ℤ) else 0) =
          ((b.filter (fun z => decide (z.deg = 5))).length : ℤ) := by
        rw [s5_fam3_filter_len_eq_sum b hbl (fun z => z.deg = 5)]; push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
      rw [hcnt] at hs; clear * - hBcap_ge hs; omega
    · dsimp only [bcap] at hbi2; clear * - hbi2 hxb5 hyc3'; omega
  · right; right; right
    refine ⟨hxb6, hyc4, by have := (hc_rng _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))).2; clear * - hxb6 hyc4 hci2 hc0_ge this; omega, ?_, ?_, ?_⟩
    · have hptA : ∀ i : Fin M,
          (((bcap i : ℤ) - 2) - 2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
          (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 4 then (1 : ℤ) else 0) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        by_cases hle : i.val ≤ i2.val
        · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
          dsimp only [bcap] at *; clear * - hxb6 hyc4 hbi hci hge hci2; split_ifs <;> omega
        · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
          dsimp only [bcap] at *; clear * - hxb6 hyc4 hbi hci hleb hbi2; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptA i)
      have hcnt : (∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 4 then (1 : ℤ) else 0) =
          ((c.filter (fun z => decide (z.deg = 4))).length : ℤ) := by
        rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 4)]; push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
      rw [hcnt] at hs; clear * - hAcap_ge hs; omega
    · have hptB : ∀ i : Fin M,
          ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
            2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
          (if (b[i.val]'(by clear * - i hbl; omega)).deg = 6 then (1 : ℤ) else 0) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        dsimp only [bcap]; clear * - hxb6 hyc4 hbi hci; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptB i)
      have hcnt : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 6 then (1 : ℤ) else 0) =
          ((b.filter (fun z => decide (z.deg = 6))).length : ℤ) := by
        rw [s5_fam3_filter_len_eq_sum b hbl (fun z => z.deg = 6)]; push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
      rw [hcnt] at hs; clear * - hBcap_ge hs; omega
    · have hptS : ∀ i : Fin M,
          ((b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg) ≤
          ((b[i.val]'(by clear * - i hbl; omega)).deg - (xb + yc)) + 1 +
            (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 4 then 1 else 0) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        by_cases hle : i.val ≤ i2.val
        · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
          clear * - hxb6 hyc4 hbi hci hge hci2; split_ifs <;> omega
        · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
          dsimp only [bcap] at hbi2; clear * - hxb6 hyc4 hbi hci hleb hbi2; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptS i)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, ← s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 4)] at hs
      clear * - hs hSsum hex_lt hover; omega


private lemma s5_fam3_cap_dichotomy_c {M sr b₁ c₁ xb yc : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hxb3 : 3 ≤ xb) (hyc3 : 3 ≤ yc) (hyx : yc ≤ xb)
    (hb_rng : ∀ it ∈ b, xb ≤ it.deg ∧ it.deg ≤ xb + yc) (hc_ge : ∀ it ∈ c, yc ≤ it.deg)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁) (hub_c_u1 : 3 + sr + s5ItemsU1 c ≤ M + c₁)
    (hover : s5DcapAll b c < sr)
    (hex_le : (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (xb + yc))) ≤ sr - s5DcapAll b c) :
    (xb = 3 ∧ yc = 3) ∨
    (yc < xb ∧ (sr - s5DcapAll b c) + c₁ ≤ M + (c.filter (fun z => decide (z.deg = yc))).length * (xb - yc - 1)) := by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := (hb_rng it hit).1; clear * - this hxb3; omega
  have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => by have := hc_ge it hit; clear * - this hyc3; omega
  rcases s5_fam3_AB_sums b c hM4 hbl hcl hb2 hc2
      (by have := (hb_rng _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega))).1; clear * - this hxb3; omega)
      (by have := hc_ge _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega)); clear * - this hyc3; omega)
      hs1 hs2 with ⟨hAsum, hBsum, hSsum, _⟩
  let ccap : Fin M → ℕ := fun i => min ((c)[i.val]'(by clear * - i hcl; omega)).deg (xb + yc)
  have hAcap_ge : (4 : ℤ) ≤ ∑ i : Fin M, (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
      2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2) ((ccap i : ℤ) - 2) + 1) := by
    have hEq : ∑ i : Fin M, (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
        2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2) ((ccap i : ℤ) - 2) + 1) =
        ∑ i : Fin M, (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
        2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) := by
      apply Finset.sum_congr rfl; intro i _
      have hbi := (hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))).2
      dsimp only [ccap]; omega
    rw [hEq, hAsum]; omega
  have hBcap_ge : (3 : ℤ) ≤ ∑ i : Fin M, (((ccap i : ℤ) - 2) -
      2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2) ((ccap i : ℤ) - 2) + 1) := by
    have hsp : ∀ i : Fin M,
        ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
          2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                  ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) =
        (((ccap i : ℤ) - 2) - 2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2) ((ccap i : ℤ) - 2) + 1) +
          ((((c)[i.val]'(by clear * - i hcl; omega)).deg - (xb + yc) : ℕ) : ℤ) := fun i => by
      have hbi := (hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))).2
      dsimp only [ccap]; omega
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hsp i)
    rw [hBsum, Finset.sum_add_distrib] at hsum
    have hex_z : (∑ i : Fin M, ((((c)[i.val]'(by clear * - i hcl; omega)).deg - (xb + yc) : ℕ) : ℤ)) =
        ((∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (xb + yc)) : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hex_z] at hsum; clear * - hsum hub_b hover hex_le; omega
  rcases s5_fam3_exists_pos_int _ (lt_of_lt_of_le (by clear * -; omega) hAcap_ge) with ⟨i1, hi1⟩
  rcases s5_fam3_exists_pos_int _ (lt_of_lt_of_le (by clear * -; omega) hBcap_ge) with ⟨i2, hi2⟩
  have hbx1 := hb_rng _ (List.getElem_mem (l := b) (n := i1.val) (by clear * - i1 hbl; omega))
  have hbx2 := hb_rng _ (List.getElem_mem (l := b) (n := i2.val) (by clear * - i2 hbl; omega))
  have hcy1 : yc ≤ ccap i1 ∧ ccap i1 ≤ xb + yc := by
    have := hc_ge _ (List.getElem_mem (l := c) (n := i1.val) (by clear * - i1 hcl; omega)); dsimp only [ccap]; omega
  have hcy2 : yc ≤ ccap i2 ∧ ccap i2 ≤ xb + yc := by
    have := hc_ge _ (List.getElem_mem (l := c) (n := i2.val) (by clear * - i2 hcl; omega)); dsimp only [ccap]; omega
  have hmono : ((b[i2.val]'(by clear * - i2 hbl; omega)).deg ≤ (b[i1.val]'(by clear * - i1 hbl; omega)).deg ∧ ccap i2 ≤ ccap i1) ∨
      ((b[i1.val]'(by clear * - i1 hbl; omega)).deg ≤ (b[i2.val]'(by clear * - i2 hbl; omega)).deg ∧ ccap i1 ≤ ccap i2) := by
    by_cases hle : i1.val ≤ i2.val
    · left; refine ⟨s5h_getElem_deg_le_of_le hbpw hle (by clear * - i1 hbl; omega) (by clear * - i2 hbl; omega), ?_⟩
      have := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i1 hcl; omega) (by clear * - i2 hcl; omega)
      dsimp only [ccap]; omega
    · right; refine ⟨s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i1.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i1 hbl; omega), ?_⟩
      have := s5h_getElem_deg_le_of_le hcpw (i := i2.val) (j := i1.val) (by clear * - hle; omega) (by clear * - i2 hcl; omega) (by clear * - i1 hcl; omega)
      dsimp only [ccap]; omega
  have hi1_lin : ccap i1 < (b[i1.val]'(by clear * - i1 hbl; omega)).deg ∧
      2 * ccap i1 ≤ (b[i1.val]'(by clear * - i1 hbl; omega)).deg + 2 := by
    clear * - hxb3 hyc3 hbx1 hcy1 hi1; omega
  have hi2_lin : (b[i2.val]'(by clear * - i2 hbl; omega)).deg < ccap i2 ∧
      2 * (b[i2.val]'(by clear * - i2 hbl; omega)).deg ≤ ccap i2 + 2 := by
    clear * - hxb3 hyc3 hbx2 hcy2 hi2; omega
  have hcases : (xb = 3 ∧ yc = 3) ∨
      (yc < xb ∧ (b[i2.val]'(by clear * - i2 hbl; omega)).deg = xb ∧
        ((xb = 4 ∧ yc = 3 ∧ 6 ≤ ccap i2) ∨ (xb = 5 ∧ yc = 3 ∧ ccap i2 = 8) ∨ (xb = 6 ∧ yc = 4 ∧ ccap i2 = 10))) := by
    rcases hmono with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ <;> (clear * - hxb3 hyc3 hyx hbx1 hbx2 hcy1 hcy2 hi1_lin hi2_lin hm1 hm2; omega)
  rcases hcases with h33 | ⟨hylt, hbi2, h456⟩
  · exact Or.inl h33
  · right; refine ⟨hylt, ?_⟩
    have hpt : ∀ i : Fin M,
        ((b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg) ≤
        1 + (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = yc then xb - yc - 1 else 0) := fun i => by
      have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
      have hci := hc_ge _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
      by_cases hle : i.val ≤ i2.val
      · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
        dsimp only [ccap] at h456
        rcases h456 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          (clear * - h1 h2 h3 hbi hci hge; split_ifs <;> omega)
      · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
        rcases h456 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          (clear * - h1 h2 h3 hbi hci hleb hbi2; split_ifs <;> omega)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
    have hcnt : (∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = yc then xb - yc - 1 else 0) =
        (c.filter (fun z => decide (z.deg = yc))).length * (xb - yc - 1) := by
      rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = yc), Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> omega
    rw [hcnt] at hs; clear * - hs hSsum hover; omega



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

private lemma f3a_flat_flip_sol {p q t sr b₁ c₁ : ℕ} (bF cF : List (ℕ × List ℕ))
    (hsol :
      let ds (L : List (ℕ × List ℕ)) := (L.map (fun r => (r.2.map (· - 1)).sum)).sum
      let ms (L : List (ℕ × List ℕ)) := ((L.map (fun r => r.1 + r.2.sum) : Multiset ℕ), (L.map (fun r => (r.2 : Multiset ℕ))).sum)
      ∃ x y z : Perm (Fin (p + q + t + sr + ds cF + ds bF)),
        fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds cF + ds bF) 1 ∧
        fullCycleType y = (ms cF).1 + (ms bF).2 + replicate c₁ 1 ∧
        fullCycleType z = (ms bF).1 + (ms cF).2 + replicate b₁ 1 ∧ x * y * z = 1 ∧ Transitive x y z) :
    let ds (L : List (ℕ × List ℕ)) := (L.map (fun r => (r.2.map (· - 1)).sum)).sum
    let ms (L : List (ℕ × List ℕ)) := ((L.map (fun r => r.1 + r.2.sum) : Multiset ℕ), (L.map (fun r => (r.2 : Multiset ℕ))).sum)
    ∃ x y z : Perm (Fin (p + q + t + sr + ds bF + ds cF)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds bF + ds cF) 1 ∧
      fullCycleType y = (ms bF).1 + (ms cF).2 + replicate b₁ 1 ∧
      fullCycleType z = (ms cF).1 + (ms bF).2 + replicate c₁ 1 ∧ x * y * z = 1 ∧ Transitive x y z := by
  dsimp only at hsol ⊢
  have heq : p + q + t + sr + (cF.map (fun r => (r.2.map (· - 1)).sum)).sum + (bF.map (fun r => (r.2.map (· - 1)).sum)).sum =
      p + q + t + sr + (bF.map (fun r => (r.2.map (· - 1)).sum)).sum + (cF.map (fun r => (r.2.map (· - 1)).sum)).sum := by omega
  have hsol' : ∃ x y z : Perm (Fin (p + q + t + sr + (bF.map (fun r => (r.2.map (· - 1)).sum)).sum + (cF.map (fun r => (r.2.map (· - 1)).sum)).sum)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + (bF.map (fun r => (r.2.map (· - 1)).sum)).sum + (cF.map (fun r => (r.2.map (· - 1)).sum)).sum) 1 ∧
      fullCycleType y = (cF.map (fun r => r.1 + r.2.sum) : Multiset ℕ) + (bF.map (fun r => (r.2 : Multiset ℕ))).sum + replicate c₁ 1 ∧
      fullCycleType z = (bF.map (fun r => r.1 + r.2.sum) : Multiset ℕ) + (cF.map (fun r => (r.2 : Multiset ℕ))).sum + replicate b₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    rw [← heq]
    rcases hsol with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hx, add_right_comm sr], hy, hz, hxyz, htr⟩
  rcases hsol' with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    have h1 : y * z * x = 1 := by
      calc y * z * x = x⁻¹ * (x * y * z) * x := by group
        _ = 1 := by rw [hxyz]; group
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = 1 := by rw [h1]; simp
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin _))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin _))) := by
      rw [Subgroup.closure_le]
      intro g hg; rcases hg with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin _)))))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, z⁻¹, g⁻¹} : Set (Perm (Fin _)))))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, g⁻¹, y⁻¹} : Set (Perm (Fin _)))))
    intro i j; rcases htr i j with ⟨g, hg, hij⟩; exact ⟨g, hsub hg, hij⟩
  exact ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hx], by rw [fullCycleType_inv, hz], by rw [fullCycleType_inv, hy], hxyz', htr'⟩


end

private lemma f3a_fam3_entry_oriented (hH1 : H1) (hH2 : H2) (hH3 : H3)
    (p q t sr b₁ c₁ : ℕ) (bF cF : List (ℕ × List ℕ))
    (hM4 : 4 ≤ bF.length) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hcFl : cF.length = bF.length)
    (hokb : List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) bF ∧ ∀ r ∈ bF, 2 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x)
    (hokc : List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) cF ∧ ∀ r ∈ cF, 2 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x)
    (hbH5 : 5 ≤ (bF.headD (0, [])).1) (hcH5 : 5 ≤ (cF.headD (0, [])).1)
    (hbL3 : 3 ≤ (bF.getLastD (0, [])).1) (hcL3 : 3 ≤ (cF.getLastD (0, [])).1)
    (hb_box_f : (bF.headD (0, [])).1 ≤ (bF.getLastD (0, [])).1 + (cF.getLastD (0, [])).1)
    (hbgap : ∀ r ∈ bF, r.2 ≠ [] → (bF.headD (0, [])).1 ≤ r.1 + (cF.getLastD (0, [])).1)
    (hcgap : ∀ r ∈ cF, r.2 ≠ [] → (cF.headD (0, [])).1 ≤ r.1 + (bF.getLastD (0, [])).1)
    (hno_dc1 : let M := bF.length; let x := (cF.getLastD (0, [])).1; let y := (bF.getLastD (0, [])).1
      ¬(x < y ∧ 1 + sr + cF.countP (fun z => z.1 == x && !z.2.isEmpty) ≤ M * (x - 1) + cF.countP (fun z => z.1 == x && z.2.isEmpty) * (y - x - 1)))
    (hno_dc2 : let M := bF.length; let x := (bF.getLastD (0, [])).1; let y := (cF.getLastD (0, [])).1
      ¬(x < y ∧ 1 + sr + bF.countP (fun z => z.1 == x && !z.2.isEmpty) ≤ M * (x - 1) + bF.countP (fun z => z.1 == x && z.2.isEmpty) * (y - x - 1)))
    (hs1 : (bF.map (·.1)).sum = 2 * bF.length + 1 + sr + c₁)
    (hs2 : (bF.map (·.1)).sum + b₁ = (cF.map (·.1)).sum + c₁)
    (hsumf : p + q + t = 2 * bF.length + 1 + (bF.map (·.2.length)).sum + (cF.map (·.2.length)).sum + b₁ + c₁)
    (hubb : 3 + sr + (bF.map (·.2.length)).sum ≤ bF.length + b₁)
    (hubc : 3 + sr + (cF.map (·.2.length)).sum ≤ bF.length + c₁)
    (hover : (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1 < sr) :
    let ds (L : List (ℕ × List ℕ)) := (L.map (fun r => (r.2.map (· - 1)).sum)).sum
    let ms (L : List (ℕ × List ℕ)) := ((L.map (fun r => r.1 + r.2.sum) : Multiset ℕ), (L.map (fun r => (r.2 : Multiset ℕ))).sum)
    ∃ x y z : Perm (Fin (p + q + t + sr + ds bF + ds cF)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds bF + ds cF) 1 ∧
      fullCycleType y = (ms bF).1 + (ms cF).2 + replicate b₁ 1 ∧
      fullCycleType z = (ms cF).1 + (ms bF).2 + replicate c₁ 1 ∧ x * y * z = 1 ∧ Transitive x y z := by
  dsimp only [H1, H2, H3] at hH1 hH2 hH3
  set M := bF.length
  let bf := bF.map (f3aFlatToItem true)
  let cf := cF.map (f3aFlatToItem false)
  rcases f3aFlatToItems_agg true bF with ⟨hbfl0, hbfdeg, hbfdf, hbfu1, _, _, _⟩
  rcases f3aFlatToItems_agg false cF with ⟨hcfl0, hcfdeg, hcfdf, hcfu1, _, _, _⟩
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
  have hbH_eq : bF.headD (0, []) = bF[0]'(by clear * - hM4; omega) := f3a_headD_eq0 bF (0, []) (by clear * - hM4; omega)
  have hcH_eq : cF.headD (0, []) = cF[0]'(by rw [hcFl]; clear * - hM4; omega) := f3a_headD_eq0 cF (0, []) (by rw [hcFl]; clear * - hM4; omega)
  have hbL_eq : bF.getLastD (0, []) = bF[M - 1]'(by clear * - hM4; omega) := f3a_getLastD_eq bF (0, []) (by clear * - hM4; omega)
  have hcL_eq : cF.getLastD (0, []) = cF[M - 1]'(by rw [hcFl]; clear * - hM4; omega) := by
    have h := f3a_getLastD_eq cF (0, []) (by rw [hcFl]; clear * - hM4; omega); simpa [hcFl] using h
  let xb := (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg
  let yc := (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg
  let b0 := (bf[0]'(by clear * - hM4 hbfl; omega)).deg
  let c0 := (cf[0]'(by clear * - hM4 hcfl; omega)).deg
  have hxb_eq : (bF.getLastD (0, [])).1 = xb := by rw [hbL_eq]; simp only [xb, bf, List.getElem_map, f3aFlatToItem]
  have hyc_eq : (cF.getLastD (0, [])).1 = yc := by rw [hcL_eq]; simp only [yc, cf, List.getElem_map, f3aFlatToItem]
  have hb0_eq : (bF.headD (0, [])).1 = b0 := by rw [hbH_eq]; simp only [b0, bf, List.getElem_map, f3aFlatToItem]
  have hc0_eq : (cF.headD (0, [])).1 = c0 := by rw [hcH_eq]; simp only [c0, cf, List.getElem_map, f3aFlatToItem]
  have hxb3 : 3 ≤ xb := by rwa [← hxb_eq]
  have hyc3 : 3 ≤ yc := by rwa [← hyc_eq]
  have hb0_5 : 5 ≤ b0 := by rwa [← hb0_eq]
  have hc0_5 : 5 ≤ c0 := by rwa [← hc0_eq]
  have hb_box : b0 ≤ xb + yc := by rw [← hb0_eq, ← hxb_eq, ← hyc_eq]; exact hb_box_f
  have hbf_rng : ∀ it ∈ bf, xb ≤ it.deg ∧ it.deg ≤ b0 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    exact ⟨s5h_getElem_deg_le_of_le hbpw (i := i) (j := M - 1) (by clear * - hi hbfl hM4; omega) hi (by clear * - hM4 hbfl; omega),
           s5h_getElem_deg_le_zero hbpw hi (by clear * - hM4 hbfl; omega)⟩
  have hcf_rng_lo : ∀ it ∈ cf, yc ≤ it.deg ∧ it.deg ≤ c0 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    exact ⟨s5h_getElem_deg_le_of_le hcpw (i := i) (j := M - 1) (by clear * - hi hcfl hM4; omega) hi (by clear * - hM4 hcfl; omega),
           s5h_getElem_deg_le_zero hcpw hi (by clear * - hM4 hcfl; omega)⟩
  have hbf3 : ∀ it ∈ bf, 3 ≤ it.deg := fun it hit => le_trans hxb3 (hbf_rng it hit).1
  have hcf3 : ∀ it ∈ cf, 3 ≤ it.deg := fun it hit => le_trans hyc3 (hcf_rng_lo it hit).1
  have hokb3 : List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) bF ∧ ∀ r ∈ bF, 3 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x :=
    ⟨hokb.1, fun r hr => ⟨hbf3 (f3aFlatToItem true r) (List.mem_map_of_mem hr), (hokb.2 r hr).2⟩⟩
  have hokc3 : List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) cF ∧ ∀ r ∈ cF, 3 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x :=
    ⟨hokc.1, fun r hr => ⟨hcf3 (f3aFlatToItem false r) (List.mem_map_of_mem hr), (hokc.2 r hr).2⟩⟩
  have hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    rcases (f3aFlatToItem_props true r).2.2.2.2.2.2.2.2 op hop with ⟨x, rfl⟩; rfl
  have hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    rcases (f3aFlatToItem_props false r).2.2.2.2.2.2.2.2 op hop with ⟨x, rfl⟩; rfl
  have hs1' : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ := by rw [hbfdeg]; exact hs1
  have hs2' : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ := by rw [hbfdeg, hcfdeg]; exact hs2
  have hub_b' : 3 + sr + s5ItemsDF bf ≤ M + b₁ := by rw [hbfdf]; exact hubb
  have hub_c' : 3 + sr + s5ItemsU1 cf ≤ M + c₁ := by rw [hcfu1]; exact hubc
  have hub_c_df : 3 + sr + s5ItemsDF cf ≤ M + c₁ := by rw [hcfdf]; exact hubc
  have hub_b_u1 : 3 + sr + s5ItemsU1 bf ≤ M + b₁ := by rw [hbfu1]; exact hubb
  have hsrc : sr + 3 ≤ M + c₁ := by clear * - hub_c'; omega
  have hsrb : sr + 3 ≤ M + b₁ := by clear * - hub_b'; omega
  have hdcap_eq : s5DcapAll bf cf = (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1 := by
    have h1 := s5DcapAll_add_one_eq bf cf (by clear * - hM4; omega) hbfl hcfl (by clear * - hb0_5; omega) (by clear * - hc0_5; omega)
    have hmb : bf.map (fun it => it.deg - 2) = bF.map (·.1 - 2) := by simp [bf, f3aFlatToItem]
    have hmc : cf.map (fun it => it.deg - 2) = cF.map (·.1 - 2) := by simp [cf, f3aFlatToItem]
    rw [hmb, hmc] at h1; clear * - h1; omega
  have hover' : s5DcapAll bf cf < sr := by rw [hdcap_eq]; exact hover
  have hdcap_sym : s5DcapAll cf bf = s5DcapAll bf cf :=
    s5DcapAll_sym cf bf (by clear * - hM4; omega) hcfl hbfl (by clear * - hc0_5; omega) (by clear * - hb0_5; omega)
  have hdcap_fl_flat : (((cF.map (·.1 - 2)).zip (bF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1 = s5DcapAll bf cf := by
    have h1 := s5DcapAll_add_one_eq cf bf (by clear * - hM4; omega) hcfl hbfl (by clear * - hc0_5; omega) (by clear * - hb0_5; omega)
    have hmb : bf.map (fun it => it.deg - 2) = bF.map (·.1 - 2) := by simp [bf, f3aFlatToItem]
    have hmc : cf.map (fun it => it.deg - 2) = cF.map (·.1 - 2) := by simp [cf, f3aFlatToItem]
    rw [hmb, hmc, hdcap_sym] at h1; clear * - h1; omega
  rcases s5_fam3_dc_ge_M bf cf hM4 hbfl hcfl hbf3 hcf3 (by clear * - hb0_5; omega) (by clear * - hc0_5; omega)
    hbf_op1 hsrc hsrb hub_b' hover' with ⟨_, hb1_4, hc1_4, _, _⟩
  have hfl_hs1 : (cF.map (·.1)).sum = 2 * cF.length + 1 + sr + b₁ := by rw [hcFl]; clear * - hs1 hs2; omega
  have hfl_hs2 : (cF.map (·.1)).sum + c₁ = (bF.map (·.1)).sum + b₁ := by clear * - hs2; omega
  have hfl_hsumf : p + q + t = 2 * cF.length + 1 + (cF.map (·.2.length)).sum + (bF.map (·.2.length)).sum + c₁ + b₁ := by rw [hcFl]; clear * - hsumf; omega
  have hfl_hover : (((cF.map (·.1 - 2)).zip (bF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1 < sr := by rw [hdcap_fl_flat]; exact hover'
  by_cases hcbox : c0 ≤ xb + yc
  · by_cases hyx : yc ≤ xb
    · have hex0 : (∑ i : Fin M, ((bf[i.val]'(by clear * - i hbfl; omega)).deg - (xb + yc))) = 0 :=
        Finset.sum_eq_zero (fun i _ => by have := (hbf_rng _ (List.getElem_mem (l := bf) (n := i.val) (by clear * - i hbfl; omega))).2; clear * - this hb_box; omega)
      have hdich := s5_fam3_cap_dichotomy (xb := xb) (yc := yc) (K := s5ItemsU1 cf) bf cf hM4 hbfl hcfl hbflex hcflex
        hxb3 hyc3 hyx (fun it hit => (hbf_rng it hit).1)
        (fun it hit => ⟨(hcf_rng_lo it hit).1, by have := (hcf_rng_lo it hit).2; clear * - this hcbox; omega⟩)
        hs1' hs2' hub_b' hub_c' hover' (by rw [hex0]; clear * - hover'; omega)
      rcases hdich with ⟨hxb3', hyc3'⟩ | ⟨hxb4, hyc3', _, _, _, _⟩ | ⟨hxb5, hyc3', hc08, hk3_bd, _, h13, _⟩ | ⟨hxb6, hyc4, _, _, _, _⟩
      · by_cases hbc : b₁ ≤ c₁
        · exact hH1 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1_4 hc1_4 hcFl hokb3 hokc3 hbH5 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
            (Or.inl ⟨by rw [hb0_eq]; clear * - hb_box hxb3' hyc3'; omega, by rw [hc0_eq]; clear * - hcbox hxb3' hyc3'; omega, hbc⟩)
        · apply f3a_flat_flip_sol bF cF
          exact hH1 p q t sr c₁ b₁ cF bF (by rw [hcFl]; exact hM4) hp2 hpq hq3 hqt hc1_4 hb1_4 hcFl.symm hokc3 hokb3 hcH5 hcgap hbgap
            hfl_hs1 hfl_hs2 hfl_hsumf (by rw [hcFl]; exact hubc) (by rw [hcFl]; exact hubb) hfl_hover
            (Or.inl ⟨by rw [hc0_eq]; clear * - hcbox hxb3' hyc3'; omega, by rw [hb0_eq]; clear * - hb_box hxb3' hyc3'; omega, by clear * - hbc; omega⟩)
      · exact hH2 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1_4 hc1_4 hcFl hokb3 hokc3 hbH5 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
          (Or.inl ⟨Or.inl ⟨by rw [hxb_eq]; exact hxb4, by rw [hyc_eq]; exact hyc3'⟩, by rw [hb0_eq, hxb_eq, hyc_eq]; exact hb_box, by rw [hc0_eq, hxb_eq, hyc_eq]; exact hcbox⟩)
      · exact hH2 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1_4 hc1_4 hcFl hokb3 hokc3 hbH5 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
          (Or.inr ⟨by rw [hxb_eq]; clear * - hxb5; omega, by rw [hyc_eq]; exact hyc3', by rw [hc0_eq]; clear * - hc08; omega, h13,
            by rw [← hcfu1, ← hdcap_eq, ← f3a_filter_deg_eq_countP false cF 3]; exact hk3_bd⟩)
      · exact hH2 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1_4 hc1_4 hcFl hokb3 hokc3 hbH5 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
          (Or.inl ⟨Or.inr ⟨by rw [hxb_eq]; exact hxb6, by rw [hyc_eq]; exact hyc4⟩, by rw [hb0_eq, hxb_eq, hyc_eq]; exact hb_box, by rw [hc0_eq, hxb_eq, hyc_eq]; exact hcbox⟩)
    · apply f3a_flat_flip_sol bF cF
      have hxy : xb < yc := by clear * - hyx; omega
      have hex0 : (∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - (yc + xb))) = 0 :=
        Finset.sum_eq_zero (fun i _ => by have := (hcf_rng_lo _ (List.getElem_mem (l := cf) (n := i.val) (by clear * - i hcfl; omega))).2; clear * - this hcbox; omega)
      have hdich := s5_fam3_cap_dichotomy (sr := sr) (b₁ := c₁) (c₁ := b₁) (xb := yc) (yc := xb) (K := s5ItemsU1 bf)
        cf bf hM4 hcfl hbfl hcflex hbflex hyc3 hxb3 (by clear * - hxy; omega)
        (fun it hit => (hcf_rng_lo it hit).1)
        (fun it hit => ⟨(hbf_rng it hit).1, by have := (hbf_rng it hit).2; clear * - this hb_box; omega⟩)
        (by clear * - hs1' hs2'; omega) (by clear * - hs2'; omega) hub_c_df hub_b_u1 (by rw [hdcap_sym]; exact hover') (by rw [hex0, hdcap_sym]; clear * - hover'; omega)
      rcases hdich with ⟨h3, h3'⟩ | ⟨h4, h3, _, _, _, _⟩ | ⟨h5, h3, hb08, hk3_bd, _, h13, _⟩ | ⟨h6, h4, _, _, _, _⟩
      · exfalso; clear * - h3 h3' hxy; omega
      · exact hH2 p q t sr c₁ b₁ cF bF (by rw [hcFl]; exact hM4) hp2 hpq hq3 hqt hc1_4 hb1_4 hcFl.symm hokc3 hokb3 hcH5 hcgap hbgap
          hfl_hs1 hfl_hs2 hfl_hsumf (by rw [hcFl]; exact hubc) (by rw [hcFl]; exact hubb) hfl_hover
          (Or.inl ⟨Or.inl ⟨by rw [hyc_eq]; exact h4, by rw [hxb_eq]; exact h3⟩, by rw [hc0_eq, hxb_eq, hyc_eq]; clear * - hcbox; omega, by rw [hb0_eq, hxb_eq, hyc_eq]; clear * - hb_box; omega⟩)
      · exact hH2 p q t sr c₁ b₁ cF bF (by rw [hcFl]; exact hM4) hp2 hpq hq3 hqt hc1_4 hb1_4 hcFl.symm hokc3 hokb3 hcH5 hcgap hbgap
          hfl_hs1 hfl_hs2 hfl_hsumf (by rw [hcFl]; exact hubc) (by rw [hcFl]; exact hubb) hfl_hover
          (Or.inr ⟨by rw [hyc_eq]; clear * - h5; omega, by rw [hxb_eq]; exact h3, by rw [hb0_eq]; clear * - hb08; omega, by clear * - h13; omega,
            by rw [hdcap_fl_flat, ← f3a_filter_deg_eq_countP true bF 3]; rw [hbfu1, hdcap_sym] at hk3_bd; exact hk3_bd⟩)
      · exact hH2 p q t sr c₁ b₁ cF bF (by rw [hcFl]; exact hM4) hp2 hpq hq3 hqt hc1_4 hb1_4 hcFl.symm hokc3 hokb3 hcH5 hcgap hbgap
          hfl_hs1 hfl_hs2 hfl_hsumf (by rw [hcFl]; exact hubc) (by rw [hcFl]; exact hubb) hfl_hover
          (Or.inl ⟨Or.inr ⟨by rw [hyc_eq]; exact h6, by rw [hxb_eq]; exact h4⟩, by rw [hc0_eq, hxb_eq, hyc_eq]; clear * - hcbox; omega, by rw [hb0_eq, hxb_eq, hyc_eq]; clear * - hb_box; omega⟩)
  · have hc_gt_box : (bF.getLastD (0, [])).1 + (cF.getLastD (0, [])).1 < (cF.headD (0, [])).1 := by
      rw [hxb_eq, hyc_eq, hc0_eq]; clear * - hcbox; omega
    have hcm_cl_all : ∀ it ∈ cf, it.deg = yc → it.ops = [] := fun it hit hdeg => by
      rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
      by_contra hne
      have hrne : r.2 ≠ [] := fun h0 => hne ((f3aFlatToItem_props false r).2.1.mpr h0)
      have h := hcgap r hr hrne; rw [hc0_eq, hxb_eq] at h; dsimp only [f3aFlatToItem] at hdeg; clear * - h hdeg hcbox; omega
    by_cases hxy : xb < yc
    · by_cases hex_c : sr - s5DcapAll bf cf ≤ ∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - b0)
      · exact hH3 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1_4 hc1_4 hcFl hokb3 hokc3 hbH5 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
          ⟨hb_box_f, hc_gt_box, Or.inl ⟨by rw [hxb_eq, hyc_eq]; exact hxy, by rw [← hdcap_eq, hb0_eq, ← f3a_fin_sub_sum_eq_flat false cF hcFl b0]; exact hex_c⟩⟩
      · apply f3a_flat_flip_sol bF cF
        have hex_box_lt : (∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - (yc + xb))) < sr - s5DcapAll cf bf := by
          rw [hdcap_sym]
          have hle : (∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - (yc + xb))) ≤
              ∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - b0) :=
            Finset.sum_le_sum (fun i _ => by clear * - hb_box; omega)
          clear * - hle hex_c; omega
        have hdich := s5_fam3_cap_dichotomy (sr := sr) (b₁ := c₁) (c₁ := b₁) (xb := yc) (yc := xb) (K := s5ItemsU1 bf)
          cf bf hM4 hcfl hbfl hcflex hbflex hyc3 hxb3 (by clear * - hxy; omega)
          (fun it hit => (hcf_rng_lo it hit).1)
          (fun it hit => ⟨(hbf_rng it hit).1, by have := (hbf_rng it hit).2; clear * - this hb_box; omega⟩)
          (by clear * - hs1' hs2'; omega) (by clear * - hs2'; omega) hub_c_df hub_b_u1 (by rw [hdcap_sym]; exact hover') hex_box_lt
        have hkd_le_df : (bf.filter (fun z => decide (z.deg = xb ∧ z.ops ≠ []))).length ≤ s5ItemsDF bf := by
          have haux : ∀ L : List S5Item, (∀ it ∈ L, ∀ q ∈ it.ops, s5OpDF q = 1) →
              (L.filter (fun z => decide (z.deg = xb ∧ z.ops ≠ []))).length ≤ s5ItemsDF L := by
            intro L hL; induction L with | nil => simp [s5ItemsDF] | cons a r ihr =>
              have hr := ihr (fun x hx => hL x (by simp [hx]))
              dsimp only [s5ItemsDF] at hr ⊢; simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
              by_cases h1 : a.deg = xb ∧ a.ops ≠ []
              · rw [if_pos h1, List.length_cons]; cases hop : a.ops with | nil => exact absurd hop h1.2 | cons q qr =>
                  have hq := hL a (by simp) q (by rw [hop]; simp)
                  have hdf1 : 1 ≤ a.dF := by simp [S5Item.dF, s5OpsDF, hop, hq]
                  clear * - hdf1 hr; omega
              · rw [if_neg h1]; clear * - hr; omega
          exact haux bf hbf_op1
        have hfilt_sp : (bf.filter (fun z => decide (z.deg = xb ∧ z.ops ≠ []))).length +
            (bf.filter (fun z => decide (z.deg = xb ∧ z.ops = []))).length =
            (bf.filter (fun z => decide (z.deg = xb))).length := by
          have haux : ∀ L : List S5Item,
              (L.filter (fun z => decide (z.deg = xb ∧ z.ops ≠ []))).length +
              (L.filter (fun z => decide (z.deg = xb ∧ z.ops = []))).length =
              (L.filter (fun z => decide (z.deg = xb))).length := by
            intro L; induction L with | nil => simp | cons a r ihr =>
              simp only [List.filter_cons, decide_eq_true_eq, ne_eq] at ihr ⊢
              by_cases h1 : a.deg = xb <;> by_cases h2 : a.ops = [] <;>
                simp only [h1, h2, not_true_eq_false, not_false_eq_true,
                  and_true, and_false, ite_true, ite_false, List.length_cons] <;> (clear * - ihr; omega)
          exact haux bf
        rcases hdich with ⟨h3, h3'⟩ | ⟨hyc4, hxb3', _, _, _, hb1_le⟩ | ⟨hyc5, hxb3', hb08, hk3_bd, _, h13, _⟩ | ⟨hyc6, hxb4, _, _, _, hb1_le⟩
        · exfalso; clear * - h3 h3' hxy; omega
        · exfalso; apply hno_dc2; rw [hxb_eq, hyc_eq]; refine ⟨hxy, ?_⟩
          rw [← f3a_filter_d_eq_countP true bF xb, ← f3a_filter_c_eq_countP true bF xb]
          rw [hxb3'] at hkd_le_df ⊢; rw [hyc4]; dsimp only [bf] at hkd_le_df hub_b'; clear * - hb1_le hub_b' hkd_le_df; omega
        · exact hH2 p q t sr c₁ b₁ cF bF (by rw [hcFl]; exact hM4) hp2 hpq hq3 hqt hc1_4 hb1_4 hcFl.symm hokc3 hokb3 hcH5 hcgap hbgap
            hfl_hs1 hfl_hs2 hfl_hsumf (by rw [hcFl]; exact hubc) (by rw [hcFl]; exact hubb) hfl_hover
            (Or.inr ⟨by rw [hyc_eq]; clear * - hyc5; omega, by rw [hxb_eq]; exact hxb3', by rw [hb0_eq]; clear * - hb08; omega, by clear * - h13; omega,
              by rw [hdcap_fl_flat, ← f3a_filter_deg_eq_countP true bF 3]; rw [hbfu1, hdcap_sym] at hk3_bd; exact hk3_bd⟩)
        · exfalso; apply hno_dc2; rw [hxb_eq, hyc_eq]; refine ⟨hxy, ?_⟩
          have hkd_leM : (bf.filter (fun z => decide (z.deg = xb ∧ z.ops ≠ []))).length ≤ M := by
            rw [← hbfl]; exact List.length_filter_le _ _
          rw [← f3a_filter_d_eq_countP true bF xb, ← f3a_filter_c_eq_countP true bF xb]
          rw [hxb4] at hkd_le_df hfilt_sp hkd_leM ⊢; rw [hyc6]; dsimp only [bf] at hkd_le_df hfilt_sp hkd_leM hub_b' hb1_le
          clear * - hb1_le hub_b' hkd_le_df hfilt_sp hkd_leM; omega
    · by_cases hyx : yc < xb
      · have hex_gt : sr - s5DcapAll bf cf < ∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - (xb + yc)) := by
          by_contra hle
          have hd := s5_fam3_cap_dichotomy_c (xb := xb) (yc := yc) bf cf hM4 hbfl hcfl hbflex hcflex hxb3 hyc3
            (by clear * - hyx; omega)
            (fun it hit => ⟨(hbf_rng it hit).1, by have := (hbf_rng it hit).2; clear * - this hb_box; omega⟩)
            (fun it hit => (hcf_rng_lo it hit).1) hs1' hs2' hub_b' hub_c' hover' (by clear * - hle; omega)
          rcases hd with ⟨h3, h3'⟩ | ⟨_, hbd⟩
          · clear * - h3 h3' hyx; omega
          · apply hno_dc1; rw [hxb_eq, hyc_eq]; refine ⟨hyx, ?_⟩
            rw [← f3a_filter_d_eq_countP false cF yc, ← f3a_filter_c_eq_countP false cF yc]
            have hkd0 : (cf.filter (fun z => decide (z.deg = yc ∧ z.ops ≠ []))).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp only [decide_eq_true_eq, not_and, not_not]
              exact hcm_cl_all z hz
            have hkc_eq : (cf.filter (fun z => decide (z.deg = yc ∧ z.ops = []))).length =
                (cf.filter (fun z => decide (z.deg = yc))).length := by
              congr 1; apply List.filter_congr; intro z hz; simp only [decide_eq_decide]
              exact ⟨fun h => h.1, fun h => ⟨h, hcm_cl_all z hz h⟩⟩
            have h2M : 2 * M ≤ M * (yc - 1) := by
              have hle2 : 2 ≤ yc - 1 := by clear * - hyc3; omega
              simpa [mul_comm] using Nat.mul_le_mul_left M hle2
            rw [hkd0, hkc_eq]; clear * - hbd hsrc hover' h2M; omega
        have hex_c : sr - s5DcapAll bf cf ≤ ∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - b0) := by
          have hle : (∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - (xb + yc))) ≤
              ∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - b0) :=
            Finset.sum_le_sum (fun i _ => by clear * - hb_box; omega)
          clear * - hex_gt hle; omega
        exact hH3 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1_4 hc1_4 hcFl hokb3 hokc3 hbH5 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
          ⟨hb_box_f, hc_gt_box, Or.inr (Or.inl ⟨by rw [hxb_eq, hyc_eq]; exact hyx, by rw [← hdcap_eq, hb0_eq, ← f3a_fin_sub_sum_eq_flat false cF hcFl b0]; exact hex_c⟩)⟩
      · have hxy_eq : xb = yc := by clear * - hxy hyx; omega
        by_cases hxb4 : 4 ≤ xb
        · exact hH3 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1_4 hc1_4 hcFl hokb3 hokc3 hbH5 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
            ⟨hb_box_f, hc_gt_box, Or.inr (Or.inr (Or.inl ⟨by rw [hxb_eq]; exact hxb4, by rw [hxb_eq, hyc_eq]; exact hxy_eq⟩))⟩
        · have hxb3' : xb = 3 := by clear * - hxb3 hxb4; omega
          have hyc3' : yc = 3 := by clear * - hxb3' hxy_eq; omega
          by_cases hex7 : 2 * (sr - s5DcapAll bf cf) ≤ ∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 7)
          · exact hH3 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1_4 hc1_4 hcFl hokb3 hokc3 hbH5 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
              ⟨hb_box_f, hc_gt_box, Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hxb_eq]; exact hxb3', by rw [hyc_eq]; exact hyc3',
                by rw [← hdcap_eq, ← f3a_fin_sub_sum_eq_flat false cF hcFl 7]; exact hex7⟩)))⟩
          · rcases s5_fam3_AB_sums bf cf hM4 hbfl hcfl (fun it hit => by have := hbf3 it hit; omega)
                (fun it hit => by have := hcf3 it hit; omega) (hbf3 _ (List.getElem_mem _)) (hcf3 _ (List.getElem_mem _))
                hs1' hs2' with ⟨hAsum, hBsum, _, _⟩
            have hbf_le6 : ∀ it ∈ bf, it.deg ≤ 6 := fun it hit => by have := (hbf_rng it hit).2; clear * - this hb_box hxb3' hyc3'; omega
            have hsplit_34 : ∀ (L : List S5Item), L.length = M → (∀ it ∈ L, 3 ≤ it.deg) →
                (L.filter (fun z => decide (z.deg = 3))).length + (L.filter (fun z => decide (4 ≤ z.deg))).length = M := fun L hL h3 => by
              rw [s5_fam3_filter_len_eq_sum L hL (fun z => z.deg = 3), s5_fam3_filter_len_eq_sum L hL (fun z => 4 ≤ z.deg), ← Finset.sum_add_distrib]
              have h1 : ∀ i : Fin M, (if (L[i.val]'(by clear * - i hL; omega)).deg = 3 then (1 : ℕ) else 0) +
                  (if 4 ≤ (L[i.val]'(by clear * - i hL; omega)).deg then (1 : ℕ) else 0) = 1 := fun i => by
                have := h3 _ (List.getElem_mem (l := L) (n := i.val) (by clear * - i hL; omega)); split_ifs <;> omega
              simp [h1]
            have hsp_b := hsplit_34 bf hbfl hbf3
            have hsp_c := hsplit_34 cf hcfl hcf3
            by_cases hbc4 : (bf.filter (fun z => decide (4 ≤ z.deg))).length < (cf.filter (fun z => decide (4 ≤ z.deg))).length
            · have hc3_imp_b3 : ∀ i : Fin M, (cf[i.val]'(by clear * - i hcfl; omega)).deg = 3 →
                  (bf[i.val]'(by clear * - i hbfl; omega)).deg = 3 :=
                s5_fam3_sorted_imp3 bf cf hbfl hcfl hbpw hcpw hbf3 (by clear * - hbc4; omega)
              have hptA1 : ∀ i : Fin M,
                  (((bf[i.val]'(by clear * - i hbfl; omega)).deg : ℤ) - 2 -
                    2 * min (((bf[i.val]'(by clear * - i hbfl; omega)).deg : ℤ) - 2)
                            (((cf[i.val]'(by clear * - i hcfl; omega)).deg : ℤ) - 2) + 1) ≤
                  (if (bf[i.val]'(by clear * - i hbfl; omega)).deg = 6 ∧ (cf[i.val]'(by clear * - i hcfl; omega)).deg = 4 then (1 : ℤ) else 0) := fun i => by
                have hbi := hbf3 _ (List.getElem_mem (l := bf) (n := i.val) (by clear * - i hbfl; omega))
                have hbi6 := hbf_le6 _ (List.getElem_mem (l := bf) (n := i.val) (by clear * - i hbfl; omega))
                have hci := hcf3 _ (List.getElem_mem (l := cf) (n := i.val) (by clear * - i hcfl; omega))
                by_cases h3 : (cf[i.val]'(by clear * - i hcfl; omega)).deg = 3
                · have hb3' := hc3_imp_b3 i h3; clear * - h3 hb3'; split_ifs <;> omega
                · clear * - h3 hbi hbi6 hci; split_ifs <;> omega
              have hA_ge : (2 : ℤ) * ((sr - s5DcapAll bf cf : ℕ) : ℤ) + 2 ≤ ∑ i : Fin M,
                  (((bf[i.val]'(by clear * - i hbfl; omega)).deg : ℤ) - 2 -
                    2 * min (((bf[i.val]'(by clear * - i hbfl; omega)).deg : ℤ) - 2)
                            (((cf[i.val]'(by clear * - i hcfl; omega)).deg : ℤ) - 2) + 1) := by
                rw [hAsum]; clear * - hsrc hover'; omega
              rcases s5_fam3_exists_pos_int _ (lt_of_lt_of_le (by clear * -; omega) hA_ge) with ⟨i1, hi1⟩
              have h64_i1 : (bf[i1.val]'(by clear * - i1 hbfl; omega)).deg = 6 ∧ (cf[i1.val]'(by clear * - i1 hcfl; omega)).deg = 4 := by
                have := hptA1 i1; split_ifs at this with h; exact h; omega
              have hptA2 : ∀ i : Fin M,
                  (((bf[i.val]'(by clear * - i hbfl; omega)).deg : ℤ) - 2 -
                    2 * min (((bf[i.val]'(by clear * - i hbfl; omega)).deg : ℤ) - 2)
                            (((cf[i.val]'(by clear * - i hcfl; omega)).deg : ℤ) - 2) + 1) ≤
                  (if (bf[i.val]'(by clear * - i hbfl; omega)).deg = 6 ∧ (cf[i.val]'(by clear * - i hcfl; omega)).deg = 4 then (1 : ℤ) else 0) -
                  (if 7 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg then (3 : ℤ) else 0) := fun i => by
                by_cases h7 : 7 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg
                · have hilt : i.val ≤ i1.val := by
                    by_contra hgt; have := s5h_getElem_deg_le_of_le hcpw (i := i1.val) (j := i.val) (by clear * - hgt; omega) (by clear * - i1 hcfl; omega) (by clear * - i hcfl; omega)
                    clear * - this h7 h64_i1; omega
                  have hb6i : (bf[i.val]'(by clear * - i hbfl; omega)).deg = 6 := by
                    have h1 := s5h_getElem_deg_le_of_le hbpw hilt (by clear * - i hbfl; omega) (by clear * - i1 hbfl; omega)
                    have h2 := hbf_le6 _ (List.getElem_mem (l := bf) (n := i.val) (by clear * - i hbfl; omega))
                    clear * - h1 h2 h64_i1; omega
                  rw [if_pos h7, if_neg (by clear * - h7; omega), hb6i]; clear * - h7; omega
                · rw [if_neg h7, sub_zero]; exact hptA1 i
              have hex6_le : (∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 6)) ≤
                  (bf.filter (fun z => decide (z.deg = 5 ∨ z.deg = 6))).length := by
                have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptA2 i)
                rw [Finset.sum_sub_distrib] at hs
                have hpt_le56 : ∀ i : Fin M,
                    (if (bf[i.val]'(by clear * - i hbfl; omega)).deg = 6 ∧ (cf[i.val]'(by clear * - i hcfl; omega)).deg = 4 then (1 : ℕ) else 0) +
                    (if 7 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg then (1 : ℕ) else 0) ≤
                    (if (bf[i.val]'(by clear * - i hbfl; omega)).deg = 5 ∨ (bf[i.val]'(by clear * - i hbfl; omega)).deg = 6 then (1 : ℕ) else 0) := fun i => by
                  by_cases h7 : 7 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg
                  · have hilt : i.val ≤ i1.val := by
                      by_contra hgt; have := s5h_getElem_deg_le_of_le hcpw (i := i1.val) (j := i.val) (by clear * - hgt; omega) (by clear * - i1 hcfl; omega) (by clear * - i hcfl; omega)
                      clear * - this h7 h64_i1; omega
                    have hb6i : (bf[i.val]'(by clear * - i hbfl; omega)).deg = 6 := by
                      have h1 := s5h_getElem_deg_le_of_le hbpw hilt (by clear * - i hbfl; omega) (by clear * - i1 hbfl; omega)
                      have h2 := hbf_le6 _ (List.getElem_mem (l := bf) (n := i.val) (by clear * - i hbfl; omega))
                      clear * - h1 h2 h64_i1; omega
                    clear * - h7 hb6i; split_ifs <;> omega
                  · split_ifs <;> omega
                have hsum56 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt_le56 i)
                rw [Finset.sum_add_distrib, ← s5_fam3_filter_len_eq_sum bf hbfl (fun z => z.deg = 5 ∨ z.deg = 6)] at hsum56
                have h67 : (∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 6)) =
                    (∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 7)) +
                    (∑ i : Fin M, if 7 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg then (1 : ℕ) else 0) := by
                  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> omega
                have hcast1 : (∑ i : Fin M, if (bf[i.val]'(by clear * - i hbfl; omega)).deg = 6 ∧ (cf[i.val]'(by clear * - i hcfl; omega)).deg = 4 then (1 : ℤ) else 0) =
                    ((∑ i : Fin M, if (bf[i.val]'(by clear * - i hbfl; omega)).deg = 6 ∧ (cf[i.val]'(by clear * - i hcfl; omega)).deg = 4 then (1 : ℕ) else 0 : ℕ) : ℤ) := by
                  push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
                have hcast2 : (∑ i : Fin M, if 7 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg then (3 : ℤ) else 0) =
                    3 * ((∑ i : Fin M, if 7 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg then (1 : ℕ) else 0 : ℕ) : ℤ) := by
                  push_cast; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> omega
                rw [hcast1, hcast2] at hs; clear * - hA_ge hs hsum56 h67 hex7; omega
              apply f3a_flat_flip_sol bF cF
              exact hH1 p q t sr c₁ b₁ cF bF (by rw [hcFl]; exact hM4) hp2 hpq hq3 hqt hc1_4 hb1_4 hcFl.symm hokc3 hokb3 hcH5 hcgap hbgap
                hfl_hs1 hfl_hs2 hfl_hsumf (by rw [hcFl]; exact hubc) (by rw [hcFl]; exact hubb) hfl_hover
                (Or.inr (Or.inl ⟨by rw [hb0_eq]; clear * - hb_box hxb3' hyc3'; omega,
                  by rw [hcFl, ← f3a_filter_deg_eq_countP false cF 3, ← f3a_filter_ge4_eq_countP true bF]; dsimp only [bf, cf] at hsp_c hbc4; clear * - hsp_c hbc4; omega,
                  by rw [← f3a_fin_sub_sum_eq_flat false cF hcFl 6, ← f3a_filter_56_eq_countP true bF]; exact hex6_le⟩))
            · have hb3_imp_c3 : ∀ i : Fin M, (bf[i.val]'(by clear * - i hbfl; omega)).deg = 3 →
                  (cf[i.val]'(by clear * - i hcfl; omega)).deg = 3 :=
                s5_fam3_sorted_imp3 cf bf hcfl hbfl hcpw hbpw hcf3 (by clear * - hbc4; omega)
              by_cases hex6 : (∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 6)) < sr - s5DcapAll bf cf
              · exact hH1 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1_4 hc1_4 hcFl hokb3 hokc3 hbH5 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
                  (Or.inr (Or.inr ⟨by rw [hb0_eq]; clear * - hb_box hxb3' hyc3'; omega,
                    by rw [← f3a_filter_deg_eq_countP true bF 3, ← f3a_filter_ge4_eq_countP false cF]; dsimp only [bf, cf] at hsp_b hbc4; clear * - hsp_b hbc4; omega,
                    by rw [← hdcap_eq, ← f3a_fin_sub_sum_eq_flat false cF hcFl 6]; exact hex6⟩))
              · have hB_ge : (3 : ℤ) ≤ ∑ i : Fin M,
                    ((((cf[i.val]'(by clear * - i hcfl; omega)).deg : ℤ) - 2 -
                      2 * min (((bf[i.val]'(by clear * - i hbfl; omega)).deg : ℤ) - 2)
                              (((cf[i.val]'(by clear * - i hcfl; omega)).deg : ℤ) - 2) + 1) -
                    (((cf[i.val]'(by clear * - i hcfl; omega)).deg - 7 : ℕ) : ℤ)) := by
                  rw [Finset.sum_sub_distrib, hBsum]
                  have hex_z : (∑ i : Fin M, (((cf[i.val]'(by clear * - i hcfl; omega)).deg - 7 : ℕ) : ℤ)) =
                      ((∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 7) : ℕ) : ℤ) := by push_cast; rfl
                  rw [hex_z]; clear * - hsrb hover' hex7; omega
                rcases s5_fam3_exists_pos_int _ (lt_of_lt_of_le (by clear * -; omega) hB_ge) with ⟨i2, hi2⟩
                have h46_i2 : (bf[i2.val]'(by clear * - i2 hbfl; omega)).deg = 4 ∧ 6 ≤ (cf[i2.val]'(by clear * - i2 hcfl; omega)).deg := by
                  have hbi := hbf3 _ (List.getElem_mem (l := bf) (n := i2.val) (by clear * - i2 hbfl; omega))
                  have hbi6 := hbf_le6 _ (List.getElem_mem (l := bf) (n := i2.val) (by clear * - i2 hbfl; omega))
                  have hci := hcf3 _ (List.getElem_mem (l := cf) (n := i2.val) (by clear * - i2 hcfl; omega))
                  by_cases h3 : (bf[i2.val]'(by clear * - i2 hbfl; omega)).deg = 3
                  · have hc3' := hb3_imp_c3 i2 h3; clear * - h3 hc3' hi2; omega
                  · clear * - h3 hbi hbi6 hci hi2; omega
                have hptA : ∀ i : Fin M,
                    (((bf[i.val]'(by clear * - i hbfl; omega)).deg : ℤ) - 2 -
                      2 * min (((bf[i.val]'(by clear * - i hbfl; omega)).deg : ℤ) - 2)
                              (((cf[i.val]'(by clear * - i hcfl; omega)).deg : ℤ) - 2) + 1) ≤
                    (if (bf[i.val]'(by clear * - i hbfl; omega)).deg = 4 ∧ (cf[i.val]'(by clear * - i hcfl; omega)).deg = 3 then (1 : ℤ) else 0) := fun i => by
                  have hbi := hbf3 _ (List.getElem_mem (l := bf) (n := i.val) (by clear * - i hbfl; omega))
                  have hbi6 := hbf_le6 _ (List.getElem_mem (l := bf) (n := i.val) (by clear * - i hbfl; omega))
                  have hci := hcf3 _ (List.getElem_mem (l := cf) (n := i.val) (by clear * - i hcfl; omega))
                  by_cases hle : i.val ≤ i2.val
                  · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcfl; omega) (by clear * - i2 hcfl; omega)
                    clear * - hbi hbi6 hci hge h46_i2; split_ifs <;> omega
                  · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbfl; omega) (by clear * - i hbfl; omega)
                    clear * - hbi hbi6 hci hleb h46_i2; split_ifs <;> omega
                have hov_ge : (sr - s5DcapAll bf cf) + 1 + (cf.filter (fun z => decide (4 ≤ z.deg))).length ≤
                    (bf.filter (fun z => decide (4 ≤ z.deg))).length := by
                  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptA i)
                  rw [hAsum] at hs
                  have hcast : (∑ i : Fin M, if (bf[i.val]'(by clear * - i hbfl; omega)).deg = 4 ∧ (cf[i.val]'(by clear * - i hcfl; omega)).deg = 3 then (1 : ℤ) else 0) =
                      ((∑ i : Fin M, if (bf[i.val]'(by clear * - i hbfl; omega)).deg = 4 ∧ (cf[i.val]'(by clear * - i hcfl; omega)).deg = 3 then (1 : ℕ) else 0 : ℕ) : ℤ) := by
                    push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
                  rw [hcast] at hs
                  have h43_ge : 2 * (sr - s5DcapAll bf cf) + 2 ≤
                      ∑ i : Fin M, if (bf[i.val]'(by clear * - i hbfl; omega)).deg = 4 ∧ (cf[i.val]'(by clear * - i hcfl; omega)).deg = 3 then (1 : ℕ) else 0 := by
                    clear * - hs hsrc hover'; omega
                  have hpt_ov : ∀ i : Fin M,
                      (if 4 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg then (1 : ℕ) else 0) +
                      (if (bf[i.val]'(by clear * - i hbfl; omega)).deg = 4 ∧ (cf[i.val]'(by clear * - i hcfl; omega)).deg = 3 then (1 : ℕ) else 0) ≤
                      (if 4 ≤ (bf[i.val]'(by clear * - i hbfl; omega)).deg then (1 : ℕ) else 0) := fun i => by
                    have hbi := hbf3 _ (List.getElem_mem (l := bf) (n := i.val) (by clear * - i hbfl; omega))
                    by_cases h3 : (bf[i.val]'(by clear * - i hbfl; omega)).deg = 3
                    · have hc3' := hb3_imp_c3 i h3; clear * - h3 hc3'; split_ifs <;> omega
                    · clear * - h3 hbi; split_ifs <;> omega
                  have hsum_ov := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt_ov i)
                  rw [Finset.sum_add_distrib, ← s5_fam3_filter_len_eq_sum bf hbfl (fun z => 4 ≤ z.deg),
                    ← s5_fam3_filter_len_eq_sum cf hcfl (fun z => 4 ≤ z.deg)] at hsum_ov
                  clear * - hsum_ov h43_ge; omega
                exact hH3 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1_4 hc1_4 hcFl hokb3 hokc3 hbH5 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
                  ⟨hb_box_f, hc_gt_box, Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hxb_eq]; exact hxb3', by rw [hyc_eq]; exact hyc3',
                    by rw [← hdcap_eq, ← f3a_fin_sub_sum_eq_flat false cF hcFl 6]; exact le_of_not_gt hex6,
                    by rw [← hdcap_eq, ← f3a_filter_ge4_eq_countP false cF, ← f3a_filter_ge4_eq_countP true bF]; exact hov_ge⟩)))⟩

theorem main : H1 → H2 → H3 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 p q t sr b₁ c₁ bF cF
  dsimp only
  intro hM4 hp2 hpq hq3 hqt _ _ hcFl hokb hokc _ _ hbgap hcgap hs1 hs2 hsumf hubb hubc hover
    hbH5 hcH5 hbL3 _ _ hcl hbr
  rcases hbr with ⟨hno_dc1, hno_dc2, hcL3⟩
  by_cases hbbox : (bF.headD (0, [])).1 ≤ (bF.getLastD (0, [])).1 + (cF.getLastD (0, [])).1
  · exact f3a_fam3_entry_oriented h1 h2 h3 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hcFl
      ⟨hokb.1, hokb.2.1⟩ ⟨hokc.1, hokc.2.1⟩ hbH5 hcH5 hbL3 hcL3 hbbox hbgap hcgap hno_dc1 hno_dc2
      hs1 hs2 hsumf hubb hubc hover
  · have hcbox : (cF.headD (0, [])).1 ≤ (cF.getLastD (0, [])).1 + (bF.getLastD (0, [])).1 := by
      rcases hcl with hbne | hcne | hlt | ⟨heq, _⟩ | hlt | ⟨heq, _⟩
      · exfalso; have h := hbgap _ (by rw [f3a_getLastD_eq bF (0, []) (by clear * - hM4; omega)]; exact List.getElem_mem _) hbne
        exact hbbox h
      · exact hcgap _ (by rw [f3a_getLastD_eq cF (0, []) (by rw [hcFl]; clear * - hM4; omega)]; exact List.getElem_mem _) hcne
      · exfalso; omega
      · exfalso; omega
      · omega
      · omega
    apply f3a_flat_flip_sol bF cF
    have hdcap_fl : (((cF.map (·.1 - 2)).zip (bF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum =
        (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum := by
      congr 1; apply List.ext_getElem (by simp only [List.length_map, List.length_zip, hcFl, min_self]); intro i hi _
      simp only [List.getElem_map, List.getElem_zip]; exact Nat.min_comm _ _
    exact f3a_fam3_entry_oriented h1 h2 h3 p q t sr c₁ b₁ cF bF (by rw [hcFl]; exact hM4) hp2 hpq hq3 hqt hcFl.symm
      ⟨hokc.1, hokc.2.1⟩ ⟨hokb.1, hokb.2.1⟩ hcH5 hbH5 hcL3 hbL3 hcbox hcgap hbgap
      (by dsimp only at hno_dc2 ⊢; rw [hcFl]; exact hno_dc2) (by dsimp only at hno_dc1 ⊢; rw [hcFl]; exact hno_dc1)
      (by rw [hcFl]; clear * - hs1 hs2; omega) (by clear * - hs2; omega) (by rw [hcFl]; clear * - hsumf; omega)
      (by rw [hcFl]; exact hubc) (by rw [hcFl]; exact hubb) (by rw [hdcap_fl]; exact hover)


end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1
