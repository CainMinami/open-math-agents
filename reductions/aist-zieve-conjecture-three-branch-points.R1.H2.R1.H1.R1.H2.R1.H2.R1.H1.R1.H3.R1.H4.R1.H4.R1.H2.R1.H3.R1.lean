import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1
-- Credit: @pokemonlover1234

/-!
# F3-A head_le4 (b0 <= 4) 4-Way Flat Case Split

Eliminates `b0 = c0 = 3` directly via descending `0/1` zip-min sum (`dc >= sr + 1`),
and partitions the remaining `b0 <= 4, b0 <= c0` states into four flat subgoals:
1. `H1`: `EQ4` (`b0 = c0 = 4`) or `b4_c3_all3` (`b0 = 3, c0 = 4`, all `bF` deg `= 3`).
2. `H2`: `b4_c3` (`b0 = 3, c0 = 4`, some `bF` deg `= 2`).
3. `H3`: `b3_cge5`, `b4_cge4_yc3`, or `b4_c5_xb4_flip` (pure `Dmge3` branch).
4. `H4`: Remaining `b0 = 4, c0 >= 5, cL = 2` states (`b4_c5_db2_flip`, `b4_c6_xb4`, `b4_c5_xb3`, `b4_cge5_clean2`).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1

open Equiv Equiv.Perm
open Multiset (replicate)
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- F3-A head_le4 branch 1: EQ4 or b4_c3_all3. -/
def H1 : Prop :=
 ∀ (p q t sr b₁ c₁ : ℕ) (bF cF : List (ℕ × List ℕ)),
 let M:=bF.length; let T:=List (ℕ × List ℕ)
 let ds (L:T):=(L.map (fun r=>(r.2.map (·-1)).sum)).sum; let df (L:T):=(L.map (·.2.length)).sum
 let ok (L : T) := List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L ∧
  (∀ r ∈ L, 2 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x) ∧ (∀ r ∈ L, r.1 = 2 → r.2 = [] ∨ ∃ w ∈ L, 3 ≤ w.1 ∧ r.2.length ≤ w.2.length + 1)
 let n2 (L : T) := L.countP (fun z => z.1 == 2 && !z.2.isEmpty)
 let ms (L : T) := ((L.map (fun r => r.1 + r.2.sum) : Multiset ℕ), (L.map (fun r => (r.2 : Multiset ℕ))).sum)
 let bs := (bF.map (·.1)).sum; let bH := bF.headD (0, []); let cH := cF.headD (0, [])
 let bL := bF.getLastD (0, []); let cL := cF.getLastD (0, [])
 4≤M→2≤p→p≤q→3≤q→q≤t→1≤b₁→1≤c₁→cF.length=M→ ok bF→ ok cF→3≤bH.1→3≤cH.1→
 (∀ r ∈ bF, r.2 ≠ [] → bH.1 ≤ r.1 + cL.1) → (∀ r ∈ cF, r.2 ≠ [] → cH.1 ≤ r.1 + bL.1) →
 bs=2*M+1+sr+c₁→bs+b₁=(cF.map (·.1)).sum+c₁→p+q+t=2*M+1+df bF+df cF+b₁+c₁→
 3+sr+df bF≤M+b₁→3+sr+df cF≤M+c₁→
 (((bF.map (·.1-2)).zip (cF.map (·.1-2))).map (fun v=>min v.1 v.2)).sum-1<sr→
 bH.1≤4→bH.1≤cH.1→(n2 bF=0∨n2 cF=0)→
 (∀ z ∈ bF, z.1 = 2 → z.2 ≠ [] → bH.1 = 2 + cL.1 → z.2.length ≤ bH.2.length + 1) →
 (∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → cH.1 = 2 + bL.1 → z.2.length ≤ cH.2.length + 1) →
 (5≤cH.1→3+sr+2*n2 cF≤M+c₁)→(0<n2 cF→∀ w ∈ bF, w.2 ≠ [] → cH.1 ≤ w.1 + 1 ∨ cH.1 ≤ bH.1)→
 (5≤cH.1→bL.1=2→cL.1=2→bL.2 = []→cL.2 = []→(bF.tail.headD (0, [])).1<4)→
 (bH.1 = 4 ∧ cH.1 = 4 ∨ bH.1 = 3 ∧ cH.1 = 4 ∧ ∀ r ∈ bF, r.1 = 3)→
 ∃ x y z : Perm (Fin (p+q+t+sr+ds bF+ds cF)),
  fullCycleType x=t::ₘp::ₘq::ₘreplicate (sr+ds bF+ds cF) 1∧
  fullCycleType y=(ms bF).1+(ms cF).2+replicate b₁ 1∧
  fullCycleType z=(ms cF).1+(ms bF).2+replicate c₁ 1∧x*y*z=1∧Transitive x y z

/-- F3-A head_le4 branch 2: b4_c3 (bH = 3, cH = 4, some deg 2 in bF). -/
def H2 : Prop :=
 ∀ (p q t sr b₁ c₁ : ℕ) (bF cF : List (ℕ × List ℕ)),
 let M:=bF.length; let T:=List (ℕ × List ℕ)
 let ds (L:T):=(L.map (fun r=>(r.2.map (·-1)).sum)).sum; let df (L:T):=(L.map (·.2.length)).sum
 let ok (L : T) := List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L ∧
  (∀ r ∈ L, 2 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x) ∧ (∀ r ∈ L, r.1 = 2 → r.2 = [] ∨ ∃ w ∈ L, 3 ≤ w.1 ∧ r.2.length ≤ w.2.length + 1)
 let n2 (L : T) := L.countP (fun z => z.1 == 2 && !z.2.isEmpty)
 let ms (L : T) := ((L.map (fun r => r.1 + r.2.sum) : Multiset ℕ), (L.map (fun r => (r.2 : Multiset ℕ))).sum)
 let bs := (bF.map (·.1)).sum; let bH := bF.headD (0, []); let cH := cF.headD (0, [])
 let bL := bF.getLastD (0, []); let cL := cF.getLastD (0, [])
 4≤M→2≤p→p≤q→3≤q→q≤t→1≤b₁→1≤c₁→cF.length=M→ ok bF→ ok cF→3≤bH.1→3≤cH.1→
 (∀ r ∈ bF, r.2 ≠ [] → bH.1 ≤ r.1 + cL.1) → (∀ r ∈ cF, r.2 ≠ [] → cH.1 ≤ r.1 + bL.1) →
 bs=2*M+1+sr+c₁→bs+b₁=(cF.map (·.1)).sum+c₁→p+q+t=2*M+1+df bF+df cF+b₁+c₁→
 3+sr+df bF≤M+b₁→3+sr+df cF≤M+c₁→
 (((bF.map (·.1-2)).zip (cF.map (·.1-2))).map (fun v=>min v.1 v.2)).sum-1<sr→
 bH.1≤4→bH.1≤cH.1→(n2 bF=0∨n2 cF=0)→
 (∀ z ∈ bF, z.1 = 2 → z.2 ≠ [] → bH.1 = 2 + cL.1 → z.2.length ≤ bH.2.length + 1) →
 (∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → cH.1 = 2 + bL.1 → z.2.length ≤ cH.2.length + 1) →
 (5≤cH.1→3+sr+2*n2 cF≤M+c₁)→(0<n2 cF→∀ w ∈ bF, w.2 ≠ [] → cH.1 ≤ w.1 + 1 ∨ cH.1 ≤ bH.1)→
 (5≤cH.1→bL.1=2→cL.1=2→bL.2 = []→cL.2 = []→(bF.tail.headD (0, [])).1<4)→
 (bH.1 = 3 ∧ cH.1 = 4 ∧ ∃ r ∈ bF, r.1 = 2)→
 ∃ x y z : Perm (Fin (p+q+t+sr+ds bF+ds cF)),
  fullCycleType x=t::ₘp::ₘq::ₘreplicate (sr+ds bF+ds cF) 1∧
  fullCycleType y=(ms bF).1+(ms cF).2+replicate b₁ 1∧
  fullCycleType z=(ms cF).1+(ms bF).2+replicate c₁ 1∧x*y*z=1∧Transitive x y z

/-- F3-A head_le4 branch 3: b3_cge5, b4_cge4_yc3, or b4_c5_xb4_flip. -/
def H3 : Prop :=
 ∀ (p q t sr b₁ c₁ : ℕ) (bF cF : List (ℕ × List ℕ)),
 let M:=bF.length; let T:=List (ℕ × List ℕ)
 let ds (L:T):=(L.map (fun r=>(r.2.map (·-1)).sum)).sum; let df (L:T):=(L.map (·.2.length)).sum
 let ok (L : T) := List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L ∧
  (∀ r ∈ L, 2 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x) ∧ (∀ r ∈ L, r.1 = 2 → r.2 = [] ∨ ∃ w ∈ L, 3 ≤ w.1 ∧ r.2.length ≤ w.2.length + 1)
 let n2 (L : T) := L.countP (fun z => z.1 == 2 && !z.2.isEmpty)
 let ms (L : T) := ((L.map (fun r => r.1 + r.2.sum) : Multiset ℕ), (L.map (fun r => (r.2 : Multiset ℕ))).sum)
 let bs := (bF.map (·.1)).sum; let bH := bF.headD (0, []); let cH := cF.headD (0, [])
 let bL := bF.getLastD (0, []); let cL := cF.getLastD (0, [])
 4≤M→2≤p→p≤q→3≤q→q≤t→1≤b₁→1≤c₁→cF.length=M→ ok bF→ ok cF→3≤bH.1→3≤cH.1→
 (∀ r ∈ bF, r.2 ≠ [] → bH.1 ≤ r.1 + cL.1) → (∀ r ∈ cF, r.2 ≠ [] → cH.1 ≤ r.1 + bL.1) →
 bs=2*M+1+sr+c₁→bs+b₁=(cF.map (·.1)).sum+c₁→p+q+t=2*M+1+df bF+df cF+b₁+c₁→
 3+sr+df bF≤M+b₁→3+sr+df cF≤M+c₁→
 (((bF.map (·.1-2)).zip (cF.map (·.1-2))).map (fun v=>min v.1 v.2)).sum-1<sr→
 bH.1≤4→bH.1≤cH.1→(n2 bF=0∨n2 cF=0)→
 (∀ z ∈ bF, z.1 = 2 → z.2 ≠ [] → bH.1 = 2 + cL.1 → z.2.length ≤ bH.2.length + 1) →
 (∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → cH.1 = 2 + bL.1 → z.2.length ≤ cH.2.length + 1) →
 (5≤cH.1→3+sr+2*n2 cF≤M+c₁)→(0<n2 cF→∀ w ∈ bF, w.2 ≠ [] → cH.1 ≤ w.1 + 1 ∨ cH.1 ≤ bH.1)→
 (5≤cH.1→bL.1=2→cL.1=2→bL.2 = []→cL.2 = []→(bF.tail.headD (0, [])).1<4)→
 (bH.1=3∧5≤cH.1∨bH.1=4∧5≤cH.1∧3≤cL.1∨bH.1=4∧cH.1=5∧cL.1=2∧0<n2 cF∧bL.1=4)→
 ∃ x y z : Perm (Fin (p+q+t+sr+ds bF+ds cF)),
  fullCycleType x=t::ₘp::ₘq::ₘreplicate (sr+ds bF+ds cF) 1∧
  fullCycleType y=(ms bF).1+(ms cF).2+replicate b₁ 1∧
  fullCycleType z=(ms cF).1+(ms bF).2+replicate c₁ 1∧x*y*z=1∧Transitive x y z

/-- F3-A head_le4 branch 4: remaining bH = 4, cH >= 5, cL = 2 states. -/
def H4 : Prop :=
 ∀ (p q t sr b₁ c₁ : ℕ) (bF cF : List (ℕ × List ℕ)),
 let M:=bF.length; let T:=List (ℕ × List ℕ)
 let ds (L:T):=(L.map (fun r=>(r.2.map (·-1)).sum)).sum; let df (L:T):=(L.map (·.2.length)).sum
 let ok (L : T) := List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L ∧
  (∀ r ∈ L, 2 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x) ∧ (∀ r ∈ L, r.1 = 2 → r.2 = [] ∨ ∃ w ∈ L, 3 ≤ w.1 ∧ r.2.length ≤ w.2.length + 1)
 let n2 (L : T) := L.countP (fun z => z.1 == 2 && !z.2.isEmpty)
 let ms (L : T) := ((L.map (fun r => r.1 + r.2.sum) : Multiset ℕ), (L.map (fun r => (r.2 : Multiset ℕ))).sum)
 let bs := (bF.map (·.1)).sum; let bH := bF.headD (0, []); let cH := cF.headD (0, [])
 let bL := bF.getLastD (0, []); let cL := cF.getLastD (0, [])
 4≤M→2≤p→p≤q→3≤q→q≤t→1≤b₁→1≤c₁→cF.length=M→ ok bF→ ok cF→3≤bH.1→3≤cH.1→
 (∀ r ∈ bF, r.2 ≠ [] → bH.1 ≤ r.1 + cL.1) → (∀ r ∈ cF, r.2 ≠ [] → cH.1 ≤ r.1 + bL.1) →
 bs=2*M+1+sr+c₁→bs+b₁=(cF.map (·.1)).sum+c₁→p+q+t=2*M+1+df bF+df cF+b₁+c₁→
 3+sr+df bF≤M+b₁→3+sr+df cF≤M+c₁→
 (((bF.map (·.1-2)).zip (cF.map (·.1-2))).map (fun v=>min v.1 v.2)).sum-1<sr→
 bH.1≤4→bH.1≤cH.1→(n2 bF=0∨n2 cF=0)→
 (∀ z ∈ bF, z.1 = 2 → z.2 ≠ [] → bH.1 = 2 + cL.1 → z.2.length ≤ bH.2.length + 1) →
 (∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → cH.1 = 2 + bL.1 → z.2.length ≤ cH.2.length + 1) →
 (5≤cH.1→3+sr+2*n2 cF≤M+c₁)→(0<n2 cF→∀ w ∈ bF, w.2 ≠ [] → cH.1 ≤ w.1 + 1 ∨ cH.1 ≤ bH.1)→
 (5≤cH.1→bL.1=2→cL.1=2→bL.2 = []→cL.2 = []→(bF.tail.headD (0, [])).1<4)→
 (bH.1=4∧5≤cH.1∧cL.1=2∧¬(cH.1=5∧0<n2 cF∧bL.1=4))→
 ∃ x y z : Perm (Fin (p+q+t+sr+ds bF+ds cF)),
  fullCycleType x=t::ₘp::ₘq::ₘreplicate (sr+ds bF+ds cF) 1∧
  fullCycleType y=(ms bF).1+(ms cF).2+replicate b₁ 1∧
  fullCycleType z=(ms cF).1+(ms bF).2+replicate c₁ 1∧x*y*z=1∧Transitive x y z

section

private lemma list_sum_zero_of_all_zero (L : List ℕ) (h : ∀ x ∈ L, x = 0) : L.sum = 0 := by
  induction L with | nil => rfl | cons a r ih => simp [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private lemma list_zip_min_zero_left (xs ys : List ℕ) (h : ∀ x ∈ xs, x = 0) :
    ((xs.zip ys).map (fun v => min v.1 v.2)).sum = 0 := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a r ih =>
    cases ys with
    | nil => rfl
    | cons b s =>
      simp [h a (by simp), ih s (fun x hx => h x (by simp [hx]))]

private lemma list_zip_min_zero_right (xs ys : List ℕ) (h : ∀ y ∈ ys, y = 0) :
    ((xs.zip ys).map (fun v => min v.1 v.2)).sum = 0 := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a r ih =>
    cases ys with
    | nil => rfl
    | cons b s =>
      simp [h b (by simp), ih s (fun y hy => h y (by simp [hy]))]

private lemma zip_min_sum_desc01 (xs ys : List ℕ)
    (hxs : List.Pairwise (· ≥ ·) xs) (hys : List.Pairwise (· ≥ ·) ys)
    (hx1 : ∀ x ∈ xs, x ≤ 1) (hy1 : ∀ y ∈ ys, y ≤ 1) :
    ((xs.zip ys).map (fun v => min v.1 v.2)).sum = min xs.sum ys.sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons a r ih =>
    cases ys with
    | nil => simp
    | cons b s =>
      rw [List.pairwise_cons] at hxs hys
      have ha1 := hx1 a (by simp); have hb1 := hy1 b (by simp)
      by_cases ha0 : a = 0
      · subst ha0
        have hr0 : ∀ x ∈ r, x = 0 := fun x hx => Nat.le_zero.mp (hxs.1 x hx)
        have hxs0 : ∀ x ∈ (0 :: r), x = 0 := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h; rfl; exact hr0 x h
        rw [list_zip_min_zero_left _ _ hxs0, list_sum_zero_of_all_zero _ hxs0]; simp
      · by_cases hb0 : b = 0
        · subst hb0
          have hs0 : ∀ y ∈ s, y = 0 := fun y hy => Nat.le_zero.mp (hys.1 y hy)
          have hys0 : ∀ y ∈ (0 :: s), y = 0 := fun y hy => by
            rcases List.mem_cons.mp hy with rfl | h; rfl; exact hs0 y h
          rw [list_zip_min_zero_right _ _ hys0, list_sum_zero_of_all_zero _ hys0]; simp
        · have ha : a = 1 := by clear * - ha1 ha0; omega
          have hb : b = 1 := by clear * - hb1 hb0; omega
          subst ha; subst hb
          simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, min_self]
          rw [ih s hxs.2 hys.2 (fun x hx => hx1 x (by simp [hx])) (fun y hy => hy1 y (by simp [hy]))]
          clear * -; omega

private lemma list_sum_sub2_add (L : List (ℕ × List ℕ)) (h2 : ∀ r ∈ L, 2 ≤ r.1) :
    (L.map (·.1 - 2)).sum + 2 * L.length = (L.map (·.1)).sum := by
  induction L with
  | nil => simp
  | cons a r ih =>
    have ha := h2 a (by simp)
    have hr := ih (fun x hx => h2 x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hr ⊢
    clear * - ha hr; omega

private lemma list_pw_sub2 (L : List (ℕ × List ℕ))
    (hpw : List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L) :
    List.Pairwise (· ≥ ·) (L.map (·.1 - 2)) := by
  induction L with
  | nil => simp
  | cons a r ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun x hx => ?_, ih hpw.2⟩
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    have h := hpw.1 u hu
    clear * - h; omega

private lemma headD_dom_ge (L : List (ℕ × List ℕ))
    (hpw : List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L) :
    ∀ r ∈ L, r.1 ≤ (L.headD (0, [])).1 := by
  cases L with
  | nil => intro r hr; simp at hr
  | cons a tl =>
    rw [List.pairwise_cons] at hpw
    intro r hr; rcases List.mem_cons.mp hr with rfl | htl
    · exact le_rfl
    · have h := hpw.1 r htl; simp only [List.headD_cons]; clear * - h; omega

private lemma getLastD_ge2 (L : List (ℕ × List ℕ)) (hL : 0 < L.length) (h2 : ∀ r ∈ L, 2 ≤ r.1) :
    2 ≤ (L.getLastD (0, [])).1 := by
  induction L with
  | nil => simp at hL
  | cons a tl ih =>
    cases tl with
    | nil => exact h2 a (by simp)
    | cons b tl2 => exact ih (by simp) (fun r hr => h2 r (by simp [hr]))

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  dsimp only [H1, H2, H3, H4] at h1 h2 h3 h4
  intro p q t sr b₁ c₁ bF cF
  dsimp only
  intro hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
    hbH4 hble hone2 hbd2t hcd2t h5c hc2g hcl4
  by_cases hb3 : (bF.headD (0, [])).1 = 3
  · by_cases hc3 : (cF.headD (0, [])).1 = 3
    · exfalso
      have hbdom : ∀ r ∈ bF, r.1 ≤ 3 := fun r hr => by have := headD_dom_ge bF hokb.1 r hr; clear * - this hb3; omega
      have hcdom : ∀ r ∈ cF, r.1 ≤ 3 := fun r hr => by have := headD_dom_ge cF hokc.1 r hr; clear * - this hc3; omega
      have hzm := zip_min_sum_desc01 (bF.map (·.1 - 2)) (cF.map (·.1 - 2))
        (list_pw_sub2 bF hokb.1) (list_pw_sub2 cF hokc.1)
        (fun x hx => by rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩; have := hbdom r hr; clear * - this; omega)
        (fun y hy => by rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩; have := hcdom r hr; clear * - this; omega)
      have hbs := list_sum_sub2_add bF (fun r hr => (hokb.2.1 r hr).1)
      have hcs := list_sum_sub2_add cF (fun r hr => (hokc.2.1 r hr).1)
      rw [hzm] at hover; rw [hcFl] at hcs
      clear * - hover hbs hcs hs1 hs2 hb1 hc1; omega
    · by_cases hc4 : (cF.headD (0, [])).1 = 4
      · by_cases hall3 : ∀ r ∈ bF, r.1 = 3
        · exact h1 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
            hbH4 hble hone2 hbd2t hcd2t h5c hc2g hcl4 (Or.inr ⟨hb3, hc4, hall3⟩)
        · have hex2 : ∃ r ∈ bF, r.1 = 2 := by
            by_contra hno; apply hall3; intro r hr
            have hge := (hokb.2.1 r hr).1; have hle := headD_dom_ge bF hokb.1 r hr
            have hne2 : r.1 ≠ 2 := fun h => hno ⟨r, hr, h⟩
            clear * - hge hle hb3 hne2; omega
          exact h2 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
            hbH4 hble hone2 hbd2t hcd2t h5c hc2g hcl4 ⟨hb3, hc4, hex2⟩
      · have hc5 : 5 ≤ (cF.headD (0, [])).1 := by clear * - hcH3 hc3 hc4; omega
        exact h3 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
          hbH4 hble hone2 hbd2t hcd2t h5c hc2g hcl4 (Or.inl ⟨hb3, hc5⟩)
  · have hb4 : (bF.headD (0, [])).1 = 4 := by clear * - hbH3 hbH4 hb3; omega
    by_cases hc4 : (cF.headD (0, [])).1 = 4
    · exact h1 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
        hbH4 hble hone2 hbd2t hcd2t h5c hc2g hcl4 (Or.inl ⟨hb4, hc4⟩)
    · have hc5 : 5 ≤ (cF.headD (0, [])).1 := by clear * - hb4 hble hc4; omega
      by_cases hcL3 : 3 ≤ (cF.getLastD (0, [])).1
      · exact h3 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
          hbH4 hble hone2 hbd2t hcd2t h5c hc2g hcl4 (Or.inr (Or.inl ⟨hb4, hc5, hcL3⟩))
      · have hcL2 : (cF.getLastD (0, [])).1 = 2 := by
          have h2 := getLastD_ge2 cF (by clear * - hM4 hcFl; omega) (fun r hr => (hokc.2.1 r hr).1)
          clear * - h2 hcL3; omega
        by_cases hsp : (cF.headD (0, [])).1 = 5 ∧ 0 < cF.countP (fun z => z.1 == 2 && !z.2.isEmpty) ∧ (bF.getLastD (0, [])).1 = 4
        · exact h3 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
            hbH4 hble hone2 hbd2t hcd2t h5c hc2g hcl4 (Or.inr (Or.inr ⟨hb4, hsp.1, hcL2, hsp.2.1, hsp.2.2⟩))
        · exact h4 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
            hbH4 hble hone2 hbd2t hcd2t h5c hc2g hcl4 ⟨hb4, hc5, hcL2, hsp⟩

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
