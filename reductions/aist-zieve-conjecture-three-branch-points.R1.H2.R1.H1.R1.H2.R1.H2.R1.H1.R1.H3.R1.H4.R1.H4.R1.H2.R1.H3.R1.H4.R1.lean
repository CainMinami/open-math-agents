import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1
-- Credit: @pokemonlover1234

/-!
# F3-A head_le4 Branch 4 (b0 = 4, c0 >= 5, cL = 2) 3-Way Flat Split

Splits `H3.R1.H4` into three disjoint flat subgoals:
1. `H1`: `b4_c6_xb4` (`0 < n2 cF, bL = 4, cH = 6`) or `b4_c5_db2_flip` (pure `box` branch).
2. `H2`: `b4_c5_xb3` (`0 < n2 cF, bL = 3, cH = 5`).
3. `H3`: `b4_cge5_clean2` (`n2 cF = 0`, non-`db2_flip`).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1

open Equiv Equiv.Perm
open Multiset (replicate)
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- F3-A H3.R1.H4 branch 1: b4_c6_xb4 or b4_c5_db2_flip. -/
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
 bH.1=4→5≤cH.1→cL.1=2→(n2 bF=0∨n2 cF=0)→
 (∀ z ∈ bF, z.1 = 2 → z.2 ≠ [] → bH.1 = 2 + cL.1 → z.2.length ≤ bH.2.length + 1) →
 (∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → cH.1 = 2 + bL.1 → z.2.length ≤ cH.2.length + 1) →
 3+sr+2*n2 cF≤M+c₁→(0<n2 cF→∀ w ∈ bF, w.2 ≠ [] → cH.1 ≤ w.1 + 1 ∨ cH.1 ≤ bH.1)→
 (bL.1=2→bL.2 = []→cL.2 = []→(bF.tail.headD (0, [])).1<4)→
 (0<n2 cF∧bL.1=4∧cH.1=6∨n2 cF=0∧cH.1=5∧bL.1=2∧bL.2 ≠ []∧bF.countP (fun z=>decide (3≤z.1))≤cF.countP (fun z=>decide (3≤z.1)))→
 ∃ x y z : Perm (Fin (p+q+t+sr+ds bF+ds cF)),
  fullCycleType x=t::ₘp::ₘq::ₘreplicate (sr+ds bF+ds cF) 1∧
  fullCycleType y=(ms bF).1+(ms cF).2+replicate b₁ 1∧
  fullCycleType z=(ms cF).1+(ms bF).2+replicate c₁ 1∧x*y*z=1∧Transitive x y z

/-- F3-A H3.R1.H4 branch 2: b4_c5_xb3. -/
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
 bH.1=4→5≤cH.1→cL.1=2→(n2 bF=0∨n2 cF=0)→
 (∀ z ∈ bF, z.1 = 2 → z.2 ≠ [] → bH.1 = 2 + cL.1 → z.2.length ≤ bH.2.length + 1) →
 (∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → cH.1 = 2 + bL.1 → z.2.length ≤ cH.2.length + 1) →
 3+sr+2*n2 cF≤M+c₁→(0<n2 cF→∀ w ∈ bF, w.2 ≠ [] → cH.1 ≤ w.1 + 1 ∨ cH.1 ≤ bH.1)→
 (bL.1=2→bL.2 = []→cL.2 = []→(bF.tail.headD (0, [])).1<4)→
 (0<n2 cF∧bL.1=3∧cH.1=5)→
 ∃ x y z : Perm (Fin (p+q+t+sr+ds bF+ds cF)),
  fullCycleType x=t::ₘp::ₘq::ₘreplicate (sr+ds bF+ds cF) 1∧
  fullCycleType y=(ms bF).1+(ms cF).2+replicate b₁ 1∧
  fullCycleType z=(ms cF).1+(ms bF).2+replicate c₁ 1∧x*y*z=1∧Transitive x y z

/-- F3-A H3.R1.H4 branch 3: b4_cge5_clean2. -/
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
 bH.1=4→5≤cH.1→cL.1=2→(n2 bF=0∨n2 cF=0)→
 (∀ z ∈ bF, z.1 = 2 → z.2 ≠ [] → bH.1 = 2 + cL.1 → z.2.length ≤ bH.2.length + 1) →
 (∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → cH.1 = 2 + bL.1 → z.2.length ≤ cH.2.length + 1) →
 3+sr+2*n2 cF≤M+c₁→(0<n2 cF→∀ w ∈ bF, w.2 ≠ [] → cH.1 ≤ w.1 + 1 ∨ cH.1 ≤ bH.1)→
 (bL.1=2→bL.2 = []→cL.2 = []→(bF.tail.headD (0, [])).1<4)→
 (n2 cF=0∧¬(cH.1=5∧bL.1=2∧bL.2 ≠ []∧bF.countP (fun z=>decide (3≤z.1))≤cF.countP (fun z=>decide (3≤z.1))))→
 ∃ x y z : Perm (Fin (p+q+t+sr+ds bF+ds cF)),
  fullCycleType x=t::ₘp::ₘq::ₘreplicate (sr+ds bF+ds cF) 1∧
  fullCycleType y=(ms bF).1+(ms cF).2+replicate b₁ 1∧
  fullCycleType z=(ms cF).1+(ms bF).2+replicate c₁ 1∧x*y*z=1∧Transitive x y z

section

private lemma countP_pos_exists {α : Type*} (L : List α) (p : α → Bool) (h : 0 < L.countP p) :
    ∃ x ∈ L, p x = true := by
  induction L with
  | nil => simp at h
  | cons a r ih =>
    simp only [List.countP_cons] at h
    cases ha : p a
    · simp only [ha] at h; rcases ih h with ⟨x, hx, hpx⟩; exact ⟨x, List.mem_cons_of_mem a hx, hpx⟩
    · exact ⟨a, List.mem_cons_self, ha⟩

private lemma getLastD_mem {α : Type*} (L : List α) (d : α) (h : 0 < L.length) :
    L.getLastD d ∈ L := by
  induction L with
  | nil => simp at h
  | cons a r ih =>
    cases r with
    | nil => exact List.mem_cons_self
    | cons b s => exact List.mem_cons_of_mem a (ih (by simp))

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

end

theorem main : H1 → H2 → H3 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3
  dsimp only [H1, H2, H3] at h1 h2 h3
  intro p q t sr b₁ c₁ bF cF
  dsimp only
  intro hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
    hbH4 hble hone2 hbd2t hcd2t h5c hc2g hcl4 hbr
  rcases hbr with ⟨hb4, hc5, hcL2, hnot5⟩
  by_cases hn0 : cF.countP (fun z => z.1 == 2 && !z.2.isEmpty) = 0
  · by_cases hdb2 : (cF.headD (0, [])).1 = 5 ∧ (bF.getLastD (0, [])).1 = 2 ∧ (bF.getLastD (0, [])).2 ≠ [] ∧
        bF.countP (fun z => decide (3 ≤ z.1)) ≤ cF.countP (fun z => decide (3 ≤ z.1))
    · exact h1 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
        hb4 hc5 hcL2 hone2 hbd2t hcd2t (h5c hc5) hc2g (fun h1 h2 h3 => hcl4 hc5 h1 hcL2 h2 h3) (Or.inr ⟨hn0, hdb2⟩)
    · exact h3 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
        hb4 hc5 hcL2 hone2 hbd2t hcd2t (h5c hc5) hc2g (fun h1 h2 h3 => hcl4 hc5 h1 hcL2 h2 h3) ⟨hn0, hdb2⟩
  · have hn_pos : 0 < cF.countP (fun z => z.1 == 2 && !z.2.isEmpty) := by clear * - hn0; omega
    rcases countP_pos_exists cF _ hn_pos with ⟨z0, hz0, hzp⟩
    have hz0_2 : z0.1 = 2 := by simpa using (Bool.and_eq_true _ _ |>.mp hzp).1
    have hz0_ne : z0.2 ≠ [] := by
      have hne := (Bool.and_eq_true _ _ |>.mp hzp).2
      cases h2 : z0.2 with | nil => simp [h2] at hne | cons _ _ => simp
    have hgap := hcgap z0 hz0 hz0_ne
    have hbL_le4 : (bF.getLastD (0, [])).1 ≤ 4 := by
      have := headD_dom_ge bF hokb.1 _ (getLastD_mem bF (0, []) (by clear * - hM4; omega))
      clear * - this hb4; omega
    by_cases hbL4 : (bF.getLastD (0, [])).1 = 4
    · have hc6 : (cF.headD (0, [])).1 = 6 := by
        have hc_ne5 : (cF.headD (0, [])).1 ≠ 5 := fun h5 => hnot5 ⟨h5, hn_pos, hbL4⟩
        clear * - hgap hz0_2 hbL4 hc5 hc_ne5; omega
      exact h1 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
        hb4 hc5 hcL2 hone2 hbd2t hcd2t (h5c hc5) hc2g (fun h1 h2 h3 => hcl4 hc5 h1 hcL2 h2 h3) (Or.inl ⟨hn_pos, hbL4, hc6⟩)
    · have hbL3 : (bF.getLastD (0, [])).1 = 3 := by clear * - hgap hz0_2 hc5 hbL_le4 hbL4; omega
      have hc5eq : (cF.headD (0, [])).1 = 5 := by clear * - hgap hz0_2 hc5 hbL3; omega
      exact h2 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
        hb4 hc5 hcL2 hone2 hbd2t hcd2t (h5c hc5) hc2g (fun h1 h2 h3 => hcl4 hc5 h1 hcL2 h2 h3) ⟨hn_pos, hbL3, hc5eq⟩

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
