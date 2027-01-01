import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1
-- Credit: @pokemonlover1234

/-!
# F3-A H4.R1.H1 2-Way Flat Split (drain_clean vs fam1)

Splits `H4.R1.H1` cleanly into two disjoint flat subgoals:
1. `H1`: `drain_clean` (`dcn cF bF ∨ dcn bF cF`).
2. `H2`: `fam1` (`¬dcn cF bF ∧ ¬dcn bF cF ∧ cL.1 = 2 ∧ n2 cF = 0 ∧ bL.1 + 3 ≤ bH.1`).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1

open Equiv Equiv.Perm
open Multiset (replicate)
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- F3-A H4.R1.H1 branch 1: drain_clean (dcn cF bF or dcn bF cF). -/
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
 let dcn (X Y : T) := let x := (X.getLastD (0, [])).1; let y := (Y.getLastD (0, [])).1
  x < y ∧ 1 + sr + X.countP (fun z => z.1 == x && !z.2.isEmpty) ≤ M * (x - 1) + X.countP (fun z => z.1 == x && z.2.isEmpty) * (y - x - 1)
 4≤M→2≤p→p≤q→3≤q→q≤t→1≤b₁→1≤c₁→cF.length=M→ ok bF→ ok cF→3≤bH.1→3≤cH.1→
 (∀ r ∈ bF, r.2 ≠ [] → bH.1 ≤ r.1 + cL.1) → (∀ r ∈ cF, r.2 ≠ [] → cH.1 ≤ r.1 + bL.1) →
 bs=2*M+1+sr+c₁→bs+b₁=(cF.map (·.1)).sum+c₁→p+q+t=2*M+1+df bF+df cF+b₁+c₁→
 3+sr+df bF≤M+b₁→3+sr+df cF≤M+c₁→
 (((bF.map (·.1-2)).zip (cF.map (·.1-2))).map (fun v=>min v.1 v.2)).sum-1<sr→
 5≤bH.1→5≤cH.1→3≤bL.1→
 (∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → cH.1 = 2 + bL.1 → z.2.length ≤ cH.2.length + 1) →
 3+sr+2*n2 cF≤M+c₁→
 (bL.2 ≠ [] ∨ cL.2 ≠ [] ∨ bH.1 < bL.1 + cL.1 ∨ (bH.1 = bL.1 + cL.1 ∧ (bF.tail.headD (0, [])).1 < bH.1) ∨ cH.1 < bL.1 + cL.1 ∨ (cH.1 = bL.1 + cL.1 ∧ (cF.tail.headD (0, [])).1 < cH.1)) →
 (dcn cF bF ∨ dcn bF cF) →
 ∃ x y z:Perm (Fin (p+q+t+sr+ds bF+ds cF)),
  fullCycleType x=t::ₘp::ₘq::ₘreplicate (sr+ds bF+ds cF) 1∧
  fullCycleType y=(ms bF).1+(ms cF).2+replicate b₁ 1∧
  fullCycleType z=(ms cF).1+(ms bF).2+replicate c₁ 1∧x*y*z=1∧Transitive x y z

/-- F3-A H4.R1.H1 branch 2: fam1 (non-drain, cL = 2, clean deg-2 in cF, bL + 3 <= bH). -/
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
 let dcn (X Y : T) := let x := (X.getLastD (0, [])).1; let y := (Y.getLastD (0, [])).1
  x < y ∧ 1 + sr + X.countP (fun z => z.1 == x && !z.2.isEmpty) ≤ M * (x - 1) + X.countP (fun z => z.1 == x && z.2.isEmpty) * (y - x - 1)
 4≤M→2≤p→p≤q→3≤q→q≤t→1≤b₁→1≤c₁→cF.length=M→ ok bF→ ok cF→3≤bH.1→3≤cH.1→
 (∀ r ∈ bF, r.2 ≠ [] → bH.1 ≤ r.1 + cL.1) → (∀ r ∈ cF, r.2 ≠ [] → cH.1 ≤ r.1 + bL.1) →
 bs=2*M+1+sr+c₁→bs+b₁=(cF.map (·.1)).sum+c₁→p+q+t=2*M+1+df bF+df cF+b₁+c₁→
 3+sr+df bF≤M+b₁→3+sr+df cF≤M+c₁→
 (((bF.map (·.1-2)).zip (cF.map (·.1-2))).map (fun v=>min v.1 v.2)).sum-1<sr→
 5≤bH.1→5≤cH.1→3≤bL.1→
 (∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → cH.1 = 2 + bL.1 → z.2.length ≤ cH.2.length + 1) →
 3+sr+2*n2 cF≤M+c₁→
 (bL.2 ≠ [] ∨ cL.2 ≠ [] ∨ bH.1 < bL.1 + cL.1 ∨ (bH.1 = bL.1 + cL.1 ∧ (bF.tail.headD (0, [])).1 < bH.1) ∨ cH.1 < bL.1 + cL.1 ∨ (cH.1 = bL.1 + cL.1 ∧ (cF.tail.headD (0, [])).1 < cH.1)) →
 (¬dcn cF bF ∧ ¬dcn bF cF ∧ cL.1 = 2 ∧ n2 cF = 0 ∧ bL.1 + 3 ≤ bH.1) →
 ∃ x y z:Perm (Fin (p+q+t+sr+ds bF+ds cF)),
  fullCycleType x=t::ₘp::ₘq::ₘreplicate (sr+ds bF+ds cF) 1∧
  fullCycleType y=(ms bF).1+(ms cF).2+replicate b₁ 1∧
  fullCycleType z=(ms cF).1+(ms bF).2+replicate c₁ 1∧x*y*z=1∧Transitive x y z

theorem main : H1 → H2 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p q t sr b₁ c₁ bF cF
  dsimp only
  intro hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
    hbH5 hcH5 hbL3 hcd2t h5c hcl hbr
  let dcn (X Y : List (ℕ × List ℕ)) : Prop :=
    let x := (X.getLastD (0, [])).1; let y := (Y.getLastD (0, [])).1
    x < y ∧ 1 + sr + X.countP (fun z => z.1 == x && !z.2.isEmpty) ≤
      bF.length * (x - 1) + X.countP (fun z => z.1 == x && z.2.isEmpty) * (y - x - 1)
  by_cases hdc1 : dcn cF bF
  · exact h1 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
      hbH5 hcH5 hbL3 hcd2t h5c hcl (Or.inl hdc1)
  · by_cases hdc2 : dcn bF cF
    · exact h1 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
        hbH5 hcH5 hbL3 hcd2t h5c hcl (Or.inr hdc2)
    · rcases hbr with h | h | h
      · exact absurd h hdc1
      · exact absurd h hdc2
      · exact h2 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
          hbH5 hcH5 hbL3 hcd2t h5c hcl ⟨hdc1, hdc2, h⟩

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
