import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1
-- Credit: @pokemonlover1234

/-!
# F3-A ge5 Branch 3 (cL = 2, dirty deg-2 in cF) 3-Way Flat Split

Splits `H4.R1.H3` into three disjoint flat subgoals matching `s5_originA1_F3A_ge5_2ge3`:
1. `H1`: `dirty2` branch.
2. `H2`: `clean2` branch (`clean2_yc4_B2`, `clean2_yc3_k2`, `clean2_yc3_cnt4`, pure `dmge3`).
3. `H3`: `fam1_yc3` branch (pure `dmge3`).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1

open Equiv Equiv.Perm
open Multiset (replicate)
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- F3-A H4.R1.H3 branch 1: dirty2. -/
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
 let dc := (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1
 let c2 := cF.countP (·.1 == 2); let cnt4 := (bF.zip cF).countP (fun v => decide (v.1.1 < v.2.1 ∧ 4 ≤ v.2.1))
 4≤M→2≤p→p≤q→3≤q→q≤t→1≤b₁→1≤c₁→cF.length=M→ ok bF→ ok cF→3≤bH.1→3≤cH.1→
 (∀ r ∈ bF, r.2 ≠ [] → bH.1 ≤ r.1 + cL.1) → (∀ r ∈ cF, r.2 ≠ [] → cH.1 ≤ r.1 + bL.1) →
 bs=2*M+1+sr+c₁→bs+b₁=(cF.map (·.1)).sum+c₁→p+q+t=2*M+1+df bF+df cF+b₁+c₁→
 3+sr+df bF≤M+b₁→3+sr+df cF≤M+c₁→dc<sr→5≤bH.1→5≤cH.1→3≤bL.1→cL.1=2→0<n2 cF→
 (∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → cH.1 = 2 + bL.1 → z.2.length ≤ cH.2.length + 1) → 3+sr+2*n2 cF≤M+c₁→
 (bL.2 ≠ [] ∨ cL.2 ≠ [] ∨ bH.1 < bL.1 + cL.1 ∨ (bH.1 = bL.1 + cL.1 ∧ (bF.tail.headD (0, [])).1 < bH.1) ∨ cH.1 < bL.1 + cL.1 ∨ (cH.1 = bL.1 + cL.1 ∧ (cF.tail.headD (0, [])).1 < cH.1)) →
 ¬(1 + sr + n2 cF ≤ M + cF.countP (fun z => z.1 == 2 && z.2.isEmpty) * (bL.1 - 3)) →
 (bH.1≤bL.1+2∨5≤bL.1∨bL.1=4∧(sr-dc≤c2∨c₁≤M+2)∨bL.1=3∧sr-dc≤c2∧(cL.2 = []∨sr-dc≤cnt4))→
 ∃ x y z : Perm (Fin (p+q+t+sr+ds bF+ds cF)),
  fullCycleType x=t::ₘp::ₘq::ₘreplicate (sr+ds bF+ds cF) 1∧
  fullCycleType y=(ms bF).1+(ms cF).2+replicate b₁ 1∧
  fullCycleType z=(ms cF).1+(ms bF).2+replicate c₁ 1∧x*y*z=1∧Transitive x y z

/-- F3-A H4.R1.H3 branch 2: clean2_yc4_B2 / clean2_yc3_k2 / clean2_yc3_cnt4. -/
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
 let dc := (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1
 let c2 := cF.countP (·.1 == 2); let cnt4 := (bF.zip cF).countP (fun v => decide (v.1.1 < v.2.1 ∧ 4 ≤ v.2.1))
 4≤M→2≤p→p≤q→3≤q→q≤t→1≤b₁→1≤c₁→cF.length=M→ ok bF→ ok cF→3≤bH.1→3≤cH.1→
 (∀ r ∈ bF, r.2 ≠ [] → bH.1 ≤ r.1 + cL.1) → (∀ r ∈ cF, r.2 ≠ [] → cH.1 ≤ r.1 + bL.1) →
 bs=2*M+1+sr+c₁→bs+b₁=(cF.map (·.1)).sum+c₁→p+q+t=2*M+1+df bF+df cF+b₁+c₁→
 3+sr+df bF≤M+b₁→3+sr+df cF≤M+c₁→dc<sr→5≤bH.1→5≤cH.1→3≤bL.1→cL.1=2→0<n2 cF→
 (∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → cH.1 = 2 + bL.1 → z.2.length ≤ cH.2.length + 1) → 3+sr+2*n2 cF≤M+c₁→
 (bL.2 ≠ [] ∨ cL.2 ≠ [] ∨ bH.1 < bL.1 + cL.1 ∨ (bH.1 = bL.1 + cL.1 ∧ (bF.tail.headD (0, [])).1 < bH.1) ∨ cH.1 < bL.1 + cL.1 ∨ (cH.1 = bL.1 + cL.1 ∧ (cF.tail.headD (0, [])).1 < cH.1)) →
 ¬(1 + sr + n2 cF ≤ M + cF.countP (fun z => z.1 == 2 && z.2.isEmpty) * (bL.1 - 3)) →
 (bL.1+3≤bH.1∧(bL.1=4∧c2<sr-dc∧M+3≤c₁∨bL.1=3∧cL.2 ≠ []∧(c2<sr-dc∨cnt4<sr-dc)))→
 ∃ x y z : Perm (Fin (p+q+t+sr+ds bF+ds cF)),
  fullCycleType x=t::ₘp::ₘq::ₘreplicate (sr+ds bF+ds cF) 1∧
  fullCycleType y=(ms bF).1+(ms cF).2+replicate b₁ 1∧
  fullCycleType z=(ms cF).1+(ms bF).2+replicate c₁ 1∧x*y*z=1∧Transitive x y z

/-- F3-A H4.R1.H3 branch 3: fam1_yc3. -/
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
 let dc := (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1
 let c2 := cF.countP (·.1 == 2)
 4≤M→2≤p→p≤q→3≤q→q≤t→1≤b₁→1≤c₁→cF.length=M→ ok bF→ ok cF→3≤bH.1→3≤cH.1→
 (∀ r ∈ bF, r.2 ≠ [] → bH.1 ≤ r.1 + cL.1) → (∀ r ∈ cF, r.2 ≠ [] → cH.1 ≤ r.1 + bL.1) →
 bs=2*M+1+sr+c₁→bs+b₁=(cF.map (·.1)).sum+c₁→p+q+t=2*M+1+df bF+df cF+b₁+c₁→
 3+sr+df bF≤M+b₁→3+sr+df cF≤M+c₁→dc<sr→5≤bH.1→5≤cH.1→3≤bL.1→cL.1=2→0<n2 cF→
 (∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → cH.1 = 2 + bL.1 → z.2.length ≤ cH.2.length + 1) → 3+sr+2*n2 cF≤M+c₁→
 (bL.2 ≠ [] ∨ cL.2 ≠ [] ∨ bH.1 < bL.1 + cL.1 ∨ (bH.1 = bL.1 + cL.1 ∧ (bF.tail.headD (0, [])).1 < bH.1) ∨ cH.1 < bL.1 + cL.1 ∨ (cH.1 = bL.1 + cL.1 ∧ (cF.tail.headD (0, [])).1 < cH.1)) →
 ¬(1 + sr + n2 cF ≤ M + cF.countP (fun z => z.1 == 2 && z.2.isEmpty) * (bL.1 - 3)) →
 (bL.1+3≤bH.1∧bL.1=3∧cL.2 = []∧c2<sr-dc)→
 ∃ x y z : Perm (Fin (p+q+t+sr+ds bF+ds cF)),
  fullCycleType x=t::ₘp::ₘq::ₘreplicate (sr+ds bF+ds cF) 1∧
  fullCycleType y=(ms bF).1+(ms cF).2+replicate b₁ 1∧
  fullCycleType z=(ms cF).1+(ms bF).2+replicate c₁ 1∧x*y*z=1∧Transitive x y z

theorem main : H1 → H2 → H3 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3
  dsimp only [H1, H2, H3] at h1 h2 h3
  intro p q t sr b₁ c₁ bF cF
  dsimp only
  intro hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
    hbH5 hcH5 hbL3 hcd2t h5c hcl hbr
  rcases hbr with ⟨hdc1, _, hcL2, hn_pos⟩
  have hdc1' : ¬(1 + sr + cF.countP (fun z => z.1 == 2 && !z.2.isEmpty) ≤
      bF.length + cF.countP (fun z => z.1 == 2 && z.2.isEmpty) * ((bF.getLastD (0, [])).1 - 3)) := fun h =>
    hdc1 ⟨by clear * - hcL2 hbL3; omega, by
      rw [hcL2, Nat.sub_sub]; simpa using h⟩
  set dc := (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1
  set c2 := cF.countP (·.1 == 2)
  set cnt4 := (bF.zip cF).countP (fun v => decide (v.1.1 < v.2.1 ∧ 4 ≤ v.2.1))
  by_cases hbox : (bF.headD (0, [])).1 ≤ (bF.getLastD (0, [])).1 + 2
  · exact h1 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
      hbH5 hcH5 hbL3 hcL2 hn_pos hcd2t h5c hcl hdc1' (Or.inl hbox)
  · have hge3 : (bF.getLastD (0, [])).1 + 3 ≤ (bF.headD (0, [])).1 := by clear * - hbox; omega
    by_cases hbL5 : 5 ≤ (bF.getLastD (0, [])).1
    · exact h1 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
        hbH5 hcH5 hbL3 hcL2 hn_pos hcd2t h5c hcl hdc1' (Or.inr (Or.inl hbL5))
    · by_cases hbL4 : (bF.getLastD (0, [])).1 = 4
      · by_cases hbr4 : sr - dc ≤ c2 ∨ c₁ ≤ bF.length + 2
        · exact h1 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
            hbH5 hcH5 hbL3 hcL2 hn_pos hcd2t h5c hcl hdc1' (Or.inr (Or.inr (Or.inl ⟨hbL4, hbr4⟩)))
        · exact h2 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
            hbH5 hcH5 hbL3 hcL2 hn_pos hcd2t h5c hcl hdc1' ⟨hge3, Or.inl ⟨hbL4, by clear * - hbr4; omega, by clear * - hbr4; omega⟩⟩
      · have hbL3eq : (bF.getLastD (0, [])).1 = 3 := by clear * - hbL3 hbL5 hbL4; omega
        by_cases hcL_nil : (cF.getLastD (0, [])).2 = []
        · by_cases hk2 : c2 < sr - dc
          · exact h3 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
              hbH5 hcH5 hbL3 hcL2 hn_pos hcd2t h5c hcl hdc1' ⟨hge3, hbL3eq, hcL_nil, hk2⟩
          · exact h1 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
              hbH5 hcH5 hbL3 hcL2 hn_pos hcd2t h5c hcl hdc1' (Or.inr (Or.inr (Or.inr ⟨hbL3eq, by clear * - hk2; omega, Or.inl hcL_nil⟩)))
        · by_cases hk2 : c2 < sr - dc
          · exact h2 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
              hbH5 hcH5 hbL3 hcL2 hn_pos hcd2t h5c hcl hdc1' ⟨hge3, Or.inr ⟨hbL3eq, hcL_nil, Or.inl hk2⟩⟩
          · by_cases hcnt : cnt4 < sr - dc
            · exact h2 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
                hbH5 hcH5 hbL3 hcL2 hn_pos hcd2t h5c hcl hdc1' ⟨hge3, Or.inr ⟨hbL3eq, hcL_nil, Or.inr hcnt⟩⟩
            · exact h1 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
                hbH5 hcH5 hbL3 hcL2 hn_pos hcd2t h5c hcl hdc1' (Or.inr (Or.inr (Or.inr ⟨hbL3eq, by clear * - hk2; omega, Or.inr (by clear * - hcnt; omega)⟩)))

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1
