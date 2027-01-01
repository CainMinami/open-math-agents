import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1
-- Credit: @pokemonlover1234

/-!
# F3-A H3.R1.H1 2-Way Flat Split (EQ4/b4_c3_all3 vs EQ4-yc3)

Eliminates `bH = cH = 4` with `bL = 4 ∨ cL = 4` directly via the zip-min sum bound,
splitting into:
1. `H1`: `EQ4` (`bL = cL = 2`) or `b4_c3_all3` (pure `box` branch).
2. `H2`: `bH = cH = 4` with `bL = 3 ∨ cL = 3` (pure `dmge3` branch).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

open Equiv Equiv.Perm
open Multiset (replicate)
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- F3-A H3.R1.H1 branch 1: EQ4 (bL=cL=2) or b4_c3_all3. -/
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
 (n2 bF=0∨n2 cF=0)→
 (∀ z ∈ bF, z.1 = 2 → z.2 ≠ [] → bH.1 = 2 + cL.1 → z.2.length ≤ bH.2.length + 1) →
 (∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → cH.1 = 2 + bL.1 → z.2.length ≤ cH.2.length + 1) →
 (bH.1 = 4 ∧ cH.1 = 4 ∧ bL.1 = 2 ∧ cL.1 = 2 ∨ bH.1 = 3 ∧ cH.1 = 4 ∧ ∀ r ∈ bF, r.1 = 3)→
 ∃ x y z : Perm (Fin (p+q+t+sr+ds bF+ds cF)),
  fullCycleType x=t::ₘp::ₘq::ₘreplicate (sr+ds bF+ds cF) 1∧
  fullCycleType y=(ms bF).1+(ms cF).2+replicate b₁ 1∧
  fullCycleType z=(ms cF).1+(ms bF).2+replicate c₁ 1∧x*y*z=1∧Transitive x y z

/-- F3-A H3.R1.H1 branch 2: EQ4 with bL=3 or cL=3. -/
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
 (n2 bF=0∨n2 cF=0)→
 (∀ z ∈ bF, z.1 = 2 → z.2 ≠ [] → bH.1 = 2 + cL.1 → z.2.length ≤ bH.2.length + 1) →
 (∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → cH.1 = 2 + bL.1 → z.2.length ≤ cH.2.length + 1) →
 (bH.1 = 4 ∧ cH.1 = 4 ∧ (bL.1 = 3 ∨ cL.1 = 3))→
 ∃ x y z : Perm (Fin (p+q+t+sr+ds bF+ds cF)),
  fullCycleType x=t::ₘp::ₘq::ₘreplicate (sr+ds bF+ds cF) 1∧
  fullCycleType y=(ms bF).1+(ms cF).2+replicate b₁ 1∧
  fullCycleType z=(ms cF).1+(ms bF).2+replicate c₁ 1∧x*y*z=1∧Transitive x y z

section

private lemma getLastD_mem {α : Type*} (L : List α) (d : α) (h : 0 < L.length) :
    L.getLastD d ∈ L := by
  induction L with
  | nil => simp at h
  | cons a r ih => cases r with | nil => exact List.mem_cons_self | cons b s => exact List.mem_cons_of_mem a (ih (by simp))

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

private lemma getLastD_dom_le (L : List (ℕ × List ℕ))
    (hpw : List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L) :
    ∀ r ∈ L, (L.getLastD (0, [])).1 ≤ r.1 := by
  induction L with
  | nil => intro r hr; simp at hr
  | cons a tl ih =>
    cases tl with
    | nil => intro r hr; simp at hr; subst hr; exact le_rfl
    | cons b s =>
      rw [List.pairwise_cons] at hpw
      intro r hr
      rcases List.mem_cons.mp hr with rfl | htl
      · have hmem : (b :: s).getLastD (0, []) ∈ b :: s := getLastD_mem (b :: s) (0, []) (by simp)
        have h := hpw.1 _ hmem; change ((b :: s).getLastD (0, [])).1 ≤ r.1; clear * - h; omega
      · exact ih hpw.2 r htl

private lemma zip_min_eq_left {xs ys : List ℕ} (hlen : xs.length = ys.length)
    (hle : ∀ i (hi : i < xs.length), xs[i]'hi ≤ ys[i]'(hlen ▸ hi)) :
    ((xs.zip ys).map (fun v => min v.1 v.2)) = xs := by
  apply List.ext_getElem (by simp [hlen]); intro i hi _
  simp only [List.length_map, List.length_zip, ← hlen, min_self] at hi
  simp only [List.getElem_map, List.getElem_zip]
  exact Nat.min_eq_left (hle i hi)

private lemma zip_min_eq_right {xs ys : List ℕ} (hlen : xs.length = ys.length)
    (hle : ∀ i (hi : i < ys.length), ys[i]'hi ≤ xs[i]'(hlen.symm ▸ hi)) :
    ((xs.zip ys).map (fun v => min v.1 v.2)) = ys := by
  apply List.ext_getElem (by simp [hlen]); intro i hi _
  simp only [List.length_map, List.length_zip, hlen, min_self] at hi
  simp only [List.getElem_map, List.getElem_zip]
  exact Nat.min_eq_right (hle i hi)

private lemma list_sum_sub2_flat (L : List (ℕ × List ℕ)) (h2 : ∀ r ∈ L, 2 ≤ r.1) :
    (L.map (·.1 - 2)).sum + 2 * L.length = (L.map (·.1)).sum := by
  induction L with
  | nil => simp
  | cons a r ih =>
    have ha := h2 a (by simp)
    have ihr := ih (fun x hx => h2 x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ihr ⊢
    clear * - ha ihr; omega

end

theorem main : H1 → H2 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p q t sr b₁ c₁ bF cF
  dsimp only
  intro hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hub_b hub_c hover
    _ _ hone2 hbd2t hcd2t _ _ _ hcase
  rcases hcase with ⟨hb4, hc4⟩ | h34
  · by_cases hboth2 : (bF.getLastD (0, [])).1 = 2 ∧ (cF.getLastD (0, [])).1 = 2
    · exact h1 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap
        hs1 hs2 hsumf hub_b hub_c hover hone2 hbd2t hcd2t (Or.inl ⟨hb4, hc4, hboth2.1, hboth2.2⟩)
    · by_cases hor3 : (bF.getLastD (0, [])).1 = 3 ∨ (cF.getLastD (0, [])).1 = 3
      · exact h2 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap
          hs1 hs2 hsumf hub_b hub_c hover hone2 hbd2t hcd2t ⟨hb4, hc4, hor3⟩
      · exfalso
        have hbL_ge2 : 2 ≤ (bF.getLastD (0, [])).1 := (hokb.2.1 _ (getLastD_mem bF (0, []) (by clear * - hM4; omega))).1
        have hcL_ge2 : 2 ≤ (cF.getLastD (0, [])).1 := (hokc.2.1 _ (getLastD_mem cF (0, []) (by rw [hcFl]; clear * - hM4; omega))).1
        have hbL_le4 : (bF.getLastD (0, [])).1 ≤ 4 := by
          have := headD_dom_ge bF hokb.1 _ (getLastD_mem bF (0, []) (by clear * - hM4; omega)); clear * - this hb4; omega
        have hcL_le4 : (cF.getLastD (0, [])).1 ≤ 4 := by
          have := headD_dom_ge cF hokc.1 _ (getLastD_mem cF (0, []) (by rw [hcFl]; clear * - hM4; omega)); clear * - this hc4; omega
        have hor4 : (bF.getLastD (0, [])).1 = 4 ∨ (cF.getLastD (0, [])).1 = 4 := by
          clear * - hboth2 hor3 hbL_ge2 hcL_ge2 hbL_le4 hcL_le4; omega
        rcases hor4 with hbL4 | hcL4
        · have hz := zip_min_eq_right (xs := bF.map (·.1 - 2)) (ys := cF.map (·.1 - 2)) (by simp [hcFl])
            (fun i hi => by
              simp only [List.length_map] at hi
              simp only [List.getElem_map]
              have h1 := headD_dom_ge cF hokc.1 _ (List.getElem_mem hi)
              have h2 := getLastD_dom_le bF hokb.1 _ (List.getElem_mem (hcFl ▸ hi))
              clear * - h1 h2 hc4 hbL4; omega)
          rw [hz] at hover
          have hsub := list_sum_sub2_flat cF (fun r hr => (hokc.2.1 r hr).1)
          rw [hcFl] at hsub; clear * - hover hsub hs1 hs2 hb1; omega
        · have hz := zip_min_eq_left (xs := bF.map (·.1 - 2)) (ys := cF.map (·.1 - 2)) (by simp [hcFl])
            (fun i hi => by
              simp only [List.length_map] at hi
              simp only [List.getElem_map]
              have h1 := headD_dom_ge bF hokb.1 _ (List.getElem_mem hi)
              have h2 := getLastD_dom_le cF hokc.1 _ (List.getElem_mem (hcFl.symm ▸ hi))
              clear * - h1 h2 hb4 hcL4; omega)
          rw [hz] at hover
          have hsub := list_sum_sub2_flat bF (fun r hr => (hokb.2.1 r hr).1)
          clear * - hover hsub hs1 hc1; omega
  · exact h1 p q t sr b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap
      hs1 hs2 hsumf hub_b hub_c hover hone2 hbd2t hcd2t (Or.inr h34)

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
