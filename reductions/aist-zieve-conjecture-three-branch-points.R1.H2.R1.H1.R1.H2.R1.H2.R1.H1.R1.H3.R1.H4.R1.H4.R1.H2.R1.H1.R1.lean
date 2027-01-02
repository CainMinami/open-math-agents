import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H1.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction R1.H3.R1.H4.R1.H4.R1.H2.R1.H1.R1 for F3-A Terminal Exit

Splits F3-A Phase 1a terminal exit (`sr <= dcap ∨ M = 3`) by high vs. low regime:
- H1: High regime (`¬(M + 1 ≤ t ∧ M ≤ p + q - 2)`).
- H2: Low regime (`M + 1 ≤ t ∧ M ≤ p + q - 2`).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1

open Equiv Equiv.Perm
open Multiset (replicate)
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- F3-A Phase 1a terminal exit in high regime (not (M+1 <= t and M <= p+q-2)). -/
def H1 : Prop :=
  ∀ (p q t sr b₁ c₁ : ℕ) (bF cF : List (ℕ × List ℕ)),
  let M := bF.length
  let ds (L : List (ℕ × List ℕ)) := (L.map (fun r => (r.2.map (· - 1)).sum)).sum
  let df (L : List (ℕ × List ℕ)) := (L.map (·.2.length)).sum
  let ok (L : List (ℕ × List ℕ)) :=
    List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L ∧
    (∀ r ∈ L, 2 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x) ∧
    (∀ r ∈ L, r.1 = 2 → r.2 = [] ∨ ∃ w ∈ L, 3 ≤ w.1 ∧ r.2.length ≤ w.2.length + 1)
  let dc := (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1
  let bs := (bF.map (·.1)).sum
  3 ≤ M → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → ¬(M + 1 ≤ t ∧ M ≤ p + q - 2) → 1 ≤ b₁ → 1 ≤ c₁ →
  cF.length = M → ok bF → ok cF → 3 ≤ (bF.headD (0, [])).1 → 3 ≤ (cF.headD (0, [])).1 →
  bs = 2 * M + 1 + sr + c₁ → bs + b₁ = (cF.map (·.1)).sum + c₁ →
  p + q + t = 2 * M + 1 + df bF + df cF + b₁ + c₁ →
  sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
  ¬((∀ r ∈ bF, r.1 = 3) ∧ (∀ r ∈ cF, r.1 = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) →
  (df bF + df cF = 0 → ¬((bF.headD (0, [])).1 = 3 ∧ (cF.headD (0, [])).1 = 3)) →
  (sr ≤ dc ∨ M = 3) →
  ∃ x y z : Perm (Fin (p + q + t + sr + ds bF + ds cF)),
    fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds bF + ds cF) 1 ∧
    fullCycleType y = (bF.map (fun r => r.1 + r.2.sum) : Multiset ℕ) + (cF.map (fun r => (r.2 : Multiset ℕ))).sum + replicate b₁ 1 ∧
    fullCycleType z = (cF.map (fun r => r.1 + r.2.sum) : Multiset ℕ) + (bF.map (fun r => (r.2 : Multiset ℕ))).sum + replicate c₁ 1 ∧
    x * y * z = 1 ∧ Transitive x y z

/-- F3-A Phase 1a terminal exit in low regime (M+1 <= t and M <= p+q-2). -/
def H2 : Prop :=
  ∀ (p q t sr b₁ c₁ : ℕ) (bF cF : List (ℕ × List ℕ)),
  let M := bF.length
  let ds (L : List (ℕ × List ℕ)) := (L.map (fun r => (r.2.map (· - 1)).sum)).sum
  let df (L : List (ℕ × List ℕ)) := (L.map (·.2.length)).sum
  let ok (L : List (ℕ × List ℕ)) :=
    List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L ∧
    (∀ r ∈ L, 2 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x) ∧
    (∀ r ∈ L, r.1 = 2 → r.2 = [] ∨ ∃ w ∈ L, 3 ≤ w.1 ∧ r.2.length ≤ w.2.length + 1)
  let dc := (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1
  let bs := (bF.map (·.1)).sum
  3 ≤ M → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → (M + 1 ≤ t ∧ M ≤ p + q - 2) → 1 ≤ b₁ → 1 ≤ c₁ →
  cF.length = M → ok bF → ok cF → 3 ≤ (bF.headD (0, [])).1 → 3 ≤ (cF.headD (0, [])).1 →
  bs = 2 * M + 1 + sr + c₁ → bs + b₁ = (cF.map (·.1)).sum + c₁ →
  p + q + t = 2 * M + 1 + df bF + df cF + b₁ + c₁ →
  sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
  ¬((∀ r ∈ bF, r.1 = 3) ∧ (∀ r ∈ cF, r.1 = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) →
  (df bF + df cF = 0 → ¬((bF.headD (0, [])).1 = 3 ∧ (cF.headD (0, [])).1 = 3)) →
  (sr ≤ dc ∨ M = 3) →
  ∃ x y z : Perm (Fin (p + q + t + sr + ds bF + ds cF)),
    fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds bF + ds cF) 1 ∧
    fullCycleType y = (bF.map (fun r => r.1 + r.2.sum) : Multiset ℕ) + (cF.map (fun r => (r.2 : Multiset ℕ))).sum + replicate b₁ 1 ∧
    fullCycleType z = (cF.map (fun r => r.1 + r.2.sum) : Multiset ℕ) + (bF.map (fun r => (r.2 : Multiset ℕ))).sum + replicate c₁ 1 ∧
    x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro hH1 hH2 p q t sr b₁ c₁ bF cF M ds df ok dc bs
    hM3 hp2 hpq hq3 hqt hb1 hc1 hcl hokb hokc hbH hcH hs1 hs2 hsumf hsrc hsrb hna3 hn33 hterm
  by_cases hlow : bF.length + 1 ≤ t ∧ bF.length ≤ p + q - 2
  · specialize hH2 p q t sr b₁ c₁ bF cF; dsimp only at hH2
    exact hH2 hM3 hp2 hpq hq3 hqt hlow hb1 hc1 hcl hokb hokc hbH hcH
      hs1 hs2 hsumf hsrc hsrb hna3 hn33 hterm
  · specialize hH1 p q t sr b₁ c₁ bF cF; dsimp only at hH1
    exact hH1 hM3 hp2 hpq hq3 hqt hlow hb1 hc1 hcl hokb hokc hbH hcH
      hs1 hs2 hsumf hsrc hsrb hna3 hn33 hterm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
