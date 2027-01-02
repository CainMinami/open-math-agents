import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

-- Higher-genus h = 1 Zieve conjecture (r(a) = 3, count 3 = 1, max(a) >= 7, both b and c spread-1, neither const+1)
-- Credit: @pokemonlover1234
--
-- Losslessly splits H3.R1.H2 (both spread-1, neither const+1) into 4 disjoint subcases by the
-- 1-cycle counts (sB, sC) and relative maximal cycle sizes so each child proof stays comfortably
-- under the 16 GiB 4-thread CI RAM cap:
-- - H1: Regime 1, max(sB, sC) >= 2 and min(sB, sC) >= 1
-- - H2: Regimes 2 and 3a, (max(sB, sC) >= 2 and min(sB, sC) = 0) or (sB = 1 and sC = 1)
-- - H3: Regime 3b with W <= V (the spread-1 side holding the unique 1-cycle has max <= the other)
-- - H4: Regime 3b with V < W (the spread-1 side holding the unique 1-cycle has max > the other)

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

open OMA.S_aist_zieve_conjecture_three_branch_points Equiv Multiset

def H1 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a,b,c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬(∃ W, ∀ x ∈ b, x=1 ∨ x=W) → ¬(∃ V, ∀ y ∈ c, y=1 ∨ y=V) →
 (∃ W V, (∀ x ∈ b, x=1 ∨ x=W ∨ x=W-1) ∧ (∀ y ∈ c, y=1 ∨ y=V ∨ y=V-1)) →
 ((2 ≤ b.count 1 ∧ 1 ∈ c) ∨ (2 ≤ c.count 1 ∧ 1 ∈ b)) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H2 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a,b,c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬(∃ W, ∀ x ∈ b, x=1 ∨ x=W) → ¬(∃ V, ∀ y ∈ c, y=1 ∨ y=V) →
 (∃ W V, (∀ x ∈ b, x=1 ∨ x=W ∨ x=W-1) ∧ (∀ y ∈ c, y=1 ∨ y=V ∨ y=V-1)) →
 (((2 ≤ b.count 1 ∧ 1 ∉ c) ∨ (2 ≤ c.count 1 ∧ 1 ∉ b)) ∨ (b.count 1 = 1 ∧ c.count 1 = 1)) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H3 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a,b,c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬(∃ W, ∀ x ∈ b, x=1 ∨ x=W) → ¬(∃ V, ∀ y ∈ c, y=1 ∨ y=V) →
 (∃ W V, (∀ x ∈ b, x=1 ∨ x=W ∨ x=W-1) ∧ (∀ y ∈ c, y=1 ∨ y=V ∨ y=V-1)) →
 ((b.count 1 = 1 ∧ 1 ∉ c ∧ ∃ y ∈ c, ∀ x ∈ b, x ≤ y) ∨
  (c.count 1 = 1 ∧ 1 ∉ b ∧ ∃ x ∈ b, ∀ y ∈ c, y ≤ x)) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H4 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a,b,c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬(∃ W, ∀ x ∈ b, x=1 ∨ x=W) → ¬(∃ V, ∀ y ∈ c, y=1 ∨ y=V) →
 (∃ W V, (∀ x ∈ b, x=1 ∨ x=W ∨ x=W-1) ∧ (∀ y ∈ c, y=1 ∨ y=V ∨ y=V-1)) →
 ((b.count 1 = 1 ∧ 1 ∉ c ∧ ¬∃ y ∈ c, ∀ x ∈ b, x ≤ y) ∨
  (c.count 1 = 1 ∧ 1 ∉ b ∧ ¬∃ x ∈ b, ∀ y ∈ c, y ≤ x)) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 d hd a b c
  dsimp only
  intro hall hr2 hcards h1s h2s _ _ h2not h3in hc3 hnot3 hnot6 hncb hncc hsp
  by_cases hR1 : (2 ≤ b.count 1 ∧ 1 ∈ c) ∨ (2 ≤ c.count 1 ∧ 1 ∈ b)
  · exact h1 d hd a b c hall hr2 hcards h1s h2s h2not h3in hc3 hnot3 hnot6 hncb hncc hsp hR1
  by_cases hR2 : ((2 ≤ b.count 1 ∧ 1 ∉ c) ∨ (2 ≤ c.count 1 ∧ 1 ∉ b)) ∨ (b.count 1 = 1 ∧ c.count 1 = 1)
  · exact h2 d hd a b c hall hr2 hcards h1s h2s h2not h3in hc3 hnot3 hnot6 hncb hncc hsp hR2
  have hb_or_hc : (b.count 1 = 1 ∧ 1 ∉ c) ∨ (c.count 1 = 1 ∧ 1 ∉ b) := by
    have h1bc : 1 ∈ b ∨ 1 ∈ c := by
      rcases h1s with ⟨_, hb⟩ | ⟨_, hc⟩ | ⟨hb, _⟩
      · exact Or.inl hb
      · exact Or.inr hc
      · exact Or.inl hb
    have hbp : 1 ∈ b ↔ 1 ≤ b.count 1 := Multiset.count_pos.symm
    have hcp : 1 ∈ c ↔ 1 ≤ c.count 1 := Multiset.count_pos.symm
    by_cases hb1 : 1 ∈ b
    · by_cases hc1 : 1 ∈ c
      · exfalso
        have hbc1 : 1 ≤ b.count 1 := hbp.mp hb1
        have hcc1 : 1 ≤ c.count 1 := hcp.mp hc1
        by_cases hb2 : 2 ≤ b.count 1
        · exact hR1 (Or.inl ⟨hb2, hc1⟩)
        · by_cases hc2 : 2 ≤ c.count 1
          · exact hR1 (Or.inr ⟨hc2, hb1⟩)
          · exact hR2 (Or.inr ⟨by omega, by omega⟩)
      · have hbc1 : 1 ≤ b.count 1 := hbp.mp hb1
        have hb2 : ¬ 2 ≤ b.count 1 := fun h => hR2 (Or.inl (Or.inl ⟨h, hc1⟩))
        exact Or.inl ⟨by omega, hc1⟩
    · have hc1 : 1 ∈ c := h1bc.resolve_left hb1
      have hcc1 : 1 ≤ c.count 1 := hcp.mp hc1
      have hc2 : ¬ 2 ≤ c.count 1 := fun h => hR2 (Or.inl (Or.inr ⟨h, hb1⟩))
      exact Or.inr ⟨by omega, hb1⟩
  rcases hb_or_hc with ⟨hb1, hnc⟩ | ⟨hc1, hnb⟩
  · by_cases hle : ∃ y ∈ c, ∀ x ∈ b, x ≤ y
    · exact h3 d hd a b c hall hr2 hcards h1s h2s h2not h3in hc3 hnot3 hnot6 hncb hncc hsp (Or.inl ⟨hb1, hnc, hle⟩)
    · exact h4 d hd a b c hall hr2 hcards h1s h2s h2not h3in hc3 hnot3 hnot6 hncb hncc hsp (Or.inl ⟨hb1, hnc, hle⟩)
  · by_cases hle : ∃ x ∈ b, ∀ y ∈ c, y ≤ x
    · exact h3 d hd a b c hall hr2 hcards h1s h2s h2not h3in hc3 hnot3 hnot6 hncb hncc hsp (Or.inr ⟨hc1, hnb, hle⟩)
    · exact h4 d hd a b c hall hr2 hcards h1s h2s h2not h3in hc3 hnot3 hnot6 hncb hncc hsp (Or.inr ⟨hc1, hnb, hle⟩)

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
