import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction `R1.H2.R1` for Stratum 3 (`max ≤ 3` or unique `3`)

Splits `OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2`
into three exhaustive, symmetric-normalized sub-regimes (using the `(b, c)`-swap involution
when `c` is the unique-`3` side):

- `H1`: Unique `3` on `b` (`max(b) ≤ 3 ∧ b.count 3 = 1`) with `2 ≤ c.count 1`.
- `H2`: Unique `3` on `b` (`max(b) ≤ 3 ∧ b.count 3 = 1`) with `c.count 1 = 1`.
- `H3`: Pillar 1 (`max(b) ≤ 3 ∧ max(c) ≤ 3` with `2 ≤ b.count 3 ∧ 2 ≤ c.count 3`).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma fullCycleType_inv {d : ℕ} (g : Perm (Fin d)) :
    fullCycleType g⁻¹ = fullCycleType g := by
  simp [fullCycleType]

private lemma realizable_swap_bc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hx], by rw [fullCycleType_inv, hz],
    by rw [fullCycleType_inv, hy], ?_, ?_⟩
  · have hyzx : y * z * x = 1 := by
      calc y * z * x = x⁻¹ * (x * y * z) * x := by group
        _ = 1 := by rw [hxyz]; group
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = 1 := by rw [hyzx, inv_one]
  · intro i j
    rcases htr i j with ⟨g, hg, rfl⟩
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({u⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, z⁻¹, u⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, u⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    exact ⟨g, hsub hg, rfl⟩

/-- Unique `3` on `b` (`max(b) ≤ 3 ∧ b.count 3 = 1`) with `2 ≤ c.count 1`. -/
def H1 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card + b.card + c.card = d + 2 →
    (a.filter (2 ≤ ·)).card = 3 →
    3 ≤ (b.filter (2 ≤ ·)).card → 3 ≤ (c.filter (2 ≤ ·)).card →
    a.count 2 ≤ 1 → 1 ∈ b ∧ 1 ∈ c →
    (∀ x ∈ b, x ≤ 3) → b.count 3 = 1 → 2 ≤ c.count 1 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Unique `3` on `b` (`max(b) ≤ 3 ∧ b.count 3 = 1`) with `c.count 1 = 1`. -/
def H2 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card + b.card + c.card = d + 2 →
    (a.filter (2 ≤ ·)).card = 3 →
    3 ≤ (b.filter (2 ≤ ·)).card → 3 ≤ (c.filter (2 ≤ ·)).card →
    a.count 2 ≤ 1 → 1 ∈ b ∧ 1 ∈ c →
    (∀ x ∈ b, x ≤ 3) → b.count 3 = 1 → c.count 1 = 1 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Pillar 1 (`max(b) ≤ 3 ∧ max(c) ≤ 3`, both `count 3 ≥ 2`, non-Euclidean). -/
def H3 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card + b.card + c.card = d + 2 →
    (a.filter (2 ≤ ·)).card = 3 →
    3 ≤ (b.filter (2 ≤ ·)).card → 3 ≤ (c.filter (2 ≤ ·)).card →
    a.count 2 ≤ 1 → 1 ∈ b ∧ 1 ∈ c →
    (∀ x ∈ b, x ≤ 3) → (∀ y ∈ c, y ≤ 3) →
    2 ≤ b.count 3 → 2 ≤ c.count 3 →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hH1 hH2 hH3 d hd10 a b c ha hb hc ha4 _ _ heuler har3 hbr3 hcr3 ha2le1 ⟨h1b, h1c⟩
    ⟨xb, hxb_in, hxb3⟩ ⟨yc, hyc_in, hyc3⟩ hcase hlcm
  by_cases hbu : (∀ x ∈ b, x ≤ 3) ∧ b.count 3 = 1
  · have hc1 : 1 ≤ c.count 1 := Multiset.count_pos.mpr h1c
    by_cases hc1_2 : 2 ≤ c.count 1
    · exact hH1 d hd10 a b c ha hb hc ha4 heuler har3 hbr3 hcr3 ha2le1 ⟨h1b, h1c⟩ hbu.1 hbu.2 hc1_2
    · exact hH2 d hd10 a b c ha hb hc ha4 heuler har3 hbr3 hcr3 ha2le1 ⟨h1b, h1c⟩ hbu.1 hbu.2 (by omega)
  · by_cases hcu : (∀ y ∈ c, y ≤ 3) ∧ c.count 3 = 1
    · have hb1 : 1 ≤ b.count 1 := Multiset.count_pos.mpr h1b
      apply realizable_swap_bc
      by_cases hb1_2 : 2 ≤ b.count 1
      · exact hH1 d hd10 a c b ha hc hb ha4 (by omega) har3 hcr3 hbr3 ha2le1 ⟨h1c, h1b⟩ hcu.1 hcu.2 hb1_2
      · exact hH2 d hd10 a c b ha hc hb ha4 (by omega) har3 hcr3 hbr3 ha2le1 ⟨h1c, h1b⟩ hcu.1 hcu.2 (by omega)
    · rcases hcase with ⟨hb_le3, hc_le3⟩ | hbu' | hcu'
      · have hxb_eq3 : xb = 3 := le_antisymm (hb_le3 xb hxb_in) hxb3
        have hyc_eq3 : yc = 3 := le_antisymm (hc_le3 yc hyc_in) hyc3
        have hb_pos3 : 1 ≤ b.count 3 := by rw [← hxb_eq3]; exact Multiset.count_pos.mpr hxb_in
        have hc_pos3 : 1 ≤ c.count 3 := by rw [← hyc_eq3]; exact Multiset.count_pos.mpr hyc_in
        have hb_23 : 2 ≤ b.count 3 := by
          have hne1 : b.count 3 ≠ 1 := fun h => hbu ⟨hb_le3, h⟩
          omega
        have hc_23 : 2 ≤ c.count 3 := by
          have hne1 : c.count 3 ≠ 1 := fun h => hcu ⟨hc_le3, h⟩
          omega
        exact hH3 d hd10 a b c ha hb hc ha4 heuler har3 hbr3 hcr3 ha2le1 ⟨h1b, h1c⟩
          hb_le3 hc_le3 hb_23 hc_23 hlcm
      · exact absurd hbu' hbu
      · exact absurd hcu' hcu

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
