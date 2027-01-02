import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-
Split `Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2` into:
- `H1`: `G = ⟨p, q⟩` has a normal abelian subgroup `N` containing a point stabilizer `Stab(x₀)`
  and `p⁻¹ * q`, with a non-`±1` conjugate point (third symmetric case of `{p, q, p⁻¹ * q} ∩ N ≠ ∅`,
  closed via bipartite re-indexing `φ(true, v) = (true, p⁻¹ v)` and explicit `C_8` / `C_16`).
- `H2`: residual.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (O : Type) [Fintype O] [Nonempty O] (p q : Equiv.Perm O),
    let G := Subgroup.closure ({p, q} : Set (Equiv.Perm O))
    ¬ Commute p q →
    (∀ x, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) →
    MulAction.IsPretransitive G O →
    Odd (Nat.card G) →
    (∃ N : Subgroup G, N.Normal ∧ (∀ a ∈ N, ∀ b ∈ N, Commute a b) ∧
      (∃ x₀ : O, ∀ g : G, g.1 x₀ = x₀ → g ∈ N) ∧
      ⟨p⁻¹ * q, Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
        (Subgroup.subset_closure (by simp))⟩ ∈ N ∧
      ∃ x : O, p (q⁻¹ x) ≠ q⁻¹ (p x) ∧ p (q⁻¹ x) ≠ p⁻¹ (q x)) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × O =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))

def H2 : Prop :=
  ∀ (O : Type) [Fintype O] [Nonempty O] (p q : Equiv.Perm O),
    let G := Subgroup.closure ({p, q} : Set (Equiv.Perm O))
    10 < Fintype.card O → ¬ Commute p q →
    (∀ x, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) →
    Fintype.card O ≤ 3 * {x : O | p (q x) ≠ q (p x)}.ncard →
    MulAction.IsPretransitive G O → Odd (Nat.card G) → 21 ≤ Nat.card G →
    ¬ Group.IsNilpotent G → Group.IsSolvable G →
    ¬ ((∃ (r : ℕ) (f : G →* Multiplicative (ZMod r × ZMod r)),
        r.Prime ∧ Odd r ∧ Function.Surjective f ∧
        (∃ x₀ : O, ∀ g : G, g.1 x₀ = x₀ → f g = 1) ∧
        (∀ g h : G, f g = 1 → f h = 1 → Commute g h)) ∨
     (∃ (f : G →* Multiplicative (ZMod 3)),
        (∃ x₀ : O, ∀ g : G, g.1 x₀ = x₀ → f g = 1) ∧
        (∀ g h : G, f g = 1 → f h = 1 → Commute g h) ∧
        f ⟨p, Subgroup.subset_closure (by simp)⟩ ≠ 1 ∧
        f ⟨q, Subgroup.subset_closure (by simp)⟩ ≠ 1 ∧
        f ⟨p, Subgroup.subset_closure (by simp)⟩ ≠ f ⟨q, Subgroup.subset_closure (by simp)⟩)) →
    ¬ (∃ N : Subgroup G, N.Normal ∧ (∀ a ∈ N, ∀ b ∈ N, Commute a b) ∧
      (∃ x₀ : O, ∀ g : G, g.1 x₀ = x₀ → g ∈ N) ∧
      ((⟨p, Subgroup.subset_closure (by simp)⟩ ∈ N ∧
        ∃ x : O, q⁻¹ (p⁻¹ (q x)) ≠ p⁻¹ x ∧ q⁻¹ (p⁻¹ (q x)) ≠ p x) ∨
       (⟨q, Subgroup.subset_closure (by simp)⟩ ∈ N ∧
        ∃ x : O, p⁻¹ (q⁻¹ (p x)) ≠ q⁻¹ x ∧ p⁻¹ (q⁻¹ (p x)) ≠ q x))) →
    ¬ (∃ N : Subgroup G, N.Normal ∧ (∀ a ∈ N, ∀ b ∈ N, Commute a b) ∧
      (∃ x₀ : O, ∀ g : G, g.1 x₀ = x₀ → g ∈ N) ∧
      ⟨p⁻¹ * q, Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
        (Subgroup.subset_closure (by simp))⟩ ∈ N ∧
      ∃ x : O, p (q⁻¹ x) ≠ q⁻¹ (p x) ∧ p (q⁻¹ x) ≠ p⁻¹ (q x)) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × O =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 O _ _ p q
  dsimp only
  intro hcard hnc hfpf hdef htrans hodd h21 hnn hsolv hno1 hno2
  by_cases h : ∃ N : Subgroup (Subgroup.closure ({p, q} : Set (Equiv.Perm O))),
      N.Normal ∧ (∀ a ∈ N, ∀ b ∈ N, Commute a b) ∧
      (∃ x₀ : O, ∀ g : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), g.1 x₀ = x₀ → g ∈ N) ∧
      ⟨p⁻¹ * q, Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
        (Subgroup.subset_closure (by simp))⟩ ∈ N ∧
      ∃ x : O, p (q⁻¹ x) ≠ q⁻¹ (p x) ∧ p (q⁻¹ x) ≠ p⁻¹ (q x)
  · exact h1 O p q hnc hfpf htrans hodd h
  · exact h2 O p q hcard hnc hfpf hdef htrans hodd h21 hnn hsolv hno1 hno2 h

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
