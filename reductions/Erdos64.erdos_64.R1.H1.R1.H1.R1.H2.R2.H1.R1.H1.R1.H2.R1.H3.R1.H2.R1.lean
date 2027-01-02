import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1

/-!
Split `Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2` into:
- `H1`: `G = ⟨p, q⟩` admits a homomorphism with abelian kernel containing some point stabilizer
  onto either `ZMod r × ZMod r` (surjective, odd prime `r`) or `ZMod 3` (with `f p, f q, f (p⁻¹ q) ≠ 1`);
  closes via abelian-kernel θ-lifting (`l = 1, 2, 3, 4`) + `smallBound`.
- `H2`: residual (no such abelian-kernel θ-quotient).
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (O : Type) [Fintype O] [Nonempty O] (p q : Equiv.Perm O), 10 < Fintype.card O → ¬ Commute p q →
    (∀ x, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) →
    Fintype.card O ≤ 3 * {x : O | p (q x) ≠ q (p x)}.ncard →
    MulAction.IsPretransitive (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) O →
    Odd (Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm O)))) →
    21 ≤ Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) →
    ¬ Group.IsNilpotent (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) →
    Group.IsSolvable (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) →
    ((∃ (r : ℕ) (f : Subgroup.closure ({p, q} : Set (Equiv.Perm O)) →* Multiplicative (ZMod r × ZMod r)),
        r.Prime ∧ Odd r ∧ Function.Surjective f ∧
        (∃ x₀ : O, ∀ g : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), g.1 x₀ = x₀ → f g = 1) ∧
        (∀ g h : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), f g = 1 → f h = 1 → Commute g h)) ∨
     (∃ (f : Subgroup.closure ({p, q} : Set (Equiv.Perm O)) →* Multiplicative (ZMod 3)),
        (∃ x₀ : O, ∀ g : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), g.1 x₀ = x₀ → f g = 1) ∧
        (∀ g h : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), f g = 1 → f h = 1 → Commute g h) ∧
        f ⟨p, Subgroup.subset_closure (by simp)⟩ ≠ 1 ∧
        f ⟨q, Subgroup.subset_closure (by simp)⟩ ≠ 1 ∧
        f ⟨p, Subgroup.subset_closure (by simp)⟩ ≠ f ⟨q, Subgroup.subset_closure (by simp)⟩)) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × O =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))

def H2 : Prop :=
  ∀ (O : Type) [Fintype O] [Nonempty O] (p q : Equiv.Perm O), 10 < Fintype.card O → ¬ Commute p q →
    (∀ x, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) →
    Fintype.card O ≤ 3 * {x : O | p (q x) ≠ q (p x)}.ncard →
    MulAction.IsPretransitive (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) O →
    Odd (Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm O)))) →
    21 ≤ Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) →
    ¬ Group.IsNilpotent (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) →
    Group.IsSolvable (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) →
    ¬ ((∃ (r : ℕ) (f : Subgroup.closure ({p, q} : Set (Equiv.Perm O)) →* Multiplicative (ZMod r × ZMod r)),
        r.Prime ∧ Odd r ∧ Function.Surjective f ∧
        (∃ x₀ : O, ∀ g : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), g.1 x₀ = x₀ → f g = 1) ∧
        (∀ g h : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), f g = 1 → f h = 1 → Commute g h)) ∨
     (∃ (f : Subgroup.closure ({p, q} : Set (Equiv.Perm O)) →* Multiplicative (ZMod 3)),
        (∃ x₀ : O, ∀ g : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), g.1 x₀ = x₀ → f g = 1) ∧
        (∀ g h : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), f g = 1 → f h = 1 → Commute g h) ∧
        f ⟨p, Subgroup.subset_closure (by simp)⟩ ≠ 1 ∧
        f ⟨q, Subgroup.subset_closure (by simp)⟩ ≠ 1 ∧
        f ⟨p, Subgroup.subset_closure (by simp)⟩ ≠ f ⟨q, Subgroup.subset_closure (by simp)⟩)) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × O =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 O _ _ p q hcard hnc hfpf hdef htrans hodd h21 hnn hsolv
  by_cases h :
      (∃ (r : ℕ) (f : Subgroup.closure ({p, q} : Set (Equiv.Perm O)) →* Multiplicative (ZMod r × ZMod r)),
        r.Prime ∧ Odd r ∧ Function.Surjective f ∧
        (∃ x₀ : O, ∀ g : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), g.1 x₀ = x₀ → f g = 1) ∧
        (∀ g h : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), f g = 1 → f h = 1 → Commute g h)) ∨
      (∃ (f : Subgroup.closure ({p, q} : Set (Equiv.Perm O)) →* Multiplicative (ZMod 3)),
        (∃ x₀ : O, ∀ g : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), g.1 x₀ = x₀ → f g = 1) ∧
        (∀ g h : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), f g = 1 → f h = 1 → Commute g h) ∧
        f ⟨p, Subgroup.subset_closure (by simp)⟩ ≠ 1 ∧
        f ⟨q, Subgroup.subset_closure (by simp)⟩ ≠ 1 ∧
        f ⟨p, Subgroup.subset_closure (by simp)⟩ ≠ f ⟨q, Subgroup.subset_closure (by simp)⟩)
  · exact h1 O p q hcard hnc hfpf hdef htrans hodd h21 hnn hsolv h
  · exact h2 O p q hcard hnc hfpf hdef htrans hodd h21 hnn hsolv h

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
