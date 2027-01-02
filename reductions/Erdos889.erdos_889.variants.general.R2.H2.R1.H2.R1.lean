import OMAReductions.R_Erdos889_erdos_889_variants_general_R2_H2_R1

/-!
Refine H2 at l = 600.
-/

namespace OMA.R_Erdos889_erdos_889_variants_general_R2_H2_R1_H2_R1

open Filter Topology Erdos889

def H1 : Prop :=
  ∀ l : ℕ, 300 < l → l ≤ 600 → Tendsto (v_l l)
    (atTop ⊓ 𝓟 ((Set.range (fun m : ℕ => m.factorial - l))ᶜ)) (𝓝 ⊤)

def H2 : Prop :=
  ∀ l : ℕ, 600 < l → Tendsto (v_l l)
    (atTop ⊓ 𝓟 ((Set.range (fun m : ℕ => m.factorial - l))ᶜ)) (𝓝 ⊤)

theorem main : H1 → H2 → OMA.R_Erdos889_erdos_889_variants_general_R2_H2_R1.H2 := by
  intro h1 h2 l hlo
  by_cases h : l ≤ 600
  · exact h1 l hlo h
  · exact h2 l (Nat.lt_of_not_ge h)

end OMA.R_Erdos889_erdos_889_variants_general_R2_H2_R1_H2_R1
