import OMAStatements.S_mo_439386_c2
import Mathlib

namespace MO439386C2
open OMA.S_mo_439386_c2

variable {G Ω : Type} [Group G] [MulAction G Ω]

theorem mem_stab {l : List Ω} {g : G} : g ∈ stab G l ↔ ∀ a ∈ l, g • a = a := by
  simp [stab, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]

theorem irr_append {l : List Ω} (hl : IsIrredundant G l) {g : G} (hg : g ∈ stab G l) {γ : Ω}
    (hγ : g • γ ≠ γ) : IsIrredundant G (l ++ [γ]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i l.length with h | h
  · obtain ⟨g', hg', hne⟩ := hl i h
    refine ⟨g', ?_, ?_⟩
    · rwa [List.take_append_of_le_length h.le]
    · rwa [List.getElem_append_left h]
  · have hi' : i = l.length := by omega
    subst hi'
    refine ⟨g, ?_, ?_⟩
    · rwa [List.take_left]
    · simpa using hγ

theorem extend [Finite G] [FaithfulSMul G Ω] :
    ∀ (n : ℕ) (l : List Ω), Nat.card (stab G l) ≤ n → IsIrredundant G l →
      ∃ l' : List Ω, IsIrredundant G (l ++ l') ∧ IsBase G (l ++ l') := by
  intro n
  induction n with
  | zero =>
    intro l hc _
    exact absurd hc (by have := Nat.card_pos (α := stab G l); omega)
  | succ n ih =>
    intro l hc hl
    by_cases hb : stab G l = ⊥
    · exact ⟨[], by simpa using hl, by simpa [IsBase] using hb⟩
    · obtain ⟨g, hg1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).mp hb
      have hg1' : (g : G) ≠ 1 := by simpa using hg1
      obtain ⟨γ, hγ⟩ : ∃ γ : Ω, (g : G) • γ ≠ γ := by
        by_contra hcon
        push Not at hcon
        exact hg1' (eq_of_smul_eq_smul (fun a => by rw [hcon a, one_smul]))
      have hl2 := irr_append hl g.2 hγ
      have hlt : stab G (l ++ [γ]) < stab G l := by
        refine lt_of_le_of_ne (fun h hh => ?_) (fun heq => ?_)
        · rw [mem_stab] at hh ⊢
          exact fun a ha => hh a (List.mem_append_left _ ha)
        · have : (g : G) ∈ stab G (l ++ [γ]) := by rw [heq]; exact g.2
          rw [mem_stab] at this
          exact hγ (this γ (by simp))
      have hcard : Nat.card (stab G (l ++ [γ])) < Nat.card (stab G l) := by
        rw [← SetLike.coe_sort_coe, ← SetLike.coe_sort_coe, Nat.card_coe_set_eq,
          Nat.card_coe_set_eq]
        exact Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr hlt) (Set.toFinite _)
      obtain ⟨l', h1, h2⟩ := ih (l ++ [γ]) (by omega) hl2
      exact ⟨γ :: l', by simpa using h1, by simpa using h2⟩

end MO439386C2

open OMA.S_mo_439386_c2 MO439386C2 in
theorem OMA.solution : type_of% @OMA.S_mo_439386_c2.main := by
  intro G Ω _ _ _ _ hIB α β hirr x hx hx1 c hc
  set H := MulAction.stabilizer G α ⊓ MulAction.stabilizer G β with hH
  have memH : ∀ g : G, g ∈ H ↔ g • α = α ∧ g • β = β := by
    intro g; simp [hH, Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
  -- points not fixed by H have trivial stabilizer in H
  have step1 : ∀ γ : Ω, (∃ h ∈ H, h • γ ≠ γ) → ∀ g ∈ H, g • γ = γ → g = 1 := by
    intro γ ⟨h, hh, hne⟩ g hg hgγ
    have hirr3 : IsIrredundant G [α, β, γ] := by
      have : [α, β, γ] = [α, β] ++ [γ] := rfl
      rw [this]
      refine irr_append hirr ?_ hne
      rw [mem_stab]; intro a ha; simp at ha; rcases ha with rfl | rfl <;> simp_all
    obtain ⟨l', h1, h2⟩ := extend (Nat.card (stab G [α, β, γ])) [α, β, γ] le_rfl hirr3
    have hlen := hIB _ h1 h2
    simp at hlen
    subst hlen
    have hb : IsBase G [α, β, γ] := by simpa using h2
    have : g ∈ stab G [α, β, γ] := by
      rw [mem_stab]; intro a ha; simp at ha; rcases ha with rfl | rfl | rfl <;> simp_all
    rw [hb] at this
    simpa using this
  -- the fixed points of x are exactly the fixed points of H
  have fixx : ∀ γ : Ω, x • γ = γ ↔ ∀ h ∈ H, h • γ = γ := by
    intro γ
    constructor
    · intro hxγ
      by_contra hcon
      push Not at hcon
      exact hx1 (step1 γ hcon x hx hxγ)
    · intro h; exact h x hx
  have hcx : c * x = x * c := by
    rw [Subgroup.mem_centralizer_iff] at hc
    exact (hc x rfl).symm
  have pres : ∀ d : G, d * x = x * d → ∀ γ : Ω, (∀ h ∈ H, h • γ = γ) → ∀ h ∈ H, h • (d • γ) = d • γ := by
    intro d hd γ hγ
    rw [← fixx] at hγ ⊢
    rw [smul_smul, ← hd, mul_smul, hγ]
  have hcx' : c⁻¹ * x = x * c⁻¹ := by
    exact Commute.inv_left (show Commute c x from hcx)
  have hαF : ∀ h ∈ H, h • α = α := fun h hh => ((memH h).mp hh).1
  have hβF : ∀ h ∈ H, h • β = β := fun h hh => ((memH h).mp hh).2
  have charH : ∀ g : G, g ∈ H ↔ ∀ γ : Ω, (∀ h ∈ H, h • γ = γ) → g • γ = γ := by
    intro g
    constructor
    · intro hg γ hγ; exact hγ g hg
    · intro hg; exact (memH g).mpr ⟨hg α hαF, hg β hβF⟩
  rw [Subgroup.mem_normalizer_iff]
  intro h
  rw [charH h, charH (c * h * c⁻¹)]
  constructor
  · intro hh γ hγ
    have h1 := pres _ hcx' γ hγ
    rw [mul_smul, mul_smul, hh _ h1, smul_inv_smul]
  · intro hh γ hγ
    have h1 := hh _ (pres _ hcx γ hγ)
    rw [mul_smul, mul_smul, inv_smul_smul] at h1
    exact smul_left_cancel c h1
