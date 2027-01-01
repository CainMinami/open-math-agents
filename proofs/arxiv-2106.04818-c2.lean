import OMAStatements.S_arxiv_2106_04818_c2
import Mathlib

namespace P2106_04818
open OMA.S_arxiv_2106_04818_c2

variable {G : Type} [Group G]

open Classical in
/-- Extension by zero. -/
noncomputable def ext0 (H : Subgroup G) (θ : H → ℂ) (g : G) : ℂ := if h : g ∈ H then θ ⟨g, h⟩ else 0

lemma ext0_conj {H : Subgroup G} {θ : H → ℂ} (hθ : ∀ a b : H, θ (a⁻¹ * b * a) = θ b) (h : H) (g : G) :
    ext0 H θ ((h : G)⁻¹ * g * h) = ext0 H θ g := by
  unfold ext0
  by_cases hg : g ∈ H
  · have h1 : (h : G)⁻¹ * g * h ∈ H := H.mul_mem (H.mul_mem (H.inv_mem h.2) hg) h.2
    rw [dif_pos hg, dif_pos h1]
    exact hθ h ⟨g, hg⟩
  · have h1 : ¬ (h : G)⁻¹ * g * h ∈ H := by
      intro h1
      apply hg
      have := H.mul_mem (H.mul_mem h.2 h1) (H.inv_mem h.2)
      convert this using 1
      group
    rw [dif_neg hg, dif_neg h1]

/-- Any representative may be used. -/
lemma rep {H : Subgroup G} {θ : H → ℂ} (hθ : ∀ a b : H, θ (a⁻¹ * b * a) = θ b) (g t : G) :
    ext0 H θ ((t : G ⧸ H).out⁻¹ * g * (t : G ⧸ H).out) = ext0 H θ (t⁻¹ * g * t) := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H t
  rw [hh, ← ext0_conj hθ h (t⁻¹ * g * t)]
  congr 1
  group

lemma char_class {χ : G → ℂ} (h : IsChar χ) (a b : G) : χ (a⁻¹ * b * a) = χ b := by
  obtain ⟨n, ρ, rfl⟩ := h
  show LinearMap.trace ℂ _ (ρ (a⁻¹ * b * a)) = LinearMap.trace ℂ _ (ρ b)
  rw [map_mul, LinearMap.trace_mul_comm, ← map_mul]
  congr 2
  group

lemma char_restrict {K : Type} [Group K] {χ : G → ℂ} (h : IsChar χ) (f : K →* G) : IsChar fun k => χ (f k) := by
  obtain ⟨n, ρ, rfl⟩ := h
  exact ⟨n, ρ.comp f, rfl⟩

lemma index_eq [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) (H : Subgroup G) (a : ℕ)
    (hH : H.index = p ^ a) : (H.subgroupOf P).index = p ^ a := by
  have hp : p.Prime := Fact.out
  have h1 : (H ⊓ (P : Subgroup G)).relIndex P * (P : Subgroup G).index = (H ⊓ P).index :=
    Subgroup.relIndex_mul_index inf_le_right
  have h2 : (H ⊓ (P : Subgroup G)).relIndex H * H.index = (H ⊓ P).index :=
    Subgroup.relIndex_mul_index inf_le_left
  rw [Subgroup.inf_relIndex_right] at h1
  have h3 : p ^ a ∣ H.relIndex P * (P : Subgroup G).index := by
    rw [h1, ← h2, hH]; exact dvd_mul_left _ _
  have h4 : p ^ a ∣ H.relIndex P :=
    (hp.coprime_pow_of_not_dvd P.not_dvd_index).symm.dvd_of_dvd_mul_right h3
  have h5 : H.relIndex P ≤ H.index := by
    rw [← Subgroup.relIndex_top_right H]
    exact Subgroup.relIndex_le_of_le_right le_top (by
      rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite)
  have h6 : H.relIndex P ≠ 0 := Subgroup.index_ne_zero_of_finite
  exact le_antisymm (h5.trans hH.le) (Nat.le_of_dvd (Nat.pos_of_ne_zero h6) h4)

/-- Mackey's formula when `P H = G`. -/
lemma mackey [Finite G] (P H : Subgroup G) (hidx : (H.subgroupOf P).index = H.index) {ψ : H → ℂ}
    (hψ : ∀ a b : H, ψ (a⁻¹ * b * a) = ψ b) (x : P) :
    ind H ψ x = ind (H.subgroupOf P) (fun q => ψ ⟨((q : P) : G), q.2⟩) x := by
  let Q := H.subgroupOf P
  let θ : Q → ℂ := fun q => ψ ⟨((q : P) : G), q.2⟩
  let F : P ⧸ Q → G ⧸ H := Quotient.map' (fun u : P => (u : G)) (by
    intro u v huv
    rw [QuotientGroup.leftRel_apply] at huv ⊢
    exact huv)
  have hFmk : ∀ u : P, F (u : P ⧸ Q) = ((u : G) : G ⧸ H) := fun u => rfl
  have hinj : Function.Injective F := by
    intro c d h
    induction c using QuotientGroup.induction_on with | _ u =>
    induction d using QuotientGroup.induction_on with | _ v =>
    rw [hFmk, hFmk, QuotientGroup.eq] at h
    rw [QuotientGroup.eq]
    exact h
  have hbij : Function.Bijective F := by
    rw [Nat.bijective_iff_injective_and_card]
    exact ⟨hinj, hidx⟩
  have hθ : ∀ a b : Q, θ (a⁻¹ * b * a) = θ b := fun a b => hψ ⟨((a : P) : G), a.2⟩ ⟨((b : P) : G), b.2⟩
  show ∑ᶠ c : G ⧸ H, ext0 H ψ (c.out⁻¹ * x * c.out) = ∑ᶠ c : P ⧸ Q, ext0 Q θ (c.out⁻¹ * x * c.out)
  refine (finsum_eq_of_bijective F hbij fun c => ?_).symm
  induction c using QuotientGroup.induction_on with | _ u =>
  rw [hFmk, rep hψ, rep hθ]
  unfold ext0
  by_cases h : (u : G)⁻¹ * x * u ∈ H
  · have h' : u⁻¹ * x * u ∈ Q := h
    rw [dif_pos h, dif_pos h']; rfl
  · have h' : ¬ u⁻¹ * x * u ∈ Q := h
    rw [dif_neg h, dif_neg h']

lemma ind_one [Finite G] (H : Subgroup G) (ψ : H → ℂ) : ind H ψ 1 = H.index * ψ 1 := by
  have h1 : ∀ c : G ⧸ H, ext0 H ψ (c.out⁻¹ * 1 * c.out) = ψ 1 := by
    intro c
    have h2 : c.out⁻¹ * 1 * c.out = 1 := by group
    rw [h2]; unfold ext0
    rw [dif_pos H.one_mem]; rfl
  show ∑ᶠ c : G ⧸ H, ext0 H ψ (c.out⁻¹ * 1 * c.out) = _
  have := Fintype.ofFinite (G ⧸ H)
  simp only [h1]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rfl

end P2106_04818

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_04818_c2.main := by
  intro G _ _ p hp P H a ψ m hH hψ hm hpm
  have hidx := P2106_04818.index_eq P H a hH
  have hcl := P2106_04818.char_class hψ
  have hmac := P2106_04818.mackey (P : Subgroup G) H (hidx.trans hH.symm) hcl
  have hfac : (p ^ a * m).factorization p = a := by
    have hm0 : m ≠ 0 := by rintro rfl; exact hpm (dvd_zero p)
    rw [Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero) hm0, Finsupp.add_apply,
      hp.out.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hpm]
    simp
  refine ⟨p ^ a * m, ?_, hfac, ?_, hidx, hmac⟩
  · rw [P2106_04818.ind_one, hm, hH]; push_cast; rfl
  · refine AddSubgroup.subset_closure ⟨H.subgroupOf P, _, ?_, by rw [hfac]; exact hidx, funext hmac⟩
    exact P2106_04818.char_restrict hψ
      (((P : Subgroup G).subtype.comp (H.subgroupOf P).subtype).codRestrict H fun q => q.2)
