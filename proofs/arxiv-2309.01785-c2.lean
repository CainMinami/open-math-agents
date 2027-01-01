import OMAStatements.S_arxiv_2309_01785_c2
import Mathlib

open Matrix Module

namespace SpInv
open OMA.S_arxiv_2309_01785_c2

variable {K : Type} [Field K]

section lin
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The `ε`-eigenspace. -/
abbrev E (L : V →ₗ[K] V) (ε : K) : Submodule K V := LinearMap.ker (L - ε • LinearMap.id)

omit [FiniteDimensional K V] in
lemma mem_E (L : V →ₗ[K] V) (ε : K) (x : V) : x ∈ E L ε ↔ L x = ε • x := by
  simp [E, LinearMap.mem_ker, sub_eq_zero]

lemma dims (h2 : (2 : K) ≠ 0) (L : V →ₗ[K] V) (hL : ∀ x, L (L x) = x) :
    finrank K (E L 1) + finrank K (E L (-1)) = finrank K V := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (E L 1) (E L (-1))
  have hinf : E L 1 ⊓ E L (-1) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h3⟩
    have h1 := (mem_E L 1 x).1 h1
    have h3 := (mem_E L (-1) x).1 h3
    rw [h1] at h3
    have : (2 : K) • x = 0 := by
      rw [two_smul]; nth_rw 1 [← one_smul K x]; rw [h3]; simp
    simpa [h2] using this
  have hsup : E L 1 ⊔ E L (-1) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨(2:K)⁻¹ • (x + L x), ?_, (2:K)⁻¹ • (x - L x), ?_, ?_⟩
    · rw [mem_E, map_smul, map_add, hL, one_smul, add_comm]
    · rw [mem_E, map_smul, map_sub, hL]; module
    · rw [← smul_add, add_add_sub_cancel, ← two_smul K x, smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [hinf, hsup, finrank_bot, finrank_top] at h
  omega

lemma even_neg (h2 : (2 : K) ≠ 0) (L : V →ₗ[K] V) (hL : ∀ x, L (L x) = x) (hd : LinearMap.det L = 1) :
    Even (finrank K (E L (-1))) := by
  have he : E L (-1) ≤ (E L (-1)).comap L := by
    intro x hx
    rw [Submodule.mem_comap, mem_E, hL]
    rw [(mem_E _ _ _).1 hx]; simp
  have h := LinearMap.det_eq_det_mul_det (E L (-1)) L he
  have h1 : L.restrict (p := E L (-1)) (q := E L (-1)) (fun x hx => he hx) = (-1 : K) • LinearMap.id := by
    ext x
    have := (mem_E _ _ _).1 x.2
    simpa using this
  have h3 : (E L (-1)).mapQ (E L (-1)) L he = LinearMap.id := by
    ext x
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.id_apply]
    rw [Submodule.Quotient.eq, mem_E, map_sub, hL]
    simp
  rw [hd, h1, h3, LinearMap.det_id, mul_one, LinearMap.det_smul, LinearMap.det_id, mul_one] at h
  by_contra hc
  rw [Nat.not_even_iff_odd] at hc
  rw [hc.neg_one_pow] at h
  exact h2 (by linear_combination h)

/-- In dimension `4k+2` an involution of determinant one has an eigenspace of dimension at least `2k+2`. -/
lemma big (h2 : (2 : K) ≠ 0) (L : V →ₗ[K] V) (hL : ∀ x, L (L x) = x) (hd : LinearMap.det L = 1) (k : ℕ)
    (hV : finrank K V = 4 * k + 2) : ∃ ε : K, ε * ε = 1 ∧ 2 * k + 2 ≤ finrank K (E L ε) := by
  have h := dims h2 L hL
  obtain ⟨r, hr⟩ := even_neg h2 L hL hd
  by_cases hc : 2 * k + 2 ≤ finrank K (E L (-1))
  · exact ⟨-1, by simp, hc⟩
  · exact ⟨1, by simp, by omega⟩

end lin

variable {m : ℕ}

lemma form_inv {c : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K} (hc : c ∈ symplecticGroup (Fin m) K)
    (x y : Fin m ⊕ Fin m → K) : (c *ᵥ x) ⬝ᵥ (J (Fin m) K *ᵥ (c *ᵥ y)) = x ⬝ᵥ (J (Fin m) K *ᵥ y) := by
  have h := SymplecticGroup.mem_iff'.1 hc
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h]

lemma form_alt (x y : Fin m ⊕ Fin m → K) : x ⬝ᵥ (J (Fin m) K *ᵥ y) = -(y ⬝ᵥ (J (Fin m) K *ᵥ x)) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]

lemma part1 (k : ℕ) (g : Matrix (Fin (2 * k + 1) ⊕ Fin (2 * k + 1)) (Fin (2 * k + 1) ⊕ Fin (2 * k + 1)) K)
    (h2 : (2 : K) ≠ 0)
    (hg : ∀ x : Fin (2 * k + 1) ⊕ Fin (2 * k + 1) → K, x ≠ 0 →
      x ⬝ᵥ (J (Fin (2 * k + 1)) K *ᵥ (g *ᵥ x)) ≠ 0) :
    ¬ IsProdThreeInvolutions g := by
  rintro ⟨a, ha, b, hb, c, hc, a2, b2, c2, rfl⟩
  have hV : finrank K (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) → K) = 4 * k + 2 := by simp; ring
  have inv : ∀ a : Matrix (Fin (2 * k + 1) ⊕ Fin (2 * k + 1)) (Fin (2 * k + 1) ⊕ Fin (2 * k + 1)) K,
      a * a = 1 → ∀ x, toLin' a (toLin' a x) = x := by
    intro a h x
    rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h, one_mulVec]
  obtain ⟨ε, e1, e2⟩ := big h2 (toLin' a) (inv a a2)
    (by rw [LinearMap.det_toLin', SymplecticGroup.det_eq_one ha]) k hV
  obtain ⟨δ, d1, d2⟩ := big h2 (toLin' b) (inv b b2)
    (by rw [LinearMap.det_toLin', SymplecticGroup.det_eq_one hb]) k hV
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (E (toLin' a) ε) (E (toLin' b) δ)
  have hle := Submodule.finrank_le (E (toLin' a) ε ⊔ E (toLin' b) δ)
  have hpos : 0 < finrank K ↥(E (toLin' a) ε ⊓ E (toLin' b) δ) := by omega
  obtain ⟨⟨x, hxa, hxb⟩, hx0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  have hxa : a *ᵥ x = ε • x := (mem_E _ _ _).1 hxa
  have hxb : b *ᵥ x = δ • x := (mem_E _ _ _).1 hxb
  have hx : x ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hcc : c *ᵥ (c *ᵥ x) = x := by rw [mulVec_mulVec, c2, one_mulVec]
  have hy : c *ᵥ x ≠ 0 := by
    intro h; rw [h, mulVec_zero] at hcc; exact hx hcc.symm
  apply hg _ hy
  have e : (a * b * c) *ᵥ (c *ᵥ x) = (δ * ε) • x := by
    rw [← mulVec_mulVec, hcc, ← mulVec_mulVec, hxb, mulVec_smul, hxa, smul_smul]
  have h1 := form_inv hc x (c *ᵥ x)
  rw [hcc] at h1
  have h3 := form_alt (c *ᵥ x) x
  rw [← h1] at h3
  have h4 : (c *ᵥ x) ⬝ᵥ (J (Fin (2 * k + 1)) K *ᵥ x) = 0 := by
    have : (2 : K) * ((c *ᵥ x) ⬝ᵥ (J (Fin (2 * k + 1)) K *ᵥ x)) = 0 := by linear_combination h3
    simpa [h2] using this
  rw [e, mulVec_smul, dotProduct_smul, h4, smul_zero]

end SpInv

open OMA.S_arxiv_2309_01785_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01785_c2.main := by
  refine ⟨fun K _ k g h2 hg => SpInv.part1 k g h2 hg, fun K _ _ _ k => ⟨SymplecticGroup.J_mem _ _, ?_⟩⟩
  refine SpInv.part1 k _ two_ne_zero fun x hx h => hx ?_
  rw [mulVec_mulVec, J_squared, neg_mulVec, one_mulVec, dotProduct_neg, neg_eq_zero] at h
  exact dotProduct_self_eq_zero.1 h
