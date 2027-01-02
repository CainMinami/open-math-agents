import OMAStatements.S_mo_302735_c2
import Mathlib

namespace MO302735B

open OMA.S_mo_302735_c2

lemma key {A : Type} [AddCommGroup A] {p : ℕ} [Fact p.Prime] [Module (ZMod p) A]
    (hfield : ∀ f : AddMonoid.End A, f ≠ 0 → ∃ g, g * f = 1) (a : A) (ha : a ≠ 0) (x : A) :
    ∃ c : ZMod p, x = c • a := by
  by_contra hx
  push Not at hx
  have hmem : x ∉ Submodule.span (ZMod p) {a} := by
    rw [Submodule.mem_span_singleton]; rintro ⟨c, rfl⟩; exact hx c rfl
  obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hmem inferInstance
  have hφa : φ a = 0 := by
    have : φ a ∈ (Submodule.span (ZMod p) {a}).map φ :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self a)
    rw [hφ] at this; simpa using this
  have hx0 : x ≠ 0 := fun h => hx 0 (by rw [h, zero_smul])
  let f : AddMonoid.End A := (φ.smulRight x).toAddMonoidHom
  have hfx : f x = φ x • x := rfl
  have hfa : f a = 0 := by
    show φ a • x = 0
    rw [hφa, zero_smul]
  have hf0 : f ≠ 0 := by
    intro h
    have h1 : f x = 0 := by rw [h]; rfl
    rw [hfx, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact hφx h1
    · exact hx0 h1
  obtain ⟨g, hg⟩ := hfield f hf0
  have h2 : (g * f) a = a := by rw [hg]; rfl
  have h3 : (g * f) a = g (f a) := rfl
  rw [h3, hfa, map_zero] at h2
  exact ha h2.symm

lemma nt {A : Type} [AddCommGroup A] (a : A) (ha : a ≠ 0) : Nontrivial (AddMonoid.End A) := by
  refine ⟨⟨0, 1, fun h => ha ?_⟩⟩
  have : (0 : AddMonoid.End A) a = (1 : AddMonoid.End A) a := by rw [h]
  exact this.symm

lemma end_bij {A : Type} [AddCommGroup A] {p : ℕ} [Fact p.Prime] [Module (ZMod p) A]
    (hfield : ∀ f : AddMonoid.End A, f ≠ 0 → ∃ g, g * f = 1) (a : A) (ha : a ≠ 0) :
    Function.Bijective (Module.toAddMonoidEnd (ZMod p) A) := by
  have := nt a ha
  refine ⟨(Module.toAddMonoidEnd (ZMod p) A).injective, ?_⟩
  intro f
  obtain ⟨c, hc⟩ := key (p := p) hfield a ha (f a)
  refine ⟨c, ?_⟩
  ext x
  obtain ⟨d, rfl⟩ := key (p := p) hfield a ha x
  show c • (d • a) = f (d • a)
  rw [ZMod.map_smul, hc, smul_comm]

lemma field_end {K A : Type} [Field K] [AddCommGroup A] (e : K ≃+* AddMonoid.End A) :
    ∀ f : AddMonoid.End A, f ≠ 0 → ∃ g, g * f = 1 := by
  intro f hf
  refine ⟨e (e.symm f)⁻¹, ?_⟩
  have hne : e.symm f ≠ 0 := by
    intro h; apply hf; rw [← e.apply_symm_apply f, h, map_zero]
  rw [← e.apply_symm_apply f, ← map_mul, e.apply_symm_apply, inv_mul_cancel₀ hne, map_one]

lemma forward (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (A : Type) [AddCommGroup A] (e : K ≃+* AddMonoid.End A) : Nonempty (K ≃+* ZMod p) := by
  have hp : ∀ a : A, p • a = 0 := by
    intro a
    have h1 : e (p : K) = 0 := by rw [CharP.cast_eq_zero, map_zero]
    rw [map_natCast] at h1
    have : (p : AddMonoid.End A) a = 0 := by rw [h1]; rfl
    rwa [AddMonoid.End.natCast_apply] at this
  let _ : Module (ZMod p) A := AddCommGroup.zmodModule hp
  have hfield := field_end e
  have : ∃ a : A, a ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : (1 : AddMonoid.End A) = 0 := by ext a; exact h _
    have h2 : (1 : K) = 0 := by
      rw [← e.symm_apply_apply 1, map_one, h1, map_zero]
    exact one_ne_zero h2
  obtain ⟨a, ha⟩ := this
  exact ⟨e.trans (RingEquiv.ofBijective _ (end_bij hfield a ha)).symm⟩

lemma zmod_end (p : ℕ) [Fact p.Prime] : Nonempty (ZMod p ≃+* AddMonoid.End (ZMod p)) := by
  have := nt (1 : ZMod p) one_ne_zero
  refine ⟨RingEquiv.ofBijective (Module.toAddMonoidEnd (ZMod p) (ZMod p)) ⟨
    (Module.toAddMonoidEnd (ZMod p) (ZMod p)).injective, ?_⟩⟩
  intro f
  refine ⟨f 1, ?_⟩
  ext x
  show f 1 • x = f x
  have : f x = f (x • 1) := by rw [smul_eq_mul, mul_one]
  rw [this, ZMod.map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

lemma rat_end : Nonempty (ℚ ≃+* AddMonoid.End ℚ) := by
  have := nt (1 : ℚ) one_ne_zero
  refine ⟨RingEquiv.ofBijective (Module.toAddMonoidEnd ℚ ℚ) ⟨
    (Module.toAddMonoidEnd ℚ ℚ).injective, ?_⟩⟩
  intro f
  refine ⟨f 1, ?_⟩
  ext x
  show f 1 • x = f x
  have : f x = f (x • 1) := by rw [smul_eq_mul, mul_one]
  rw [this, map_rat_smul, smul_eq_mul, smul_eq_mul, mul_comm]

end MO302735B

open OMA.S_mo_302735_c2 MO302735B in
theorem OMA.solution : type_of% @OMA.S_mo_302735_c2.main := by
  refine ⟨?_, ⟨ℚ, inferInstance, rat_end⟩⟩
  intro p _ K _ _
  constructor
  · rintro ⟨A, _, ⟨e⟩⟩
    exact forward p K A e
  · rintro ⟨e⟩
    obtain ⟨e'⟩ := zmod_end p
    exact ⟨ZMod p, inferInstance, ⟨e.trans e'⟩⟩
