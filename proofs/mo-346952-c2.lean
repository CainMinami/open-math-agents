import OMAStatements.S_mo_346952_c2
import Mathlib

namespace W11Torus

open OMA.S_mo_346952_c2

/-- The covering map `ℝ^n → T^n`. -/
noncomputable def cov (n : ℕ) : (Fin n → ℝ) → (Fin n → AddCircle (1 : ℝ)) :=
  Pi.map fun _ x => (x : AddCircle (1 : ℝ))

lemma cov_oqm (n : ℕ) : IsOpenQuotientMap (cov n) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

lemma coe_eq_iff (a b : ℝ) : ((a : AddCircle (1 : ℝ)) = b) ↔ ∃ k : ℤ, (k : ℝ) = b - a := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨-k, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨-k, by push_cast; linarith⟩

lemma rel_iff (n : ℕ) (x y : Fin n → ℝ) :
    (AddDoubleCosetSetoid (lattice n) (⊥ : AddSubgroup (Fin n → ℝ))) x y ↔ cov n x = cov n y := by
  constructor
  · rintro ⟨γ, hγ, h, hh, rfl⟩
    rw [AddSubgroup.mem_bot] at hh
    subst hh
    funext i
    obtain ⟨k, hk⟩ := hγ i
    simp only [cov, Pi.map_apply, Pi.add_apply, add_zero]
    rw [coe_eq_iff]
    exact ⟨k, by rw [hk]; ring⟩
  · intro hxy
    refine ⟨y - x, fun i => ?_, 0, AddSubgroup.zero_mem _, by abel⟩
    have := congrFun hxy i
    simp only [cov, Pi.map_apply] at this
    obtain ⟨k, hk⟩ := (coe_eq_iff _ _).1 this
    exact ⟨k, by simp [hk]⟩

end W11Torus

open W11Torus OMA.S_mo_346952_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_346952_c2.main := by
  intro n
  set s := AddDoubleCosetSetoid (lattice n) (⊥ : AddSubgroup (Fin n → ℝ))
  have hq := (cov_oqm n).isQuotientMap
  constructor
  · have : ((lattice n : AddSubgroup (Fin n → ℝ)) : Set (Fin n → ℝ)) = cov n ⁻¹' {cov n 0} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
      rw [eq_comm, ← rel_iff]
      constructor
      · intro hx
        exact ⟨x, hx, 0, AddSubgroup.zero_mem _, by simp⟩
      · rintro ⟨γ, hγ, h, hh, e⟩
        rw [AddSubgroup.mem_bot] at hh
        subst hh
        simpa [e] using hγ
    rw [this]
    exact isClosed_singleton.preimage hq.continuous
  · let g : Quotient s → (Fin n → AddCircle (1 : ℝ)) :=
      Quotient.lift (cov n) fun a b h => (rel_iff n a b).1 h
    have hg : IsHomeomorph g := by
      rw [isHomeomorph_iff_isQuotientMap_injective]
      refine ⟨?_, ?_⟩
      · refine Topology.IsQuotientMap.of_comp_isQuotientMap (f := Quotient.mk s) isQuotientMap_quotient_mk' ?_
        exact hq
      · intro a b hab
        induction a using Quotient.inductionOn
        induction b using Quotient.inductionOn
        exact Quotient.sound ((rel_iff n _ _).2 hab)
    exact ⟨(hg.homeomorph g).symm⟩
