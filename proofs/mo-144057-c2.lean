import OMAStatements.S_mo_144057_c2
import Mathlib

namespace P144057
open LaurentPolynomial OMA.S_mo_144057_c2

section
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {F : ℤ → Submodule R M} {G : ℤ → Submodule R N} {f : M →ₗ[R] N}

lemma gr_mk (hf : ∀ p, ∀ x ∈ F p, f x ∈ G p) (p : ℤ) (x : F p) :
    grMap F G f hf p (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨f x, hf p x x.2⟩ := rfl

lemma mk_zero {F : ℤ → Submodule R M} {p : ℤ} (x : F p) :
    (Submodule.Quotient.mk x : F p ⧸ (F (p - 1)).submoduleOf (F p)) = 0 ↔ (x : M) ∈ F (p - 1) := by
  rw [Submodule.Quotient.mk_eq_zero]; rfl

lemma faithful (hF : IsGoodFiltration F) (hf : ∀ p, ∀ x ∈ F p, f x ∈ G p)
    (hs : ∀ p x, f x ∈ G p → ∃ y ∈ F p, f y = f x) (h0 : ∀ p, grMap F G f hf p = 0) : f = 0 := by
  obtain ⟨-, hex, p₀, hp₀⟩ := hF
  have step : ∀ p, ∀ x ∈ F p, ∃ y ∈ F (p - 1), f y = f x := by
    intro p x hx
    refine hs _ _ ?_
    have := LinearMap.congr_fun (h0 p) (Submodule.Quotient.mk ⟨x, hx⟩)
    rw [gr_mk, LinearMap.zero_apply, mk_zero] at this
    exact this
  have it : ∀ k : ℕ, ∀ p, ∀ x ∈ F p, ∃ y ∈ F (p - k), f y = f x := by
    intro k
    induction k with
    | zero => intro p x hx; exact ⟨x, by simpa using hx, rfl⟩
    | succ k ih =>
      intro p x hx
      obtain ⟨y, hy, e⟩ := ih p x hx
      obtain ⟨z, hz, e'⟩ := step _ y hy
      exact ⟨z, by push_cast; rwa [← sub_sub], e'.trans e⟩
  ext x
  obtain ⟨p, hp⟩ := hex x
  obtain ⟨y, hy, e⟩ := it (p - p₀).toNat p x hp
  rw [hp₀ _ (by omega), Submodule.mem_bot] at hy
  rw [← e, hy]; simp

lemma conservative (hF : IsGoodFiltration F) (hG : IsGoodFiltration G) (hf : ∀ p, ∀ x ∈ F p, f x ∈ G p)
    (hb : ∀ p, Function.Bijective (grMap F G f hf p)) :
    Function.Bijective f ∧ ∀ p, (F p).map f = G p := by
  obtain ⟨hm, hex, p₀, hp₀⟩ := hF
  obtain ⟨-, hex', q₀, hq₀⟩ := hG
  have inj : ∀ k : ℕ, ∀ p, ∀ x ∈ F p, f x = 0 → x ∈ F (p - k) := by
    intro k
    induction k with
    | zero => intro p x hx _; simpa using hx
    | succ k ih =>
      intro p x hx h
      have h1 := ih p x hx h
      have h2 : grMap F G f hf _ (Submodule.Quotient.mk ⟨x, h1⟩) = 0 := by
        rw [gr_mk, mk_zero]; simp [h]
      have h3 := (hb (p - k)).1 (h2.trans (map_zero _).symm)
      rw [mk_zero] at h3
      push_cast; rwa [← sub_sub]
  have sur : ∀ k : ℕ, ∀ p, p ≤ q₀ + k → ∀ y ∈ G p, ∃ x ∈ F p, f x = y := by
    intro k
    induction k with
    | zero =>
      intro p hp y hy
      rw [hq₀ p (by simpa using hp), Submodule.mem_bot] at hy
      exact ⟨0, zero_mem _, by simp [hy]⟩
    | succ k ih =>
      intro p hp y hy
      obtain ⟨c, hc⟩ := (hb p).2 (Submodule.Quotient.mk ⟨y, hy⟩)
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      rw [gr_mk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, mk_zero] at hc
      obtain ⟨z, hz, e⟩ := ih (p - 1) (by push_cast at hp; omega) _ hc
      refine ⟨x - z, sub_mem x.2 (hm (by omega) hz), ?_⟩
      rw [map_sub, e]; simp
  refine ⟨⟨?_, fun y => ?_⟩, fun p => le_antisymm ?_ ?_⟩
  · refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
    obtain ⟨p, hp⟩ := hex x
    have := inj (p - p₀).toNat p x hp hx
    rwa [hp₀ _ (by omega), Submodule.mem_bot] at this
  · obtain ⟨p, hp⟩ := hex' y
    obtain ⟨x, _, e⟩ := sur (p - q₀).toNat p (by omega) y hp
    exact ⟨x, e⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hf p x hx
  · intro y hy
    obtain ⟨x, hx, e⟩ := sur (p - q₀).toNat p (by omega) y hy
    exact ⟨x, hx, e⟩
end

lemma θ_T (α : ℂ) (n : ℤ) : θ α (T n) = ((n : ℂ) + α) • T n := by
  have := (AddMonoidAlgebra.basis ℤ ℂ).constr_basis ℂ (fun n : ℤ => ((n : ℂ) + α) • (T n : ℂ[T;T⁻¹])) n
  rwa [AddMonoidAlgebra.basis_apply] at this

lemma lin_ext {f g : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ[T;T⁻¹]} (h : ∀ n, f (T n) = g (T n)) : f = g :=
  (AddMonoidAlgebra.basis ℤ ℂ).ext fun n => by rw [AddMonoidAlgebra.basis_apply]; exact h n

lemma θ_coeff (α : ℂ) (m : ℂ[T;T⁻¹]) (n : ℤ) : (θ α m).coeff n = ((n : ℂ) + α) * m.coeff n := by
  let c : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ := { toFun := fun m => m.coeff n, map_add' := by simp, map_smul' := by simp }
  have : c ∘ₗ θ α = ((n : ℂ) + α) • c := by
    refine (AddMonoidAlgebra.basis ℤ ℂ).ext fun k => ?_
    rw [AddMonoidAlgebra.basis_apply]
    change (θ α (T k)).coeff n = ((n : ℂ) + α) * (T k : ℂ[T;T⁻¹]).coeff n
    rw [θ_T]
    by_cases h : k = n <;> simp [h]
  exact LinearMap.congr_fun this m

end P144057

open P144057 LaurentPolynomial OMA.S_mo_144057_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_144057_c2.main := by
  refine ⟨fun R M N _ _ _ _ _ F G hF hG f hf => ⟨faithful hF hf, conservative hF hG hf⟩, ?_, fun α β => ⟨?_, ?_⟩⟩
  · intro α p m hm
    unfold hodge at *
    split_ifs at * with h
    · trivial
    · rw [Submodule.mem_bot] at *; rw [hm, map_zero]
  · rintro ⟨f, hf0, hf⟩
    have hp : f 1 ≠ 0 := fun h => hf0 (LinearMap.ext_ring (by simpa using h))
    have h1 : θ β (f 1) = α • f 1 := by
      rw [← hf, ← T_zero, θ_T, Int.cast_zero, zero_add, T_zero]
      have := f.map_smul (C α) 1
      rw [smul_eq_mul, mul_one] at this
      rw [Algebra.smul_def, ← C_eq_algebraMap, mul_one, this, smul_eq_mul, Algebra.smul_def, ← C_eq_algebraMap]
    obtain ⟨n, hn⟩ : ∃ n, (f 1).coeff n ≠ 0 := by
      by_contra h
      push Not at h
      exact hp (LaurentPolynomial.ext fun n => by simpa using h n)
    refine ⟨n, ?_⟩
    have h2 := congrArg (fun m : ℂ[T;T⁻¹] => m.coeff n) h1
    simp only [θ_coeff] at h2
    have h3 : ((n : ℂ) + β) * (f 1).coeff n = α * (f 1).coeff n := by simpa using h2
    linear_combination -(mul_right_cancel₀ hn h3)
  · rintro ⟨n, hn⟩
    refine ⟨LinearMap.mulLeft ℂ[T;T⁻¹] (T n), fun h => ?_, fun m => ?_⟩
    · have := LinearMap.congr_fun h 1
      rw [LinearMap.mulLeft_apply, mul_one, LinearMap.zero_apply] at this
      exact (isUnit_T n).ne_zero this
    · have : (LinearMap.mulLeft ℂ (T n : ℂ[T;T⁻¹])) ∘ₗ θ α = θ β ∘ₗ LinearMap.mulLeft ℂ (T n : ℂ[T;T⁻¹]) := by
        refine lin_ext fun k => ?_
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, θ_T, ← T_add, mul_smul_comm]
        congr 1
        push_cast
        linear_combination hn
      exact LinearMap.congr_fun this m
