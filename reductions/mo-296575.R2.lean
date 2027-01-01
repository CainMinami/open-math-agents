import OMAStatements.S_mo_296575

-- Credit: @djinyus
-- Source: https://mathoverflow.net/questions/296575
-- Source: https://www.math.umd.edu/~laskow/713/Spring17/juliarobinson.pdf (Julia Robinson)
-- Source: https://scholars.lib.ntu.edu.tw/server/api/core/bitstreams/5db54c14-a9a1-47a0-82e9-5116bbbd998c/content (Hua's theorem)
/-
Recover the missing operation directly on each ultrapower. Both criteria
are equivalences. No extension of a partial permutation is assumed here.
-/

namespace OMA.R_mo_296575_R2

open Filter OMA.S_mo_296575

private lemma robinson {A : Type} [CommRing A] [IsDomain A] (x y z : A) (hz : z ≠ 0) :
    x + y = z ↔ (z*x+1)*(z*y+1) = z*z*(x*y+1)+1 := by
  constructor
  · intro h
    subst z
    ring
  · intro h
    apply mul_left_cancel₀ hz
    linear_combination h

private lemma recover_add {A : Type} [CommRing A] [IsDomain A] (e : A ≃* A)
    (hs : ∀ t, e (t+1) = e t + 1) (x y : A) : e (x+y) = e x + e y := by
  have good (u v : A) (h : u+v ≠ 0) : e (u+v) = e u + e v := by
    have ne : e (u+v) ≠ 0 := by
      rw [← map_zero e]
      exact e.injective.ne h
    have eq := congrArg e ((robinson u v (u+v) h).mp rfl)
    simp only [map_mul,hs] at eq
    exact ((robinson _ _ _ ne).mpr eq).symm
  by_cases h : x+y = 0
  · have eq := good x (y+1) (by rw [← add_assoc,h,zero_add]; exact one_ne_zero)
    rw [← add_assoc,hs,hs,← add_assoc] at eq
    exact add_right_cancel eq
  · exact good x y h

theorem multiplicative_criterion (A : Type) [CommRing A] [IsDomain A] :
    HasNontrivialAutomorphism A ↔
      ∃ (e : A ≃* A) (x : A), e x ≠ x ∧ ∀ t, e (t+1) = e t + 1 := by
  constructor
  · rintro ⟨e,x,hx⟩
    exact ⟨e.toMulEquiv,x,hx,fun t => (map_add e t 1).trans (by rw [map_one]; rfl)⟩
  · rintro ⟨e,x,hx,hs⟩
    let r : A ≃+* A := { e with map_add' := recover_add e hs }
    exact ⟨r,x,hx⟩

private lemma hua {K : Type} [Field K] (x : K) (h : x ≠ 0) (h' : x ≠ 1) :
    x^2 = x - (x⁻¹ + (1-x)⁻¹)⁻¹ := by
  have ht : 1-x ≠ 0 := sub_ne_zero.mpr h'.symm
  have eq : x⁻¹ + (1-x)⁻¹ = (x*(1-x))⁻¹ := by
    field_simp
    ring
  rw [eq,inv_inv]
  ring

private lemma recover_mul {K : Type} [Field K] [CharZero K] (e : K ≃+ K)
    (one : e 1 = 1) (inv : ∀ t, e (t⁻¹) = (e t)⁻¹) (x y : K) :
    e (x*y) = e x * e y := by
  have sq (z : K) : e (z^2) = (e z)^2 := by
    by_cases hz : z = 0
    · simp [hz]
    by_cases ho : z = 1
    · simp [ho,one]
    have nz : e z ≠ 0 := fun h => hz (e.injective (h.trans (map_zero e).symm))
    have no : e z ≠ 1 := fun h => ho (e.injective (h.trans one.symm))
    rw [hua z hz ho, hua (e z) nz no]
    simp only [map_sub,map_add,inv,one]
  have h := sq (x+y)
  rw [show (x+y)^2 = x^2+y^2+(x*y+x*y) by ring] at h
  simp only [map_add, sq] at h
  apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
  linear_combination h

theorem additive_criterion (K : Type) [Field K] [CharZero K] :
    HasNontrivialAutomorphism K ↔
      ∃ (e : K ≃+ K) (x : K), e x ≠ x ∧ e 1 = 1 ∧ ∀ t, e (t⁻¹) = (e t)⁻¹ := by
  constructor
  · rintro ⟨e,x,hx⟩
    exact ⟨e.toAddEquiv,x,hx,map_one e,map_inv₀ e⟩
  · rintro ⟨e,x,hx,one,inv⟩
    let r : K ≃+* K := { e with map_mul' := recover_mul e one inv }
    exact ⟨r,x,hx⟩

/-- A multiplicative symmetry commuting with successor on the integer ultrapower. -/
def H1 : Prop :=
  Cardinal.continuum.{0} ≠ Cardinal.aleph 1 →
  ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite →
    let A := Germ (U : Filter ℕ) ℤ
    ∃ (e : A ≃* A) (x : A), e x ≠ x ∧ ∀ t, e (t+1) = e t + 1

/-- An additive symmetry fixing one and respecting inversion on the real ultrapower. -/
def H2 : Prop :=
  Cardinal.continuum.{0} ≠ Cardinal.aleph 1 →
  ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite →
    let K := Germ (U : Filter ℕ) ℝ
    ∃ (e : K ≃+ K) (x : K), e x ≠ x ∧ e 1 = 1 ∧ ∀ t, e (t⁻¹) = (e t)⁻¹

theorem main : H1 → H2 → type_of% @OMA.S_mo_296575.main := by
  intro hi hr hc U hu
  exact ⟨(multiplicative_criterion (Germ (U : Filter ℕ) ℤ)).mpr (hi hc U hu),
    (additive_criterion (Germ (U : Filter ℕ) ℝ)).mpr (hr hc U hu)⟩

end OMA.R_mo_296575_R2
