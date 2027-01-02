import OMAStatements.S_mo_450508

-- Credit: @djinyus
-- Source: https://mathoverflow.net/questions/450508
-- Source: https://arxiv.org/abs/2611.37782 (Remark 1.5)

/-!
A sufficient route through smooth quartics in projective four-space.
H1 asks for the special period, without any birational condition.
H2 is a generic-point form of the quartic irrationality obstruction
motivated by Iskovskikh–Manin. It involves only polynomials and field
extensions. The two triples are individually algebraically independent
over ℂ, with no joint independence requirement.

The bridge is insensitive to the choice of principal open in RationalModel.
First extend the quartic relation to a polynomial identity. Then specialize
a generic collision while avoiding both excluded loci, the diagonal and
the zero scale, using the Nullstellensatz.
-/

namespace OMA.R_mo_450508_R1

open OMA.S_mo_450508 MvPolynomial

def H1 : Prop :=
  ∃ (F : MvPolynomial (Fin 5) ℂ), F.IsHomogeneous 4 ∧
    (∀ z : Fin 5 → ℂ, z ≠ 0 → eval z F = 0 → ∃ j, eval z (pderiv j F) ≠ 0) ∧
    ∃ (Z : Type) (_ : TopologicalSpace Z),
      T2Space Z ∧ CompactSpace Z ∧ ConnectedSpace Z ∧
      ∃ (A : Atlas 3 Z) (s : Fin 5 → LocalFunctions 3 Z),
        Good A ∧ ProjectiveModel A 1 4 s ∧
        (∀ (x : Z) (a : ℂ), eval (fun j => a * s j x (A x x)) F = 0) ∧
        ∃ (l : ℕ) (Y : Fin l → Type) (T : ∀ i, TopologicalSpace (Y i)),
          letI : ∀ i, TopologicalSpace (Y i) := T
          ∃ B : ∀ i, Atlas 1 (Y i), ProductTest A Y B

def H2 : Prop :=
  ∀ (F : MvPolynomial (Fin 5) ℂ), F.IsHomogeneous 4 →
    (∀ z : Fin 5 → ℂ, z ≠ 0 → eval z F = 0 → ∃ j, eval z (pderiv j F) ≠ 0) →
    ∀ p : Fin 5 → MvPolynomial (Fin 3) ℂ, bind₁ p F = 0 →
      ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (u v : Fin 3 → K) (a : K),
        AlgebraicIndependent ℂ u ∧ AlgebraicIndependent ℂ v ∧ u ≠ v ∧ a ≠ 0 ∧
        ∀ j, aeval u (p j) = a * aeval v (p j)

/-- Polynomial implications over complex points persist over any extension field.
Use the ideal of all relations of the given point. -/
lemma transfer {σ K : Type} [Finite σ] [Field K] [Algebra ℂ K]
    (z : σ → K) (g : MvPolynomial σ ℂ)
    (h : ∀ w : σ → ℂ, (∀ f : MvPolynomial σ ℂ, aeval z f = 0 → aeval w f = 0) →
      aeval w g = 0) : aeval z g = 0 := by
  let I : Ideal (MvPolynomial σ ℂ) := vanishingIdeal ℂ {z}
  have hg : g ∈ vanishingIdeal ℂ (zeroLocus ℂ I) := by
    apply mem_vanishingIdeal_iff.mpr
    intro w hw
    exact h w (fun f hf => mem_zeroLocus_iff.mp hw f
      ((mem_vanishingIdeal_singleton_iff z f).mpr hf))
  rw [vanishingIdeal_zeroLocus_eq_radical] at hg
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hg
  have he : aeval z (g ^ n) = 0 := (mem_vanishingIdeal_singleton_iff z _).mp hn
  rw [map_pow] at he
  exact of_not_not fun hne => pow_ne_zero n hne he

/-- Proportionality on the principal open forces equality of the generic triples. -/
lemma generic_injective {K : Type} [Field K] [Algebra ℂ K]
    (p : Fin 5 → MvPolynomial (Fin 3) ℂ) (h : MvPolynomial (Fin 3) ℂ)
    (hn : h ≠ 0)
    (inj : ∀ u v, eval u h ≠ 0 → eval v h ≠ 0 →
      ∀ a : ℂ, a ≠ 0 → (∀ j, eval u (p j) = a * eval v (p j)) → u = v)
    (u v : Fin 3 → K) (a : K) (hu : AlgebraicIndependent ℂ u)
    (hv : AlgebraicIndependent ℂ v) (ha : a ≠ 0)
    (hp : ∀ j, aeval u (p j) = a * aeval v (p j)) : u = v := by
  let L : Fin 3 → Option (Fin 3 ⊕ Fin 3) := fun i => some (.inl i)
  let R : Fin 3 → Option (Fin 3 ⊕ Fin 3) := fun i => some (.inr i)
  let z : Option (Fin 3 ⊕ Fin 3) → K := fun t => t.elim a (Sum.elim u v)
  have hU : aeval u h ≠ 0 := fun e => hn (hu.eq_zero_of_aeval_eq_zero h e)
  have hV : aeval v h ≠ 0 := fun e => hn (hv.eq_zero_of_aeval_eq_zero h e)
  funext i
  let g := rename L h * rename R h * X none * (X (L i) - X (R i))
  have hz : aeval z g = 0 := by
    apply transfer
    intro w hw
    have eq (j : Fin 5) :
        aeval (w ∘ L) (p j) = w none * aeval (w ∘ R) (p j) := by
      have rel := hw (rename L (p j) - X none * rename R (p j))
      simp only [map_sub, map_mul, aeval_rename, aeval_X, sub_eq_zero] at rel
      exact rel (hp j)
    simp only [g, map_mul, map_sub, aeval_rename, aeval_X]
    by_cases hL : aeval (w ∘ L) h = 0
    · rw [hL, zero_mul, zero_mul, zero_mul]
    by_cases hR : aeval (w ∘ R) h = 0
    · rw [hR, mul_zero, zero_mul, zero_mul]
    by_cases hw0 : w none = 0
    · rw [hw0, mul_zero, zero_mul]
    have same := inj (w ∘ L) (w ∘ R) hL hR (w none) hw0 eq
    have hi : w (L i) = w (R i) := congrFun same i
    rw [hi, sub_self, mul_zero]
  simp only [g, map_mul, map_sub, aeval_rename, aeval_X] at hz
  change aeval u h * aeval v h * a * (u i - v i) = 0 at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (mul_ne_zero hU hV) ha))

/-- Clearing the excluded locus works even at base points of the tuple. -/
lemma extend_relation (F : MvPolynomial (Fin 5) ℂ)
    (p : Fin 5 → MvPolynomial (Fin 3) ℂ) (h : MvPolynomial (Fin 3) ℂ)
    (hn : h ≠ 0)
    (onOpen : ∀ u, eval u h ≠ 0 → eval (fun j => eval u (p j)) F = 0) :
    bind₁ p F = 0 := by
  have he : h * bind₁ p F = 0 := by
    apply MvPolynomial.funext
    intro u
    rw [map_mul, map_zero]
    by_cases hu : eval u h = 0
    · rw [hu, zero_mul]
    apply mul_eq_zero_of_right
    change aeval u (bind₁ p F) = 0
    rw [aeval_bind₁]
    exact onOpen u hu
  exact (mul_eq_zero.mp he).resolve_left hn

theorem main : H1 → H2 → type_of% @OMA.S_mo_450508.main := by
  rintro ⟨F, deg, smooth, Z, t, sep, compact, conn, A, s, good, proj, cone, periods⟩ obstruction
  refine ⟨Z, t, sep, compact, conn, A, 1, 4, s, good, proj, ?_, periods⟩
  rintro ⟨p, h, ⟨w, hw⟩, image, inj⟩
  have hn : h ≠ 0 := fun e => hw (by rw [e, map_zero])
  have rel : bind₁ p F = 0 := by
    apply extend_relation F p h hn
    intro u hu
    obtain ⟨x, a, _, he⟩ := image u hu
    rw [show (fun j => eval u (p j)) = (fun j => a * s j x (A x x)) from funext he]
    exact cone x a
  obtain ⟨K, fld, alg, u, v, a, hu, hv, ne, ha, hp⟩ := obstruction F deg smooth p rel
  exact ne (generic_injective p h hn inj u v a hu hv ha hp)

end OMA.R_mo_450508_R1
