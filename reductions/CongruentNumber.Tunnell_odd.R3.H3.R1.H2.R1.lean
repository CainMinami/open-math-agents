-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean
-- of this repository; combined with the logarithmic derivative slope component of R3.H3.R1.H2.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R1
import Mathlib

/-!
# Logarithmic derivative slope and global class-field reciprocity for odd twists

Splits OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1.H2 into four modular components:
- H1: Nonzero rational logarithmic derivative of the signed division product at 0.
- H2: Product formula for principal ideles modulo global norms in totally complex extensions.
- H3: Cyclic adelic norm index and Hilbert 90 for idele classes.
- H4: Abelian global Artin isomorphism and local-global norm membership from cyclic class formation.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H2_R1
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped ComplexConjugate Classical NumberField TensorProduct IsMulCommutative

def H1 : Prop :=
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let a := 1+3*(4*n)
  let ω : ℝ := (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹)
  let b (v : ZMod (4*n) × ZMod (4*n)) : GaussianInt := ⟨v.1.val,v.2.val⟩
  let χ (v : ZMod (4*n) × ZMod (4*n)) : ℤ :=
    let m := (b v).norm.natAbs
    if (⟨2,2⟩:GaussianInt) ∣ b v-1 then (if Odd m then jacobiSym n m else 0) else 0
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=Complex.I*(ω:ℂ) →
  let t (j : Fin a × Fin a) : ℂ := ((j.1.val:ℂ)*M.ω₁+(j.2.val:ℂ)*M.ω₂)/(a:ℂ)
  let D (z : ℂ) := ∏ j ∈ Finset.univ.filter (fun j => t j ∉ M.lattice),
    (M.weierstrassP z-M.weierstrassP (t j))
  let G (z : ℂ) := ∏ v ∈ Finset.univ.filter (fun v => χ v≠0),
    D (z+((ω/(4*n):ℝ):ℂ)*(b v:ℂ))^χ v
  let f : ℂ := (4*n:ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n), (χ v:ℂ)*(-conj
    ((a:ℂ)*ζ ((a:ℂ)*(b v:ℂ))-(a:ℂ)^2*ζ (b v:ℂ)))
  ∀ r : ℚ, r≠0 → ((a:ℂ)^2-(a:ℂ))*((r:ℂ)*(ω:ℂ))=U → ∃ c : ℚ, c≠0 ∧ logDeriv G 0=(c:ℂ)

def H2 : Prop :=
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],(∀ i:InfinitePlace D,i.IsComplex) →
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  ∀ j : ∀ v:HeightOneSpectrum (𝓞 D),(v.adicCompletion D)ˣ →* Aˣ,
    (∀ v x,(j v x).val.1=1 ∧ (j v x).val.2 v=x.val ∧
      ∀ w:HeightOneSpectrum (𝓞 D), w≠v → (j v x).val.2 w=1) →
    ∀ x:Dˣ, ∏ᶠ v, QuotientGroup.mk' P (j v (Units.map (algebraMap D (v.adicCompletion D)).toMonoidHom x))=1

def H3 : Prop :=
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z

def H4 : Prop :=
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  Nonempty ((Aˣ ⧸ P) ≃* Gal(N/D)) ∧
  ∀ v : HeightOneSpectrum (𝓞 D),
  let V := v.adicCompletion D
  ∃ t:HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
    Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
    letI : Algebra V (t.adicCompletion N):=f.toAlgebra
    ∀ (x:Vˣ) (z:Aˣ),z.val.1=1 → z.val.2 v=x.val →
      (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
      (z∈P ↔ ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val)

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H2_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H2_R1
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative

private theorem artinFromProduct (product : H2) (classes : H3) (reciprocity : H4) :
    ∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
      [FiniteDimensional D N] [IsAbelianGalois D N],
    (∀ i : InfinitePlace D, i.IsComplex) →
    ∃ σ : HeightOneSpectrum (𝓞 D) → (𝓞 D)ˣ → Gal(N/D),
      (∀ u, ∏ᶠ v, σ v u = 1) ∧
      ∀ v : HeightOneSpectrum (𝓞 D), let V := v.adicCompletion D
        ∃ t : HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧
          ∃ f : V →+* t.adicCompletion N, Continuous f ∧
            (∀ c : D, f (algebraMap D V c) = algebraMap N (t.adicCompletion N) (algebraMap D N c)) ∧
            letI : Algebra V (t.adicCompletion N) := f.toAlgebra
            ∀ u : (𝓞 D)ˣ, σ v u = 1 ↔ ∃ y : (t.adicCompletion N)ˣ,
              Algebra.norm V (y : t.adicCompletion N) = algebraMap D V u.val.val := by
  classical
  intro D N _ _ _ _ _ _ _ hc
  obtain ⟨⟨e⟩, localKer⟩ := reciprocity classes D N
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  let q := QuotientGroup.mk' P
  let place (v:HeightOneSpectrum (𝓞 D)) : v.adicCompletion D →* A :=
    { toFun := fun x => (1,RestrictedProduct.mulSingle (fun w:HeightOneSpectrum (𝓞 D)=>w.adicCompletionIntegers D) v x)
      map_one' := Prod.ext rfl (RestrictedProduct.mulSingle_one _ _)
      map_mul' := fun x y=>Prod.ext (one_mul _).symm (RestrictedProduct.mulSingle_mul _ _ _ _) }
  let j (v:HeightOneSpectrum (𝓞 D)) := Units.map (place v)
  have supp (v:HeightOneSpectrum (𝓞 D)) (x:(v.adicCompletion D)ˣ) :
      (j v x).val.1=1 ∧ (j v x).val.2 v=x.val ∧ ∀ w:HeightOneSpectrum (𝓞 D),w≠v → (j v x).val.2 w=1 :=
    ⟨rfl,RestrictedProduct.mulSingle_eq_same _ v x.val,fun _ h=>RestrictedProduct.mulSingle_eq_of_ne _ x.val h⟩
  let σ (v:HeightOneSpectrum (𝓞 D)) := e.toMonoidHom.comp (q.comp (j v))
  let x (u:(𝓞 D)ˣ) := Units.map (algebraMap (𝓞 D) D).toMonoidHom u
  let loc (v:HeightOneSpectrum (𝓞 D)) (u:(𝓞 D)ˣ) :=
    Units.map (algebraMap D (v.adicCompletion D)).toMonoidHom (x u)
  refine ⟨fun v u => σ v (loc v u), ?_, ?_⟩
  · intro u
    have h := product D N hc j supp (x u)
    let a (v:HeightOneSpectrum (𝓞 D)) : Aˣ ⧸ P := q (j v (loc v u))
    let E : (Aˣ ⧸ P) ≃* Gal(N/D) := e
    change (∏ᶠ v, E (a v)) = 1
    rw [← MulEquiv.map_finprod E a, show (∏ᶠ v, a v) = 1 from h, map_one]
  · intro v
    obtain ⟨t, ht, f, hf, hc', hk⟩ := localKer v
    refine ⟨t, ht, f, hf, hc', ?_⟩
    intro u
    obtain ⟨h1, h2, h3⟩ := supp v (loc v u)
    change e (q (j v (loc v u))) = 1 ↔ _
    exact (map_eq_one_iff e e.injective).trans ((QuotientGroup.eq_one_iff _).trans (hk (loc v u) (j v (loc v u)) h1 h2 h3))

theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1.H2 :=
  fun h1 h2 h3 h4 => ⟨h1, artinFromProduct h2 h3 h4⟩

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H2_R1
