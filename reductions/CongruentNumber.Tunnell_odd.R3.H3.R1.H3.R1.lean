-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean,
-- reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean, and
-- reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.lean
-- of this repository; flattened and changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R1
import Mathlib

/-!
# Elliptic units and Gaussian division tower norms for odd twists

Flattens the three-step decomposition of the division-tower norm construction for odd squarefree
n congruent to 1 or 3 modulo 8 (with 1 < n) into four directly provable components:
1. H1: Integrality of the signed division product at torsion translates coprime to the conductor.
2. H2: Existence of a primitive local formal division point of degree phi(p^(r+1)).
3. H3: Global comparison identifying the analytic division field degrees and first-place uniformizer.
4. H4: Selection of a large split prime p where evaluation yields a global unit with first-order
   difference and norm preimages from every level of the Gaussian division tower.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1
open Complex NumberField IsDedekindDomain IntermediateField IsLocalRing Set MeasureTheory
open scoped Classical NumberField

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
  (n%8=1 ∨ n%8=3) → (Squarefree n ∧ 1<n) → ∀ (m:ℕ), 0 < m → (4*n).Coprime (a*m) → ∀ z:ℂ, (m:ℂ)*z∈M.lattice →
    ∃ u:(𝓞 (algebraicClosure ℚ ℂ))ˣ, ((u.val.val:algebraicClosure ℚ ℂ):ℂ)=G z

set_option maxHeartbeats 1400000 in
def H2 : Prop :=
  ∀ (n p:ℕ) (hp:p.Prime),0<n → 3<p → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let v:HeightOneSpectrum ℤ:=Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
  let Q:Type:=v.adicCompletion ℚ
  let Z:ValuationSubring (v.adicCompletion ℚ):=v.adicCompletionIntegers ℚ
  ∀ (j:Z),j^2= -1 → IsUnit ((Int.castRingHom (v.adicCompletionIntegers ℚ)) q.re-(Int.castRingHom (v.adicCompletionIntegers ℚ)) q.im*j) → ∀ r:ℕ,
  let a:=q^(r+1)
  let d:=(p^(r+1)).totient
  ∃ N:Type,∃ hN:Field N,letI:=hN;
  ∃ O:ValuationSubring N,IsDiscreteValuationRing O ∧ ∃ (g:(v.adicCompletion ℚ)→+*N) (f:(v.adicCompletionIntegers ℚ)→+*O),IsLocalHom (f:(v.adicCompletionIntegers ℚ)→+*O) ∧
    (∀ z:Z,(f z:N)=g z.val) ∧ ∃ (t h:O) (u:Oˣ),t∈maximalIdeal O ∧ h-1∈maximalIdeal O ∧
    t^d=(p:O)*u.val ∧ (letI:Algebra Q N:=g.toAlgebra; (minpoly Q (t:N)).natDegree=d) ∧
    let x:=1/((t:N)^2*h)
    let y:= -1/((t:N)^3*h)
    let W:WeierstrassCurve N:=⟨0,0,0,-(n:N)^2,0⟩
    ∃ (k:W.toAffine.Nonsingular x y) (l:W.toAffine.Nonsingular (-x) ((f j:N)*y)),
    let P:=WeierstrassCurve.Affine.Point.some x y k
    addOrderOf P=p^(r+1) ∧ a.re • P+a.im • (.some (-x) ((f j:N)*y) l)=0

set_option maxHeartbeats 1400000 in
def H3 : Prop :=
  ∀ (n:ℕ),0<n → let ω:ℝ:=∫ x in Ioi (n:ℝ),(Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹
  ∀ M:PeriodPair,M.ω₁=ω → M.ω₂=I*ω → ∀ (p:ℕ) (hp:p.Prime), 3<p → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let v:HeightOneSpectrum ℤ:=Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
  let Q:Type:=v.adicCompletion ℚ
  let Z:ValuationSubring (v.adicCompletion ℚ):=v.adicCompletionIntegers ℚ
  (∀ (j:Z),j^2= -1 → IsUnit ((Int.castRingHom (v.adicCompletionIntegers ℚ)) q.re-(Int.castRingHom (v.adicCompletionIntegers ℚ)) q.im*j) → ∀ r:ℕ,
  let a:=q^(r+1)
  let d:=(p^(r+1)).totient
  ∃ N:Type,∃ hN:Field N,letI:=hN;
  ∃ O:ValuationSubring N,IsDiscreteValuationRing O ∧ ∃ (g:(v.adicCompletion ℚ)→+*N) (f:(v.adicCompletionIntegers ℚ)→+*O),IsLocalHom (f:(v.adicCompletionIntegers ℚ)→+*O) ∧
    (∀ z:Z,(f z:N)=g z.val) ∧ ∃ (t h:O) (u:Oˣ),t∈maximalIdeal O ∧ h-1∈maximalIdeal O ∧
    t^d=(p:O)*u.val ∧ (letI:Algebra Q N:=g.toAlgebra; (minpoly Q (t:N)).natDegree=d) ∧
    let x:=1/((t:N)^2*h)
    let y:= -1/((t:N)^3*h)
    let W:WeierstrassCurve N:=⟨0,0,0,-(n:N)^2,0⟩
    ∃ (k:W.toAffine.Nonsingular x y) (l:W.toAffine.Nonsingular (-x) ((f j:N)*y)),
    let P:=WeierstrassCurve.Affine.Point.some x y k
    addOrderOf P=p^(r+1) ∧ a.re • P+a.im • (.some (-x) ((f j:N)*y) l)=0) →
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r:ℕ):=let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap Ω.val
  let T:=A 1
  (∀ r:ℕ,@Module.finrank K (A (r+1)) _ _ (IntermediateField.module' (A (r+1)))=(p^(r+1)).totient) ∧ ∃ hT:NumberField T,letI:=hT; ∃ (w:HeightOneSpectrum (𝓞 T)) (k:𝓞 T),k∈w.asIdeal ∧ (((k:T):Ω):ℂ)=q ∧
  let O:=w.adicCompletionIntegers T
  let L:=w.adicCompletion T
  let t:=M.ω₁/(q:ℂ)
  ∃ (x y:T) (f:T→ₐ[K]ℂ) (s h:O),f x=M.weierstrassP t ∧ f y=M.derivWeierstrassP t/2 ∧
    h-1∈maximalIdeal O ∧ maximalIdeal O=Ideal.span {s} ∧
    algebraMap T L x=1/((s:L)^2*h) ∧ algebraMap T L y= -1/((s:L)^3*h)

def H4 : Prop :=
  ∀ (n:ℕ) (hn:0<n),
  letI:NeZero (4*n):=⟨by omega⟩
  let ω:ℝ:=∫ x in Ioi (n:ℝ),(Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹
  ∀ M:PeriodPair,M.ω₁=ω → M.ω₂=I*ω →
  let a:=1+3*(4*n)
  let b (v:ZMod (4*n)×ZMod (4*n)):GaussianInt:=⟨v.1.val,v.2.val⟩
  let χ (v:ZMod (4*n)×ZMod (4*n)):ℤ:=let m:=(b v).norm.natAbs
    if (⟨2,2⟩:GaussianInt)∣b v-1 then (if Odd m then jacobiSym n m else 0) else 0
  let t (j:Fin a×Fin a):ℂ:=(j.1.val*M.ω₁+j.2.val*M.ω₂)/a
  let D z:=∏ j ∈ Finset.univ.filter (fun j=>t j∉M.lattice),(M.weierstrassP z-M.weierstrassP (t j))
  let G z:=∏ v ∈ Finset.univ.filter (fun v=>χ v≠0),D (z+((ω/(4*n):ℝ):ℂ)*(b v:ℂ))^χ v
  (n%8=1 ∨ n%8=3) → (Squarefree n ∧ 1<n) → (∀ (m:ℕ) (z:ℂ),0 < m → (4*n).Coprime (a*m) → (m:ℂ)*z∈M.lattice →
    ∃ u:(𝓞 (algebraicClosure ℚ ℂ))ˣ,(u.val.val.val:ℂ)=G z) → ∀ c:ℚ,c≠0 → logDeriv G 0=c → ∀ B:ℕ,
  ∃ p:ℕ,p.Prime ∧ B<p ∧ 3<p ∧ p%4=1 ∧ ¬p∣2*n ∧ ∃ q:GaussianInt,q.norm.natAbs=p ∧
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r:ℕ):=let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap Ω.val
  let T:=A 1
  (∀ r:ℕ,@Module.finrank K (A (r+1)) _ _ (IntermediateField.module' (A (r+1)))=(p^(r+1)).totient) → ∀ hT:NumberField T,letI:=hT; ∀ (w:HeightOneSpectrum (𝓞 T)) (k:𝓞 T),k∈w.asIdeal → (((k:T):Ω):ℂ)=q →
  let O:=w.adicCompletionIntegers T
  let L:=w.adicCompletion T
  (let t:=M.ω₁/(q:ℂ)
  ∃ (x y:T) (f:T→ₐ[K]ℂ) (s h:O),f x=M.weierstrassP t ∧ f y=M.derivWeierstrassP t/2 ∧
    h-1∈maximalIdeal O ∧ maximalIdeal O=Ideal.span {s} ∧
    algebraMap T L x=1/((s:L)^2*h) ∧ algebraMap T L y= -1/((s:L)^3*h)) →
  ∃ (u:(𝓞 T)ˣ) (b:K) (v c:Oˣ),((v:O):L)=algebraMap T L u.val.val ∧
    ((c:O):L)=algebraMap T L (algebraMap K T b) ∧ maximalIdeal O=Ideal.span {(v:O)-(c:O)} ∧
    ∀ r:ℕ,∃ h:T≤A (r+1),letI:Algebra T (A (r+1)):=(IntermediateField.inclusion h).toAlgebra
      ∃ x:(𝓞 (A (r+1)))ˣ,Algebra.norm T x.val.val=u.val.val

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1.H3 := by
  intro integrality primitive compare evaluate
  refine fun n hn M h₁ h₂ hmod hsq c hc hc' B => ?_
  have hint := integrality n hn M h₁ h₂ hmod hsq
  obtain ⟨p, hp, hB, h₃, h₄, good, q, hq, ev⟩ :=
    evaluate n hn M h₁ h₂ hmod hsq (fun m z hm hcop h => hint m hm hcop z h) c hc hc' B
  obtain ⟨deg, hT, w, k, hk, eq, parameter⟩ :=
    compare n hn M h₁ h₂ p hp h₃ h₄ good q hq (primitive n p hp hn h₃ h₄ good q hq)
  obtain ⟨u, b, v, d, hv, hd, htop, norms⟩ := ev deg hT w k hk eq parameter
  exact ⟨p, hp, hB, h₃, h₄, good, q, hq, hT, w, k, hk, eq, u, b, ⟨v, d, hv, hd, htop⟩, norms⟩

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1
