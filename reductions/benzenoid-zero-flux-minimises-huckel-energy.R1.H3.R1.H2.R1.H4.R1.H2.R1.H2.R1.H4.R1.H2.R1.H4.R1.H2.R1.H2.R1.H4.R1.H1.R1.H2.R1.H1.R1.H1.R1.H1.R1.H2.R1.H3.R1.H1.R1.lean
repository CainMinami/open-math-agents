import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib
/-! Original formal determinant Fourier projection and actual zero-slack radial certificate separated. Credit: @nlhoahiep (problem), merged reduction authors, @damred. -/
open Matrix MvPolynomial
open scoped BigOperators
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
def H1 : Prop :=
  ∀ (φ:Fin 6→ℝ)(Q:Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 17) (AddMonoidAlgebra ℂ (Fin 6→ℤ))))(W:(Fin 17→₀ℕ)→ℝ),
  Q=(let I:=C (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I);let u:=1;let x:=I*X (0:Fin 17);let d i:=X (0:Fin 17)^2*X i;let e (j:Fin 6) (s:ℤ):=C (AddMonoidAlgebra.single (fun k=> if k=j then s else 0) (1:ℂ));let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13]) →
  let M (θ:Fin 6→ℝ):Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 17) ℂ):=(let I:=C Complex.I;let u:=1;let x:=I*X (0:Fin 17);let d i:=X (0:Fin 17)^2*X i;let e j (s:ℤ):=C (Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I));let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
  let q:=(M 0).det-(M φ).det
  ∑ e∈Q.det.support,W e*(∑ a∈(Q.det.coeff e).coeff.support, (((Q.det.coeff e).coeff a).re*(1-Real.cos (∑ j,(a j:ℝ)*φ j))+((Q.det.coeff e).coeff a).im*Real.sin (∑ j,(a j:ℝ)*φ j)))=∑ e∈q.support,(q.coeff e).re*W e

def H2 : Prop :=
  ∀ (v:Fin 17 → ℝ) (φ:Fin 6 → ℝ),(∀ i,0≤ v i) → (∀ i,i≠0 → v i≤1) → (v 3≤1/2) → (v 14≤1/2) → ((v 3)^2≤ v 1) → ((v 3)^2≤ v 2) → ((v 7)^2≤ v 5) → ((v 7)^2≤ v 6) → ((v 10)^2≤ v 8) → ((v 10)^2≤ v 9) → ((v 14)^2≤ v 12) → ((v 14)^2≤ v 13) →
  let w (i:Fin 17):ℝ:=if i=15∨i=16 then 0 else v i
  let k (e:Fin 17→₀ ℕ)(i:Fin 17):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=12∨i=13 then min (e 12) (e 13) else 0
  let W (e:Fin 17→₀ℕ):ℝ:=(∏ i,w i^(e i-k e i))*(w 15+(w 3)^2)^(min (e 1) (e 2))*(w 16+(w 14)^2)^(min (e 12) (e 13))
  let M (θ:Fin 6→ℝ):Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 17) ℂ):=(let I:=C Complex.I;let u:=1;let x:=I*X (0:Fin 17);let d i:=X (0:Fin 17)^2*X i;let e j (s:ℤ):=C (Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I));let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
  let q:=(M 0).det-(M φ).det
  let F:ℝ:=∑ e∈q.support,(q.coeff e).re*W e
  ∃ (p a:ℕ→ℝ)(P:List (ℕ×ℚ))(L:List (ℝ×ℝ×List (ℝ×ℝ×List (ℕ×ℚ)))),
  let V (f:ℕ→ℝ)(C:List (ℕ×ℚ)):ℝ:=(C.map fun x=>(x.2:ℝ)*f x.1).sum
  (∀ i,0≤ p i) ∧ (∀ x∈L,0≤ x.1 ∧ x.2.1=(x.2.2.map fun y=> y.2.1).sum ∧ (x.2.2.map fun y=> y.1⁻¹).sum≤1 ∧ ∀ y∈x.2.2,0< y.1 ∧ x.1*y.1≤ V p y.2.2 ∧ ∀ z∈y.2.2,0≤ z.2 ∧ Real.cos (y.2.1)=Real.cos (a z.1)) ∧ (∀ f:ℕ→ℝ,(∀ i,0≤ f i)→V f (L.flatMap fun x=> x.2.2.flatMap fun y=> y.2.2)≤ V f P) ∧ 2*(V (fun i=> p i*(1-Real.cos (a i))) P-(L.map fun x=> x.1*(1-Real.cos x.2.1)).sum)≤ F

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 v φ hn hu ha hb hc hd he hf hg hh hi hj Q W hQ hW
  have E := h1 φ Q W hQ
  obtain ⟨p,a,P,L,hp,hL,hpay,H⟩:=h2 v φ hn hu ha hb hc hd he hf hg hh hi hj
  refine ⟨p,a,P,L,hp,hL,hpay,?_⟩
  dsimp only at E H ⊢
  rw [E]
  have EW : W=(fun e : Fin 17→₀ℕ=> 
    let w (i:Fin 17):ℝ:=if i=15∨i=16 then 0 else v i
    let k (e:Fin 17→₀ ℕ)(i:Fin 17):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=12∨i=13 then min (e 12) (e 13) else 0
    (∏ i,w i^(e i-k e i))*(w 15+(w 3)^2)^(min (e 1) (e 2))*(w 16+(w 14)^2)^(min (e 12) (e 13))) := by
    funext e
    exact hW e
  rw [EW]
  exact H
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
