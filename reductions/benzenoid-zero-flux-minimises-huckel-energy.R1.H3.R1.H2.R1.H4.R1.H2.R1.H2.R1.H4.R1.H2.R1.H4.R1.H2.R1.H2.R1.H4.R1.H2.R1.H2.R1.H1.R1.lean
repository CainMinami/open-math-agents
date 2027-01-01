import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
/-! Separate the exact original weighted six-centre ring determinant inequality, its hereditary physical lifting, and the remaining non-ring closed six-centre configurations.
Credit: original problem and merged reduction authors, including @damred. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

open Matrix

def H1 : Prop :=
  ∀ (v:Fin 19→ℝ) (φ:Fin 7→ℝ),(∀ i,0≤v i)→(∀ p∈([(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(10,12),(11,12),(13,15),(14,15),(16,18),(17,18)]:List (Fin 19×Fin 19)),(v p.2)^2≤v p.1)→(∀ i,i≠0→v i≤1)→let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=(let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1),x,0,0,0,0,0;x,C,x,0,0,0,0,x,0,0,0,0;0,x,C,x,0,0,0,0,x,0,0,0;0,0,x,C,x,0,0,0,0,x,0,0;0,0,0,x,C,x,0,0,0,0,x,0;y 0 1,0,0,0,x,C,0,0,0,0,0,x;x,0,0,0,0,0,C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);0,x,0,0,0,0,p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,0,x,0,0,0,0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,0,x,0,0,0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,0,x,0,0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;0,0,0,0,0,x,p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16]); (M φ).det.re≤(M 0).det.re

def H2 : Prop := (∀ (v:Fin 19→ℝ) (φ:Fin 7→ℝ),(∀ i,0≤v i)→(∀ p∈([(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(10,12),(11,12),(13,15),(14,15),(16,18),(17,18)]:List (Fin 19×Fin 19)),(v p.2)^2≤v p.1)→(∀ i,i≠0→v i≤1)→let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=(let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1),x,0,0,0,0,0;x,C,x,0,0,0,0,x,0,0,0,0;0,x,C,x,0,0,0,0,x,0,0,0;0,0,x,C,x,0,0,0,0,x,0,0;0,0,0,x,C,x,0,0,0,0,x,0;y 0 1,0,0,0,x,C,0,0,0,0,0,x;x,0,0,0,0,0,C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);0,x,0,0,0,0,p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,0,x,0,0,0,0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,0,x,0,0,0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,0,x,0,0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;0,0,0,0,0,x,p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16]); (M φ).det.re≤(M 0).det.re) →
  let V := ℤ×ℤ×Bool
  let F (H:Finset (ℤ×ℤ)) (u:V):Prop:=cellsOf u⊆H
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop:=(∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z→z∉K→(cellsOf a∩cellsOf z).card≤1
  let L (u v:V):Prop:=u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  let P (H:Finset (ℤ×ℤ)):Prop:=∀ u v w z p,F H u→F H v→F H w→F H z→F H p→
    u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→
    (L u p∨L v p∨L w p∨L z p)→
    C H ({u,v,w,z,p}:Finset V) ∨ ∃ a b:ℤ,C H (R a b) ∧ ({u,v,w,z,p}:Finset V)⊆R a b
  ∀ H,IsBenzenoid H→P H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0)

def H3 : Prop :=
  let V := ℤ×ℤ×Bool
  let F (H:Finset (ℤ×ℤ)) (u:V):Prop:=cellsOf u⊆H
  let Q (u v:V):Prop:=u≠v ∧ 2≤(cellsOf u∩cellsOf v).card
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop:=(∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z→z∉K→(cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop:=∀ f:Fin 6→V,Function.Injective f→(∀ i,F H (f i))→
    (∀ j:Fin 6,0<j.val→∃ i:Fin 6,i.val<j.val∧Q (f i) (f j))→C H (Finset.univ.image f)
  let L (u v:V):Prop:=u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  let P (H:Finset (ℤ×ℤ)):Prop:=∀ u v w z p,F H u→F H v→F H w→F H z→F H p→
    u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→
    (L u p∨L v p∨L w p∨L z p)→
    C H ({u,v,w,z,p}:Finset V) ∨ ∃ a b:ℤ,C H (R a b) ∧ ({u,v,w,z,p}:Finset V)⊆R a b
  ∀ H,IsBenzenoid H→E H→¬P H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0)

theorem main : H1 → H2 → H3 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 H hb hE θ hs
  unfold H2 at h2
  unfold H3 at h3
  dsimp only at h2 h3
  let V := ℤ×ℤ×Bool
  let F (H:Finset (ℤ×ℤ)) (u:V):Prop:=cellsOf u⊆H
  let Q (u v:V):Prop:=u≠v ∧ 2≤(cellsOf u∩cellsOf v).card
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop:=(∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z→z∉K→(cellsOf a∩cellsOf z).card≤1
  let L (u v:V):Prop:=u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  let P (H:Finset (ℤ×ℤ)):Prop:=∀ u v w z p,F H u→F H v→F H w→F H z→F H p→
    u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→
    (L u p∨L v p∨L w p∨L z p)→
    C H ({u,v,w,z,p}:Finset V) ∨ ∃ a b:ℤ,C H (R a b) ∧ ({u,v,w,z,p}:Finset V)⊆R a b
  by_cases hP:P H
  · exact h2 h1 H hb hP θ hs
  · exact h3 H hb hE hP θ hs

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
