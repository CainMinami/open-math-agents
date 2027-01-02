import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib
/-! Genuine lower-dimensional Schur-product separation for the original
closed-six ring weighted determinant inequality. Credit: original problem
and merged reduction authors, including @damred. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Matrix
def H1 : Prop :=
  ∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),
  let A (θ:Fin 7→ℝ):Matrix (Fin 6) (Fin 6) ℂ:=(let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1);x,C,x,0,0,0;0,x,C,x,0,0;0,0,x,C,x,0;0,0,0,x,C,x;y 0 1,0,0,0,x,C]);
  let D (θ:Fin 7→ℝ):Matrix (Fin 6) (Fin 6) ℂ:=(let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16]);
  let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=(let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1),x,0,0,0,0,0;x,C,x,0,0,0,0,x,0,0,0,0;0,x,C,x,0,0,0,0,x,0,0,0;0,0,x,C,x,0,0,0,0,x,0,0;0,0,0,x,C,x,0,0,0,0,x,0;y 0 1,0,0,0,x,C,0,0,0,0,0,x;x,0,0,0,0,0,C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);0,x,0,0,0,0,p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,0,x,0,0,0,0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,0,x,0,0,0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,0,x,0,0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;0,0,0,0,0,x,p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16]);
  (M φ).det=(A φ*D φ+((v 0)^2:ℂ)•1).det
def H2 : Prop :=
    ∀ (v:Fin 19→ℝ) (φ:Fin 7→ℝ),(∀ i,0≤v i)→(∀ p∈([(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(10,12),(11,12),(13,15),(14,15),(16,18),(17,18)]:List (Fin 19×Fin 19)),(v p.2)^2≤v p.1)→(∀ i,i≠0→v i≤1)→
  let A (θ:Fin 7→ℝ):Matrix (Fin 6) (Fin 6) ℂ:=(let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1);x,C,x,0,0,0;0,x,C,x,0,0;0,0,x,C,x,0;0,0,0,x,C,x;y 0 1,0,0,0,x,C]);
  let D (θ:Fin 7→ℝ):Matrix (Fin 6) (Fin 6) ℂ:=(let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16]);
  (A φ*D φ+((v 0)^2:ℂ)•1).det.re≤(A 0*D 0+((v 0)^2:ℂ)•1).det.re
theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 v φ hn hl hc
  have E:=h1 v φ
  have F:=h1 v 0
  dsimp only at E F ⊢
  rw [E,F]
  exact h2 v φ hn hl hc
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
