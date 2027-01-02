import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
open Matrix MvPolynomial
open scoped Matrix BigOperators
def H1 : Prop :=
  ∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ q∈([(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]:List (Fin 19×Fin 19)),(v q.2)^2≤v q.1)→
    (∀ i,i≠0→v i≤((if i=3∨i=10 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
  let g:=(P 0).det-(P φ).det
  let k (e:Fin 19→₀ℕ)(i:Fin 19):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=8∨i=9 then min (e 8) (e 9) else 0
  let W (e:Fin 19→₀ℕ):ℝ:=if e 0≤11 then 100 else if e 0=12 then (if 0<e 13∧0<e 16 then 55 else 20) else if 0<e 13∧0<e 16 then 0 else if e 0=13 then 13 else if e 0=14 then 9 else 0
  let F (w:Fin 19→ℝ):ℝ:=∑ e∈g.support,W e*((g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 17+(w 3)^2)^(min (e 1) (e 2))*(w 18+(w 10)^2)^(min (e 8) (e 9))))
  0≤F (fun i=>if i=17∨i=18 then 0 else v i)

def H2 : Prop :=
  ∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ q∈([(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]:List (Fin 19×Fin 19)),(v q.2)^2≤v q.1)→
    (∀ i,i≠0→v i≤((if i=3∨i=10 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
  let g:=(P 0).det-(P φ).det
  let k (e:Fin 19→₀ℕ)(i:Fin 19):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=8∨i=9 then min (e 8) (e 9) else 0
  let W (e:Fin 19→₀ℕ):ℝ:=if e 0≤11 then 100 else if e 0=12 then (if 0<e 13∧0<e 16 then 55 else 20) else if 0<e 13∧0<e 16 then 0 else if e 0=13 then 13 else if e 0=14 then 9 else 0
  let J (e:Fin 19→₀ℕ):ℝ:=let b:=0<e 13∧0<e 16;let c:=0<e 6∧0<e 10+2*min (e 8) (e 9);if e 0≤13 then 100-W e else if e 0=14 then (if b then 100 else if c then 75 else 69) else if e 0=15 then (if b then (if c then 73 else 71) else if c then 36 else 62) else if e 0=16 then (if c then 0 else if b then 36 else 37) else 0
  let F (w:Fin 19→ℝ):ℝ:=∑ e∈g.support,J e*((g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 17+(w 3)^2)^(min (e 1) (e 2))*(w 18+(w 10)^2)^(min (e 8) (e 9))))
  0≤F (fun i=>if i=17∨i=18 then 0 else v i)

def H3 : Prop :=
  ∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ q∈([(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]:List (Fin 19×Fin 19)),(v q.2)^2≤v q.1)→
    (∀ i,i≠0→v i≤((if i=3∨i=10 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
  let g:=(P 0).det-(P φ).det
  let k (e:Fin 19→₀ℕ)(i:Fin 19):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=8∨i=9 then min (e 8) (e 9) else 0
  let W (e:Fin 19→₀ℕ):ℝ:=if e 0≤11 then 100 else if e 0=12 then (if 0<e 13∧0<e 16 then 55 else 20) else if 0<e 13∧0<e 16 then 0 else if e 0=13 then 13 else if e 0=14 then 9 else 0
  let J (e:Fin 19→₀ℕ):ℝ:=let b:=0<e 13∧0<e 16;let c:=0<e 6∧0<e 10+2*min (e 8) (e 9);if e 0≤13 then 100-W e else if e 0=14 then (if b then 100 else if c then 75 else 69) else if e 0=15 then (if b then (if c then 73 else 71) else if c then 36 else 62) else if e 0=16 then (if c then 0 else if b then 36 else 37) else 0
  let F (w:Fin 19→ℝ):ℝ:=∑ e∈g.support,(100-W e-J e)*((g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 17+(w 3)^2)^(min (e 1) (e 2))*(w 18+(w 10)^2)^(min (e 8) (e 9))))
  0≤F (fun i=>if i=17∨i=18 then 0 else v i)
 
lemma spectral_combine_three {α:Type*}(S:Finset α)(f w j:α→ℝ)
    (h1:0≤∑ e∈S,w e*f e)(h2:0≤∑ e∈S,j e*f e)
    (h3:0≤∑ e∈S,(100-w e-j e)*f e):0≤∑ e∈S,f e:=by
  have H:=add_nonneg (add_nonneg h1 h2) h3
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib] at H
  have E:(∑ e∈S,(w e*f e+j e*f e+(100-w e-j e)*f e))=100*(∑ e∈S,f e):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    ring
  rw [E] at H
  linarith
theorem main : H1 → H2 → H3 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 v φ hn hl hc
  exact spectral_combine_three _ _ _ _ (h1 v φ hn hl hc) (h2 v φ hn hl hc) (h3 v φ hn hl hc)
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
