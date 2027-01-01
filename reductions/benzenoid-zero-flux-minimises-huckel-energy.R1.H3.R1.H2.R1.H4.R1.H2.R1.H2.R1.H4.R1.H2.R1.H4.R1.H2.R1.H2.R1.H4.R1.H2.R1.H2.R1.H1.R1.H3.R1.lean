import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib
/-! The exact arbitrary original non-ring six-centre complement reduces under genuine lattice symmetries and translations to eight canonical occupied closed tree shapes, preserving both original magnetic and zero-field energies. Credit: original problem and merged reduction authors, including @damred. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

def H1 : Prop :=
  let V := ℤ×ℤ×Bool
  let F (H:Finset (ℤ×ℤ)) (u:V):Prop:=cellsOf u⊆H
  let Q (u v:V):Prop:=u≠v ∧ 2 ≤ (cellsOf u∩cellsOf v).card
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop:=(∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z→z∉K→(cellsOf a∩cellsOf z).card ≤ 1
  let E (H:Finset (ℤ×ℤ)):Prop:=∀ f:Fin 6→V,Function.Injective f→(∀ i,F H (f i))→
    (∀ j:Fin 6,0<j.val→∃ i:Fin 6,i.val<j.val∧Q (f i) (f j))→C H (Finset.univ.image f)
  let L (u v:V):Prop:=u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  let P (H:Finset (ℤ×ℤ)):Prop:=∀ u v w z p,F H u→F H v→F H w→F H z→F H p→
    u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→
    (L u p∨L v p∨L w p∨L z p)→
    C H ({u,v,w,z,p}:Finset V) ∨ ∃ a b:ℤ,C H (R a b) ∧ ({u,v,w,z,p}:Finset V)⊆R a b
  let S (i:Fin 12):Finset V :=
    match i.val with
    | 0=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(0,2,true)}
    | 1=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true),(1,0,true)}
    | 5=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,false),(1,1,true)}
    | 6=>{(0,0,false),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(1,0,true)}
    | 7=>{(0,0,false),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(1,1,true)}
    | 8=>{(0,0,false),(0,1,false),(0,1,true),(0,2,true),(1,1,false),(1,1,true)}
    | 10=>{(0,0,false),(0,1,false),(0,1,true),(1,1,false),(1,1,true),(1,2,true)}
    | 11=>{(0,1,false),(0,1,true),(0,2,true),(1,0,false),(1,1,false),(1,1,true)}
    | _=>∅
  ∀ H:Finset (ℤ×ℤ),IsBenzenoid H→E H→¬P H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→
    ∃ (K:Finset (ℤ×ℤ))(i:Fin 12)(η:V→V→ℝ),
      IsBenzenoid K ∧ E K ∧ i∈([0,1,5,6,7,8,10,11]:List (Fin 12)) ∧ C K (S i) ∧
      (∀ u v,η v u= -η u v) ∧
      traceAbs (hamiltonian K η)=traceAbs (hamiltonian H θ) ∧
      traceAbs (hamiltonian K fun _ _=>0)=traceAbs (hamiltonian H fun _ _=>0)

def H2 : Prop :=
  let V := ℤ×ℤ×Bool
  let F (H:Finset (ℤ×ℤ)) (u:V):Prop:=cellsOf u⊆H
  let Q (u v:V):Prop:=u≠v ∧ 2 ≤ (cellsOf u∩cellsOf v).card
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop:=(∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z→z∉K→(cellsOf a∩cellsOf z).card ≤ 1
  let E (H:Finset (ℤ×ℤ)):Prop:=∀ f:Fin 6→V,Function.Injective f→(∀ i,F H (f i))→
    (∀ j:Fin 6,0<j.val→∃ i:Fin 6,i.val<j.val∧Q (f i) (f j))→C H (Finset.univ.image f)
  let S (i:Fin 12):Finset V :=
    match i.val with
    | 0=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(0,2,true)}
    | 1=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true),(1,0,true)}
    | 5=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,false),(1,1,true)}
    | 6=>{(0,0,false),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(1,0,true)}
    | 7=>{(0,0,false),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(1,1,true)}
    | 8=>{(0,0,false),(0,1,false),(0,1,true),(0,2,true),(1,1,false),(1,1,true)}
    | 10=>{(0,0,false),(0,1,false),(0,1,true),(1,1,false),(1,1,true),(1,2,true)}
    | 11=>{(0,1,false),(0,1,true),(0,2,true),(1,0,false),(1,1,false),(1,1,true)}
    | _=>∅
  ∀ K:Finset (ℤ×ℤ),IsBenzenoid K→E K→∀ i:Fin 12,
    i∈([0,1,5,6,7,8,10,11]:List (Fin 12))→C K (S i)→
    ∀ η:V→V→ℝ,(∀ u v,η v u= -η u v)→
      traceAbs (hamiltonian K η)≤traceAbs (hamiltonian K fun _ _=>0)

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 H hb hE hP θ hs
  unfold H1 at h1
  unfold H2 at h2
  dsimp only at h1 h2
  obtain ⟨K,i,η,hbK,hEK,hi,hC,hη,hEθ,hE0⟩:=h1 H hb hE hP θ hs
  have B:=h2 K hbK hEK i hi hC η hη
  rw [hEθ,hE0] at B
  exact B

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
