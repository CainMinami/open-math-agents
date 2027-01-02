import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
/-! The three exact original earlier translated PathA, PathB and ForkA native weighted local join propositions imply their canonical origin cases. Original problem/reduction authors including @damred. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy Matrix
open scoped Matrix BigOperators SimpleGraph
def H1 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let J (S : ℤ→ℤ→Finset V):Prop:=∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,let A:Finset V:=S a b;((∀ u∈A,cellsOf u⊆H)∧∀ u∈A,∀ z:V,cellsOf z⊆H→z∉A→(cellsOf u∩cellsOf z).card≤1)→(∀ K:Finset (ℤ×ℤ),K⊆H→K.card<H.card→IsBenzenoid K→G K)→G H
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a+1,b,false),(a+1,b+1,true)})

def H2 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let J (S : ℤ→ℤ→Finset V):Prop:=∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,let A:Finset V:=S a b;((∀ u∈A,cellsOf u⊆H)∧∀ u∈A,∀ z:V,cellsOf z⊆H→z∉A→(cellsOf u∩cellsOf z).card≤1)→(∀ K:Finset (ℤ×ℤ),K⊆H→K.card<H.card→IsBenzenoid K→G K)→G H
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a+1,b,false),(a+2,b,true)})

def H3 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let J (S : ℤ→ℤ→Finset V):Prop:=∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,let A:Finset V:=S a b;((∀ u∈A,cellsOf u⊆H)∧∀ u∈A,∀ z:V,cellsOf z⊆H→z∉A→(cellsOf u∩cellsOf z).card≤1)→(∀ K:Finset (ℤ×ℤ),K⊆H→K.card<H.card→IsBenzenoid K→G K)→G H
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a,b+1,true),(a+1,b,false)})

theorem main : H1 → H2 → H3 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro ha hb hf
  dsimp only [OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3]
  intro K hB i hi hc hs
  fin_cases i
  · let Q (A:Finset (ℤ×ℤ×Bool)):Prop:=
      (∀ u∈A,cellsOf u⊆K)∧∀ u∈A,∀ z:ℤ×ℤ×Bool,cellsOf z⊆K→z∉A→(cellsOf u∩cellsOf z).card≤1
    have E:({(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true)}:Finset (ℤ×ℤ×Bool))=({(0,0,true),(0,0,false),(1,0,true),(1,0,false),(1,1,true)}:Finset (ℤ×ℤ×Bool)):=by decide +kernel
    change Q ({(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true)}:Finset (ℤ×ℤ×Bool)) at hc
    rw [E] at hc
    exact ha K hB 0 0 hc hs
  · let Q (A:Finset (ℤ×ℤ×Bool)):Prop:=
      (∀ u∈A,cellsOf u⊆K)∧∀ u∈A,∀ z:ℤ×ℤ×Bool,cellsOf z⊆K→z∉A→(cellsOf u∩cellsOf z).card≤1
    have E:({(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,true)}:Finset (ℤ×ℤ×Bool))=({(0,0,true),(0,0,false),(1,0,true),(1,0,false),(2,0,true)}:Finset (ℤ×ℤ×Bool)):=by decide +kernel
    change Q ({(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,true)}:Finset (ℤ×ℤ×Bool)) at hc
    rw [E] at hc
    exact hb K hB 0 0 hc hs
  · let Q (A:Finset (ℤ×ℤ×Bool)):Prop:=
      (∀ u∈A,cellsOf u⊆K)∧∀ u∈A,∀ z:ℤ×ℤ×Bool,cellsOf z⊆K→z∉A→(cellsOf u∩cellsOf z).card≤1
    have E:({(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)}:Finset (ℤ×ℤ×Bool))=({(0,0,true),(0,0,false),(1,0,true),(0,1,true),(1,0,false)}:Finset (ℤ×ℤ×Bool)):=by decide +kernel
    change Q ({(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)}:Finset (ℤ×ℤ×Bool)) at hc
    rw [E] at hc
    exact hf K hB 0 0 hc hs
  · exact (hi rfl).elim
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
