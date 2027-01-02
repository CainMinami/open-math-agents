import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
/-! The exact original weighted local ring comparison separates its geometric seven-sector partition and arbitrary weighted physical sector join. Original problem credit @nlhoahiep, merged reduction authors, @damred. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy Matrix
open scoped Matrix BigOperators SimpleGraph
def H1 : Prop :=
  let V:=ℤ×ℤ×Bool
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  let root (a b:ℤ):Fin 7→(ℤ×ℤ):= ![(a+1,b+1),(a,b+1),(a,b+2),(a+1,b+2),(a+2,b+1),(a+2,b),(a+1,b)]
  ∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,((∀ u∈R a b,cellsOf u⊆H)∧∀ u∈R a b,∀ z:V,cellsOf z⊆H→ z∉R a b→(cellsOf u∩cellsOf z).card ≤ 1)→
    ∃ p:Fin 7→Finset (ℤ×ℤ), (∀ i,root a b i∈p i) ∧
      (∀ c,c∈H↔∃ i,c∈p i) ∧ (∀ i j,i≠j→Disjoint (p i) (p j)) ∧
      (∀ i j,i≠j→∀ u∈p i,∀ v∈p j,cellGraph.Adj u v → u=root a b i∧v=root a b j) ∧
      ∀ i,IsBenzenoid (p i) ∧ (p i).card<H.card

def H2 : Prop :=
  let V:=ℤ×ℤ×Bool
  let C:=ℤ×ℤ
  let f:=cellsOf
  let G (H:Finset C):=
    let P (W:V→V→ℝ)(r:V→ℝ):=∀ a b s,f (a,b,s)⊆H→let U (u:V):=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):=Matrix.diagonal (fun i:verts H=>(((r i.val)^2:ℝ):ℂ))+(Complex.I*(t:ℂ))•(Matrix.of fun i j:verts H=>(W i.val j.val:ℂ)*hamiltonian H θ i j)
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W Y:V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,Y v u=Y u v)→(∀ u v,0 ≤ W u v)→(∀ u v,W u v ≤ Y u v)→∀(r q:V→ℝ),(∀ u,1 ≤ r u)→(∀ u,r u ≤ q u)→P W r→P Y q→∀ t:ℝ,0<t→‖(M θ W r t).det‖ ≤ ‖(M 0 Y q t).det‖
  let M (v:Fin 19→ℝ)(θ:Fin 7→ℝ):=
    let I:=Complex.I;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;
    Matrix.fromBlocks !![1,x,0,0,0,y 0 (-1);x,1,x,0,0,0;0,x,1,x,0,0;0,0,x,1,x,0;0,0,0,x,1,x;y 0 1,0,0,0,x,1] (x•1) (x•1) !![1+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);p 3 1 (-1),1+d 2+d 4,p 6 2 1,0,0,0;0,p 6 2 (-1),1+d 5+d 7,p 9 3 1,0,0;0,0,p 9 3 (-1),1+d 8+d 10,p 12 4 1,0;0,0,0,p 12 4 (-1),1+d 11+d 13,p 15 5 1;p 18 6 1,0,0,0,p 15 5 (-1),1+d 14+d 16]
  (∀ (v:Fin 19→ℝ) (φ:Fin 7→ℝ),(∀ i,0 ≤ v i)→(∀ p∈([(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(10,12),(11,12),(13,15),(14,15),(16,18),(17,18)]:List (Fin 19×Fin 19)),(v p.2)^2 ≤ v p.1)→(∀ i,i≠0→ v i ≤ 1)→(M v φ).det.re ≤ (M v 0).det.re)→
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  let o (a b:ℤ):Fin 7→C:= ![(a+1,b+1),(a,b+1),(a,b+2),(a+1,b+2),(a+2,b+1),(a+2,b),(a+1,b)]
  ∀ H:Finset C,IsBenzenoid H→∀ a b:ℤ,((∀ u∈R a b,f u⊆H)∧∀ u∈R a b,∀ z:V,f z⊆H→z∉R a b→(f u∩f z).card ≤ 1)→
    ∀ p:Fin 7→Finset C,(∀ i,o a b i∈p i)→ (∀ c,c∈H↔∃ i,c∈p i)→(∀ i j,i≠j→Disjoint (p i) (p j))→ (∀ i j,i≠j→∀ u∈p i,∀ v∈p j,cellGraph.Adj u v → u=o a b i∧v=o a b j)→ (∀ i,IsBenzenoid (p i))→(∀ i,G (p i))→G H

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2]
  intro scalar H hb a b hC hs
  obtain ⟨p,hroot,hcover,hdisj,hcross,hvalid⟩:=h1 H hb a b hC
  apply h2 scalar H hb a b hC p hroot hcover hdisj hcross (fun i=>(hvalid i).1)
  intro i
  exact hs (p i) (fun c hc=>(hcover c).mpr ⟨i,hc⟩) (hvalid i).2 (hvalid i).1
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
