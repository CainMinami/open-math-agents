import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
/-! The exact original arbitrary-size closed-five canonical lattice-weighted transport. Original problem and merged reduction authors including @damred. -/
/- Exact original private source BenzenoidOriginalGeometryDefinitionsPureV1 49a2bcaa4c7bfa1ae0919d2006bd79b034aae3ef. -/
/-! Exact pinned original statement definitions, private namespace for narrow mathematical source checking, no conjecture theorem. Original source ea989134 with original credit @nlhoahiep; actual original definitional bridge required. -/
namespace Astra2.BenzenoidPhysicalModelNarrow
open BigOperators

/-- Two cells of the hexagonal tiling share an edge. -/
def cellAdj (c d : ℤ × ℤ) : Prop :=
  d - c ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Set (ℤ × ℤ))

/-- The edge-sharing graph of the cells. -/
def cellGraph : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel cellAdj

/-- The three cells (hexagons) around a vertex of the tiling. -/
def cellsOf : ℤ × ℤ × Bool → Finset (ℤ × ℤ)
  | (a, b, true) => {(a, b), (a + 1, b), (a, b + 1)}
  | (a, b, false) => {(a + 1, b), (a, b + 1), (a + 1, b + 1)}

/-- The six corners of a cell. -/
def corners : ℤ × ℤ → Finset (ℤ × ℤ × Bool)
  | (a, b) => {(a, b, true), (a - 1, b, true), (a, b - 1, true),
      (a - 1, b - 1, false), (a - 1, b, false), (a, b - 1, false)}

/-- `H` is a benzenoid: nonempty, connected, and without holes. -/
def IsBenzenoid (H : Finset (ℤ × ℤ)) : Prop :=
  H.Nonempty ∧ (cellGraph.induce (H : Set (ℤ × ℤ))).Connected ∧
    (cellGraph.induce (H : Set (ℤ × ℤ))ᶜ).Connected

/-- The vertices of the benzenoid `H`. -/
def verts (H : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ × Bool) :=
  H.biUnion corners

/-- `u v` is an edge of the benzenoid `H`. -/
def IsEdge (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Prop :=
  u ≠ v ∧ (cellsOf u ∩ cellsOf v).card = 2 ∧ ∃ c ∈ cellsOf u ∩ cellsOf v, c ∈ H

end Astra2.BenzenoidPhysicalModelNarrow

/- Exact original private source BenzenoidOriginalPhysicalDefinitionsNarrowV3 204337b03e65280243383d0dbe5989a34ddfdb53. -/
/-! Exact pinned original statement definitions, private namespace for narrow mathematical source checking, no conjecture theorem. Original source ea989134 with original credit @nlhoahiep; actual original definitional bridge required. -/
namespace Astra2.BenzenoidPhysicalModelNarrow
open BigOperators
/-- The magnetic Hückel matrix `A_θ` of the benzenoid `H`. -/
noncomputable def hamiltonian (H : Finset (ℤ × ℤ)) (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) :
    Matrix (verts H) (verts H) ℂ := by
  classical exact
    fun u v => if IsEdge H u v then Complex.exp (Complex.I * θ u v) else 0

/-- `Tr|A|`, the sum of the absolute values of the eigenvalues. -/
noncomputable def traceAbs {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  (A.charpoly.roots.map fun z => ‖z‖).sum

end Astra2.BenzenoidPhysicalModelNarrow

/- Exact original private source BenzenoidOriginalClosedSixRingPhysicalLiteralInterfaceV1 ea42f274f8feb3febdd9e801ba68da6edd194f88. -/
namespace Astra2.ClosedSixRingPhysicalLiteral
open Astra2.BenzenoidPhysicalModelNarrow Matrix
def H1 : Prop :=
  ∀ (v:Fin 19→ℝ) (φ:Fin 7→ℝ),(∀ i,0 ≤ v i)→(∀ p∈([(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(10,12),(11,12),(13,15),(14,15),(16,18),(17,18)]:List (Fin 19×Fin 19)),(v p.2)^2 ≤ v p.1)→(∀ i,i≠0→v i ≤ 1)→let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=(let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1),x,0,0,0,0,0;x,C,x,0,0,0,0,x,0,0,0,0;0,x,C,x,0,0,0,0,x,0,0,0;0,0,x,C,x,0,0,0,0,x,0,0;0,0,0,x,C,x,0,0,0,0,x,0;y 0 1,0,0,0,x,C,0,0,0,0,0,x;x,0,0,0,0,0,C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);0,x,0,0,0,0,p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,0,x,0,0,0,0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,0,x,0,0,0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,0,x,0,0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;0,0,0,0,0,x,p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16]); (M φ).det.re ≤ (M 0).det.re

def H2 : Prop := (∀ (v:Fin 19→ℝ) (φ:Fin 7→ℝ),(∀ i,0 ≤ v i)→(∀ p∈([(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(10,12),(11,12),(13,15),(14,15),(16,18),(17,18)]:List (Fin 19×Fin 19)),(v p.2)^2 ≤ v p.1)→(∀ i,i≠0→v i ≤ 1)→let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=(let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1),x,0,0,0,0,0;x,C,x,0,0,0,0,x,0,0,0,0;0,x,C,x,0,0,0,0,x,0,0,0;0,0,x,C,x,0,0,0,0,x,0,0;0,0,0,x,C,x,0,0,0,0,x,0;y 0 1,0,0,0,x,C,0,0,0,0,0,x;x,0,0,0,0,0,C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);0,x,0,0,0,0,p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,0,x,0,0,0,0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,0,x,0,0,0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,0,x,0,0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;0,0,0,0,0,x,p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16]); (M φ).det.re ≤ (M 0).det.re) →
  let V := ℤ×ℤ×Bool
  let F (H:Finset (ℤ×ℤ)) (u:V):Prop:=cellsOf u⊆H
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop:=(∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z→z∉K→(cellsOf a∩cellsOf z).card ≤ 1
  let L (u v:V):Prop:=u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  let P (H:Finset (ℤ×ℤ)):Prop:=∀ u v w z p,F H u→F H v→F H w→F H z→F H p→
    u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→
    (L u p∨L v p∨L w p∨L z p)→
    C H ({u,v,w,z,p}:Finset V) ∨ ∃ a b:ℤ,C H (R a b) ∧ ({u,v,w,z,p}:Finset V)⊆R a b
  ∀ H,IsBenzenoid H→P H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

def H3 : Prop :=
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
  ∀ H,IsBenzenoid H→E H→¬P H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)
end Astra2.ClosedSixRingPhysicalLiteral

/- Exact original private source BenzenoidOriginalClosedSixRingPhysicalNoTopDefsInterfaceV1 816b2e499b54e4532b44d704234952f934279a28. -/
namespace Astra2.ClosedSixRingPhysicalNoTopDefs
open Astra2.BenzenoidPhysicalModelNarrow Matrix
open scoped Matrix BigOperators
def H1 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→ V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→ let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→ V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→ V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→ V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0 ≤ W u v)→(∀ u v,W u v ≤ W' u v)→∀(r r':V→ℝ),(∀ u,1 ≤ r u)→(∀ u,r u ≤ r' u)→ P W r→ P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖ ≤ ‖(M 0 W' r' t).det‖
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let K (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→ z∉A→(cellsOf u∩cellsOf z).card ≤ 1
  let E (H:Finset C):Prop:=∀ u v w z p,f H u→ f H v→ f H w→ f H z→ f H p→ u≠w→ v≠z→ u≠z→ L u v→ L v w→ L w z→ p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→ K H ({u,v,w,z,p}:Finset V)
  ∀ H:Finset C,IsBenzenoid H→ E H→ G H

def H2 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→ V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→ let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→ V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→ V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→ V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0 ≤ W u v)→(∀ u v,W u v ≤ W' u v)→∀(r r':V→ℝ),(∀ u,1 ≤ r u)→(∀ u,r u ≤ r' u)→ P W r→ P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖ ≤ ‖(M 0 W' r' t).det‖
  let M (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 6⊕Fin 6) (Fin 6⊕Fin 6) ℂ:=
    let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;
    Matrix.fromBlocks !![C,x,0,0,0,y 0 (-1);x,C,x,0,0,0;0,x,C,x,0,0;0,0,x,C,x,0;0,0,0,x,C,x;y 0 1,0,0,0,x,C] (x•1) (x•1)
    !![C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16]
  (∀ (v:Fin 19→ℝ) (φ:Fin 7→ℝ),(∀ i,0 ≤ v i)→(∀ p∈([(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(10,12),(11,12),(13,15),(14,15),(16,18),(17,18)]:List (Fin 19×Fin 19)),(v p.2)^2 ≤ v p.1)→(∀ i,i≠0→ v i ≤ 1)→(M v φ).det.re ≤ (M v 0).det.re)→
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  ∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,((∀ u∈R a b,cellsOf u⊆H)∧∀ u∈R a b,∀ z:V,cellsOf z⊆H→ z∉R a b→(cellsOf u∩cellsOf z).card ≤ 1)→(∀ K:Finset (ℤ×ℤ),K⊆H→ K.card<H.card→ IsBenzenoid K→ G K)→ G H

def H3 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ),
    A.IsHermitian → B.IsHermitian →
    (∀ t:ℝ,0 < t →
      ‖(1+(Complex.I/(t:ℂ))•A).det‖ ≤ ‖(1+(Complex.I/(t:ℂ))•B).det‖) →
    (A.charpoly.roots.map (fun z=>‖z‖)).sum ≤ (B.charpoly.roots.map (fun z=>‖z‖)).sum

end Astra2.ClosedSixRingPhysicalNoTopDefs

/- Exact original private source BenzenoidOriginalWeightedFiveGeometrySplitInterfaceV1 cb8f07f6c5f5dca93d643e954ba4ba2457553128. -/
namespace Astra2.ClosedSixRingPhysicalWeightedFiveGeometrySplit
open Astra2.BenzenoidPhysicalModelNarrow Matrix
open scoped Matrix BigOperators SimpleGraph
def H1 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let K (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→z∉A→(cellsOf u∩cellsOf z).card≤1
  let B (H:Finset C):Prop:=∀ u v w z:V,f H u→f H v→f H w→f H z→u≠w→v≠z→u≠z→L u v→L v w→L w z→K H ({u,v,w,z}:Finset V)
  ∀ H:Finset C,IsBenzenoid H→B H→G H

def H2 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let J (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→z∉A→(cellsOf u∩cellsOf z).card≤1
  let B (H:Finset C):Prop:=∀ u v w z:V,f H u→f H v→f H w→f H z→u≠w→v≠z→u≠z→L u v→L v w→L w z→J H ({u,v,w,z}:Finset V)
  let E (H:Finset C):Prop:=∀ u v w z p,f H u→f H v→f H w→f H z→f H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→J H ({u,v,w,z,p}:Finset V)
  let S (i:Fin 4):Finset V:=match i.val with
    | 0=>{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true)}
    | 1=>{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,true)}
    | 2=>{(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)}
    | _=>{(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)}
  ∀ H:Finset C,IsBenzenoid H→E H→¬B H→∃ (K:Finset C)(i:Fin 4),
    IsBenzenoid K∧E K∧K.card=H.card∧i≠3∧J K (S i)∧(G K→G H)

def H3 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let J (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→z∉A→(cellsOf u∩cellsOf z).card≤1
  let S (i:Fin 4):Finset V:=match i.val with
    | 0=>{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true)}
    | 1=>{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,true)}
    | 2=>{(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)}
    | _=>{(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)}
  ∀ K:Finset C,IsBenzenoid K→∀ i:Fin 4,i≠3→J K (S i)→
    (∀ L:Finset C,L⊆K→L.card<K.card→IsBenzenoid L→G L)→G K
end Astra2.ClosedSixRingPhysicalWeightedFiveGeometrySplit

/- Exact original private source BenzenoidOriginalSixCenterRootedFiniteCoreV1FixGrowV1 327ca9a57b81561848cdb1c0974de2d99c3a300d. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow

abbrev V := ℤ×ℤ×Bool
def neighbors (v:V):Finset V := let d:ℤ:=if v.2.2 then -1 else 1; {(v.1,v.2.1,!v.2.2),(v.1+d,v.2.1,!v.2.2),(v.1,v.2.1+d,!v.2.2)}
def growOne (S:Finset V):Finset (Finset V) :=
  S.biUnion fun u=>(neighbors u \ S).image fun v=>insert v S
def grow (S:Finset (Finset V)):Finset (Finset V) := S.biUnion growOne
def rooted (s:Bool):ℕ→Finset (Finset V)
  | 0=>{{(0,0,s)}}
  | n+1=>grow (rooted s n)
def swapV (v:V):V := (v.2.1,v.1,v.2.2)
def shearV (v:V):V := if v.2.2 then (-v.1-v.2.1,v.2.1,true) else (-1-v.1-v.2.1,v.2.1,false)
def flipV (v:V):V := (-v.1,-v.2.1,!v.2.2)
def shiftV (a b:ℤ)(v:V):V := (v.1+a,v.2.1+b,v.2.2)
def symV (k:Fin 12)(v:V):V :=
  match k.val with
  | 0=>v
  | 1=>swapV (v)
  | 2=>shearV (v)
  | 3=>flipV (v)
  | 4=>shearV (swapV (v))
  | 5=>flipV (swapV (v))
  | 6=>swapV (shearV (v))
  | 7=>flipV (shearV (v))
  | 8=>swapV (shearV (swapV (v)))
  | 9=>flipV (shearV (swapV (v)))
  | 10=>flipV (swapV (shearV (v)))
  | 11=>flipV (swapV (shearV (swapV (v))))
  | _=>v

def rep (i:Fin 12):Finset V :=
  match i.val with
  | 0=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(0,2,true)}
  | 1=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true),(1,0,true)}
  | 2=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,false),(1,0,true)}
  | 3=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,false),(1,1,true)}
  | 4=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true),(1,1,true)}
  | 5=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,false),(1,1,true)}
  | 6=>{(0,0,false),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(1,0,true)}
  | 7=>{(0,0,false),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(1,1,true)}
  | 8=>{(0,0,false),(0,1,false),(0,1,true),(0,2,true),(1,1,false),(1,1,true)}
  | 9=>{(0,0,false),(0,1,false),(0,1,true),(1,0,false),(1,0,true),(1,1,true)}
  | 10=>{(0,0,false),(0,1,false),(0,1,true),(1,1,false),(1,1,true),(1,2,true)}
  | 11=>{(0,1,false),(0,1,true),(0,2,true),(1,0,false),(1,1,false),(1,1,true)}
  | _=>∅
structure Witness where
  source : Finset V
  shape : Fin 12
  symmetry : Fin 12
  dx : ℤ
  dy : ℤ
  deriving DecidableEq
def valid (w:Witness):Prop :=
  w.source.image (symV w.symmetry)=(rep w.shape).image (shiftV w.dx w.dy)
instance (w:Witness):Decidable (valid w) := by unfold valid; infer_instance

lemma grow_union (S T:Finset (Finset V)):grow (S∪T)=grow S∪grow T := by
  ext W
  constructor
  · intro h
    obtain ⟨U,hU,hW⟩ := Finset.mem_biUnion.mp h
    rcases Finset.mem_union.mp hU with hs|ht
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨U,hs,hW⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨U,ht,hW⟩))
  · intro h
    rcases Finset.mem_union.mp h with hs|ht
    · obtain ⟨U,hU,hW⟩:=Finset.mem_biUnion.mp hs
      exact Finset.mem_biUnion.mpr ⟨U,Finset.mem_union.mpr (Or.inl hU),hW⟩
    · obtain ⟨U,hU,hW⟩:=Finset.mem_biUnion.mp ht
      exact Finset.mem_biUnion.mpr ⟨U,Finset.mem_union.mpr (Or.inr hU),hW⟩
theorem witnessed_of_cover {S P : Finset (Finset V)} {L:List Witness}
    (h:S⊆P) (hc:P⊆L.toFinset.image Witness.source)
    (hv:∀ w∈L,valid w) : ∀ W∈S,∃ w:Witness,w.source=W∧valid w := by
  intro W hm
  obtain ⟨w,hw,E⟩:=Finset.mem_image.mp (hc (h hm))
  exact ⟨w,E,hv w (List.mem_toFinset.mp hw)⟩

end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT0DataV1FixGrowV1 395a53bfc61c11e774562eb9a2a24ac5a6ec8e9d. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT0:Finset (Finset V) := {{(-2,0,false),(-2,0,true),(-1,0,false),(-1,0,true),(0,0,true)},{(-2,0,false),(-2,1,true),(-1,0,false),(-1,0,true),(0,0,true)},{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,true)},{(-2,0,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},{(-2,0,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true)},{(-2,0,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true)},{(-2,1,false),(-2,1,true),(-1,0,false),(-1,1,true),(0,0,true)},{(-2,1,false),(-2,2,true),(-1,0,false),(-1,1,true),(0,0,true)},{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,0,true)}}
def bookT0:List Witness := [⟨{(-3,0,false),(-2,0,false),(-2,0,true),(-1,0,false),(-1,0,true),(0,0,true)},0,6,0,0⟩,
  ⟨{(-3,1,false),(-2,0,false),(-2,1,true),(-1,0,false),(-1,0,true),(0,0,true)},5,6,0,0⟩,
  ⟨{(-3,1,false),(-2,1,false),(-2,1,true),(-1,0,false),(-1,1,true),(0,0,true)},5,2,0,0⟩,
  ⟨{(-3,2,false),(-2,1,false),(-2,2,true),(-1,0,false),(-1,1,true),(0,0,true)},0,2,0,0⟩,
  ⟨{(-2,-1,false),(-2,0,false),(-2,0,true),(-1,0,false),(-1,0,true),(0,0,true)},6,10,0,-2⟩,
  ⟨{(-2,0,false),(-2,0,true),(-2,1,true),(-1,0,false),(-1,0,true),(0,0,true)},1,1,0,-2⟩,
  ⟨{(-2,0,false),(-2,0,true),(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,true)},7,5,0,0⟩,
  ⟨{(-2,0,false),(-2,0,true),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},1,6,0,0⟩,
  ⟨{(-2,0,false),(-2,0,true),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true)},6,5,0,0⟩,
  ⟨{(-2,0,false),(-2,0,true),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true)},0,1,0,-2⟩,
  ⟨{(-2,0,false),(-2,1,false),(-2,1,true),(-1,0,false),(-1,0,true),(0,0,true)},3,6,0,0⟩,
  ⟨{(-2,0,false),(-2,1,false),(-2,1,true),(-1,0,false),(-1,1,true),(0,0,true)},3,2,0,0⟩,
  ⟨{(-2,0,false),(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},2,2,0,0⟩,
  ⟨{(-2,0,false),(-2,1,true),(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,true)},8,7,-1,-1⟩,
  ⟨{(-2,0,false),(-2,1,true),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},4,6,0,0⟩,
  ⟨{(-2,0,false),(-2,1,true),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true)},10,2,0,-1⟩,
  ⟨{(-2,0,false),(-2,1,true),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true)},6,1,0,-2⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(0,0,true)},8,5,0,0⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},11,2,0,-1⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true)},4,10,0,-1⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,true),(0,0,true)},2,7,-1,0⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true)},1,10,0,-1⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true)},8,1,0,-2⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true)},8,2,0,-1⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true)},7,1,0,-2⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)},3,10,0,-1⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true)},1,5,0,0⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-1,true)},5,2,0,-1⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,true)},6,6,0,-1⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,0,true)},0,6,0,-1⟩,
  ⟨{(-2,1,false),(-2,1,true),(-2,2,true),(-1,0,false),(-1,1,true),(0,0,true)},1,4,0,-2⟩,
  ⟨{(-2,1,false),(-2,1,true),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},4,2,0,0⟩,
  ⟨{(-2,1,false),(-2,1,true),(-1,0,false),(-1,1,false),(-1,1,true),(0,0,true)},8,10,-1,-1⟩,
  ⟨{(-2,1,false),(-2,1,true),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true)},6,4,0,-2⟩,
  ⟨{(-2,1,false),(-2,1,true),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true)},10,6,0,-1⟩,
  ⟨{(-2,1,false),(-2,2,false),(-2,2,true),(-1,0,false),(-1,1,true),(0,0,true)},6,7,0,-2⟩,
  ⟨{(-2,1,false),(-2,2,true),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},1,2,0,0⟩,
  ⟨{(-2,1,false),(-2,2,true),(-1,0,false),(-1,1,false),(-1,1,true),(0,0,true)},7,7,0,-2⟩,
  ⟨{(-2,1,false),(-2,2,true),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true)},0,4,0,-2⟩,
  ⟨{(-2,1,false),(-2,2,true),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true)},6,9,0,0⟩,
  ⟨{(-2,1,false),(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},8,4,0,-2⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true)},11,1,0,-2⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true)},7,2,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true)},8,6,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(-1,2,true),(0,0,true)},8,9,0,0⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,true)},1,7,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true)},4,7,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,0,true),(0,1,true)},2,7,0,-1⟩]

end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT1CombinedExactV1FixGrowV1 8000ba2b41e2be9777025ae84460c3f8fb925127. -/
/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT1DataV1FixGrowV1 078a4fc62d8b4508db708aec760a76a3d0d2cb96. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT1:Finset (Finset V) := {{(-2,1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true)},{(-2,1,false),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true)},{(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(0,0,true)},{(-1,-1,false),(-1,-1,true),(0,-1,false),(0,-1,true),(0,0,true)},{(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true)},{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,true),(0,0,true)},{(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true)},{(-1,-1,false),(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true)},{(-1,-1,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)}}
def bookT1:List Witness := [⟨{(-2,-1,false),(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(0,0,true)},10,1,-1,-2⟩,
  ⟨{(-2,-1,false),(-1,-1,false),(-1,-1,true),(0,-1,false),(0,-1,true),(0,0,true)},6,6,-1,0⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(0,0,true)},8,5,0,0⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},11,2,0,-1⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true)},4,10,0,-1⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,true),(0,0,true)},2,7,-1,0⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true)},1,10,0,-1⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)},3,7,-1,0⟩,
  ⟨{(-2,1,false),(-2,1,true),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true)},6,4,0,-2⟩,
  ⟨{(-2,1,false),(-2,1,true),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true)},10,6,0,-1⟩,
  ⟨{(-2,1,false),(-2,2,true),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true)},0,4,0,-2⟩,
  ⟨{(-2,1,false),(-2,2,true),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true)},6,9,0,0⟩,
  ⟨{(-2,1,false),(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},8,4,0,-2⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true)},7,2,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true)},8,6,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,true)},1,7,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true)},4,7,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true)},6,2,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true)},1,9,0,0⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true),(1,-1,true)},0,2,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},3,7,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(1,0,true)},5,6,0,-1⟩,
  ⟨{(-1,-2,false),(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(0,0,true)},6,8,-1,0⟩,
  ⟨{(-1,-2,false),(-1,-1,false),(-1,-1,true),(0,-1,false),(0,-1,true),(0,0,true)},10,0,-1,-2⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},1,8,-1,0⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true)},3,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(0,-1,true),(0,0,true)},4,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true)},5,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true)},3,1,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)},4,1,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},8,3,0,0⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},5,1,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},1,6,-1,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true)},7,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true)},2,4,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,true),(0,0,true)},4,8,-1,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true)},8,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-2,false),(0,-1,true),(0,0,true)},3,9,-1,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)},9,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true)},4,5,0,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-1,true)},3,2,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,true),(0,0,false),(0,0,true)},3,5,0,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,true)},10,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,0,true)},6,10,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true)},3,4,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},4,11,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},4,3,0,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},2,2,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,true),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},2,9,-1,0⟩,
  ⟨{(-1,-1,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},3,3,0,0⟩,
  ⟨{(-1,-1,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},4,6,-1,0⟩]

end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT1ExactCoverV1FixGrowV1 7e47283a4b92d139b368a5b80c6544c765741cfc. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem coverT1:grow pageT1⊆bookT1.toFinset.image Witness.source := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT1ExactWitnessV1FixGrowV1 2aca5a1d1aca0ebe2316a61e1ac3f42aa0a448bc. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem validT1:∀ w∈bookT1,valid w := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT1TransportV1FixGrowV1 a6a7d55d3ac16d999694857f74f13ba6467aac26. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedT1:∀ S∈grow pageT1,∃ w:Witness,w.source=S∧valid w :=
  witnessed_of_cover (fun _ h=>h) coverT1 validT1
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT2CombinedExactV1FixGrowV1 2861779f88a23b3198c18938de50afee09c22ecd. -/
/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT2DataV1FixGrowV1 d1d91fd09cf5369c8025c14152669c5bc0f7ceea. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT2:Finset (Finset V) := {{(-1,-1,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true)},{(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true)},{(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true)},{(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)},{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true)},{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-1,true)},{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,true)}}
def bookT2:List Witness := [⟨{(-2,0,false),(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true)},8,1,0,-2⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true)},8,2,0,-1⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true)},7,1,0,-2⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)},3,10,0,-1⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true)},1,5,0,0⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-1,true)},5,2,0,-1⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,true)},6,6,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true)},11,1,0,-2⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true)},7,2,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true)},8,6,0,-1⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},8,3,0,0⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},5,1,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},1,6,-1,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true)},7,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true)},2,4,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true)},8,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)},9,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true)},4,5,0,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-1,true)},3,2,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,true)},10,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},4,11,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},4,3,0,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},2,2,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,true),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},2,9,-1,0⟩,
  ⟨{(-1,-1,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},3,3,0,0⟩,
  ⟨{(-1,-1,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},4,6,-1,0⟩,
  ⟨{(-1,-1,false),(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true)},7,3,0,0⟩,
  ⟨{(-1,-1,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},1,11,0,-1⟩,
  ⟨{(-1,-1,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,true)},8,9,-1,-1⟩,
  ⟨{(-1,-1,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},11,2,0,-2⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},6,11,0,-1⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true)},8,1,-1,-1⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,true)},10,1,-1,-1⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,true)},8,2,0,-2⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true)},7,1,-1,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(-1,2,true),(0,0,true)},1,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,true)},8,8,-1,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true)},2,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true),(0,1,true)},4,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(0,0,false),(0,0,true),(0,1,true)},3,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true)},4,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true)},11,0,-1,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true),(1,-1,true)},1,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},4,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true),(1,0,true)},1,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},3,11,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},2,3,0,0⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},4,2,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},8,3,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true),(1,-1,true)},8,10,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true),(1,0,true)},7,5,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true)},6,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true)},10,6,-1,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},5,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},1,6,0,-1⟩]

end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT2ExactCoverV1FixGrowV1 c61b15b5212a83c8f3228cebed2969cbc56bd9ad. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem coverT2:grow pageT2⊆bookT2.toFinset.image Witness.source := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT2ExactWitnessV1FixGrowV1 5d70372150187abd48fc4e31fba69e17ea6ad311. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem validT2:∀ w∈bookT2,valid w := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT2TransportV1FixGrowV1 052bb339ae5431748b6fc9eebd7d08c08e2c7e8d. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedT2:∀ S∈grow pageT2,∃ w:Witness,w.source=S∧valid w :=
  witnessed_of_cover (fun _ h=>h) coverT2 validT2
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT3CombinedExactV1FixGrowV1 15b5b191228849cfdcd023fafe67af0b4e10b64f. -/
/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT3DataV1FixGrowV1 d7c8f2958e5fee92dec3bb04fd6808cdfd06ca3e. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT3:Finset (Finset V) := {{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,0,true)},{(-1,0,false),(-1,1,false),(-1,1,true),(-1,2,true),(0,0,true)},{(-1,0,false),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,true)},{(-1,0,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true)},{(-1,0,false),(-1,1,false),(-1,1,true),(0,0,true),(0,1,true)},{(-1,0,false),(-1,1,false),(0,0,false),(0,0,true),(0,1,true)},{(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true)},{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true)},{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true),(1,-1,true)},{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)}}
def bookT3:List Witness := [⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,0,true)},0,6,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(-1,2,true),(0,0,true)},8,9,0,0⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,true)},1,7,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true)},4,7,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,0,true),(0,1,true)},2,7,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true)},6,2,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true)},1,9,0,0⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true),(1,-1,true)},0,2,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},3,7,0,-1⟩,
  ⟨{(-2,2,false),(-1,0,false),(-1,1,false),(-1,1,true),(-1,2,true),(0,0,true)},10,4,-1,-2⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,0,true)},6,10,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true)},3,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(-1,2,true),(0,0,true)},1,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,true)},8,8,-1,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true)},2,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true),(0,1,true)},4,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(0,0,false),(0,0,true),(0,1,true)},3,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true)},4,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true)},11,0,-1,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true),(1,-1,true)},1,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},4,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true),(1,0,true)},1,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true),(1,0,true)},7,5,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},1,6,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},6,5,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},0,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(-1,2,false),(-1,2,true),(0,0,true)},6,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(-1,2,true),(0,-1,false),(0,0,true)},5,8,-1,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(-1,2,true),(0,0,false),(0,0,true)},3,8,-1,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(-1,2,true),(0,0,true),(0,1,true)},4,8,-1,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true)},10,8,-1,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true)},4,9,0,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,true),(0,1,true)},3,9,0,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,true),(1,-1,true)},6,7,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},9,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true),(1,0,true)},3,6,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,0,true),(0,1,false),(0,1,true)},3,5,-1,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,2,true),(0,0,false),(0,0,true),(0,1,true)},3,4,-1,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},4,11,0,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},4,3,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},2,2,-1,0⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},5,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},8,11,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},1,2,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},2,9,0,0⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true),(1,-1,true)},7,7,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true),(1,0,true)},8,7,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true)},0,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true)},6,9,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},3,3,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},4,6,0,-1⟩]

end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT3ExactCoverV1FixGrowV1 f83ed09103cb3e508750d414853c309eb90eae96. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem coverT3:grow pageT3⊆bookT3.toFinset.image Witness.source := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT3ExactWitnessV1FixGrowV1 568695bd72fd159dc901eedf522acba78f00ad9b. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem validT3:∀ w∈bookT3,valid w := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT3TransportV1FixGrowV1 6ae43a2ddf43228b8de044919a9327daf9d73677. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedT3:∀ S∈grow pageT3,∃ w:Witness,w.source=S∧valid w :=
  witnessed_of_cover (fun _ h=>h) coverT3 validT3
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT4CombinedExactV1FixGrowV1 adfd3d780e047b125aaf0469cecd989605ad31e6. -/
/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT4DataV1FixGrowV1 da09f767a3bb2d55a240fcc0f4eaf789f4b6ef8a. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT4:Finset (Finset V) := {{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(1,0,true)},{(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-1,true)},{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,0,true)},{(-1,0,false),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true)},{(-1,0,false),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true)},{(-1,0,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)}}
def bookT4:List Witness := [⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(1,0,true)},5,6,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},4,11,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},4,3,0,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},2,2,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true),(1,0,true)},1,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},3,11,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},2,3,0,0⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},4,2,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},8,3,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true),(1,-1,true)},8,10,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true),(1,0,true)},7,5,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true)},6,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true)},10,6,-1,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},5,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true),(1,0,true)},3,6,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},4,11,0,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},4,3,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},5,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},8,11,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},1,2,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},2,9,0,0⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true),(1,-1,true)},7,7,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true),(1,0,true)},8,7,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true)},0,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true)},6,9,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},3,3,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},4,6,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},10,2,-1,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},6,1,0,-1⟩,
  ⟨{(-1,0,false),(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true)},6,3,0,0⟩,
  ⟨{(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},1,3,0,0⟩,
  ⟨{(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,true)},10,4,0,-1⟩,
  ⟨{(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},8,4,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},7,3,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true)},11,1,-1,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,true)},8,5,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,true)},7,2,0,-2⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true)},8,6,-1,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},1,11,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,true)},8,9,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},11,2,-1,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-2,false),(1,-1,true)},1,7,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true)},4,7,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},4,10,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-1,true),(1,0,true)},2,7,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},1,10,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,true)},6,2,0,-2⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true)},1,9,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true),(2,-2,true)},0,2,0,-2⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},3,7,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(2,-1,true)},5,6,-1,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},6,11,0,0⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},8,1,0,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,true)},10,1,0,-1⟩]

end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT4ExactCoverV1FixGrowV1 ac663991ec2f11c46f4188fdc695455ef25e8938. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem coverT4:grow pageT4⊆bookT4.toFinset.image Witness.source := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT4ExactWitnessV1FixGrowV1 4e0a0f516e0f30e5e3723c3410d313bdd0abb7dd. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem validT4:∀ w∈bookT4,valid w := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT4TransportV1FixGrowV1 bdcd3fb6dc8ad0db38d6fbb2700fdcb6ac82f3ed. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedT4:∀ S∈grow pageT4,∃ w:Witness,w.source=S∧valid w :=
  witnessed_of_cover (fun _ h=>h) coverT4 validT4
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT5CombinedExactV1FixGrowV1 876d1dbca5ad40eab4f811278ddb09ba5814afeb. -/
/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT5DataV1FixGrowV1 90d1c69cc0041733379c21704712121b51a45860. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT5:Finset (Finset V) := {{(-1,0,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},{(-1,0,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},{(-1,0,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},{(-1,1,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},{(-1,1,false),(-1,2,true),(0,0,false),(0,0,true),(0,1,true)},{(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},{(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},{(-1,1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},{(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true)},{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)}}
def bookT5:List Witness := [⟨{(-2,1,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},3,10,-1,0⟩,
  ⟨{(-2,2,false),(-1,1,false),(-1,2,true),(0,0,false),(0,0,true),(0,1,true)},6,2,-1,0⟩,
  ⟨{(-1,-2,false),(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true)},6,11,0,-2⟩,
  ⟨{(-1,-1,false),(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true)},7,3,0,0⟩,
  ⟨{(-1,-1,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},1,11,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},1,6,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},6,5,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},0,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},9,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,2,true),(0,0,false),(0,0,true),(0,1,true)},3,4,-1,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},4,11,0,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},4,3,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},2,2,-1,0⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},4,6,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},10,2,-1,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},6,1,0,-1⟩,
  ⟨{(-1,0,false),(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true)},6,3,0,0⟩,
  ⟨{(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},1,3,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},11,2,-1,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},4,10,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},1,10,0,0⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},8,1,0,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true)},8,2,-1,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)},7,1,0,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},3,10,0,0⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,false),(1,0,true)},1,5,0,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true),(2,-1,true)},5,2,-1,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true)},6,6,0,-2⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,true)},0,6,0,-2⟩,
  ⟨{(-1,1,false),(-1,1,true),(-1,2,true),(0,0,false),(0,0,true),(0,1,true)},4,4,-1,-1⟩,
  ⟨{(-1,1,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},3,11,0,0⟩,
  ⟨{(-1,1,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},2,3,0,-1⟩,
  ⟨{(-1,1,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},4,2,-1,0⟩,
  ⟨{(-1,1,false),(-1,2,false),(-1,2,true),(0,0,false),(0,0,true),(0,1,true)},10,8,-1,-2⟩,
  ⟨{(-1,1,false),(-1,2,true),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},5,4,-1,-1⟩,
  ⟨{(-1,1,false),(-1,2,true),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},8,11,0,0⟩,
  ⟨{(-1,1,false),(-1,2,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},1,2,-1,0⟩,
  ⟨{(-1,1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},6,3,0,-1⟩,
  ⟨{(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},1,3,0,-1⟩,
  ⟨{(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,true)},10,4,-1,-1⟩,
  ⟨{(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},8,4,-1,-1⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},7,3,0,-2⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},11,1,0,-1⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,true)},8,5,-1,-1⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true)},7,2,-1,-1⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)},8,6,0,-2⟩,
  ⟨{(0,-3,false),(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true)},0,8,0,0⟩,
  ⟨{(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},0,0,0,-2⟩,
  ⟨{(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,true)},1,0,0,-2⟩,
  ⟨{(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},1,8,0,0⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},0,8,0,-1⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-2,true)},6,0,0,-2⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true)},7,0,0,-2⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,true)},6,8,0,-1⟩]

end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT5ExactCoverV1FixGrowV1 c52150647d11fc024c50fd339ac1f23bd2383914. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem coverT5:grow pageT5⊆bookT5.toFinset.image Witness.source := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT5ExactWitnessV1FixGrowV1 0983af943488c91fc6c91c0b02d9b59d6e7b9b3a. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem validT5:∀ w∈bookT5,valid w := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT5TransportV1FixGrowV1 6c572df58bb7c4e18134d5ae894e4fe6e8d83607. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedT5:∀ S∈grow pageT5,∃ w:Witness,w.source=S∧valid w :=
  witnessed_of_cover (fun _ h=>h) coverT5 validT5
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT6CombinedExactV1FixGrowV1 eea9e5f5c1269580f9618f5ba9faefadc4c9b775. -/
/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT6DataV1FixGrowV1 2071150f7f1499382abd945dccc81553a573fb86. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT6:Finset (Finset V) := {{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,true)},{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true)},{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,true)},{(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,true)},{(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true)},{(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,true)},{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)}}
def bookT6:List Witness := [⟨{(-1,-1,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,true)},8,9,-1,-1⟩,
  ⟨{(-1,-1,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},11,2,0,-2⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},6,11,0,-1⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true)},8,1,-1,-1⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,true)},10,1,-1,-1⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,true)},8,2,0,-2⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true)},7,1,-1,-1⟩,
  ⟨{(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,true)},10,4,0,-1⟩,
  ⟨{(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},8,4,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},7,3,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true)},11,1,-1,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,true)},8,5,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,true)},7,2,0,-2⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true)},8,6,-1,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},1,11,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,true)},8,9,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},11,2,-1,-1⟩,
  ⟨{(-1,1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},6,3,0,-1⟩,
  ⟨{(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},1,3,0,-1⟩,
  ⟨{(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,true)},10,4,-1,-1⟩,
  ⟨{(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},8,4,-1,-1⟩,
  ⟨{(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,true)},1,0,0,-2⟩,
  ⟨{(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},1,8,0,0⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},0,8,0,-1⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-2,true)},6,0,0,-2⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true)},7,0,0,-2⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,true)},6,8,0,-1⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-3,false),(1,-2,true)},5,8,0,0⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-2,true)},3,8,0,0⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,true)},2,4,0,0⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,true),(1,-1,true)},4,8,0,0⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true)},8,0,0,-2⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},0,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true),(1,-1,true)},1,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},1,8,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-2,false),(1,-1,true)},8,8,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true)},2,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},3,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true),(1,0,true)},4,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},5,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,true)},4,4,0,0⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true)},11,0,0,-2⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,true),(2,-2,true)},1,4,0,0⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},4,1,-1,0⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true),(2,-1,true)},1,1,-1,0⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},0,8,0,-2⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,-1,true)},6,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},7,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,true)},6,8,0,-2⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-2,false),(1,-1,true)},5,8,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,-1,true)},3,8,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true)},2,4,-1,0⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,true),(1,0,true)},4,8,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)},8,0,0,-1⟩]

end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT6ExactCoverV1FixGrowV1 2b9e5bacb0c89c480fc72dcda8eb5f15fce90f22. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem coverT6:grow pageT6⊆bookT6.toFinset.image Witness.source := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT6ExactWitnessV1FixGrowV1 b57d82ce1fa68d25a9b126fb1770d6b4248c9680. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem validT6:∀ w∈bookT6,valid w := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT6TransportV1FixGrowV1 afdfee099232150f2386ea0acd7792ffdd23c8ed. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedT6:∀ S∈grow pageT6,∃ w:Witness,w.source=S∧valid w :=
  witnessed_of_cover (fun _ h=>h) coverT6 validT6
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT7CombinedExactV1FixGrowV1 9f8c6dd795379839bca0243f0436921a36736f31. -/
/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT7DataV1FixGrowV1 cea730ec881f3942a4a0e56b690cb97335f20fab. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT7:Finset (Finset V) := {{(0,-1,false),(0,0,false),(0,0,true),(1,-2,false),(1,-1,true)},{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true)},{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},{(0,-1,false),(0,0,false),(0,0,true),(1,-1,true),(1,0,true)},{(0,-1,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},{(0,-1,false),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,true)},{(0,-1,false),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true)},{(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true),(2,-2,true)},{(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},{(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(2,-1,true)}}
def bookT7:List Witness := [⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-2,false),(1,-1,true)},1,7,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true)},4,7,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},4,10,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-1,true),(1,0,true)},2,7,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},1,10,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,true)},6,2,0,-2⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true)},1,9,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true),(2,-2,true)},0,2,0,-2⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},3,7,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(2,-1,true)},5,6,-1,-1⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,true)},3,4,0,0⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-2,false),(1,-1,true)},8,8,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true)},2,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},3,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true),(1,0,true)},4,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},5,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,true)},4,4,0,0⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true)},11,0,0,-2⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,true),(2,-2,true)},1,4,0,0⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},4,1,-1,0⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true),(2,-1,true)},1,1,-1,0⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-2,false),(1,-1,true)},5,8,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,-1,true)},3,8,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true)},2,4,-1,0⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,true),(1,0,true)},4,8,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)},8,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,true)},10,8,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true)},4,9,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-2,false),(1,-1,true),(1,0,true)},3,9,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-2,false),(1,-1,true),(2,-2,true)},6,7,0,0⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},9,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(2,-1,true)},3,6,-1,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,false),(1,0,true)},4,5,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true),(2,-1,true)},3,2,-1,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,true),(1,0,false),(1,0,true)},3,5,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true)},10,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,true)},6,10,0,0⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-3,false),(1,-2,false),(1,-2,true),(1,-1,true)},5,4,0,0⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,false),(1,-1,true)},8,11,-1,-1⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,true),(2,-2,true)},1,2,0,-2⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true),(1,0,true)},2,9,0,-1⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true),(2,-2,true)},7,7,0,0⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true),(2,-1,true)},8,7,0,0⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true),(2,-3,false),(2,-2,true)},0,4,0,0⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true),(2,-2,false),(2,-2,true)},6,9,0,-2⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,false),(1,0,true)},3,3,-1,0⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true),(2,-1,true)},4,6,-1,-1⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(2,-2,false),(2,-1,true)},10,2,-1,-2⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(2,-1,false),(2,-1,true)},6,1,-1,0⟩]

end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT7ExactCoverV1FixGrowV1 566a38b9388849dc399df11a4c9c95b963eea1cd. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem coverT7:grow pageT7⊆bookT7.toFinset.image Witness.source := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT7ExactWitnessV1FixGrowV1 0c00540e1257cac16bbeddc16293f7c0b614e525. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem validT7:∀ w∈bookT7,valid w := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT7TransportV1FixGrowV1 a8c1d7bc522f38b026c366c7efb01e18eedfce2d. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedT7:∀ S∈grow pageT7,∃ w:Witness,w.source=S∧valid w :=
  witnessed_of_cover (fun _ h=>h) coverT7 validT7
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT8CombinedExactV1FixGrowV1 ab2ee6ffe49d23e258c209269504024f455e197a. -/
/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT8DataV1FixGrowV1 0a75312c7689623b171c0988c055456345e61ae7. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT8:Finset (Finset V) := {{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,true)},{(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true)},{(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)},{(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},{(0,0,false),(0,0,true),(1,-1,false),(1,0,false),(1,0,true)},{(0,0,false),(0,0,true),(1,-1,false),(1,0,true),(2,-1,true)},{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true)},{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,true)}}
def bookT8:List Witness := [⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},6,11,0,0⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},8,1,0,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,true)},10,1,0,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true)},8,2,-1,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)},7,1,0,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},3,10,0,0⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,false),(1,0,true)},1,5,0,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true),(2,-1,true)},5,2,-1,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true)},6,6,0,-2⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,true)},0,6,0,-2⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},7,3,0,-2⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},11,1,0,-1⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,true)},8,5,-1,-1⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true)},7,2,-1,-1⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)},8,6,0,-2⟩,
  ⟨{(-1,2,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},6,3,0,-2⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},0,8,0,-2⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},7,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,true)},6,8,0,-2⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true)},2,4,-1,0⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)},8,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},9,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,false),(1,0,true)},4,5,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true),(2,-1,true)},3,2,-1,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true)},10,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,true)},6,10,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(0,2,true)},0,0,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true),(1,0,true)},1,0,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true),(1,1,true)},1,8,0,-2⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,-1,false),(1,0,true)},8,8,0,-2⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,false),(1,0,true)},2,0,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,false),(1,1,true)},3,0,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true),(1,1,true)},4,0,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,false),(1,1,true)},5,0,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(1,0,false),(1,0,true),(1,1,true)},3,1,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,-1,true),(1,0,true)},4,4,-1,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,false),(1,0,true)},11,0,0,-1⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true),(2,-1,true)},1,4,-1,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true),(1,1,true)},4,1,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true),(2,0,true)},1,1,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true),(1,0,true)},3,11,-1,0⟩,
  ⟨{(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,false),(1,0,true)},2,3,-1,0⟩,
  ⟨{(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true),(2,-1,true)},4,2,-1,-1⟩,
  ⟨{(0,0,false),(0,0,true),(1,-1,false),(1,0,false),(1,0,true),(1,1,true)},8,3,-1,-1⟩,
  ⟨{(0,0,false),(0,0,true),(1,-1,false),(1,0,false),(1,0,true),(2,-1,true)},8,10,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(1,-1,false),(1,0,false),(1,0,true),(2,0,true)},7,5,0,-2⟩,
  ⟨{(0,0,false),(0,0,true),(1,-1,false),(1,0,true),(2,-2,false),(2,-1,true)},6,4,-1,0⟩,
  ⟨{(0,0,false),(0,0,true),(1,-1,false),(1,0,true),(2,-1,false),(2,-1,true)},10,6,-1,-2⟩,
  ⟨{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,false),(1,1,true)},5,1,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true),(2,0,true)},1,6,0,-2⟩,
  ⟨{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,-1,false),(2,0,true)},6,5,0,-2⟩,
  ⟨{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,false),(2,0,true)},0,1,0,0⟩]

end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT8ExactCoverV1FixGrowV1 2a79ab15c20bb8bf83ae56d808de11928dee304c. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem coverT8:grow pageT8⊆bookT8.toFinset.image Witness.source := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT8ExactWitnessV1FixGrowV1 d6ef66f82d1ea21fb824e756487e708dc82c424d. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem validT8:∀ w∈bookT8,valid w := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT8TransportV1FixGrowV1 9c4ba7fecc932a00d3f432a01543ae87b3580c74. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedT8:∀ S∈grow pageT8,∃ w:Witness,w.source=S∧valid w :=
  witnessed_of_cover (fun _ h=>h) coverT8 validT8
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedRoot5TrueExactV1FixGrowV1CombinedPagesV1 7b1c416bc6af84cb08143baa4635d705edd934cd. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem root5True_eq : rooted true 4=pageT0∪pageT1∪pageT2∪pageT3∪pageT4∪pageT5∪pageT6∪pageT7∪pageT8 := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalFiveCenterTrueNativeWitnessCoreV1 9c0c4d498e615c11ef1157f64cfac3e8dc030bf7. -/
namespace Astra2.OriginalSixCenterRooted
/-- The three original native five-center representatives and one impossible occupied class. -/
def fiveNativeRep (i:Fin 4):Finset V :=
  match i.val with
  | 0=>{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true)}
  | 1=>{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,true)}
  | 2=>{(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)}
  | 3=>{(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)}
  | _=>∅
structure FiveNativeWitness where
  source : Finset V
  shape : Fin 4
  symmetry : Fin 12
  dx : ℤ
  dy : ℤ
  deriving DecidableEq
def validFiveNative (w:FiveNativeWitness):Prop :=
  w.source.image (symV w.symmetry)=(fiveNativeRep w.shape).image (shiftV w.dx w.dy)
instance (w:FiveNativeWitness):Decidable (validFiveNative w) := by unfold validFiveNative; infer_instance
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalFiveCenterTrueNativeWitnessPage0V1 5206876ee1001d311c96af0e3360110b5e3135fc. -/
namespace Astra2.OriginalSixCenterRooted
def fiveNativeBookT0 : List FiveNativeWitness := [
  ⟨{(-2,0,false),(-2,0,true),(-1,0,false),(-1,0,true),(0,0,true)},1,0,(-2),(0)⟩,
  ⟨{(-2,0,false),(-2,1,true),(-1,0,false),(-1,0,true),(0,0,true)},0,2,(0),(0)⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,true)},2,7,(-1),(0)⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},2,2,(0),(0)⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true)},0,7,(-1),(0)⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true)},1,3,(0),(0)⟩,
  ⟨{(-2,1,false),(-2,1,true),(-1,0,false),(-1,1,true),(0,0,true)},0,6,(0),(0)⟩,
  ⟨{(-2,1,false),(-2,2,true),(-1,0,false),(-1,1,true),(0,0,true)},1,6,(0),(0)⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},2,6,(0),(0)⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,0,true)},2,10,(-1),(0)⟩]
theorem fiveNativeBookT0_valid : ∀ w∈fiveNativeBookT0,validFiveNative w := by decide +kernel
theorem fiveNativeBookT0_cover : pageT0⊆fiveNativeBookT0.toFinset.image FiveNativeWitness.source := by decide +kernel
theorem fiveTruePage0_classified : ∀ S∈pageT0,∃ w:FiveNativeWitness,w.source=S∧validFiveNative w := by
  intro S hs
  obtain ⟨w,hw,E⟩:=Finset.mem_image.mp (fiveNativeBookT0_cover hs)
  exact ⟨w,E,fiveNativeBookT0_valid w (List.mem_toFinset.mp hw)⟩
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalFiveCenterTrueNativeWitnessPage1V1 8e3a9e53eeb4869728c6850c1765a3c3410e5019. -/
namespace Astra2.OriginalSixCenterRooted
def fiveNativeBookT1 : List FiveNativeWitness := [
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true)},1,10,(-1),(0)⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true)},0,10,(-1),(0)⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(0,0,true)},0,1,(-1),(-1)⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(0,-1,false),(0,-1,true),(0,0,true)},0,0,(-1),(-1)⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},2,4,(0),(-1)⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true)},3,9,(-1),(1)⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,true),(0,0,true)},3,2,(0),(0)⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true)},0,3,(0),(0)⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true)},3,7,(-1),(1)⟩,
  ⟨{(-1,-1,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)},3,4,(0),(0)⟩]
theorem fiveNativeBookT1_valid : ∀ w∈fiveNativeBookT1,validFiveNative w := by decide +kernel
theorem fiveNativeBookT1_cover : pageT1⊆fiveNativeBookT1.toFinset.image FiveNativeWitness.source := by decide +kernel
theorem fiveTruePage1_classified : ∀ S∈pageT1,∃ w:FiveNativeWitness,w.source=S∧validFiveNative w := by
  intro S hs
  obtain ⟨w,hw,E⟩:=Finset.mem_image.mp (fiveNativeBookT1_cover hs)
  exact ⟨w,E,fiveNativeBookT1_valid w (List.mem_toFinset.mp hw)⟩
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalFiveCenterTrueNativeWitnessPage2V1 4d60483eb1802b7e4c19648de5569bfdc6d57d8e. -/
namespace Astra2.OriginalSixCenterRooted
def fiveNativeBookT2 : List FiveNativeWitness := [
  ⟨{(-1,-1,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},2,9,(-1),(0)⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},0,5,(0),(0)⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},2,2,(0),(-1)⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true)},2,1,(0),(-1)⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true)},2,8,(-1),(0)⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true)},2,0,(-1),(0)⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)},3,0,(-1),(0)⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true)},2,3,(0),(0)⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-1,true)},0,6,(-1),(0)⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,true)},0,0,(-1),(0)⟩]
theorem fiveNativeBookT2_valid : ∀ w∈fiveNativeBookT2,validFiveNative w := by decide +kernel
theorem fiveNativeBookT2_cover : pageT2⊆fiveNativeBookT2.toFinset.image FiveNativeWitness.source := by decide +kernel
theorem fiveTruePage2_classified : ∀ S∈pageT2,∃ w:FiveNativeWitness,w.source=S∧validFiveNative w := by
  intro S hs
  obtain ⟨w,hw,E⟩:=Finset.mem_image.mp (fiveNativeBookT2_cover hs)
  exact ⟨w,E,fiveNativeBookT2_valid w (List.mem_toFinset.mp hw)⟩
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalFiveCenterTrueNativeWitnessPage3V1 df6347162845472bb8f25e3883c58e9a5859749f. -/
namespace Astra2.OriginalSixCenterRooted
def fiveNativeBookT3 : List FiveNativeWitness := [
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,0,true)},1,0,(-1),(0)⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(-1,2,true),(0,0,true)},0,4,(-1),(-1)⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,true)},0,11,(0),(0)⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true)},3,3,(0),(0)⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,0,true),(0,1,true)},3,2,(-1),(1)⟩,
  ⟨{(-1,0,false),(-1,1,false),(0,0,false),(0,0,true),(0,1,true)},3,7,(0),(0)⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true)},0,8,(-1),(0)⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true)},2,11,(0),(0)⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true),(1,-1,true)},1,6,(-1),(0)⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},3,4,(-1),(0)⟩]
theorem fiveNativeBookT3_valid : ∀ w∈fiveNativeBookT3,validFiveNative w := by decide +kernel
theorem fiveNativeBookT3_cover : pageT3⊆fiveNativeBookT3.toFinset.image FiveNativeWitness.source := by decide +kernel
theorem fiveTruePage3_classified : ∀ S∈pageT3,∃ w:FiveNativeWitness,w.source=S∧validFiveNative w := by
  intro S hs
  obtain ⟨w,hw,E⟩:=Finset.mem_image.mp (fiveNativeBookT3_cover hs)
  exact ⟨w,E,fiveNativeBookT3_valid w (List.mem_toFinset.mp hw)⟩
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalFiveCenterTrueNativeWitnessPage4V1 73036a2a9d2354df0cd9227f780ae106a58a4213. -/
namespace Astra2.OriginalSixCenterRooted
def fiveNativeBookT4 : List FiveNativeWitness := [
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(1,0,true)},0,2,(-1),(0)⟩,
  ⟨{(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},0,9,(-1),(0)⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},2,5,(0),(0)⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},2,6,(-1),(0)⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},2,9,(0),(0)⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-1,true)},2,10,(0),(0)⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,0,true)},2,7,(0),(0)⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true)},1,10,(0),(0)⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true)},0,10,(0),(0)⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},0,5,(-1),(0)⟩]
theorem fiveNativeBookT4_valid : ∀ w∈fiveNativeBookT4,validFiveNative w := by decide +kernel
theorem fiveNativeBookT4_cover : pageT4⊆fiveNativeBookT4.toFinset.image FiveNativeWitness.source := by decide +kernel
theorem fiveTruePage4_classified : ∀ S∈pageT4,∃ w:FiveNativeWitness,w.source=S∧validFiveNative w := by
  intro S hs
  obtain ⟨w,hw,E⟩:=Finset.mem_image.mp (fiveNativeBookT4_cover hs)
  exact ⟨w,E,fiveNativeBookT4_valid w (List.mem_toFinset.mp hw)⟩
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalFiveCenterTrueNativeWitnessPage5V1 60ec58199f9aea413db3241ea25474e319209023. -/
namespace Astra2.OriginalSixCenterRooted
def fiveNativeBookT5 : List FiveNativeWitness := [
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},2,2,(-1),(0)⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},0,7,(0),(0)⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},1,3,(-1),(0)⟩,
  ⟨{(-1,1,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},3,0,(-1),(1)⟩,
  ⟨{(-1,1,false),(-1,2,true),(0,0,false),(0,0,true),(0,1,true)},0,8,(-1),(-1)⟩,
  ⟨{(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},0,9,(0),(0)⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},2,5,(-1),(0)⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},2,6,(0),(-1)⟩,
  ⟨{(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true)},1,1,(-2),(0)⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},1,5,(0),(0)⟩]
theorem fiveNativeBookT5_valid : ∀ w∈fiveNativeBookT5,validFiveNative w := by decide +kernel
theorem fiveNativeBookT5_cover : pageT5⊆fiveNativeBookT5.toFinset.image FiveNativeWitness.source := by decide +kernel
theorem fiveTruePage5_classified : ∀ S∈pageT5,∃ w:FiveNativeWitness,w.source=S∧validFiveNative w := by
  intro S hs
  obtain ⟨w,hw,E⟩:=Finset.mem_image.mp (fiveNativeBookT5_cover hs)
  exact ⟨w,E,fiveNativeBookT5_valid w (List.mem_toFinset.mp hw)⟩
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalFiveCenterTrueNativeWitnessPage6V1 2d5acd4adba4a9ae5a5ba10c88cdc3d614fddadb. -/
namespace Astra2.OriginalSixCenterRooted
def fiveNativeBookT6 : List FiveNativeWitness := [
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,true)},0,4,(0),(0)⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},2,4,(0),(0)⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},1,1,(-1),(0)⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true)},2,1,(-1),(0)⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,true)},0,1,(-1),(0)⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,true)},2,8,(0),(0)⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true)},2,0,(0),(-1)⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},1,5,(-1),(0)⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,true)},0,4,(-1),(0)⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},2,4,(-1),(0)⟩]
theorem fiveNativeBookT6_valid : ∀ w∈fiveNativeBookT6,validFiveNative w := by decide +kernel
theorem fiveNativeBookT6_cover : pageT6⊆fiveNativeBookT6.toFinset.image FiveNativeWitness.source := by decide +kernel
theorem fiveTruePage6_classified : ∀ S∈pageT6,∃ w:FiveNativeWitness,w.source=S∧validFiveNative w := by
  intro S hs
  obtain ⟨w,hw,E⟩:=Finset.mem_image.mp (fiveNativeBookT6_cover hs)
  exact ⟨w,E,fiveNativeBookT6_valid w (List.mem_toFinset.mp hw)⟩
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalFiveCenterTrueNativeWitnessPage7V1 425ff1d8ca0bc20a14a3e0385307c72636b483fd. -/
namespace Astra2.OriginalSixCenterRooted
def fiveNativeBookT7 : List FiveNativeWitness := [
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-2,false),(1,-1,true)},0,11,(-1),(0)⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true)},3,3,(-1),(1)⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},3,9,(0),(0)⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,true),(1,0,true)},3,2,(-1),(0)⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},0,3,(-1),(0)⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,true)},0,8,(0),(0)⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true)},2,11,(-1),(0)⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true),(2,-2,true)},1,6,(-2),(0)⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},3,4,(-1),(1)⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(2,-1,true)},0,2,(-1),(-1)⟩]
theorem fiveNativeBookT7_valid : ∀ w∈fiveNativeBookT7,validFiveNative w := by decide +kernel
theorem fiveNativeBookT7_cover : pageT7⊆fiveNativeBookT7.toFinset.image FiveNativeWitness.source := by decide +kernel
theorem fiveTruePage7_classified : ∀ S∈pageT7,∃ w:FiveNativeWitness,w.source=S∧validFiveNative w := by
  intro S hs
  obtain ⟨w,hw,E⟩:=Finset.mem_image.mp (fiveNativeBookT7_cover hs)
  exact ⟨w,E,fiveNativeBookT7_valid w (List.mem_toFinset.mp hw)⟩
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalFiveCenterTrueNativeWitnessPage8V1 c122fe4d99e315b42ab0e1b03a3a92cf1243945f. -/
namespace Astra2.OriginalSixCenterRooted
def fiveNativeBookT8 : List FiveNativeWitness := [
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},1,1,(0),(0)⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},2,1,(0),(0)⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,true)},0,1,(0),(0)⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true)},2,8,(0),(-1)⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)},2,0,(0),(0)⟩,
  ⟨{(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},3,0,(0),(0)⟩,
  ⟨{(0,0,false),(0,0,true),(1,-1,false),(1,0,false),(1,0,true)},2,3,(-1),(0)⟩,
  ⟨{(0,0,false),(0,0,true),(1,-1,false),(1,0,true),(2,-1,true)},0,6,(-1),(-1)⟩,
  ⟨{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true)},0,0,(0),(0)⟩,
  ⟨{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,true)},1,0,(0),(0)⟩]
theorem fiveNativeBookT8_valid : ∀ w∈fiveNativeBookT8,validFiveNative w := by decide +kernel
theorem fiveNativeBookT8_cover : pageT8⊆fiveNativeBookT8.toFinset.image FiveNativeWitness.source := by decide +kernel
theorem fiveTruePage8_classified : ∀ S∈pageT8,∃ w:FiveNativeWitness,w.source=S∧validFiveNative w := by
  intro S hs
  obtain ⟨w,hw,E⟩:=Finset.mem_image.mp (fiveNativeBookT8_cover hs)
  exact ⟨w,E,fiveNativeBookT8_valid w (List.mem_toFinset.mp hw)⟩
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalFiveCenterRootedTrueNativeClassificationV2 2f5c4bcdc0f650c101505731dba3c5fb5e2179ca. -/
namespace Astra2.OriginalSixCenterRooted
theorem root5True_native_classified : ∀ S∈rooted true 4,∃ w:FiveNativeWitness,w.source=S∧validFiveNative w := by
  intro S h
  rw [root5True_eq] at h
  simp only [Finset.mem_union] at h
  rcases h with h|h
  ·
    rcases h with h|h
    ·
      rcases h with h|h
      ·
        rcases h with h|h
        ·
          rcases h with h|h
          ·
            rcases h with h|h
            ·
              rcases h with h|h
              ·
                rcases h with h|h
                ·
                  exact fiveTruePage0_classified S h
                · exact fiveTruePage1_classified S h
              · exact fiveTruePage2_classified S h
            · exact fiveTruePage3_classified S h
          · exact fiveTruePage4_classified S h
        · exact fiveTruePage5_classified S h
      · exact fiveTruePage6_classified S h
    · exact fiveTruePage7_classified S h
  · exact fiveTruePage8_classified S h
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidGenericOrderedConnectedFiveGrowthV1 e6b9e7f1a87a8dbd081276040a430ccbc3ff88b4. -/
namespace Astra2.GenericOrderedConnectedFiveGrowth
variable {α : Type*} [DecidableEq α]
/-- The four legitimate insertions of a connected ordered path with
an exterior neighbor, entirely independent of lattice coordinates. -/
theorem ordered_five_growth (R:ℕ→Finset (Finset α))(N:α→Finset α)
    (u v w z p:α)
    (root:{u}∈R 0)
    (step:∀ (n:ℕ)(S:Finset α)(a b:α),S∈R n→a∈S→b∈N a→b∉S→insert b S∈R (n+1))
    (huw:u≠w)(hvz:v≠z)(huz:u≠z)(huv0:u≠v)(hvw0:v≠w)(hwz0:w≠z)
    (huv:v∈N u)(hvw:w∈N v)(hwz:z∈N w)
    (hpn:p∉({u,v,w,z}:Finset α))(hpa:p∈N u∨p∈N v∨p∈N w∨p∈N z):
    ({u,v,w,z,p}:Finset α)∈R 4 := by
  let S1:Finset α:={u}
  let S2:=insert v S1
  let S3:=insert w S2
  let S4:=insert z S3
  have h1:S1∈R 0 := root
  have h2:S2∈R 1 := step 0 S1 u v h1 (by simp [S1]) huv (by simp [S1,Ne.symm huv0])
  have h3:S3∈R 2 := step 1 S2 v w h2 (by simp [S2]) hvw (by simp [S2,S1,Ne.symm hvw0,Ne.symm huw])
  have h4:S4∈R 3 := step 2 S3 w z h3 (by simp [S3]) hwz
      (by simp [S3,S2,S1,Ne.symm hwz0,Ne.symm hvz,Ne.symm huz])
  have hnot:p∉S4 := by
    simpa [S4,S3,S2,S1,or_comm,or_left_comm,or_assoc] using hpn
  have hp0:∃ x∈S4,p∈N x := by
    rcases hpa with h|h|h|h
    · exact ⟨u,by simp [S4,S3,S2,S1],h⟩
    · exact ⟨v,by simp [S4,S3,S2],h⟩
    · exact ⟨w,by simp [S4,S3],h⟩
    · exact ⟨z,by simp [S4],h⟩
  obtain ⟨x,hx,hxp⟩:=hp0
  have h5:insert p S4∈R 4 := step 3 S4 x p h4 hx hxp hnot
  have E:insert p S4=({u,v,w,z,p}:Finset α) := by
    ext x
    simp [S4,S3,S2,S1,or_left_comm,or_comm,or_assoc]
  rw [←E]
  exact h5
end Astra2.GenericOrderedConnectedFiveGrowth

/- Exact original private source BenzenoidOriginalFiveCenterRootedPathMembershipNeighborsV3 f1fec38ed2b8ee0bc244216e4beb710c6bf832dd. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
lemma rooted_insert_neighbor {s:Bool}{n:ℕ}{S:Finset V}{u v:V}
    (h:S∈rooted s n)(hu:u∈S)(hv:v∈neighbors u)(hn:v∉S):
    insert v S∈rooted s (n+1) := by
  change insert v S∈grow (rooted s n)
  exact Finset.mem_biUnion.mpr ⟨S,h,Finset.mem_biUnion.mpr ⟨u,hu,
    Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨hv,hn⟩,rfl⟩⟩⟩

/-- Apply the independent finite growth lemma to the actual rooted
integer-coordinate honeycomb neighbors; no bounded host assumption. -/
theorem rooted_five_path_mem_neighbors (u v w z p:V)(h0:u=(0,0,true))
    (huw:u≠w)(hvz:v≠z)(huz:u≠z)(huv0:u≠v)(hvw0:v≠w)(hwz0:w≠z)
    (huv:v∈neighbors u)(hvw:w∈neighbors v)(hwz:z∈neighbors w)
    (hpn:p∉({u,v,w,z}:Finset V))(hpa:p∈neighbors u∨p∈neighbors v∨p∈neighbors w∨p∈neighbors z):
    ({u,v,w,z,p}:Finset V)∈rooted true 4 := by
  apply Astra2.GenericOrderedConnectedFiveGrowth.ordered_five_growth (rooted true) neighbors u v w z p
  · rw [h0]
    exact Finset.mem_singleton_self _
  · intro n S a b h ha hb hn
    exact rooted_insert_neighbor h ha hb hn
  · exact huw
  · exact hvz
  · exact huz
  · exact huv0
  · exact hvw0
  · exact hwz0
  · exact huv
  · exact hvw
  · exact hwz
  · exact hpn
  · exact hpa
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidGenericClosedOnePointExtensionV1 9af0e335941f25ab4d72d9782cd703b55c25f0c8. -/
namespace Astra2.ClosedFullClusterGeneric

variable {V : Type*} [DecidableEq V]

/-- Every selected vertex is present and pairs with any exterior present
vertex satisfy a prescribed relation. No geometric or adjacency assumption
is needed for the one-point extension principle below. -/
def closed (present : V → Prop) (safe : V → V → Prop) (P : Finset V) : Prop :=
  (∀ x∈P,present x) ∧ ∀ x∈P,∀ y,present y → y∉P → safe x y

theorem restrict_present (large small : V → Prop) (safe : V → V → Prop)
    (hmon : ∀ x,small x → large x) {P C : Finset V}
    (hC : closed large safe C) (hPC : P⊆C)
    (hP : ∀ x∈P,small x) (hcomplete : ∀ x∈C,small x → x∈P) :
    closed small safe P := by
  refine ⟨hP,?_⟩
  intro x hx y hy hyn
  exact hC.2 x (hPC hx) y (hmon y hy) (fun h=>hyn (hcomplete y h hy))

/-- If a closed ambient cluster is exactly one vertex larger than an
entirely surviving selected subset, in a smaller region either all
of the original cluster survives and is closed, or the selected
subset itself is closed. In particular this holds for all six-center
closed rings relative to any five surviving original full centers. -/
theorem one_point_extension_restrict (large small : V → Prop) (safe : V → V → Prop)
    (hmon : ∀ x,small x → large x) {P C : Finset V}
    (hC : closed large safe C) (hPC:P⊆C) (hP:∀ x∈P,small x)
    (hcard:C.card=P.card+1) :
    closed small safe P ∨ closed small safe C := by
  classical
  by_cases hfull : ∀ x∈C,small x
  · exact Or.inr (restrict_present large small safe hmon hC (fun _ hx=>hx)
      hfull (fun _ hx _=>hx))
  · push_neg at hfull
    obtain ⟨x,hx,hxno⟩ := hfull
    have hxn : x∉P := fun h=>hxno (hP x h)
    have hTsub : insert x P⊆C := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact hx
      · exact hPC hy
    have hTcard : (insert x P).card=C.card := by
      rw [Finset.card_insert_of_notMem hxn,hcard]
    have hEq : insert x P=C :=
      Finset.eq_of_subset_of_card_le hTsub hTcard.ge
    refine Or.inl (restrict_present large small safe hmon hC hPC hP ?_)
    intro y hy hyfull
    rw [←hEq] at hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact (hxno hyfull).elim
    · exact hy

end Astra2.ClosedFullClusterGeneric

/- Exact original private source BenzenoidOriginalClosedSixRingHeredityNarrowV2 4f1e2de6b4c938b732eb0a9769ff97e1a54f4273. -/
namespace Astra2.ClosedSixRingHeredityNarrow
open Astra2.BenzenoidPhysicalModelNarrow
abbrev V := ℤ×ℤ×Bool
def lace (u v:V):Prop := u≠v ∧ (cellsOf u∩cellsOf v).card=2
def closedSet (H:Finset (ℤ×ℤ))(C:Finset V):Prop :=
  (∀ a∈C,cellsOf a⊆H)∧∀ a∈C,∀ z:V,cellsOf z⊆H→z∉C→(cellsOf a∩cellsOf z).card ≤ 1
def literalRing (a b:ℤ):Finset V :=
  {(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
def fiveOrRingCondition (H:Finset (ℤ×ℤ)):Prop :=
  ∀ u v w z p:V,cellsOf u⊆H→cellsOf v⊆H→cellsOf w⊆H→cellsOf z⊆H→cellsOf p⊆H→
    u≠w→v≠z→u≠z→lace u v→lace v w→lace w z→p∉({u,v,w,z}:Finset V)→
    (lace u p∨lace v p∨lace w p∨lace z p)→
    closedSet H ({u,v,w,z,p}:Finset V)∨∃ a b:ℤ,closedSet H (literalRing a b)∧
      ({u,v,w,z,p}:Finset V)⊆literalRing a b
def fiveClosedCondition (H:Finset (ℤ×ℤ)):Prop :=
  ∀ u v w z p:V,cellsOf u⊆H→cellsOf v⊆H→cellsOf w⊆H→cellsOf z⊆H→cellsOf p⊆H→
    u≠w→v≠z→u≠z→lace u v→lace v w→lace w z→p∉({u,v,w,z}:Finset V)→
    (lace u p∨lace v p∨lace w p∨lace z p)→closedSet H ({u,v,w,z,p}:Finset V)
lemma literalRing_card (a b:ℤ):(literalRing a b).card=6 := by
  classical
  unfold literalRing
  repeat' rw [Finset.card_insert_of_notMem]
  all_goals first | decide | simp <;> omega
lemma selected_five_extension_card {u v w z p : V}
    (huw:u≠w) (hvz:v≠z) (huz:u≠z)
    (huv:lace u v) (hvw:lace v w) (hwz:lace w z)
    (hpn:p∉({u,v,w,z}:Finset V)) :
    ({u,v,w,z,p}:Finset V).card=5 := by
  classical
  have hpu:p≠u := fun q=>hpn (by simp [q])
  have hpv:p≠v := fun q=>hpn (by simp [q])
  have hpw:p≠w := fun q=>hpn (by simp [q])
  have hpz:p≠z := fun q=>hpn (by simp [q])
  have U : u∉({v,w,z,p}:Finset V) := by
    simp [huv.1,huw,huz,Ne.symm hpu]
  have notV : v∉({w,z,p}:Finset V) := by
    simp [hvw.1,hvz,Ne.symm hpv]
  have W : w∉({z,p}:Finset V) := by
    simp [hwz.1,Ne.symm hpw]
  have Z : z∉({p}:Finset V) := by
    simp [Ne.symm hpz]
  rw [Finset.card_insert_of_notMem U,Finset.card_insert_of_notMem notV,
    Finset.card_insert_of_notMem W,Finset.card_insert_of_notMem Z]
  simp

lemma closedSet_restrict_present {S H : Finset (ℤ×ℤ)}
    (hsub:S⊆H) {P C : Finset V} (hC:closedSet H C)
    (hPC:P⊆C) (hP:∀ x∈P,cellsOf x⊆S)
    (hcomplete:∀ x∈C,cellsOf x⊆S → x∈P) :
    closedSet S P := by
  exact Astra2.ClosedFullClusterGeneric.restrict_present
    (fun x : V=>cellsOf x⊆H) (fun x : V=>cellsOf x⊆S)
    (fun x y : V=>(cellsOf x∩cellsOf y).card≤1)
    (fun _ hx=>hx.trans hsub) hC hPC hP hcomplete

/-- If a genuine six-center closed ring loses one center while five
selected full centers survive, they form a closed five-center cluster
in the smaller physical region. The proof uses the real ring cardinality,
not any artificial boundary restriction. -/
theorem closedSixRing_five_restrict {S H : Finset (ℤ×ℤ)}
    (hsub:S⊆H) {a b : ℤ} {P : Finset V}
    (hC:closedSet H (literalRing a b))
    (hPC:P⊆literalRing a b) (hP:∀ x∈P,cellsOf x⊆S) (hcard:P.card=5) :
    closedSet S P ∨ closedSet S (literalRing a b) := by
  apply Astra2.ClosedFullClusterGeneric.one_point_extension_restrict
    (fun x : V=>cellsOf x⊆H) (fun x : V=>cellsOf x⊆S)
    (fun x y : V=>(cellsOf x∩cellsOf y).card≤1)
    (fun _ hx=>hx.trans hsub) hC hPC hP
  rw [literalRing_card,hcard]

theorem fiveOrRingCondition_restrict {S H : Finset (ℤ×ℤ)}
    (hsub:S⊆H) (h:fiveOrRingCondition H) :
    fiveOrRingCondition S := by
  intro u v w z p hu hv hw hz hp huw hvz huz huv hvw hwz hpn hpa
  let P : Finset V := {u,v,w,z,p}
  have hP : ∀ x∈P,cellsOf x⊆S := by
    intro x hx
    have h : x=u∨x=v∨x=w∨x=z∨x=p := by simpa [P] using hx
    rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption
  have HC := h u v w z p (hu.trans hsub) (hv.trans hsub) (hw.trans hsub)
    (hz.trans hsub) (hp.trans hsub) huw hvz huz huv hvw hwz hpn hpa
  change closedSet H P ∨ ∃ a b, closedSet H (literalRing a b) ∧
    P⊆literalRing a b at HC
  rcases HC with C | ⟨a,b,C,R⟩
  · exact Or.inl (closedSet_restrict_present hsub C (fun _ hx=>hx) hP
      (fun _ hx _=>hx))
  · rcases closedSixRing_five_restrict hsub C R hP
      (selected_five_extension_card huw hvz huz huv hvw hwz hpn) with A|B
    · exact Or.inl A
    · exact Or.inr ⟨a,b,B,R⟩

theorem fiveOrRingCondition_select {H : Finset (ℤ×ℤ)}
    (h:fiveOrRingCondition H) (hn:¬fiveClosedCondition H) :
    ∃ a b : ℤ,closedSet H (literalRing a b) := by
  by_contra hnR
  apply hn
  intro u v w z p hu hv hw hz hp huw hvz huz huv hvw hwz hpn hpa
  rcases h u v w z p hu hv hw hz hp huw hvz huz huv hvw hwz hpn hpa with C|⟨a,b,C,_⟩
  · exact C
  · exact (hnR ⟨a,b,C⟩).elim

end Astra2.ClosedSixRingHeredityNarrow

/- Exact original private source BenzenoidOneInteriorFillBaseGeometryOnlyNarrowV2 b2a8765d70e4f98aa405c66f5b9262139eda053a. -/
/-! Exact role-private narrow original lattice filling prerequisites, extracted unchanged from the previously kernel-positive source f9e22068. Original credits including the original problem and merged reduction authors retained. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open Astra2.BenzenoidPhysicalModelNarrow
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
abbrev Cell := ℤ × ℤ
abbrev Vertex := ℤ × ℤ × Bool

lemma grid_neighbors (a b c d : ℤ) :
    cellGraph.Adj (a,b) (c,d) ↔
      (c,d)=(a+1,b) ∨ (c,d)=(a-1,b) ∨ (c,d)=(a,b+1) ∨
      (c,d)=(a,b-1) ∨ (c,d)=(a+1,b-1) ∨ (c,d)=(a-1,b+1) := by
  simp [cellGraph, cellAdj, Prod.mk_sub_mk, Prod.mk.injEq] <;> omega

lemma corner_iff (c : Cell) (v : Vertex) : v ∈ corners c ↔ c ∈ cellsOf v := by
  rcases c with ⟨a,b⟩
  rcases v with ⟨x,y,s⟩
  cases s <;> simp [corners,cellsOf,Prod.mk.injEq] <;> omega

lemma vert_iff (H : Finset Cell) (v : Vertex) :
    v ∈ verts H ↔ ∃ c ∈ H, c ∈ cellsOf v := by
  simp [verts,corner_iff]

lemma cells_card (v : Vertex) : (cellsOf v).card=3 := by
  rcases v with ⟨a,b,s⟩
  cases s <;> (unfold cellsOf; rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp <;> omega)

lemma no_triple (H : Finset Cell)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2) (v : Vertex) :
    ¬ cellsOf v ⊆ H := by
  intro hs
  have he : cellsOf v ∩ H = cellsOf v := Finset.inter_eq_left.mpr hs
  have hnon : (cellsOf v).Nonempty := Finset.card_pos.mp (by rw [cells_card]; decide)
  obtain ⟨c,hc⟩ := hnon
  have hv := (vert_iff H v).mpr ⟨c,hs hc,hc⟩
  have h := hcata v hv
  rw [he,cells_card] at h
  omega

def lace (u v : Vertex) : Prop := u≠v ∧ (cellsOf u ∩ cellsOf v).card=2

lemma inter_diag (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b,false) = {(a+1,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma inter_horizontal (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b-1,false) = {(a,b),(a+1,b)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma inter_vertical (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a-1,b,false) = {(a,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma lace_symm {u v : Vertex} (h : lace u v) : lace v u :=
  ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩

lemma lace_up (a b : ℤ) (w : Vertex) :
    lace (a,b,true) w ↔ w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false) := by
  constructor
  · intro h
    obtain ⟨hn,hc⟩ := h
    have hlt : 1<(cellsOf (a,b,true) ∩ cellsOf w).card := by omega
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
    rcases x with ⟨i,j⟩
    rcases y with ⟨k,l⟩
    rcases w with ⟨c,d,s⟩
    cases s <;> simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
  · rintro (rfl|rfl|rfl)
    · refine ⟨by simp,?_⟩
      rw [inter_diag, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_horizontal, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_vertical, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega

lemma lace_down (a b : ℤ) (w : Vertex) :
    lace (a,b,false) w ↔ w=(a,b,true) ∨ w=(a,b+1,true) ∨ w=(a+1,b,true) := by
  constructor
  · intro h
    rcases w with ⟨c,d,s⟩
    cases s
    · obtain ⟨hn,hc⟩ := h
      have hlt : 1<(cellsOf (a,b,false) ∩ cellsOf (c,d,false)).card := by omega
      obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
      rcases x with ⟨i,j⟩
      rcases y with ⟨k,l⟩
      simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
    · have h' := (lace_up c d (a,b,false)).mp (lace_symm h)
      simp only [Prod.mk.injEq, and_true] at h' ⊢
      omega
  · rintro (rfl|rfl|rfl) <;> apply lace_symm
    · exact (lace_up a b _).mpr (Or.inl rfl)
    · exact (lace_up a (b+1) _).mpr (Or.inr (Or.inl (by congr <;> omega)))
    · exact (lace_up (a+1) b _).mpr (Or.inr (Or.inr (by congr <;> omega)))

end FluxHex

namespace FluxHex
lemma connected_constant {V β : Type*} (G : SimpleGraph V) (c : G.Connected)
    (f : V → β) (hf : ∀ u v, G.Adj u v → f u=f v) (u v : V) : f u=f v := by
  obtain ⟨p⟩ := c.preconnected u v
  induction p with
  | nil => rfl
  | cons h p ih => exact (hf _ _ h).trans ih

lemma cell_bounds (H : Finset Cell) :
    ∃ B A : ℤ, (∀ a b, b<B → (a,b)∉H) ∧ (∀ a b, A<a → (a,b)∉H) := by
  induction H using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert c H hc ih =>
    obtain ⟨B,A,hB,hA⟩ := ih
    refine ⟨min B c.2,max A c.1,?_,?_⟩
    · intro a b hb h
      rcases Finset.mem_insert.mp h with e | h
      · have hb' : b < c.2 := lt_of_lt_of_le hb (min_le_right _ _)
        have he : b = c.2 := congrArg Prod.snd e
        exact (lt_irrefl _ ) (he ▸ hb')
      · exact hB a b (lt_of_lt_of_le hb (min_le_left _ _)) h
    · intro a b ha h
      rcases Finset.mem_insert.mp h with e | h
      · have ha' : c.1 < a := lt_of_le_of_lt (le_max_right _ _) ha
        have he : a = c.1 := congrArg Prod.fst e
        exact (lt_irrefl _ ) (he ▸ ha')
      · exact hA a b (lt_of_le_of_lt (le_max_left _ _) ha) h



end FluxHex
end Astra2.BenzenoidOneInterior.Geometry

/- Exact original private source BenzenoidOriginalTripleLatticeAutoIndependentGeometryV1 bd04aea5c80d0a7e6e3109f6205da496f6d1ca34. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

/- Genuine original physical lattice automorphisms, with both exact
cell and physical vertex maps. -/
namespace TripleLattice

def swapCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.2, c.1)
  invFun c := (c.2, c.1)
  left_inv c := by rcases c with ⟨a, b⟩; rfl
  right_inv c := by rcases c with ⟨a, b⟩; rfl

def swapVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.2.1, v.1, v.2.2)
  invFun v := (v.2.1, v.1, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; rfl
  right_inv v := by rcases v with ⟨a, b, s⟩; rfl

def shearCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1 - c.2, c.2)
  invFun c := (1 - c.1 - c.2, c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp <;> omega
  right_inv c := by rcases c with ⟨a, b⟩; simp <;> omega

def shearVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  invFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> omega
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> omega

def flipCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1, 1 - c.2)
  invFun c := (1 - c.1, 1 - c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp
  right_inv c := by rcases c with ⟨a, b⟩; simp

def flipVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (-v.1, -v.2.1, !v.2.2)
  invFun v := (-v.1, -v.2.1, !v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp

lemma cellsOf_swap (u : ℤ × ℤ × Bool) :
    cellsOf (swapVert u) = (cellsOf u).image swapCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, swapVert, swapCell] <;> tauto

lemma cellsOf_shear (u : ℤ × ℤ × Bool) :
    cellsOf (shearVert u) = (cellsOf u).image shearCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, shearVert, shearCell] <;> omega

lemma cellsOf_flip (u : ℤ × ℤ × Bool) :
    cellsOf (flipVert u) = (cellsOf u).image flipCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, flipVert, flipCell] <;> omega

lemma cellAdj_swap (c d : ℤ × ℤ) : cellAdj (swapCell c) (swapCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, swapCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_shear (c d : ℤ × ℤ) : cellAdj (shearCell c) (shearCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, shearCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_flip (c d : ℤ × ℤ) : cellAdj (flipCell c) (flipCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, flipCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega





structure Auto where
  cell : Equiv.Perm Cell
  vert : Equiv.Perm Vertex
  cells (v : Vertex) : cellsOf (vert v) = (cellsOf v).image cell
  adjacent (c d : Cell) : cellAdj (cell c) (cell d) ↔ cellAdj c d

def ident : Auto := ⟨Equiv.refl _,Equiv.refl _,by simp,by simp⟩
def swap : Auto := ⟨swapCell,swapVert,cellsOf_swap,cellAdj_swap⟩
def shear : Auto := ⟨shearCell,shearVert,cellsOf_shear,cellAdj_shear⟩
def flip : Auto := ⟨flipCell,flipVert,cellsOf_flip,cellAdj_flip⟩

def Auto.trans (e f : Auto) : Auto where
  cell := e.cell.trans f.cell
  vert := e.vert.trans f.vert
  cells v := by
    change cellsOf (f.vert (e.vert v)) = (cellsOf v).image (f.cell ∘ e.cell)
    rw [f.cells,e.cells,Finset.image_image]
  adjacent c d := by
    change cellAdj (f.cell (e.cell c)) (f.cell (e.cell d)) ↔ cellAdj c d
    rw [f.adjacent,e.adjacent]

lemma Auto.mem_image_iff (e : Auto) (H : Finset Cell) (c : Cell) :
    e.cell c ∈ H.image e.cell ↔ c∈H := by
  simp [Finset.mem_image,e.cell.injective.eq_iff]

lemma Auto.vert_mem_image_iff (e : Auto) (C : Finset Vertex) (v : Vertex) :
    e.vert v ∈ C.image e.vert ↔ v∈C := by
  simp [Finset.mem_image,e.vert.injective.eq_iff]

lemma Auto.full_iff (e : Auto) (H : Finset Cell) (v : Vertex) :
    cellsOf (e.vert v)⊆H.image e.cell ↔ cellsOf v⊆H := by
  rw [e.cells]
  constructor
  · intro h c hc
    exact (e.mem_image_iff H c).mp (h (Finset.mem_image_of_mem _ hc))
  · intro h c hc
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem _ (h hd)

lemma Auto.inter_card (e : Auto) (u v : Vertex) :
    (cellsOf (e.vert u)∩cellsOf (e.vert v)).card=(cellsOf u∩cellsOf v).card := by
  rw [e.cells,e.cells,←Finset.image_inter _ _ e.cell.injective,Finset.card_image_of_injective _ e.cell.injective]

lemma Auto.lace_iff (e : Auto) (u v : Vertex) :
    lace (e.vert u) (e.vert v) ↔ lace u v := by
  simp only [lace,e.vert.injective.ne_iff,e.inter_card]

lemma Auto.edge_iff (e : Auto) (H : Finset Cell) (u v : Vertex) :
    IsEdge (H.image e.cell) (e.vert u) (e.vert v) ↔ IsEdge H u v := by
  unfold IsEdge
  rw [e.inter_card,e.vert.injective.ne_iff,e.cells,e.cells,←Finset.image_inter _ _ e.cell.injective]
  constructor
  · rintro ⟨hne,hcard,c,hc,hH⟩
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact ⟨hne,hcard,d,hd,(e.mem_image_iff H d).mp hH⟩
  · rintro ⟨hne,hcard,c,hc,hH⟩
    exact ⟨hne,hcard,e.cell c,Finset.mem_image_of_mem _ hc,Finset.mem_image_of_mem _ hH⟩

lemma Auto.verts_iff (e : Auto) (H : Finset Cell) (u : Vertex) :
    e.vert u∈verts (H.image e.cell) ↔ u∈verts H := by
  rw [vert_iff,vert_iff,e.cells]
  constructor
  · rintro ⟨c,hc,hu⟩
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact ⟨d,hd,(e.mem_image_iff (cellsOf u) d).mp hu⟩
  · rintro ⟨c,hc,hu⟩
    exact ⟨e.cell c,Finset.mem_image_of_mem _ hc,Finset.mem_image_of_mem _ hu⟩

end TripleLattice
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact original private source BenzenoidOriginalSixCenterReuseActualTripleLatticeClosedTransportV1 e8c5aa3d7253d038c00bda7e4a81364e5e268b1f. -/
namespace Astra2.OriginalSixCenterRooted.AutoPure
open Astra2.BenzenoidPhysicalModelNarrow
open Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open scoped SimpleGraph BigOperators
abbrev Cell := ℤ×ℤ
abbrev Vertex := V
abbrev Auto := Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice.Auto
def transCell (dx dy : ℤ) : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.1 + dx, c.2 + dy)
  invFun c := (c.1 - dx, c.2 - dy)
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

def transVert (dx dy : ℤ) : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.1 + dx, v.2.1 + dy, v.2.2)
  invFun v := (v.1 - dx, v.2.1 - dy, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; simp
  right_inv v := by rcases v with ⟨a, b, s⟩; simp

lemma cellsOf_trans (dx dy : ℤ) (u : ℤ × ℤ × Bool) :
    cellsOf (transVert dx dy u) = (cellsOf u).image (transCell dx dy) := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, transVert, transCell] <;> omega


lemma cellAdj_trans (a b:ℤ)(c d:Cell):cellAdj (transCell a b c) (transCell a b d)↔cellAdj c d := by
  rcases c with ⟨x,y⟩
  rcases d with ⟨z,w⟩
  simp only [cellAdj,transCell,Equiv.coe_fn_mk,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk_sub_mk,Prod.mk.injEq]
  omega
def translation (a b:ℤ):Auto := ⟨transCell a b,transVert a b,cellsOf_trans a b,cellAdj_trans a b⟩

def symAuto (k:Fin 12):Auto :=
  match k.val with
  | 0=>ident
  | 1=>(ident.trans swap)
  | 2=>(ident.trans shear)
  | 3=>(ident.trans flip)
  | 4=>((ident.trans swap).trans shear)
  | 5=>((ident.trans swap).trans flip)
  | 6=>((ident.trans shear).trans swap)
  | 7=>((ident.trans shear).trans flip)
  | 8=>(((ident.trans swap).trans shear).trans swap)
  | 9=>(((ident.trans swap).trans shear).trans flip)
  | 10=>(((ident.trans shear).trans swap).trans flip)
  | 11=>((((ident.trans swap).trans shear).trans swap).trans flip)
  | _=>ident
lemma symAuto_vert (k:Fin 12)(v:Vertex): (symAuto k).vert v=symV k v := by
  fin_cases k <;> rfl
lemma translation_vert (a b:ℤ)(v:Vertex): (translation a b).vert v=shiftV a b v := rfl

def closedSet (H:Finset Cell)(C:Finset Vertex):Prop := (∀ a∈C,cellsOf a⊆H)∧∀ a∈C,∀ z:Vertex,cellsOf z⊆H→z∉C→(cellsOf a∩cellsOf z).card ≤ 1
theorem closedSet_image (e : Auto) (H : Finset Cell) (C : Finset Vertex)
    (hC : closedSet H C) :
    closedSet (H.image e.cell) (C.image e.vert) := by
  constructor
  · intro v hv
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
    exact (e.full_iff H u).mpr (hC.1 u hu)
  · intro v hv w hw hnot
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨z,rfl⟩:=e.vert.surjective w
    rw [e.inter_card]
    exact hC.2 u hu z ((e.full_iff H z).mp hw) (fun hz=>hnot (Finset.mem_image_of_mem _ hz))



end Astra2.OriginalSixCenterRooted.AutoPure

/- Exact original private source BenzenoidOriginalSixCenterRootedThreeForcedExtraCentersV1FixGrowV1 6f2edc73dad3040e937a9b9724960241f38e671d. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem forced_extra_2 : ((0,1,false):V)∈rep 2 ∧ ((1,1,true):V)∉rep 2 ∧ ((1,1,true):V)∈neighbors (0,1,false) ∧ cellsOf (1,1,true)⊆(rep 2).biUnion cellsOf := by decide +kernel
theorem forced_extra_3 : ((0,0,false):V)∈rep 3 ∧ ((1,0,true):V)∉rep 3 ∧ ((1,0,true):V)∈neighbors (0,0,false) ∧ cellsOf (1,0,true)⊆(rep 3).biUnion cellsOf := by decide +kernel
theorem forced_extra_4 : ((1,0,true):V)∈rep 4 ∧ ((1,0,false):V)∉rep 4 ∧ ((1,0,false):V)∈neighbors (1,0,true) ∧ cellsOf (1,0,false)⊆(rep 4).biUnion cellsOf := by decide +kernel

end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedNeighborTransportV1FixGrowV1 58c12c832164b2f3efc85595221958b730ef67d6. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

/-- Two distinct original full-center vertices sharing at least two
cells are exactly neighbors in the genuine honeycomb geometry. -/
theorem original_adjacent_mem_neighbors {u v:V}
    (h:u≠v ∧ 2 ≤ (cellsOf u∩cellsOf v).card):v∈neighbors u := by
  obtain ⟨x,hx,y,hy,hxy⟩:=Finset.one_lt_card.mp (by omega : 1<(cellsOf u∩cellsOf v).card)
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  rcases u with ⟨a,b,s⟩
  rcases v with ⟨c,d,t⟩
  obtain ⟨hne,_⟩:=h
  cases s <;> cases t <;> simp [cellsOf,neighbors,Prod.mk.injEq] at hx hy hxy hne ⊢ <;> omega

theorem mem_neighbors_lace {u v:V}(h:v∈neighbors u):lace u v := by
  rcases u with ⟨a,b,s⟩
  cases s
  · apply (lace_down a b v).mpr
    simpa [neighbors,or_comm,or_left_comm,or_assoc] using h
  · apply (lace_up a b v).mpr
    simpa [neighbors,sub_eq_add_neg,or_comm,or_left_comm,or_assoc] using h

lemma shiftV_injective (a b:ℤ):Function.Injective (shiftV a b) := by
  rintro ⟨x,y,s⟩ ⟨u,v,t⟩ h
  simpa [shiftV,Prod.mk.injEq] using h
lemma shiftV_add (a b c d:ℤ)(v:V):shiftV c d (shiftV a b v)=shiftV (a+c) (b+d) v := by
  rcases v with ⟨x,y,s⟩
  simp [shiftV,add_assoc]
lemma shiftV_back (a b:ℤ)(v:V):shiftV a b (shiftV (-a) (-b) v)=v := by
  rcases v with ⟨x,y,s⟩
  simp [shiftV]
lemma shift_neigh (a b:ℤ){u v:V}(h:v∈neighbors u):shiftV a b v∈neighbors (shiftV a b u) := by
  rcases u with ⟨x,y,s⟩
  rcases v with ⟨z,w,t⟩
  cases s <;> cases t <;> simp [neighbors,shiftV,Prod.mk.injEq] at h ⊢ <;> omega

def linA (k:Fin 12)(a b:ℤ):ℤ := (symV k (a,b,true)).1-(symV k (0,0,true)).1
def linB (k:Fin 12)(a b:ℤ):ℤ := (symV k (a,b,true)).2.1-(symV k (0,0,true)).2.1
lemma sym_shift (k:Fin 12)(a b:ℤ)(v:V):
    symV k (shiftV a b v)=shiftV (linA k a b) (linB k a b) (symV k v) := by
  rcases v with ⟨x,y,s⟩
  fin_cases k <;> cases s <;>
    simp [symV,shiftV,linA,linB,swapV,shearV,flipV,Prod.mk.injEq] <;> omega
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterClosedFeasibleNativeV4 99889f4e446da4e58b7e4c652168a2b8f9003335. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow AutoPure
open Astra2.BenzenoidOneInterior.Geometry.FluxHex (lace)

lemma impossible_closed_of_forced {H:Finset (ℤ×ℤ)}{C:Finset V}{u z:V}
    (h:closedSet H C)(hu:u∈C)(hz:z∉C)(hn:z∈neighbors u)
    (hf:cellsOf z⊆C.biUnion cellsOf):False := by
  have full:cellsOf z⊆H := by
    intro c hc
    obtain ⟨v,hv,hcv⟩:=Finset.mem_biUnion.mp (hf hc)
    exact h.1 v hv hcv
  have K:=h.2 u hu z full hz
  have L:(cellsOf u∩cellsOf z).card=2:=(mem_neighbors_lace hn).2
  omega

theorem closed_native_feasible (H:Finset (ℤ×ℤ))(i:Fin 12)(h:closedSet H (rep i)):
    i∈([0,1,5,6,7,8,9,10,11]:List (Fin 12)) := by
  fin_cases i
  all_goals first
    | decide
    | exact (impossible_closed_of_forced h forced_extra_2.1 forced_extra_2.2.1 forced_extra_2.2.2.1 forced_extra_2.2.2.2).elim
    | exact (impossible_closed_of_forced h forced_extra_3.1 forced_extra_3.2.1 forced_extra_3.2.2.1 forced_extra_3.2.2.2).elim
    | exact (impossible_closed_of_forced h forced_extra_4.1 forced_extra_4.2.1 forced_extra_4.2.2.1 forced_extra_4.2.2.2).elim
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalFiveCenterNativeAutoNormalizeV5 a8dd394d8edaf5d6c107f8f5f1f537eb1a801f9c. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow AutoPure
open Astra2.ClosedSixRingHeredityNarrow (lace)
open Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice (flip)

/-- Normalize the actual marked center without any bounded-coordinate restriction. -/
def fiveCenterRootAuto (u:V):AutoPure.Auto :=
  if u.2.2 then translation (-u.1) (-u.2.1)
  else (translation (-u.1) (-u.2.1)).trans flip
lemma fiveCenterRootAuto_center (u:V):(fiveCenterRootAuto u).vert u=(0,0,true) := by
  rcases u with ⟨a,b,s⟩
  cases s <;> simp [fiveCenterRootAuto,translation,transVert,
    Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice.Auto.trans,
    Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice.flip,
    Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice.flipVert]

/-- Every genuine closed ordered five-center original cluster is carried
to the exact native PathA, PathB or ForkA representative by a physical
lattice automorphism. The fourth rooted class is excluded by an actual
forced exterior occupied center, not by a coordinate assumption. -/
theorem five_native_auto_normalize (H:Finset (ℤ×ℤ))(u v w z p:V)
    (huw:u≠w)(hvz:v≠z)(huz:u≠z)(huv:lace u v)(hvw:lace v w)(hwz:lace w z)
    (hpn:p∉({u,v,w,z}:Finset V))(hpa:lace u p∨lace v p∨lace w p∨lace z p)
    (hC:closedSet H ({u,v,w,z,p}:Finset V)):
    ∃ (e:AutoPure.Auto)(i:Fin 4),i≠3 ∧
      ({u,v,w,z,p}:Finset V).image e.vert=fiveNativeRep i ∧
      closedSet (H.image e.cell) (fiveNativeRep i) := by
  classical
  let e0:=fiveCenterRootAuto u
  let S:Finset V:={u,v,w,z,p}
  let S0:Finset V:={e0.vert u,e0.vert v,e0.vert w,e0.vert z,e0.vert p}
  have ES:S.image e0.vert=S0 := by simp [S,S0]
  have LN (a b:V)(h:lace a b):lace (e0.vert a) (e0.vert b) := by
    exact ⟨e0.vert.injective.ne h.1,(e0.inter_card a b).trans h.2⟩
  have P:e0.vert p∉({e0.vert u,e0.vert v,e0.vert w,e0.vert z}:Finset V) := by
    simpa [e0.vert.injective.eq_iff] using hpn
  have A:lace (e0.vert u) (e0.vert p)∨lace (e0.vert v) (e0.vert p)∨
      lace (e0.vert w) (e0.vert p)∨lace (e0.vert z) (e0.vert p) := by
    rcases hpa with h|h|h|h
    · exact Or.inl (LN _ _ h)
    · exact Or.inr (Or.inl (LN _ _ h))
    · exact Or.inr (Or.inr (Or.inl (LN _ _ h)))
    · exact Or.inr (Or.inr (Or.inr (LN _ _ h)))
  have N (a b:V)(h:lace a b):b∈neighbors a := original_adjacent_mem_neighbors ⟨h.1,h.2.ge⟩
  have R:S0∈rooted true 4 := rooted_five_path_mem_neighbors _ _ _ _ _ (fiveCenterRootAuto_center u)
    (e0.vert.injective.ne huw) (e0.vert.injective.ne hvz) (e0.vert.injective.ne huz)
    (e0.vert.injective.ne huv.1) (e0.vert.injective.ne hvw.1) (e0.vert.injective.ne hwz.1)
    (N _ _ (LN _ _ huv)) (N _ _ (LN _ _ hvw)) (N _ _ (LN _ _ hwz)) P
    (by rcases A with h|h|h|h
        · exact Or.inl (N _ _ h)
        · exact Or.inr (Or.inl (N _ _ h))
        · exact Or.inr (Or.inr (Or.inl (N _ _ h)))
        · exact Or.inr (Or.inr (Or.inr (N _ _ h))))
  obtain ⟨q,hq,hV⟩:=root5True_native_classified _ R
  let e1:=symAuto q.symmetry
  let e2:=translation (-q.dx) (-q.dy)
  have Q:S0.image e1.vert=(fiveNativeRep q.shape).image (shiftV q.dx q.dy) := by
    have T:(e1.vert:V→V)=symV q.symmetry := funext (symAuto_vert q.symmetry)
    rw [T,←hq]
    exact hV
  have Q2:((fiveNativeRep q.shape).image (shiftV q.dx q.dy)).image e2.vert=fiveNativeRep q.shape := by
    rw [Finset.image_image]
    have K:(e2.vert:V→V)∘shiftV q.dx q.dy=id := by
      funext a
      change shiftV (-q.dx) (-q.dy) (shiftV q.dx q.dy a)=a
      simpa using shiftV_back (-q.dx) (-q.dy) a
    rw [K,Finset.image_id]
  let e:AutoPure.Auto:=(e0.trans e1).trans e2
  have E:S.image e.vert=fiveNativeRep q.shape := by
    change S.image ((e2.vert:V→V)∘e1.vert∘e0.vert)=_
    rw [←Finset.image_image,←Finset.image_image,ES,Q,Q2]
  have C:=closedSet_image e H S hC
  rw [E] at C
  have I:q.shape≠3 := by
    intro I
    rw [I] at C
    exact impossible_closed_of_forced (u:=(1,-1,true)) (z:=(0,-1,false)) C
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨e,q.shape,I,E,C⟩
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalClosedFiveLocalScopeIndependentV1 f15481a3b4adf9bd79141692fcde8d5f739808e4. -/
namespace Astra2.ClosedSixRingHeredityNarrow
open Astra2.BenzenoidPhysicalModelNarrow
def fourClosedCondition (H:Finset (ℤ×ℤ)):Prop :=
  ∀ u v w z:V,cellsOf u⊆H→ cellsOf v⊆H→ cellsOf w⊆H→ cellsOf z⊆H→
    u≠w→ v≠z→ u≠z→ lace u v→ lace v w→ lace w z→
    closedSet H ({u,v,w,z}:Finset V)

theorem fiveClosedCondition_restrict {S H:Finset (ℤ×ℤ)} (hsub:S⊆H)
    (h:fiveClosedCondition H):fiveClosedCondition S := by
  intro u v w z p hu hv hw hz hp huw hvz huz huv hvw hwz hpn hpa
  have HC:=h u v w z p (hu.trans hsub) (hv.trans hsub) (hw.trans hsub)
    (hz.trans hsub) (hp.trans hsub) huw hvz huz huv hvw hwz hpn hpa
  refine ⟨?_,?_⟩
  · intro j hj
    have HJ:j=u∨j=v∨j=w∨j=z∨j=p:=by simpa using hj
    rcases HJ with rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro j hj k hk hkn
    exact HC.2 j hj k (hk.trans hsub) hkn

/-- Under the actual old closed-five condition, failure of the old
closed-four condition selects a genuine closed five-center extension. -/
theorem select_closed_five_of_not_four {H:Finset (ℤ×ℤ)}
    (hE:fiveClosedCondition H)(hn:¬fourClosedCondition H):
    ∃ u v w z p:V,cellsOf u⊆H ∧ cellsOf v⊆H ∧ cellsOf w⊆H ∧ cellsOf z⊆H ∧ cellsOf p⊆H ∧
      u≠w ∧ v≠z ∧ u≠z ∧ lace u v ∧ lace v w ∧ lace w z ∧ p∉({u,v,w,z}:Finset V) ∧
      (lace u p∨lace v p∨lace w p∨lace z p) ∧ closedSet H ({u,v,w,z,p}:Finset V) := by
  classical
  by_contra hNo
  apply hn
  intro u v w z hu hv hw hz huw hvz huz huv hvw hwz
  let A:Finset V:={u,v,w,z}
  have fullA:∀ x∈A,cellsOf x⊆H := by
    intro x hx
    have X:x=u∨x=v∨x=w∨x=z:=by simpa [A]using hx
    rcases X with rfl|rfl|rfl|rfl <;> assumption
  by_contra hC
  have ex:∃ x∈A,∃ p:V,cellsOf p⊆H∧p∉A∧1<(cellsOf x∩cellsOf p).card := by
    by_contra hN
    apply hC
    refine ⟨fullA,?_⟩
    intro x hx p hp hpn
    by_contra bad
    exact hN ⟨x,hx,p,hp,hpn,by omega⟩
  obtain ⟨x,hx,p,hp,hpn,hxp⟩:=ex
  have hne:x≠p:=fun e=>hpn (e ▸ hx)
  have L:lace x p:=
    Astra2.OriginalSixCenterRooted.mem_neighbors_lace
      (Astra2.OriginalSixCenterRooted.original_adjacent_mem_neighbors ⟨hne,by omega⟩)
  have hpa:lace u p∨lace v p∨lace w p∨lace z p:=by
    have X:x=u∨x=v∨x=w∨x=z:=by simpa [A]using hx
    rcases X with rfl|rfl|rfl|rfl
    · exact Or.inl L
    · exact Or.inr (Or.inl L)
    · exact Or.inr (Or.inr (Or.inl L))
    · exact Or.inr (Or.inr (Or.inr L))
  exact hNo ⟨u,v,w,z,p,hu,hv,hw,hz,hp,huw,hvz,huz,huv,hvw,hwz,hpn,hpa,
    hE u v w z p hu hv hw hz hp huw hvz huz huv hvw hwz hpn hpa⟩
end Astra2.ClosedSixRingHeredityNarrow

/- Exact original private source BenzenoidOriginalFiveCenterClosureTransportV2 2e24e09f6195a6f2310ac136ca2e808f9a5dfd00. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
open Astra2.ClosedSixRingHeredityNarrow (lace fiveClosedCondition)
open AutoPure

/-- The actual closed-five hypothesis is invariant under the genuine
physical lattice automorphisms, without a bound on the host. -/
theorem five_closed_condition_image (e:AutoPure.Auto)(H:Finset (ℤ×ℤ))
    (h:fiveClosedCondition H):fiveClosedCondition (H.image e.cell) := by
  intro u v w z p hu hv hw hz hp huw hvz huz huv hvw hwz hpn hpa
  let g:V→V:=e.vert.symm
  have E (x:V):e.vert (g x)=x := e.vert.apply_symm_apply x
  have F (x:V)(hx:cellsOf x⊆H.image e.cell):cellsOf (g x)⊆H :=
    (e.full_iff H (g x)).mp (by simpa only [E] using hx)
  have N (a b:V)(hn:a≠b):g a≠g b := e.vert.symm.injective.ne hn
  have L (a b:V)(hl:lace a b):lace (g a) (g b) := by
    refine ⟨N a b hl.1,?_⟩
    rw [←e.inter_card (g a) (g b),E,E]
    exact hl.2
  have P:g p∉({g u,g v,g w,g z}:Finset V) := by
    simpa [g,e.vert.symm.injective.eq_iff] using hpn
  have A:lace (g u) (g p)∨lace (g v) (g p)∨lace (g w) (g p)∨lace (g z) (g p) := by
    rcases hpa with q|q|q|q
    · exact Or.inl (L _ _ q)
    · exact Or.inr (Or.inl (L _ _ q))
    · exact Or.inr (Or.inr (Or.inl (L _ _ q)))
    · exact Or.inr (Or.inr (Or.inr (L _ _ q)))
  have C:=h (g u) (g v) (g w) (g z) (g p) (F _ hu) (F _ hv) (F _ hw) (F _ hz) (F _ hp)
    (N _ _ huw) (N _ _ hvz) (N _ _ huz) (L _ _ huv) (L _ _ hvw) (L _ _ hwz) P A
  have CC:=closedSet_image e H ({g u,g v,g w,g z,g p}:Finset V) C
  have EQ:({g u,g v,g w,g z,g p}:Finset V).image e.vert={u,v,w,z,p} := by
    simp [E]
  exact Eq.mp (congrArg (fun S:Finset V=>closedSet (H.image e.cell) S) EQ) CC
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalLatticeAutoBenzenoidEnergyTransportV1 4276a8113f9d9faf506f6f5f82080d96df7fab99. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

/-- Connectivity of either the occupied region or its entire infinite
complement is preserved by the same genuine cell graph automorphism. -/
theorem Auto.connected (e : Auto) (S T : Set Cell)
    (hST : ∀ c,e.cell c∈T ↔ c∈S) (hS : (cellGraph.induce S).Connected) :
    (cellGraph.induce T).Connected := by
  let E : S≃T :=
    { toFun := fun x=>⟨e.cell x.val,(hST x.val).mpr x.property⟩
      invFun := fun y=>⟨e.cell.symm y.val,(hST _).mp (by simpa using y.property)⟩
      left_inv := fun x=>Subtype.ext (by simp)
      right_inv := fun y=>Subtype.ext (by simp) }
  let g : cellGraph.induce S ≃g cellGraph.induce T :=
    { toEquiv := E
      map_rel_iff' := by
        intro x y
        change cellGraph.Adj (e.cell x.val) (e.cell y.val) ↔ cellGraph.Adj x.val y.val
        simp only [cellGraph,SimpleGraph.fromRel_adj,e.cell.injective.ne_iff,e.adjacent] }
  exact hS.map g.toHom g.surjective

theorem Auto.benzenoid (e : Auto) {H : Finset Cell} (hB : IsBenzenoid H) :
    IsBenzenoid (H.image e.cell) := by
  refine ⟨hB.1.image _,?_,?_⟩
  · exact e.connected _ _ (by intro c; exact e.mem_image_iff H c) hB.2.1
  · exact e.connected _ _ (by intro c; simp only [Set.mem_compl_iff,Finset.mem_coe,e.mem_image_iff]) hB.2.2

/-- Exact hamiltonian reindexing under a genuine automorphism of the
original cell and vertex geometry. This equality is valid without a
spectral or phase approximation. -/
def Auto.phase (e : Auto) (θ : Vertex → Vertex→ℝ) : Vertex → Vertex→ℝ :=
  fun u v=>θ (e.vert.symm u) (e.vert.symm v)

noncomputable def Auto.vertexEquiv (e : Auto) (H : Finset Cell) : (verts H)≃(verts (H.image e.cell)) where
  toFun u:=⟨e.vert u.val,(e.verts_iff H u.val).mpr u.property⟩
  invFun v:=⟨e.vert.symm v.val,(e.verts_iff H _).mp (by simpa using v.property)⟩
  left_inv u:=Subtype.ext (by simp)
  right_inv v:=Subtype.ext (by simp)

theorem Auto.hamiltonian_reindex (e:Auto)(H:Finset Cell)(θ:Vertex→Vertex→ℝ):
    Matrix.reindex (e.vertexEquiv H) (e.vertexEquiv H) (hamiltonian H θ)=
      hamiltonian (H.image e.cell) (e.phase θ) := by
  classical
  ext u v
  obtain ⟨x,rfl⟩:=(e.vertexEquiv H).surjective u
  obtain ⟨y,rfl⟩:=(e.vertexEquiv H).surjective v
  have E (z:verts H) : (e.vertexEquiv H z).val=e.vert z.val := rfl
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,hamiltonian,E,e.edge_iff,Auto.phase]

theorem Auto.traceAbs_eq (e:Auto)(H:Finset Cell)(θ:Vertex→Vertex→ℝ):
    traceAbs (hamiltonian (H.image e.cell) (e.phase θ))=traceAbs (hamiltonian H θ) := by
  rw [←e.hamiltonian_reindex H θ]
  unfold traceAbs
  rw [Matrix.charpoly_reindex]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice

/- Exact original private source BenzenoidOriginalClosedSixRingPhysicalWeightedSplitInterfaceV2 5d300b4b171eb3c746fc6725ea6acc37d9f6a209. -/
namespace Astra2.ClosedSixRingPhysicalWeightedSplit
open Astra2.BenzenoidPhysicalModelNarrow Matrix
open scoped Matrix BigOperators
def H1 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0 ≤ W u v)→(∀ u v,W u v ≤ W' u v)→∀(r r':V→ℝ),(∀ u,1 ≤ r u)→(∀ u,r u ≤ r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖ ≤ ‖(M 0 W' r' t).det‖
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let K (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→z∉A→(cellsOf u∩cellsOf z).card ≤ 1
  let E (H:Finset C):Prop:=∀ u v w z p,f H u→f H v→f H w→f H z→f H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→K H ({u,v,w,z,p}:Finset V)
  ∀ H:Finset C,IsBenzenoid H→E H→G H

def H2 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0 ≤ W u v)→(∀ u v,W u v ≤ W' u v)→∀(r r':V→ℝ),(∀ u,1 ≤ r u)→(∀ u,r u ≤ r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖ ≤ ‖(M 0 W' r' t).det‖
  let M (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 6⊕Fin 6) (Fin 6⊕Fin 6) ℂ:=
    let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;
    Matrix.fromBlocks !![C,x,0,0,0,y 0 (-1);x,C,x,0,0,0;0,x,C,x,0,0;0,0,x,C,x,0;0,0,0,x,C,x;y 0 1,0,0,0,x,C] (x•1) (x•1)
    !![C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16]
  (∀ (v:Fin 19→ℝ) (φ:Fin 7→ℝ),(∀ i,0 ≤ v i)→(∀ p∈([(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(10,12),(11,12),(13,15),(14,15),(16,18),(17,18)]:List (Fin 19×Fin 19)),(v p.2)^2 ≤ v p.1)→(∀ i,i≠0→v i ≤ 1)→(M v φ).det.re ≤ (M v 0).det.re)→
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  ∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,((∀ u∈R a b,cellsOf u⊆H)∧∀ u∈R a b,∀ z:V,cellsOf z⊆H→z∉R a b→(cellsOf u∩cellsOf z).card ≤ 1)→(∀ K:Finset (ℤ×ℤ),K⊆H→K.card<H.card→IsBenzenoid K→G K)→G H
end Astra2.ClosedSixRingPhysicalWeightedSplit

/- Exact original private source BenzenoidOriginalClosedSixRingWeightedLiteralDataV2 867512e48b8ea319f65a08ade7da7b76b2cf0df5. -/
namespace Astra2.ClosedSixRingPhysicalWeightedSplit
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix BigOperators
open Matrix

abbrev V := ℤ×ℤ×Bool
abbrev C := ℤ×ℤ

def terminal (a b : ℤ) (s : Bool) : Fin 3→V :=
  ![if s then (a-1,b,false) else (a,b+1,true),
    if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)]
def unload (W : V→V→ℝ) (r : V→ℝ) (u : V) : Prop :=
  r u=1 ∧ ∀ v,W u v=1 ∧ W v u=1
def isProtected (H : Finset C) (W : V→V→ℝ) (r : V→ℝ) : Prop :=
  ∀ a b s,cellsOf (a,b,s)⊆H → unload W r (a,b,s) ∧ ∀ k,unload W r (terminal a b s k)
noncomputable def loaded (H : Finset C) (θ : V→V→ℝ) (W : V→V→ℝ) (r : V→ℝ) (t : ℝ) :
    Matrix (verts H) (verts H) ℂ :=
  let d : Matrix (verts H) (verts H) ℂ := Matrix.diagonal (fun i => ((r i.val)^2:ℝ))
  let A : Matrix (verts H) (verts H) ℂ := fun i j => (W i.val j.val:ℂ)*hamiltonian H θ i j
  d + (Complex.I*(t:ℂ)) • A
def good (H : Finset C) : Prop :=
  ∀ (θ : V→V→ℝ),(∀ u v,θ v u= -θ u v)→
  ∀ (W W' : V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→
    (∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→
  ∀ (r r' : V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→
    isProtected H W r→isProtected H W' r'→∀ t:ℝ,0<t→
    ‖(loaded H θ W r t).det‖≤‖(loaded H (fun _ _=>0) W' r' t).det‖
end Astra2.ClosedSixRingPhysicalWeightedSplit

/- Exact original private source BenzenoidOriginalLatticeAutoWeightedLiteralGoodTransportV2 48234df312ca39d1696dab3bcd06b8e25a4d87f6. -/
namespace Astra2.ClosedSixRingPhysicalWeightedSplit
open Astra2.BenzenoidPhysicalModelNarrow
open Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open Astra2.BenzenoidOneInterior.Geometry.FluxHex (lace lace_up lace_down)
open Astra2.OriginalSixCenterRooted (neighbors original_adjacent_mem_neighbors mem_neighbors_lace)
open Matrix
open scoped Matrix BigOperators

lemma literal_terminal_lace (a b:ℤ)(s:Bool)(i:Fin 3) : lace (a,b,s) (terminal a b s i) := by
  apply mem_neighbors_lace
  cases s <;> fin_cases i <;> simp [terminal,neighbors,sub_eq_add_neg]
lemma literal_terminal_index_of_lace (a b:ℤ)(s:Bool)(v:V)(h:lace (a,b,s) v) :
    ∃ i:Fin 3,terminal a b s i=v := by
  cases s
  · rcases (lace_down a b v).mp h with rfl|rfl|rfl
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · rcases (lace_up a b v).mp h with rfl|rfl|rfl
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩

lemma literal_protected_iff_lace (H:Finset C)(W:V→V→ℝ)(r:V→ℝ):
    isProtected H W r ↔ ∀ u:V,cellsOf u⊆H→unload W r u ∧ ∀ v:V,lace u v→unload W r v := by
  constructor
  · intro h u hu
    rcases u with ⟨a,b,s⟩
    obtain ⟨h0,h1⟩:=h a b s hu
    refine ⟨h0,?_⟩
    intro v hv
    obtain ⟨i,rfl⟩:=literal_terminal_index_of_lace a b s v hv
    exact h1 i
  · intro h a b s hu
    obtain ⟨h0,h1⟩:=h (a,b,s) hu
    exact ⟨h0,fun i=>h1 _ (literal_terminal_lace a b s i)⟩

def literalAutoDiag (e:Auto)(r:V→ℝ):V→ℝ:=fun u=>r (e.vert.symm u)
lemma literal_auto_unload (e:Auto)(W:V→V→ℝ)(r:V→ℝ)(u:V)(h:unload W r u):
    unload (e.phase W) (literalAutoDiag e r) (e.vert u) := by
  exact ⟨by simpa [literalAutoDiag] using h.1,fun v=>by simpa [Auto.phase] using h.2 (e.vert.symm v)⟩

theorem literal_auto_protected (e:Auto)(H:Finset C)(W:V→V→ℝ)(r:V→ℝ)
    (h:isProtected H W r):isProtected (H.image e.cell) (e.phase W) (literalAutoDiag e r) := by
  apply (literal_protected_iff_lace _ _ _).mpr
  intro v hv
  obtain ⟨u,rfl⟩:=e.vert.surjective v
  obtain ⟨h0,h1⟩:=(literal_protected_iff_lace H W r).mp h u ((e.full_iff H u).mp hv)
  refine ⟨literal_auto_unload e W r u h0,?_⟩
  intro z hz
  obtain ⟨w,rfl⟩:=e.vert.surjective z
  exact literal_auto_unload e W r w (h1 w ((e.lace_iff u w).mp hz))

theorem literal_auto_loaded_reindex (e:Auto)(H:Finset C)(θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):
    Matrix.reindex (e.vertexEquiv H) (e.vertexEquiv H) (loaded H θ W r t)=
      loaded (H.image e.cell) (e.phase θ) (e.phase W) (literalAutoDiag e r) t := by
  classical
  ext u v
  obtain ⟨x,rfl⟩:=(e.vertexEquiv H).surjective u
  obtain ⟨y,rfl⟩:=(e.vertexEquiv H).surjective v
  have E (z:verts H) : (e.vertexEquiv H z).val=e.vert z.val := rfl
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,loaded,
    Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply,(e.vertexEquiv H).injective.eq_iff,
    hamiltonian,E,e.edge_iff,Auto.phase,literalAutoDiag]
  congr 1
  change (Complex.I*(t:ℂ))*((W x.val y.val:ℂ)*
    (if IsEdge H x.val y.val then Complex.exp (Complex.I*(θ x.val y.val:ℂ)) else 0)) =
    (Complex.I*(t:ℂ))*((W (e.vert.symm (e.vertexEquiv H x).val) (e.vert.symm (e.vertexEquiv H y).val):ℂ)*
    (if IsEdge (H.image e.cell) (e.vertexEquiv H x).val (e.vertexEquiv H y).val
      then Complex.exp (Complex.I*(θ (e.vert.symm (e.vertexEquiv H x).val) (e.vert.symm (e.vertexEquiv H y).val):ℂ)) else 0))
  simp only [E,Equiv.symm_apply_apply,e.edge_iff]

theorem literal_auto_loaded_det (e:Auto)(H:Finset C)(θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):
    (loaded (H.image e.cell) (e.phase θ) (e.phase W) (literalAutoDiag e r) t).det=
      (loaded H θ W r t).det := by
  rw [←literal_auto_loaded_reindex e H θ W r t,Matrix.det_reindex_self]

theorem literal_good_back (e:Auto)(H:Finset C)(h:good (H.image e.cell)):good H := by
  intro θ hθ W W' hW hW' hn hwle r r' hr hrle hp hp' t ht
  have K:=h (e.phase θ) (fun u v=>hθ _ _) (e.phase W) (e.phase W')
    (fun u v=>hW _ _) (fun u v=>hW' _ _) (fun u v=>hn _ _) (fun u v=>hwle _ _)
    (literalAutoDiag e r) (literalAutoDiag e r') (fun u=>hr _) (fun u=>hrle _)
    (literal_auto_protected e H W r hp) (literal_auto_protected e H W' r' hp') t ht
  rw [show (fun _ _ : V=> (0:ℝ))=e.phase (fun _ _=>0) from rfl,
    literal_auto_loaded_det,literal_auto_loaded_det] at K
  exact K
end Astra2.ClosedSixRingPhysicalWeightedSplit

/- Exact original private source BenzenoidOriginalWeightedFiveGeometryWitnessLiteralV1 54ecc286e9b1f7a18658397b9dabd03ba491dded. -/
namespace Astra2.ClosedSixRingPhysicalWeightedFiveGeometrySplit
open Astra2.BenzenoidPhysicalModelNarrow
/-- Genuine original lattice normalization and weighted determinant
transport, not any assumption about the canonical three local joins. -/
theorem actual_closed_five_geometry_witness : H2 := by
  intro H hb hE h4
  have hc:Astra2.ClosedSixRingHeredityNarrow.fiveClosedCondition H:=hE
  have h4':¬Astra2.ClosedSixRingHeredityNarrow.fourClosedCondition H:=h4
  obtain ⟨u,v,w,z,p,hu,hv,hw,hz,hp,huw,hvz,huz,huv,hvw,hwz,hpn,hpa,hC⟩:=
    Astra2.ClosedSixRingHeredityNarrow.select_closed_five_of_not_four hc h4'
  obtain ⟨k,i,hi,_,hC'⟩:=Astra2.OriginalSixCenterRooted.five_native_auto_normalize H u v w z p
    huw hvz huz huv hvw hwz hpn hpa hC
  let K:=H.image k.cell
  refine ⟨K,i,k.benzenoid hb,Astra2.OriginalSixCenterRooted.five_closed_condition_image k H hc,
    Finset.card_image_of_injective H k.cell.injective,hi,?_,?_⟩
  · fin_cases i <;> first | exact hC' | (simp at hi)
  · exact Astra2.ClosedSixRingPhysicalWeightedSplit.literal_good_back k H
end Astra2.ClosedSixRingPhysicalWeightedFiveGeometrySplit

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  exact Astra2.ClosedSixRingPhysicalWeightedFiveGeometrySplit.actual_closed_five_geometry_witness
