import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib.Topology.Covering.Basic
import Mathlib.GroupTheory.Torsion

open Complex FundamentalGroup
open OMA.S_wp_hodge_conjecture Module Finsupp Set
open scoped Classical
open _root_.stdSimplex (continuous_map)
open Abelianization (of)
/-!
For @William7743's ordered slice criterion, separate the geometry of the
sum map from its intersection moments. In H1, the period cover identifies
the maximal torsion-free abelian quotient with the lattice by lifting
differences of values. The linear equations cut a fibre in its Segre
projective embedding. H2 asks for moments for any such smooth section,
independently of the particular fibre and equations, with g fixed by
the torus. It needs no assumption about the section's fundamental group.
-/
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
def H1 : Prop :=
  ∀ n d X, SmoothProj n d X→2≤d→(∃ o:↥X,∃ a:Abelianization (FundamentalGroup ↥X o),¬IsOfFinOrder a)→∃ (g:ℕ) (A:Type) (_ : AddCommGroup A) (_ : TopologicalSpace A) (_ : IsTopologicalAddGroup A) (_ : T2Space A) (_ : CompactSpace A) (_ : ConnectedSpace A) (f:C(↥X,A)) (p:HChartSpace g→+A) (o:↥X),
  IsCoveringMap p∧(∃ e:Abelianization (FundamentalGroup ↥X o)⧸CommGroup.torsion _ ≃* Multiplicative ↥p.ker,∀γ:Path o o,∃L:Path 0 (e (QuotientGroup.mk (of (Path.Homotopic.Quotient.mk γ)))).toAdd.val,∀s,p (L s)=f o-f (γ s))∧
  ∃ t₀:ℕ,∀t≥t₀,let r:=t+2
  let E:=Fin r→HSpace n
  ∀(M:ℕ) (e:Fin (M+1)≃(Fin r→Fin (n+1))),
  ∃ (S:Set E) (h:∀ x∈S,∀ i,x i∈X), (∀ x∈S,∀ σ:Equiv.Perm (Fin r),x ∘ σ∈S)∧
  (∀ i j,∃ x∈S,x i=x j)∧
  (∀ (b:↥S) (o:↥X) (u:∀i,Path (⟨b.val i,h _ b.property i⟩:↥X) o),
    let f:=fun x:FundamentalGroup ↥S b=>fun i=>
      fundamentalGroupMulEquivOfPath (u i)
        (FundamentalGroup.map (⟨fun z:↥S=>⟨z.val i,h _ z.property i⟩,((continuous_apply i).comp continuous_subtype_val).subtype_mk _⟩:C(↥S,↥X)) b x)
    Function.Injective f∧∀ x,x∈range f ↔ IsOfFinOrder (∏i,of (x i)))∧
  let B:=fun x:E=>fun ij:Fin (M+1)×Fin (M+1)=>∏i,x i (e ij.1 i,e ij.2 i)
  SmoothProj M d (B '' S)∧
  (∃b:Fin r→↥X,∃L:(Fin (M+1)→ℂ)→L[ℂ] (Fin (r*d-d-g)→ℂ),let U:=B '' ((fun x:Fin r→↥X=>fun i=>(x i).val) '' {x|∑i,f (x i)=∑i,f (b i)})
  ProjAlg M U∧B '' S={x∈U|∑j,∑k,normSq (L (fun i=>x (i,j)) k)=0})

def H2 : Prop :=
  ∀ n d X,SmoothProj n d X→2≤d→∀ (g:ℕ) (A:Type) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [T2Space A] [CompactSpace A] [ConnectedSpace A] (f:C(↥X,A)) (p:HChartSpace g→+A) (o:↥X),
  IsCoveringMap p→(∃ e:Abelianization (FundamentalGroup ↥X o)⧸CommGroup.torsion _ ≃* Multiplicative ↥p.ker,∀γ:Path o o,∃L:Path 0 (e (QuotientGroup.mk (of (Path.Homotopic.Quotient.mk γ)))).toAdd.val,∀s,p (L s)=f o-f (γ s))→∀k≤d,
  let N:=fun (c:ℕ→ℚ) (t:ℕ)=>∑i∈Finset.range (t+1),(t.choose i:ℚ)*c i
  let a:=2*(d-k)
  let b:=2*k
  let m:=a+b
  let Y:=HSpace n
  let D:=fun j=>Dual ℚ (Chain j Y)
  let Z:=fun j (v:D j)=>∀c,ChainIn X c→v (boundary j c)=0
  let I:=fun j (h:Fin (j+1)→Fin (m+1))=>(⟨_root_.stdSimplex.map h,continuous_map h⟩:C(BarySimplex j,BarySimplex m))
  let P:=fun (E:Type) [TopologicalSpace E] (F G:C(E,Y)) (v:D a) (w:D b)=>
  linearCombination ℚ (fun s:Simplex m E=>
  v (single (F.comp (s.comp (I a fun i=>⟨i.val,by omega⟩))) 1)*w (single (G.comp (s.comp (I b fun i=>⟨a+i.val,by omega⟩))) 1))
  let p:=P _ (.id _) (.id _)
  ∃u:Chain m Y,ChainIn X u∧IsCycle u∧(¬∃c,ChainIn X c∧boundary m c=u)∧
  ∃e:Chain b Y,ChainIn X e∧IsSmoothChain e∧IsCycle e∧
  (∀η,OffDiagonalTest X d k η→period η e=0)∧∃l:D b,Z b l∧l e≠0∧
  ∃C:ℕ→ℚ,∃R:ℕ→D a→ₗ[ℚ]D b→ₗ[ℚ]ℚ,
  C g≠0∧(∀j,g<j→C j=0∧R j=0)∧
  (∀v w,R g v w=p v l u*w e*C g)∧
  (∀j,g=j+1→∀v w,p v l u=0→w e=0→R j v w=0)∧
  ∀t≥g,let r:=t+2
  let E:=Fin r→Y
  let F:=fun i:Fin r=>(⟨fun x=>x i,continuous_apply i⟩:C(E,Y))
  ∀(M:ℕ) (h:Fin (M+1)≃(Fin r→Fin (n+1))) (S:Set E), S⊆{x|∀i,x i∈X}→
  let B:=fun x:E=>fun ij:Fin (M+1)×Fin (M+1)=>∏i,x i (h ij.1 i,h ij.2 i)
  SmoothProj M d (B '' S)→
  (∃b:Fin r→↥X,∃L:(Fin (M+1)→ℂ)→L[ℂ] (Fin (r*d-d-g)→ℂ),let U:=B '' ((fun x:Fin r→↥X=>fun i=>(x i).val) '' {x|∑i,f (x i)=∑i,f (b i)})
  ProjAlg M U∧B '' S={x∈U|∑j,∑k,normSq (L (fun i=>x (i,j)) k)=0})→
  ∃z:Chain m E,ChainIn S z∧IsCycle z∧
  ∀v w,Z a v→Z b w→∀c i,(r:ℚ)*P E (F c) (F i) v w z=
  if c=i then p v w u*N C (t+1) else N (fun j=>R j v w) t

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro geo num n d X hx hd hi k hk
  obtain ⟨g,A,ad,top,tg,t2,c,t,f,p,o,cov,ep,m,h⟩ := geo n d X hx hd hi
  obtain ⟨u,a,b,v,e,i,s,z,q,l,w,y,C,R,cg,hi,lead,tan,all⟩ := num n d X hx hd g A f p o cov ep k hk
  refine ⟨u,a,b,v,e,i,s,z,q,l,w,y,max m g,g,C,R,cg,fun j h => (hi j h).1,
    fun j h => (hi j h).2,lead,tan,?_⟩
  intro r hr
  let I := Fin (r+2) → Fin (n+1)
  have hI : 0 < Fintype.card I := Fintype.card_pos
  let N := Fintype.card I - 1
  let hN := (finCongr (show N+1 = Fintype.card I by omega)).trans (Fintype.equivFin I).symm
  obtain ⟨S,j,sy,co,ker,sm,cut⟩ := h r (by omega) N hN
  exact ⟨S,j,sy,⟨N,hN,sm⟩,co,ker,all r (by omega) N hN S (fun _ => j _) sm cut⟩
end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
