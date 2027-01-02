import OMAReductions.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Whole-tiling checkerboard and two-coordinate character constraints.
The two-dimensional orbit condition generalizes the previous axial root condition. -/
namespace OMA.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_oeis_a363381 Finset

def H1 : Prop :=
  ∀ p:ℕ,p.Prime→2<p→∀ P:Finset Cell,
    ∀(m:Fin p→Motion)(v:Fin p→Cell),
    (∀ i,copy P (m i) (v i)⊆board p)→
    (∀ i j,i≠j→copy P (m i) (v i)∩copy P (m j) (v j)=∅)→
    (∀ z,z∈board p→∃i,z∈copy P (m i) (v i))→((let e:ℤ:=∑z∈P,if (z.1+z.2)%2=0 then 1 else -1;e=1∨e= -1)∧(∀(K:Type)[Field K](x y:K),x≠0→y≠0→(∑i∈range p,x^i)≠0→(∑i∈range p,y^i)≠0→∃s a b:Bool,(∑z∈P,x^((Motion.move ⟨s,a,b⟩ z).1)*y^((Motion.move ⟨s,a,b⟩ z).2))≠0))

def H2 : Prop :=
  ∀ p:ℕ,p.Prime→2<p→∀ P:Finset Cell,IsPattern p P→(∀ (G:Type) [Group G] [Fintype G] [DecidableEq G] (s:G→Motion),s 1=⟨false,false,false⟩→(∀ h g,s (h*g)=⟨(s h).swap.xor (s g).swap,(s h).negx.xor (if (s h).swap then (s g).negy else (s g).negx),(s h).negy.xor (if (s h).swap then (s g).negx else (s g).negy)⟩)→∀ (m:Fin p→G) (v:Fin p→Cell),let T (i:Fin p):=copy P (s (m i)) (v i);(∀ i,T i⊆board p)→(∀ i j,i≠j→T i∩T j=∅)→(∀ z,z∈board p→∃ i,z∈T i)→(p:ℤ)^2∣Matrix.det (fun h j:G=> ((univ.filter (fun i:Fin p=> h*m i=j)).card:ℤ)))→¬((∃ y:ℤ,P=(range p).image (fun x:ℕ=> ((x:ℤ),y)))∨(∃ x:ℤ,P=(range p).image (fun y:ℕ=> (x,(y:ℤ)))))→∀ (m:Fin p→Motion) (v:Fin p→Cell),let T (i:Fin p):=copy P (m i) (v i);(∀ i,T i⊆board p)→(∀ i j,i≠j→T i∩T j=∅)→(∀ z,z∈board p→∃ i,z∈T i)→((let e:ℤ:=∑z∈P,if (z.1+z.2)%2=0 then 1 else -1;e=1∨e= -1)∧(∀(K:Type)[Field K](x y:K),x≠0→y≠0→(∑i∈range p,x^i)≠0→(∑i∈range p,y^i)≠0→∃s a b:Bool,(∑z∈P,x^((Motion.move ⟨s,a,b⟩ z).1)*y^((Motion.move ⟨s,a,b⟩ z).2))≠0))→(∃ i,(m i).swap=true)→(p%4≠3∨∃ i j,((m i).swap.xor (m i).negx).xor (m i).negy≠((m j).swap.xor (m j).negx).xor (m j).negy)→(∀ (c u:Cell) (h:ℕ),p=2*h+1→u≠0→let S:=P.image (fun z=> z-c);let Q:Cell→Cell:=fun z=> (-z.2,z.1);let L:=S.image (fun z=> z+u);let R:=(S.image Q).image (fun z=> z-u);Disjoint L R→(∀ z∈L∪R,-z∈L∪R)→(∀ z∈L,|z.1|≤(h:ℤ)∧|z.2|≤(h:ℤ))→(∀ z∈R,|z.1|≤(h:ℤ)∧|z.2|≤(h:ℤ))→S.image (fun z=> -z)≠S.image Q→((4*|u.1|<(p:ℤ)∧4*|u.2|<(p:ℤ))∧(|u.1|+2*|u.2|≤(h:ℤ)∧|u.2|+2*|u.1|≤(h:ℤ))∧((h:ℤ)<3*max |u.1| |u.2|→p%4=1∧(0:Cell)∈S))∧(3<p→(∃ i j,(m i).swap=false∧(m j).swap=true)→(∃ i j,(m i).negx.xor (m i).negy=false∧(m j).negx.xor (m j).negy=true)→(let f (a b:ZMod p) (z:Cell):=a*(z.1:ZMod p)+b*(z.2:ZMod p);let w (F:Cell→ZMod p) (r:ZMod p):=(S.filter (fun z=> F z=r)).card;(∀a b:ZMod p,∀k:ℕ,k=1∨k=3∨k=5→(∑z∈S,(f a b z)^k)=0)∧(0≤u.2→u.2<u.1→3<(((range p).filter (fun r:ℕ=>w (f 1 0) r≠w (f 1 0) (-(r:ZMod p)))).image (fun r:ℕ=>(r:ZMod p)^2)).card))))→False

theorem main : H1 → H2 → OMA.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hi hr p hp hp2 P Pat r2 nonbar m v T F D C Swap Remain OldGate
  apply hr p hp hp2 P Pat r2 nonbar m v F D C (hi p hp hp2 P m v F D C) Swap Remain
  intro c u h ph nu
  dsimp only
  intro pd hc BF BG ne
  have O:=OldGate c u h ph nu pd hc BF BG ne
  exact ⟨O.1,fun p3 ms mn=>⟨(O.2 p3 ms mn).1,(O.2 p3 ms mn).2.1⟩⟩

end OMA.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
