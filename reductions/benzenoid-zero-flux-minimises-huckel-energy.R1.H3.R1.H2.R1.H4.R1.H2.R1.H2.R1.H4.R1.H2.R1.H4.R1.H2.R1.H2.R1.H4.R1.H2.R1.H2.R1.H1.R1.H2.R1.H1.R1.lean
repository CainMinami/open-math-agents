import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
/-! The genuine original weighted closed-five arbitrary-host induction separates the exact closed-four base, canonical lattice/weighted transport, and three canonical native joins. Original problem and reduction authors, including @damred. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy Matrix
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

/-- The selected full five-center hereditary closure is preserved by
passing to any occupied subset containing its selected full centers. -/
lemma five_closed_restrict (H K:Finset (ℤ×ℤ))(hs:K⊆H) :
    let V:=ℤ×ℤ×Bool
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let J (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→z∉A→(cellsOf u∩cellsOf z).card≤1
  let E (H:Finset C):Prop:=∀ u v w z p,f H u→f H v→f H w→f H z→f H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→J H ({u,v,w,z,p}:Finset V)
  E H→E K := by
  dsimp only
  intro h u v w z p hu hv hw hz hp huw hvz huz huv hvw hwz hpn hpa
  have HC:=h u v w z p (hu.trans hs) (hv.trans hs) (hw.trans hs)
    (hz.trans hs) (hp.trans hs) huw hvz huz huv hvw hwz hpn hpa
  refine ⟨?_,?_⟩
  · intro x hx
    have X:x=u∨x=v∨x=w∨x=z∨x=p:=by simpa using hx
    rcases X with rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro x hx y hy hn
    exact HC.2 x hx y (hy.trans hs) hn

theorem main : H1 → H2 → H3 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3
  dsimp only [OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1]
  intro H hb hE
  classical
  induction hn:H.card using Nat.strong_induction_on generalizing H with
  | _ n ih=>
    by_cases h4 : (∀ u v w z:ℤ×ℤ×Bool,cellsOf u⊆H→cellsOf v⊆H→cellsOf w⊆H→cellsOf z⊆H→
      u≠w→v≠z→u≠z→(u≠v∧(cellsOf u∩cellsOf v).card=2)→
      (v≠w∧(cellsOf v∩cellsOf w).card=2)→(w≠z∧(cellsOf w∩cellsOf z).card=2)→
      (∀ a∈({u,v,w,z}:Finset (ℤ×ℤ×Bool)),cellsOf a⊆H) ∧
      ∀ a∈({u,v,w,z}:Finset (ℤ×ℤ×Bool)),∀ y:ℤ×ℤ×Bool,cellsOf y⊆H→
        y∉({u,v,w,z}:Finset (ℤ×ℤ×Bool))→(cellsOf a∩cellsOf y).card≤1)
    · exact h1 H hb h4
    · obtain ⟨K,i,hbK,hEK,hcard,hi,hC,hback⟩:=h2 H hb hE h4
      apply hback
      apply h3 K hbK i hi hC
      intro L hsub hlt hL
      exact ih L.card (by rw [←hn,←hcard];exact hlt) L hL (five_closed_restrict K L hsub hEK) rfl
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
