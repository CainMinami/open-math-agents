import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib
/-! The genuine original unrestricted-size six-closed nonring comparison is reduced to the weighted closed-five-or-ring baseline, exact lattice-weighted normalization, the eight canonical weighted local joins, and the general Hermitian determinant/trace bridge. Original problem and reduction authors including @damred. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
  let J (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→z∉A→(cellsOf u∩cellsOf z).card≤1
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  let P (H:Finset C):Prop:=∀ u v w z p,f H u→f H v→f H w→f H z→f H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→J H ({u,v,w,z,p}:Finset V)∨∃ a b:ℤ,J H (R a b)∧({u,v,w,z,p}:Finset V)⊆R a b
  ∀ H:Finset C,IsBenzenoid H→P H→G H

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
  let E (H:Finset C):Prop:=∀ g:Fin 6→V,Function.Injective g→(∀ i,f H (g i))→(∀ j:Fin 6,0<j.val→∃ i:Fin 6,i.val<j.val∧g i≠g j∧2≤(cellsOf (g i)∩cellsOf (g j)).card)→J H (Finset.univ.image g)
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  let P (H:Finset C):Prop:=∀ u v w z p,f H u→f H v→f H w→f H z→f H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→J H ({u,v,w,z,p}:Finset V)∨∃ a b:ℤ,J H (R a b)∧({u,v,w,z,p}:Finset V)⊆R a b
  let S (i:Fin 8):Finset V:=((![[0,1,2,3,4,5],[0,1,2,3,5,7],[0,1,2,3,8,9],[0,2,3,4,5,7],[0,2,3,4,5,9],[0,2,3,5,8,9],[0,2,3,8,9,11],[2,3,5,6,8,9]] i:List ℕ).map (fun n=>(Int.ofNat (n/6),Int.ofNat (n/2%3),n%2==1))).toFinset
  ∀ H:Finset C,IsBenzenoid H→E H→¬P H→∃ (K:Finset C)(i:Fin 8),IsBenzenoid K∧E K∧K.card=H.card∧J K (S i)∧(G K→G H)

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
  let E (H:Finset C):Prop:=∀ g:Fin 6→V,Function.Injective g→(∀ i,f H (g i))→(∀ j:Fin 6,0<j.val→∃ i:Fin 6,i.val<j.val∧g i≠g j∧2≤(cellsOf (g i)∩cellsOf (g j)).card)→J H (Finset.univ.image g)
  let S (i:Fin 8):Finset V:=((![[0,1,2,3,4,5],[0,1,2,3,5,7],[0,1,2,3,8,9],[0,2,3,4,5,7],[0,2,3,4,5,9],[0,2,3,5,8,9],[0,2,3,8,9,11],[2,3,5,6,8,9]] i:List ℕ).map (fun n=>(Int.ofNat (n/6),Int.ofNat (n/2%3),n%2==1))).toFinset
  ∀ K:Finset C,IsBenzenoid K→E K→∀ i:Fin 8,J K (S i)→(∀ L:Finset C,L⊆K→L.card<K.card→IsBenzenoid L→G L)→G K

def H4 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ),
    A.IsHermitian → B.IsHermitian →
    (∀ t:ℝ,0 < t →
      ‖(1+(Complex.I/(t:ℂ))•A).det‖ ≤ ‖(1+(Complex.I/(t:ℂ))•B).det‖) →
    (A.charpoly.roots.map (fun z=>‖z‖)).sum ≤ (B.charpoly.roots.map (fun z=>‖z‖)).sum

lemma six_closed_restrict (H K:Finset (ℤ×ℤ))(hs:K⊆H):
  let V:=ℤ×ℤ×Bool
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let J (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→z∉A→(cellsOf u∩cellsOf z).card≤1
  let E (H:Finset C):Prop:=∀ g:Fin 6→V,Function.Injective g→(∀ i,f H (g i))→(∀ j:Fin 6,0<j.val→∃ i:Fin 6,i.val<j.val∧g i≠g j∧2≤(cellsOf (g i)∩cellsOf (g j)).card)→J H (Finset.univ.image g)
  E H→E K := by
  dsimp only
  intro h g hgi hgf hgc
  have HC:=h g hgi (fun i=>(hgf i).trans hs) hgc
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    exact hgf i
  · intro x hx y hy hn
    exact HC.2 x hx y (hy.trans hs) hn

/-- Actual strong induction on the original occupied-cell cardinality.
The closed-five-or-ring baseline and the local weighted nonring join
are used only on their indicated geometric scopes. -/
lemma weighted_six_induction (h1:H1)(h2:H2)(h3:H3):
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let J (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→z∉A→(cellsOf u∩cellsOf z).card≤1
  let E (H:Finset C):Prop:=∀ g:Fin 6→V,Function.Injective g→(∀ i,f H (g i))→(∀ j:Fin 6,0<j.val→∃ i:Fin 6,i.val<j.val∧g i≠g j∧2≤(cellsOf (g i)∩cellsOf (g j)).card)→J H (Finset.univ.image g)
  ∀ H:Finset C,IsBenzenoid H→E H→G H := by
  dsimp only
  intro H hb hE
  classical
  induction hn:H.card using Nat.strong_induction_on generalizing H with
  | _ n ih=>
    by_cases hP : (let V:=ℤ×ℤ×Bool
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let J (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→z∉A→(cellsOf u∩cellsOf z).card≤1
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  let P (H:Finset C):Prop:=∀ u v w z p,f H u→f H v→f H w→f H z→f H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→J H ({u,v,w,z,p}:Finset V)∨∃ a b:ℤ,J H (R a b)∧({u,v,w,z,p}:Finset V)⊆R a b; P H)
    · exact h1 H hb hP
    · obtain ⟨K,i,hbK,hEK,hcard,hC,hback⟩:=h2 H hb hE hP
      apply hback
      apply h3 K hbK hEK i hC
      intro L hsub hlt hL
      exact ih L.card (by rw [←hn,←hcard];exact hlt) L hL (six_closed_restrict K L hsub hEK) rfl

lemma literal_edge_symm {H:Finset (ℤ×ℤ)}{u v:ℤ×ℤ×Bool}(h:IsEdge H u v):IsEdge H v u := by
  rcases h with ⟨hn,hc,x,hx,hH⟩
  refine ⟨Ne.symm hn,?_,x,?_,hH⟩
  · rw [Finset.inter_comm];exact hc
  · rw [Finset.inter_comm];exact hx
lemma literal_phase_star (θ:(ℤ×ℤ×Bool) → (ℤ×ℤ×Bool) → ℝ)(hθ:∀ u v,θ v u= -θ u v)(u v:ℤ×ℤ×Bool):
    star (Complex.exp (Complex.I*(θ u v:ℂ)))=Complex.exp (Complex.I*(θ v u:ℂ)) := by
  rw [Complex.star_def,←Complex.exp_conj,hθ]
  congr 1
  simp [Complex.conj_I]
/-- Direct actual original Hermitian Hamiltonian, without any unrelated
three-sector Schur decomposition or physical graph certificate import. -/
theorem literal_hamiltonian_hermitian (H:Finset (ℤ×ℤ))(θ:(ℤ×ℤ×Bool) → (ℤ×ℤ×Bool) → ℝ)
    (hθ:∀ u v,θ v u= -θ u v):(hamiltonian H θ).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply,hamiltonian]
  by_cases h:IsEdge H i.val j.val
  · rw [if_pos h,if_pos (literal_edge_symm h),literal_phase_star θ hθ]
  · have hh:¬IsEdge H j.val i.val := fun he=>h (literal_edge_symm he)
    rw [if_neg h,if_neg hh,star_zero]

theorem main : H1 → H2 → H3 → H4 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  dsimp only [OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2]
  intro K hb hE i hi hc θ hθ
  classical
  have hg:=weighted_six_induction h1 h2 h3 K hb hE
  have ha:=literal_hamiltonian_hermitian K θ hθ
  have hb':(hamiltonian K (fun _ _=>0)).IsHermitian:=literal_hamiltonian_hermitian K _ (by simp)
  apply h4 (↥(verts K)) (hamiltonian K θ) (hamiltonian K (fun _ _=>0)) ha hb'
  intro t ht
  let V:=ℤ×ℤ×Bool
  let W:V→V→ℝ:=fun _ _=>1
  let r:V→ℝ:=fun _=>1
  have prot:∀ a b s,cellsOf (a,b,s)⊆K→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;
      U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k):=by simp [W,r]
  have X (ψ:V→V→ℝ):
    (Matrix.diagonal (fun i:verts K=>(((r i.val)^2:ℝ):ℂ))+
      (Complex.I*((t⁻¹:ℝ):ℂ))•(Matrix.of fun i j:verts K=>(W i.val j.val:ℂ)*hamiltonian K ψ i j))=
        1+(Complex.I/(t:ℂ))•hamiltonian K ψ := by
    ext a b
    simp [W,r,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,div_eq_mul_inv]
  rw [←X θ,←X (fun _ _=>0)]
  exact hg θ hθ W W (by simp [W]) (by simp [W]) (by simp [W])
    (by simp) r r (by simp [r]) (by simp) prot prot _ (inv_pos.mpr ht)
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
