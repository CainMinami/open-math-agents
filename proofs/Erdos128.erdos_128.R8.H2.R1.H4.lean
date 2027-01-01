import OMAReductions.R_Erdos128_erdos_128_R8_H2_R1
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

-- Credit: @prodypanda, @damred
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R2.H3.R5.lean
/-! Signed matching contacts follow from saturation of the negative eigenspace and the zero diagonal of the positive-semidefinite Schur remainder. -/
namespace OMA.R_Erdos128_erdos_128_R8_H2_R1_H4
section
namespace ErdosSparseInertia
open Finset Matrix QuadraticMap
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem qeval (A:Matrix V V ℝ)(x:V→ℝ):A.toQuadraticForm' x=x ⬝ᵥ A *ᵥ x:=by
 rw[Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,Matrix.toLinearMap₂'_apply']
theorem negative_eigenvalue_count (A:Matrix V V ℝ)(h:A.IsHermitian):
 sigNeg A.toQuadraticForm'={i|h.eigenvalues i<0}.ncard:=by
 let U:Matrix V V ℝ:=h.eigenvectorUnitary
 have starU:star U=U.transpose:=Matrix.conjTranspose_eq_transpose_of_trivial U
 have inv1:Uᵀ*U=1:=by rw[←starU];exact Unitary.coe_star_mul_self h.eigenvectorUnitary
 have inv2:U*Uᵀ=1:=by rw[←starU];exact Unitary.coe_mul_star_self h.eigenvectorUnitary
 let isom:(V→ℝ)≃ₗ[ℝ](V→ℝ):=LinearEquiv.ofLinearMap U.mulVecLin Uᵀ.mulVecLin
   (by rw[←Matrix.mulVecLin_mul,inv2];simp) (by rw[←Matrix.mulVecLin_mul,inv1];simp)
 have diag:Uᵀ*A*U=diagonal h.eigenvalues:=by
   have e:=h.conjStarAlgAut_star_eigenvectorUnitary
   rw[Unitary.conjStarAlgAut_star_apply]at e
   simpa only[←starU,RCLike.ofReal_real_eq_id,Function.id_comp] using e
 let w:=weightedSumSquares ℝ h.eigenvalues
 have ident:w.IsometryEquiv A.toQuadraticForm':=
  {toLinearEquiv:=isom
   map_app':=by
    intro x
    change A.toQuadraticForm' (U*ᵥ x)=w x
    rw[qeval,dotProduct_comm,←dotProduct_transpose_mulVec U x (A*ᵥ (U*ᵥ x)),mulVec_mulVec,mulVec_mulVec,diag]
    unfold w;rw[weightedSumSquares_apply];unfold dotProduct
    apply sum_congr rfl;intro i _
    simp only[Matrix.mulVec_diagonal,smul_eq_mul];ring}
 exact QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨ident.symm⟩
end ErdosSparseInertia
namespace ErdosSparseInertia
open Finset Matrix QuadraticMap
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem countWitness {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)
 (L:(Fin k→ℝ)→ₗ[ℝ](V→ℝ))(hn:∀x:Fin k→ℝ,x≠0→A.toQuadraticForm' (L x)<0):
 k≤{i|h.eigenvalues i<0}.ncard:=by
 rw[←negative_eigenvalue_count]
 have inj:Function.Injective L:=by
   intro x y he
   by_contra ne
   have n:=hn (x-y) (sub_ne_zero.mpr ne)
   rw[map_sub,he,sub_self,map_zero]at n
   exact lt_irrefl _ n
 let B:=LinearEquiv.ofInjective L inj
 have dim:Module.finrank ℝ (LinearMap.range L)=k:=by
   rw[←B.finrank_eq,Module.finrank_pi,Fintype.card_fin]
 have ok:((-A.toQuadraticForm').restrict (LinearMap.range L)).PosDef:=by
  intro x hx;obtain ⟨z,hz⟩:=x.2
  have nz:z≠0:=by
   intro e;rw[e,map_zero]at hz;exact hx (Subtype.ext hz.symm)
  change 0< -A.toQuadraticForm' x.val
  rw[←hz];exact neg_pos.mpr (hn z nz)
 rw[←dim];exact le_sigNeg_of_negDef A.toQuadraticForm' ok
theorem formCongr {k:Type*}[Fintype k][DecidableEq k](A:Matrix V V ℝ)(B:Matrix V k ℝ)(x:k→ℝ):
 A.toQuadraticForm' (B *ᵥ x)=x ⬝ᵥ (Bᵀ*A*B) *ᵥ x:=by
 rw[qeval,dotProduct_comm,←dotProduct_transpose_mulVec B x (A*ᵥ (B*ᵥ x)),mulVec_mulVec,mulVec_mulVec]
theorem countMatrix {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)(B:Matrix V (Fin k) ℝ)
 (hn:∀x:Fin k→ℝ,x≠0→x ⬝ᵥ (Bᵀ*A*B) *ᵥ x<0):k≤{i|h.eigenvalues i<0}.ncard:=by
 apply countWitness A h B.mulVecLin
 intro x hx;simpa only[Matrix.mulVecLin_apply,formCongr] using hn x hx
end ErdosSparseInertia
namespace ErdosSparseInertia
open Finset Matrix
variable {V:Type*}[Fintype V][DecidableEq V]
omit [DecidableEq V] in
theorem symmForm(A:Matrix V V ℝ)(h:A.IsHermitian)(x y:V→ℝ):
 x ⬝ᵥ A *ᵥ y=y ⬝ᵥ A *ᵥ x:=by
 simpa only[←Matrix.conjTranspose_eq_transpose_of_trivial,h.eq] using dotProduct_transpose_mulVec A x y
theorem saturated {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)
 (cap:{i|h.eigenvalues i<0}.ncard≤k)(L:(Fin k→ℝ)→ₗ[ℝ](V→ℝ))
 (neg:∀x:Fin k→ℝ,x≠0→A.toQuadraticForm' (L x)<0)(y:V→ℝ)(orth:∀x,(L x) ⬝ᵥ A *ᵥ y=0):0≤y ⬝ᵥ A *ᵥ y:=by
 let ext {k:ℕ}(L:(Fin k→ℝ)→ₗ[ℝ](V→ℝ))(y:V→ℝ):
 (Fin (k+1)→ℝ)→ₗ[ℝ](V→ℝ) :=
  {toFun u:=u 0 • y+L (fun i=>u i.succ)
   map_add' u v:=by
    change (u 0+v 0) • y+L ((fun i=>u i.succ)+(fun i=>v i.succ))=_
    rw[add_smul,map_add];abel
   map_smul' r u:=by
    change (r*u 0) • y+L (r • (fun i=>u i.succ))=r • (u 0 • y+L (fun i=>u i.succ))
    rw[mul_smul,map_smul,smul_add]}

 by_contra! ny
 suffices lower:k+1≤{i|h.eigenvalues i<0}.ncard by omega
 apply countWitness A h (ext L y)
 intro u nz
 let v:Fin k→ℝ:=fun i=>u i.succ
 change A.toQuadraticForm' (u 0 • y+L v)<0
 rw[qeval,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,dotProduct_smul,
    dotProduct_smul,smul_dotProduct,orth,symmForm A h y (L v),orth]
 simp only[smul_eq_mul,mul_zero,zero_add,add_zero]
 by_cases zv:v=0
 · have nu:u 0≠0:=by
    intro e;apply nz;funext i;refine Fin.cases (by simpa using e) (fun j=>?_) i
    exact congrFun zv j
   rw[zv,map_zero,zero_dotProduct,add_zero]
   nlinarith only[mul_neg_of_pos_of_neg (sq_pos_of_ne_zero nu) ny]
 · have ng:=neg v zv;rw[qeval]at ng
   nlinarith only[ng,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (u 0)) ny.le]
variable {m:Type*}[Fintype m][DecidableEq m]
theorem schurPSD {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)(T:Matrix V m ℝ)
 (K:Matrix m m ℝ)(inv:(Tᵀ*A*T)*K=1)(W:Matrix m (Fin k) ℝ)
 (neg:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Wᵀ*(Tᵀ*A*T)*W) *ᵥ x<0)
 (cap:{i|h.eigenvalues i<0}.ncard≤k)(x:V→ℝ):
 0≤x ⬝ᵥ (A-A*T*K*Tᵀ*A) *ᵥ x:=by
 let P:Matrix V V ℝ:=1-T*K*Tᵀ*A
 have ort:Tᵀ*A*P=0:=by
  unfold P;rw[Matrix.mul_sub,Matrix.mul_one]
  have v:(Tᵀ*A)*(T*K*Tᵀ*A)=((Tᵀ*A*T)*K)*(Tᵀ*A):=by simp only[Matrix.mul_assoc]
  rw[v,inv,Matrix.one_mul,sub_self]
 have full:A*P=A-A*T*K*Tᵀ*A:=by unfold P;rw[Matrix.mul_sub,Matrix.mul_one];simp only[Matrix.mul_assoc]
 have pt:Pᵀ*A*P=A*P:=by
  change (1-T*K*Tᵀ*A)ᵀ*A*P=A*P
  rw[Matrix.transpose_sub,Matrix.transpose_one,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul]
  have z:(T*K*Tᵀ*A)ᵀ*A*P=0:=by
    simp only[Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
     _=(Aᵀ*T*Kᵀ)*(Tᵀ*A*P):=by simp only[Matrix.mul_assoc]
     _=0:=by rw[ort,Matrix.mul_zero]
  rw[z,sub_zero]
 have nw:∀u:Fin k→ℝ,u≠0→A.toQuadraticForm' ((T*W).mulVecLin u)<0:=by
  intro u un;rw[Matrix.mulVecLin_apply,formCongr]
  simpa only[Matrix.transpose_mul,Matrix.mul_assoc] using neg u un
 have ow:∀u,(T*W).mulVecLin u ⬝ᵥ A *ᵥ (P *ᵥ x)=0:=by
  intro u
  rw[Matrix.mulVecLin_apply,dotProduct_comm,←dotProduct_transpose_mulVec (T*W) u,
     mulVec_mulVec,mulVec_mulVec,Matrix.transpose_mul]
  have z:Wᵀ*Tᵀ*A*P=0:=by rw[show Wᵀ*Tᵀ*A*P=Wᵀ*(Tᵀ*A*P) by simp only[Matrix.mul_assoc],ort,Matrix.mul_zero]
  rw[z,Matrix.zero_mulVec,dotProduct_zero]
 have ok:=saturated A h cap _ nw _ ow
 rw[←qeval,formCongr,pt,full]at ok
 exact ok
end ErdosSparseInertia
namespace ErdosMatchLocal28
open Matrix SimpleGraph Finset ErdosSparseInertia
theorem actualContact {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (tri:G.CliqueFree 3){q:ℕ}(e:(Fin q⊕Fin q)→V)
 (match0:∀i j,G.Adj (e i) (e j) ↔ i=Sum.elim Sum.inr Sum.inl j)
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤q)(u v:V):
 G.Adj u v ↔ ∃i:Fin q⊕Fin q,G.Adj u (e (Sum.elim Sum.inr Sum.inl i)) ∧ G.Adj v (e i):=by
 let sw:Fin q⊕Fin q→Fin q⊕Fin q:=Sum.elim Sum.inr Sum.inl
 have ss(i:Fin q⊕Fin q):sw (sw i)=i:=by cases i <;>rfl
 have seq(i j:Fin q⊕Fin q):i=sw j ↔ j=sw i:=⟨fun h=>by rw[h,ss],fun h=>by rw[h,ss]⟩
 let K:Matrix (Fin q⊕Fin q) (Fin q⊕Fin q) ℝ:=fun i j=>if i=sw j then 1 else 0
 have ks:Kᵀ=K:=by ext i j;rw[Matrix.transpose_apply];simp only[K,seq j i]
 have ki:K*K=1:=by ext i j;rw[Matrix.mul_apply,Matrix.one_apply];simp [K,mul_ite,ss]
 let W:Matrix (Fin q⊕Fin q) (Fin q) ℝ:=fun u i=>match u with
  |.inl j=>if j=i then 1 else 0
  |.inr j=>if j=i then -1 else 0
 have kw:K*W= -W:=by
  ext i j;have aa:(K*W) i j=W (sw i) j:=by rw[Matrix.mul_apply];simp [K,seq i,ite_mul]
  rw[aa,Matrix.neg_apply];cases i with
  | inl a=>by_cases eq:a=j <;> simp [W,sw,Matrix.neg_apply,eq]
  | inr a=>by_cases eq:a=j <;> simp [W,sw,Matrix.neg_apply,eq]
 have wt:Wᵀ*K*W=diagonal (fun _=>(-2:ℝ)):=by
  rw[Matrix.mul_assoc,kw,Matrix.mul_neg]
  ext i j;simp only[Matrix.neg_apply,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_sum_type]
  by_cases eq:i=j
  · subst j;norm_num [W,diagonal,mul_ite]
  · simp [W,diagonal,eq,Ne.symm eq,mul_ite]
 let T:Matrix V (Fin q⊕Fin q) ℝ:=fun s i=>if s=e i then 1 else 0
 let A:=G.adjMatrix ℝ
 let Q:=A*T*K*Tᵀ*A
 have tv(s:V)(j:Fin q⊕Fin q):T s j=(if s=e j then 1 else 0):=rfl
 have left(i:Fin q⊕Fin q)(s:V):(Tᵀ*A) i s=A (e i) s:=by
  rw[Matrix.mul_apply];simp only[Matrix.transpose_apply];simp only[tv,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
 have be:Tᵀ*A*T=K:=by
  have p:Tᵀ*A*T=A.submatrix e e:=by ext i j;rw[Matrix.mul_apply];simp only[tv,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true];exact left _ _
  rw[p];ext i j;simp only[Matrix.submatrix_apply,A,SimpleGraph.adjMatrix_apply,K,sw,match0 i j]
 have nw:∀x:Fin q→ℝ,x≠0→x ⬝ᵥ (Wᵀ*(Tᵀ*A*T)*W) *ᵥ x<0:=by
  intro x nz;rw[be,wt]
  obtain ⟨i,hi⟩:(∃i,x i≠0):=by by_contra! h;exact nz (funext h)
  have gt:0<∑j,x j^2:=sum_pos' (fun j _=>sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  have eq:x ⬝ᵥ diagonal (fun _:Fin q=>(-2:ℝ)) *ᵥ x=(-2)*∑j,x j^2:=by
   unfold dotProduct;rw[mul_sum];apply sum_congr rfl;intro j _;rw[mulVec_diagonal];ring
  rw[eq];linarith
 have atp:Aᵀ=A:=by rw[←conjTranspose_eq_transpose_of_trivial,(G.isHermitian_adjMatrix ℝ).eq]
 have qt:Qᵀ=Q:=by dsimp only[Q];simp only[Matrix.transpose_mul,Matrix.transpose_transpose,ks,atp,Matrix.mul_assoc]
 have pos:(A-Q).PosSemidef:=by
  apply posSemidef_iff_dotProduct_mulVec.mpr;constructor
  · change (A-Q)ᴴ=A-Q;rw[conjTranspose_eq_transpose_of_trivial,Matrix.transpose_sub,atp,qt]
  · intro x
    have inv:(Tᵀ*A*T)*K=1:=by rw[be,ki]
    simpa only[star_trivial] using schurPSD A (G.isHermitian_adjMatrix ℝ) T K inv W nw cap x
 have slot(s:V)(i:Fin q⊕Fin q):(A*T) s i=A s (e i):=by
  rw[Matrix.mul_apply];simp only[T,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
 have rot(s:V)(i:Fin q⊕Fin q):(A*T*K) s i=A s (e (sw i)):=by
  rw[Matrix.mul_apply];simp only[K,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true];exact slot _ _
 have entry(s t:V):Q s t=∑i:Fin q⊕Fin q,if G.Adj s (e (sw i)) ∧ G.Adj t (e i) then (1:ℝ) else 0:=by
  dsimp only[Q]
  rw[Matrix.mul_assoc (A*T*K) Tᵀ A,Matrix.mul_apply]
  apply sum_congr rfl;intro i _;rw[rot,left];simp only[A,adjMatrix_apply]
  by_cases p:G.Adj s (e (sw i)) <;> by_cases q:G.Adj t (e i) <;> simp [p,q,adj_comm _ (e i)]
 have dg(s:V):(A-Q) s s=0:=by
  have z(i:Fin q⊕Fin q):¬(G.Adj s (e (sw i)) ∧ G.Adj s (e i)):=by
   rintro ⟨l,r⟩;have ed:G.Adj (e i) (e (sw i)):=(match0 _ _).mpr (ss i).symm
   exact tri {s,e i,e (sw i)} (is3Clique_triple_iff.mpr ⟨r,l,ed⟩)
  change A s s-Q s s=0;rw[entry]
  simp only[A,if_neg (z _),sum_const_zero,adjMatrix_apply,if_neg (G.loopless.irrefl s),sub_self]
 have tr:(A-Q).trace=0:=by simp[Matrix.trace,dg]
 have m:A=Q:=sub_eq_zero.mp ((pos.trace_eq_zero_iff).mp tr)
 have val:=congrFun (congrFun m u) v
 change (G.adjMatrix ℝ) u v=Q u v at val
 rw[entry,adjMatrix_apply]at val
 constructor
 · intro h;by_contra no
   have z:∀i:Fin q⊕Fin q,¬(G.Adj u (e (sw i)) ∧ G.Adj v (e i)):=fun i h=>no ⟨i,h⟩
   simp only[if_pos h,if_neg (z _),sum_const_zero]at val;norm_num at val
 · rintro ⟨i,hi⟩;by_contra h
   have p:0<∑j:Fin q⊕Fin q,if G.Adj u (e (sw j)) ∧ G.Adj v (e j) then (1:ℝ) else 0:=by
    apply sum_pos' (fun j _=>by positivity) ⟨i,mem_univ _,by simp[show G.Adj u (e (sw i)) ∧ G.Adj v (e i) from hi]⟩
   simp only[if_neg h]at val;linarith
end ErdosMatchLocal28

end
end OMA.R_Erdos128_erdos_128_R8_H2_R1_H4

/-- The full signed contact characterization. -/
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R8_H2_R1.H4 := by
 intro V _ _ G _ tri q e mat cap u v
 exact OMA.R_Erdos128_erdos_128_R8_H2_R1_H4.ErdosMatchLocal28.actualContact G tri e mat cap u v
