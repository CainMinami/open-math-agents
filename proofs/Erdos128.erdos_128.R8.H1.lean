import OMAReductions.R_Erdos128_erdos_128_R8

/-! # The induced-matching extension exists for every finite triangle-free graph

Orient each base edge from its smaller endpoint, replace each vertex by a fibre of
size N, and add two private tags per fibre. The tag matching gives the lower
spectral bound; the adjacency form is exactly a sum of n hyperbolic column
products, so it has at most n negative eigenvalues. Distinct twin neighbourhoods
are bounded by 3n and the old complete blow-up is retained. The transfer from
this extension to Erdős #128 is the separate statement in the parent reduction.
The proof of this structural subgoal does not assert the unrestricted conjecture.
The matrix inertia comparison is the classical negative-index variational argument. -/
-- Proof of Erdos128.erdos_128.R8.H1
-- Credit: @prodypanda, @damred
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R2.H3.R5.lean
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R8_H1
section
namespace ErdosSparseInertia
open Finset Matrix QuadraticMap
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem qeval (A:Matrix V V ℝ)(x:V → ℝ):A.toQuadraticForm' x=x ⬝ᵥ A *ᵥ x:=by
 rw[Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,Matrix.toLinearMap₂'_apply']
theorem negative_eigenvalue_count (A:Matrix V V ℝ)(h:A.IsHermitian):
 sigNeg A.toQuadraticForm'={i|h.eigenvalues i<0}.ncard:=by
 let U:Matrix V V ℝ:=h.eigenvectorUnitary
 have starU:star U=U.transpose:=Matrix.conjTranspose_eq_transpose_of_trivial U
 have inv1:Uᵀ*U=1:=by rw[←starU];exact Unitary.coe_star_mul_self h.eigenvectorUnitary
 have inv2:U*Uᵀ=1:=by rw[←starU];exact Unitary.coe_mul_star_self h.eigenvectorUnitary
 let isom:(V → ℝ)≃ₗ[ℝ](V → ℝ):=LinearEquiv.ofLinearMap U.mulVecLin Uᵀ.mulVecLin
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

end

section
namespace ErdosSparseInertia
open Finset Matrix QuadraticMap
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem countWitness {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)
 (L:(Fin k → ℝ) →ₗ[ℝ](V → ℝ))(hn:∀x:Fin k → ℝ,x≠0 → A.toQuadraticForm' (L x)<0):
 k ≤ {i|h.eigenvalues i<0}.ncard:=by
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
theorem formCongr {k:Type*}[Fintype k][DecidableEq k](A:Matrix V V ℝ)(B:Matrix V k ℝ)(x:k → ℝ):
 A.toQuadraticForm' (B *ᵥ x)=x ⬝ᵥ (Bᵀ*A*B) *ᵥ x:=by
 rw[qeval,dotProduct_comm,←dotProduct_transpose_mulVec B x (A*ᵥ (B*ᵥ x)),mulVec_mulVec,mulVec_mulVec]
theorem countMatrix {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)(B:Matrix V (Fin k) ℝ)
 (hn:∀x:Fin k → ℝ,x≠0 → x ⬝ᵥ (Bᵀ*A*B) *ᵥ x<0):k ≤ {i|h.eigenvalues i<0}.ncard:=by
 apply countWitness A h B.mulVecLin
 intro x hx;simpa only[Matrix.mulVecLin_apply,formCongr] using hn x hx
end ErdosSparseInertia

end

section
namespace ErdosInertiaSandwich26
open QuadraticMap Finset
variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
 [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
theorem monotone (Q : QuadraticForm ℝ M) (P : QuadraticForm ℝ N) (L : M  →ₗ[ℝ] N)
 (h : ∀ x, P (L x)  ≤  Q x) : sigNeg Q  ≤  sigNeg P := by
 obtain ⟨S, dim, neg⟩ := exists_finrank_eq_sigNeg_and_negDef Q
 let F : S  →ₗ[ℝ] N := L.comp S.subtype
 have nn (x : S) (hx : x ≠ 0) : P (F x) < 0 := by
  apply lt_of_le_of_lt (h x.val)
  exact neg_pos.mp (neg x hx)
 have inj : Function.Injective F := by
  intro x y he
  by_contra ne
  have hn := nn (x-y) (sub_ne_zero.mpr ne)
  rw [map_sub, he, sub_self, map_zero] at hn
  exact lt_irrefl _ hn
 have rd : Module.finrank ℝ S = Module.finrank ℝ (LinearMap.range F) :=
  (LinearEquiv.ofInjective F inj).finrank_eq
 have ok : ((-P).restrict (LinearMap.range F)).PosDef := by
  intro u hu
  obtain ⟨x, hx⟩ := u.2
  have nz : x ≠ 0 := by
   intro eq
   rw [eq, map_zero] at hx
   exact hu (Subtype.ext hx.symm)
  change 0 < -P u.val
  rw [←hx]
  exact neg_pos.mpr (nn x nz)
 rw [←dim,rd]
 exact le_sigNeg_of_negDef P ok
end ErdosInertiaSandwich26

end

section
namespace ErdosUniversalMatchLower27
open Matrix Finset SimpleGraph ErdosSparseInertia
abbrev Positions(k:ℕ):=Fin k⊕Fin k
def turn{ k:ℕ}:Positions k → Positions k:=Sum.elim Sum.inr Sum.inl
@[simp] theorem turn_inl{k:ℕ}(i:Fin k):turn (Sum.inl i)=Sum.inr i:=rfl
@[simp] theorem turn_inr{k:ℕ}(i:Fin k):turn (Sum.inr i)=Sum.inl i:=rfl
@[simp] theorem turn_turn{k:ℕ}(i:Positions k):turn (turn i)=i:=by cases i <;> rfl
def K(k:ℕ):Matrix (Positions k) (Positions k) ℝ:=fun i j=>if i=turn j then 1 else 0
theorem turn_eq{k:ℕ}(u v:Positions k):u=turn v ↔ v=turn u:=⟨fun h=>by rw[h,turn_turn],fun h=>by rw[h,turn_turn]⟩
theorem ksym(k:ℕ):(K k)ᵀ=K k:=by ext i j;simp [K,Matrix.transpose_apply,turn_eq j i]
theorem kinv(k:ℕ):K k*K k=1:=by ext i j;simp [K,Matrix.mul_apply,Matrix.one_apply,mul_ite]
def W(k:ℕ):Matrix (Positions k) (Fin k) ℝ:=fun u i=>match u with
 | .inl j=>if j=i then 1 else 0
 | .inr j=>if j=i then -1 else 0
theorem kw(k:ℕ):K k*W k= -(W k):=by
 ext u i;have h:(K k*W k) u i=W k (turn u) i:=by simp [Matrix.mul_apply,K,turn_eq u,ite_mul]
 rw[h];cases u with
 | inl j=>by_cases eq:j=i <;> simp [W,Matrix.neg_apply,eq]
 | inr j=>by_cases eq:j=i <;> simp [W,Matrix.neg_apply,eq]
theorem gram(k:ℕ):(W k)ᵀ*K k*W k=diagonal (fun _=>(-2:ℝ)):=by
 rw[Matrix.mul_assoc,kw,Matrix.mul_neg]
 ext i j;simp only[Matrix.neg_apply,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_sum_type]
 by_cases eq:i=j
 · subst j;norm_num [W,diagonal,mul_ite]
 · simp [W,diagonal,eq,Ne.symm eq,mul_ite]
theorem negative{k:ℕ}(x:Fin k → ℝ)(nz:x≠0):x ⬝ᵥ ((W k)ᵀ*K k*W k) *ᵥ x<0:=by
 rw[gram]
 obtain ⟨i,hi⟩:(∃i,x i≠0):=by by_contra! h;exact nz (funext h)
 have gt:0<∑j,x j^2:=sum_pos' (fun j _=>sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
 have eq:x ⬝ᵥ diagonal (fun _:Fin k=>(-2:ℝ)) *ᵥ x=(-2)*∑j,x j^2:=by
  unfold dotProduct;rw[mul_sum];apply sum_congr rfl;intro j _;rw[mulVec_diagonal];ring
 rw[eq];linarith
variable {V:Type*}[Fintype V][DecidableEq V]{k:ℕ}(G:SimpleGraph V)[DecidableRel G.Adj]
def tagSelection (e:Positions k → V):Matrix V (Positions k) ℝ:=fun v i=>if v=e i then 1 else 0
def Induced(e:Positions k → V):Prop:=∀i j,G.Adj (e i) (e j) ↔ i=turn j
theorem principal'(e:Positions k → V)(A:Matrix V V ℝ):(tagSelection e)ᵀ*A*tagSelection e=A.submatrix e e:=by
 ext i j;simp [Matrix.mul_apply,tagSelection,Matrix.transpose_apply,mul_ite,ite_mul]
theorem base(e:Positions k → V)(h:Induced G e):(tagSelection e)ᵀ*(G.adjMatrix ℝ)*tagSelection e=K k:=by
 rw[principal'];ext i j;simp only[Matrix.submatrix_apply,SimpleGraph.adjMatrix_apply,K,h i j]
theorem lower(e:Positions k → V)(h:Induced G e):
 k ≤ {i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard:=by
 apply countMatrix (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ) (tagSelection e*W k)
 intro x nz;have eq:(tagSelection e*W k)ᵀ*(G.adjMatrix ℝ)*(tagSelection e*W k)=(W k)ᵀ*((tagSelection e)ᵀ*(G.adjMatrix ℝ)*tagSelection e)*W k:=by simp only[Matrix.transpose_mul,Matrix.mul_assoc]
 rw[eq,base G e h];exact negative _ nz
end ErdosUniversalMatchLower27

end

section
namespace ErdosUniversalMatch27
open Finset SimpleGraph Matrix
variable {n N:ℕ}
abbrev P (n N:ℕ):= (Fin n×Fin N) ⊕ (Fin n⊕Fin n)
def dir (G:SimpleGraph (Fin n))(u v:Fin n):Prop:= u<v ∧ G.Adj u v
instance (G:SimpleGraph (Fin n))[DecidableRel G.Adj](u v): Decidable (dir G u v):=inferInstanceAs (Decidable (_ ∧ _))
def edge(G:SimpleGraph (Fin n)):P n N → P n N → Prop
 | .inl x,.inl y =>G.Adj x.1 y.1
 | .inl x,.inr (.inl y) =>dir G y x.1
 | .inr (.inl x),.inl y =>dir G x y.1
 | .inl x,.inr (.inr y) =>x.1=y
 | .inr (.inr x),.inl y =>y.1=x
 | .inr (.inl x),.inr (.inr y) =>x=y
 | .inr (.inr x),.inr (.inl y) =>y=x
 | _,_ =>False
def gadget(G:SimpleGraph (Fin n))(N:ℕ):SimpleGraph (P n N) where
 Adj:=edge G
 symm:=by constructor; rintro (x|x|x) (y|y|y) h <;>first|exact G.adj_symm h|exact h
 loopless:=by constructor; rintro (x|x|x) h <;>first|exact G.loopless.irrefl _ h|exact h
instance(G:SimpleGraph (Fin n))[DecidableRel G.Adj] : DecidableRel (gadget G N).Adj := by
 rintro (x|x|x) (y|y|y) <;>dsimp only [gadget,edge] <;>infer_instance
lemma old(G:SimpleGraph (Fin n))(u v:Fin n×Fin N) : (gadget G N).Adj (.inl u) (.inl v) ↔ G.Adj u.1 v.1 := Iff.rfl
lemma triangleFree (G:SimpleGraph (Fin n)) (tri:G.CliqueFree 3) : (gadget G N).CliqueFree 3 := by
 have no(u v z:Fin n) (uv:G.Adj u v) (uz:G.Adj u z) : ¬G.Adj v z:=fun vz=>tri {u,v,z} (is3Clique_triple_iff.mpr ⟨uv,uz,vz⟩)
 have safe : ∀ x y z:P n N,edge G x y  →  edge G x z  →  ¬edge G y z := by
   rintro (⟨u,_⟩|u|u) (⟨v,_⟩|v|v) (⟨z,_⟩|z|z) <;>simp only[edge,dir] <;>grind only [G.loopless,G.symm]
 intro s hs;obtain ⟨u,v,z,uv,uz,vz,_⟩:=is3Clique_iff.mp hs;exact safe u v z uv uz vz
lemma matching (G:SimpleGraph (Fin n))(i j:Fin n⊕Fin n): (gadget G N).Adj (.inr i) (.inr j) ↔
 i=(match j with | .inl x=>.inr x | .inr x=>.inl x) := by cases i <;>cases j <;>simp[gadget,edge,eq_comm]
def center : P n N → Option (Fin n)
 | .inl v=>some v.1
 | .inr (.inl i)=>some i
 | .inr (.inr _)=>none
def rightAt (G:SimpleGraph (Fin n)) : P n N → Fin n → Prop
 | .inl v,i=>dir G i v.1
 | .inr (.inl _),_=>False
 | .inr (.inr j),i=>i=j
instance(G:SimpleGraph (Fin n))[DecidableRel G.Adj](x:P n N)(i:Fin n):Decidable (rightAt G x i):=by rcases x with x|x|x <;>dsimp[rightAt] <;>infer_instance
def L : Matrix (P n N) (Fin n) ℝ:= fun u i=>if center u=some i then 1 else 0
def R (G:SimpleGraph (Fin n))[DecidableRel G.Adj]:Matrix (P n N) (Fin n) ℝ:=fun u i=>if rightAt G u i then 1 else 0
lemma product (G:SimpleGraph (Fin n))[DecidableRel G.Adj](u v:P n N):
 (L (n:=n) (N:=N)*(R (N:=N) G)ᵀ) u v=(match center u with | none=>0 | some i=>R G v i):=by
 cases h:center u <;>simp [Matrix.mul_apply,L,h,ite_mul]
lemma transposed (G:SimpleGraph (Fin n))[DecidableRel G.Adj](u v:P n N): (R (N:=N) G*(L (n:=n) (N:=N))ᵀ) u v=(L (n:=n) (N:=N)*(R (N:=N) G)ᵀ) v u:=by
 simp only[Matrix.mul_apply,Matrix.transpose_apply];apply sum_congr rfl;intro i _;ring
lemma oriented (G:SimpleGraph (Fin n))[DecidableRel G.Adj](u v:Fin n):
 (if G.Adj u v then (1:ℝ) else 0)=(if dir G u v then 1 else 0)+(if dir G v u then 1 else 0):=by
 rcases lt_trichotomy u v with h|h|h
 · by_cases e:G.Adj u v <;>simp[dir,h,not_lt_of_ge h.le,e]
 · subst v;simp[dir]
 · by_cases e:G.Adj u v <;>simp[dir,h,not_lt_of_ge h.le,e,G.adj_comm v u]
theorem factor (G:SimpleGraph (Fin n))[DecidableRel G.Adj]: (gadget G N).adjMatrix ℝ=L*(R G)ᵀ+R G*Lᵀ := by
 ext u v
 rw [Matrix.add_apply]
 have lr := product (N:=N) G u v
 have rl := (transposed (N:=N) G u v).trans (product (N:=N) G v u)
 apply Eq.trans ?_ (congrArg₂ (· + ·) lr.symm rl.symm)
 rw [SimpleGraph.adjMatrix_apply]
 rcases u with x|i|i <;>rcases v with y|j|j
 · exact oriented G x.1 y.1
 all_goals (simp only[gadget,edge,center,R,rightAt,Matrix.of_apply]; split_ifs <;> simp_all)
end ErdosUniversalMatch27

end

section
namespace ErdosUniversalMatch27
open Finset SimpleGraph
variable {n N:ℕ}
abbrev Code(n:ℕ):=Fin n ⊕ (Fin n⊕Fin n)
def rep (j:Fin N):Code n  →  P n N
 | .inl i=>.inl (i,j)
 | .inr p=>.inr p
def profileIdentifier :P n N → Code n
 | .inl (i,_)=>.inl i
 | .inr p=>.inr p
lemma twin_profile(G:SimpleGraph (Fin n))(j:Fin N)(u:P n N): (gadget G N).neighborSet (rep j (profileIdentifier u))=(gadget G N).neighborSet u:=by
 ext v;rcases u with ⟨i,k⟩|u|u <;>rcases v with v|v|v <;>rfl
lemma profiles(G:SimpleGraph (Fin n))(j:Fin N):(Set.range (gadget G N).neighborSet).ncard ≤ 3*n:=by
 let f:Code n → Set (P n N):=fun k=>(gadget G N).neighborSet (rep j k)
 have sub: Set.range (gadget G N).neighborSet ⊆ Set.range f :=by
  rintro _ ⟨u,rfl⟩;exact ⟨profileIdentifier u,twin_profile G j u⟩
 calc
  _ ≤ (Set.range f).ncard:=Set.ncard_le_ncard sub
  _ ≤ Nat.card (Code n):=Finite.card_range_le f
  _=3*n:=by simp[Code,Nat.card_eq_fintype_card];omega
end ErdosUniversalMatch27

end

section
namespace ErdosUniversalMatch27
open Matrix Finset QuadraticMap ErdosSparseInertia
variable {V : Type*} [Fintype V] [DecidableEq V] {n N:ℕ}
omit [DecidableEq V] in
lemma bilinear (L R:Matrix V (Fin n) ℝ) (x:V → ℝ):
 x ⬝ᵥ (L*Rᵀ+R*Lᵀ) *ᵥ x=(Rᵀ*ᵥx) ⬝ᵥ (Lᵀ*ᵥx)+(Lᵀ*ᵥx) ⬝ᵥ (Rᵀ*ᵥx):=by
 rw[Matrix.add_mulVec,dotProduct_add,←mulVec_mulVec,←mulVec_mulVec,←dotProduct_transpose_mulVec L _ x,←dotProduct_transpose_mulVec R _ x]
lemma upper (A:Matrix V V ℝ)(h:A.IsHermitian) (L R:Matrix V (Fin n) ℝ) (eq:A=L*Rᵀ+R*Lᵀ) : {i|h.eigenvalues i<0}.ncard ≤ n := by
 let P:=weightedSumSquares ℝ (fun _:Fin n=>(-1:ℝ))
 have le:=ErdosInertiaSandwich26.monotone A.toQuadraticForm' P (Lᵀ-Rᵀ).mulVecLin (by
  intro x;rw[qeval,eq,bilinear];unfold P;rw[weightedSumSquares_apply]
  simp only [Matrix.mulVecLin_apply,Matrix.sub_mulVec,Pi.sub_apply,smul_eq_mul]
  unfold dotProduct;rw[←sum_add_distrib];apply sum_le_sum;intro i _
  nlinarith [sq_nonneg ((Lᵀ*ᵥx) i),sq_nonneg ((Rᵀ*ᵥx) i)])
 rw[negative_eigenvalue_count A h] at le
 simpa [P,QuadraticForm.sigNeg_weightedSumSquares] using le
theorem exactNegative (G:SimpleGraph (Fin n))[DecidableRel G.Adj] :
 {i|((gadget G N).isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard=n := by
 apply Nat.le_antisymm (upper _ _ _ _ (factor G))
 apply ErdosUniversalMatchLower27.lower (gadget G N) (fun p=>Sum.inr p)
 intro i j
 cases j <;> exact matching (N:=N) G i _
end ErdosUniversalMatch27

end

section
namespace ErdosUniversalMatch27
open Matrix Finset SimpleGraph
/-- The extension lemma has a completely explicit witness; it does not depend on the conjecture. -/
theorem structural : OMA.R_Erdos128_erdos_128_R8.H1 :=by
 intro n N pos G tri
 classical
 refine ⟨gadget G N,inferInstance,triangleFree G tri,exactNegative G,profiles G ⟨0,pos⟩,?_,?_⟩
 · intro i j;cases j <;>exact matching G i _
 · intro u v i j ed;exact ed
end ErdosUniversalMatch27

end

end OMA.R_Erdos128_erdos_128_R8_H1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R8.H1 := OMA.R_Erdos128_erdos_128_R8_H1.ErdosUniversalMatch27.structural
