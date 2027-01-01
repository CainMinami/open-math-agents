import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib
/-! Actual original physical weighted closed-five base, local weighted closed-ring join, and genuinely independent general Hermitian spectral trace-norm comparison. Original problem credit @nlhoahiep, merged reduction authors, @damred. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy Matrix
open scoped Matrix BigOperators

/- Actual private proof source BenzenoidOriginalClosedSixRingPhysicalNoTopDefsInterfaceV1.lean 816b2e499b54e4532b44d704234952f934279a28. -/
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


/- Actual private proof source BenzenoidOriginalClosedSixRingPhysicalNoTopDefsGenericSupportV1.lean e5002808affbda54a85687a7dca76ff3b2cbe565. -/
variable {V : Type*} [DecidableEq V]

/-- Every selected vertex is present and pairs with any exterior present
vertex satisfy a prescribed relation. No geometric or adjacency assumption
is needed for the one-point extension principle below. -/
theorem literal_restrict_present (large small : V → Prop) (safe : V → V → Prop)
    (hmon : ∀ x,small x → large x) {P C : Finset V}
    (hC : ((∀ x∈C,large x) ∧ ∀ x∈C,∀ y,large y → y∉C → safe x y)) (hPC : P⊆C)
    (hP : ∀ x∈P,small x) (hcomplete : ∀ x∈C,small x → x∈P) :
    ((∀ x∈P,small x) ∧ ∀ x∈P,∀ y,small y → y∉P → safe x y) := by
  refine ⟨hP,?_⟩
  intro x hx y hy hyn
  exact hC.2 x (hPC hx) y (hmon y hy) (fun h=>hyn (hcomplete y h hy))

/-- If a closed ambient cluster is exactly one vertex larger than an
entirely surviving selected subset, in a smaller region either all
of the original cluster survives and is closed, or the selected
subset itself is closed. In particular this holds for all six-center
closed rings relative to any five surviving original full centers. -/
theorem literal_one_point_extension_restrict (large small : V → Prop) (safe : V → V → Prop)
    (hmon : ∀ x,small x → large x) {P C : Finset V}
    (hC : ((∀ x∈C,large x) ∧ ∀ x∈C,∀ y,large y → y∉C → safe x y)) (hPC:P⊆C) (hP:∀ x∈P,small x)
    (hcard:C.card=P.card+1) :
    ((∀ x∈P,small x) ∧ ∀ x∈P,∀ y,small y → y∉P → safe x y) ∨ ((∀ x∈C,small x) ∧ ∀ x∈C,∀ y,small y → y∉C → safe x y) := by
  classical
  by_cases hfull : ∀ x∈C,small x
  · exact Or.inr (literal_restrict_present large small safe hmon hC (fun _ hx=>hx)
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
    refine Or.inl (literal_restrict_present large small safe hmon hC hPC hP ?_)
    intro y hy hyfull
    rw [←hEq] at hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact (hxno hyfull).elim
    · exact hy


lemma literal_edge_symm {H:Finset (ℤ×ℤ)}{u v:(ℤ×ℤ×Bool)}(h:IsEdge H u v):IsEdge H v u := by
  rcases h with ⟨hn,hc,x,hx,hH⟩
  refine ⟨Ne.symm hn,?_,x,?_,hH⟩
  · rw [Finset.inter_comm];exact hc
  · rw [Finset.inter_comm];exact hx
lemma literal_phase_star (θ:(ℤ×ℤ×Bool) → (ℤ×ℤ×Bool) → ℝ)(hθ:∀ u v,θ v u= -θ u v)(u v:(ℤ×ℤ×Bool)):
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


/- Actual private proof source BenzenoidOriginalClosedSixRingPhysicalNoTopDefsBlockTopLeftV1.lean fb2ea0c9e7710d309cc47a2b8d6c23d9c110c61d. -/
theorem literal_block_TopLeft (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(i j:Fin 6):
  let M12 (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ := (let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1),x,0,0,0,0,0;x,C,x,0,0,0,0,x,0,0,0,0;0,x,C,x,0,0,0,0,x,0,0,0;0,0,x,C,x,0,0,0,0,x,0,0;0,0,0,x,C,x,0,0,0,0,x,0;y 0 1,0,0,0,x,C,0,0,0,0,0,x;x,0,0,0,0,0,C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);0,x,0,0,0,0,p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,0,x,0,0,0,0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,0,x,0,0,0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,0,x,0,0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;0,0,0,0,0,x,p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16])
  let A6 (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 6) (Fin 6) ℂ := (let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1);x,C,x,0,0,0;0,x,C,x,0,0;0,0,x,C,x,0;0,0,0,x,C,x;y 0 1,0,0,0,x,C])
  M12 v θ ((finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (Sum.inl i)) ((finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (Sum.inl j))=A6 v θ i j := by
  dsimp only
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply,Matrix.one_apply,finSumFinEquiv]

/- Actual private proof source BenzenoidOriginalClosedSixRingPhysicalNoTopDefsBlockTopRightV1.lean cc252f2b5850ef7fccde20b050ce2cb618d0ec85. -/
theorem literal_block_TopRight (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(i j:Fin 6):
  let M12 (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ := (let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1),x,0,0,0,0,0;x,C,x,0,0,0,0,x,0,0,0,0;0,x,C,x,0,0,0,0,x,0,0,0;0,0,x,C,x,0,0,0,0,x,0,0;0,0,0,x,C,x,0,0,0,0,x,0;y 0 1,0,0,0,x,C,0,0,0,0,0,x;x,0,0,0,0,0,C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);0,x,0,0,0,0,p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,0,x,0,0,0,0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,0,x,0,0,0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,0,x,0,0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;0,0,0,0,0,x,p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16])
  M12 v θ ((finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (Sum.inl i)) ((finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (Sum.inr j))=((Complex.I*(v 0:ℂ))•(1:Matrix (Fin 6) (Fin 6) ℂ)) i j := by
  dsimp only
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply,Matrix.one_apply,finSumFinEquiv]

/- Actual private proof source BenzenoidOriginalClosedSixRingPhysicalNoTopDefsBlockBottomLeftV1.lean 14cd031eb2452fd3af3335e585957077c9830313. -/
theorem literal_block_BottomLeft (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(i j:Fin 6):
  let M12 (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ := (let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1),x,0,0,0,0,0;x,C,x,0,0,0,0,x,0,0,0,0;0,x,C,x,0,0,0,0,x,0,0,0;0,0,x,C,x,0,0,0,0,x,0,0;0,0,0,x,C,x,0,0,0,0,x,0;y 0 1,0,0,0,x,C,0,0,0,0,0,x;x,0,0,0,0,0,C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);0,x,0,0,0,0,p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,0,x,0,0,0,0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,0,x,0,0,0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,0,x,0,0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;0,0,0,0,0,x,p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16])
  M12 v θ ((finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (Sum.inr i)) ((finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (Sum.inl j))=((Complex.I*(v 0:ℂ))•(1:Matrix (Fin 6) (Fin 6) ℂ)) i j := by
  dsimp only
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply,Matrix.one_apply,finSumFinEquiv]

/- Actual private proof source BenzenoidOriginalClosedSixRingPhysicalNoTopDefsBlockBottomRightV1.lean a05e6312def7eaac0ea868ceb58736d5e6bda85b. -/
theorem literal_block_BottomRight (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(i j:Fin 6):
  let M12 (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ := (let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1),x,0,0,0,0,0;x,C,x,0,0,0,0,x,0,0,0,0;0,x,C,x,0,0,0,0,x,0,0,0;0,0,x,C,x,0,0,0,0,x,0,0;0,0,0,x,C,x,0,0,0,0,x,0;y 0 1,0,0,0,x,C,0,0,0,0,0,x;x,0,0,0,0,0,C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);0,x,0,0,0,0,p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,0,x,0,0,0,0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,0,x,0,0,0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,0,x,0,0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;0,0,0,0,0,x,p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16])
  let D6 (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 6) (Fin 6) ℂ := (let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16])
  M12 v θ ((finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (Sum.inr i)) ((finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (Sum.inr j))=D6 v θ i j := by
  dsimp only
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply,Matrix.one_apply,finSumFinEquiv]

/- Actual private proof source BenzenoidOriginalClosedSixRingPhysicalNoTopDefsScalarBlockV2.lean a26eb90cc4aeff07974cf5521bdfa9ff7dfeb727. -/
/-- Exact conversion of the actual literal twelve-dimensional scalar
hypothesis to the compact block-matrix hypothesis of the local ring join. -/
theorem literal_scalar_block_transport :
  (∀ (v:Fin 19→ℝ) (φ:Fin 7→ℝ),(∀ i,0 ≤ v i)→(∀ p∈([(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(10,12),(11,12),(13,15),(14,15),(16,18),(17,18)]:List (Fin 19×Fin 19)),(v p.2)^2 ≤ v p.1)→(∀ i,i≠0→ v i ≤ 1)→ let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=(let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1),x,0,0,0,0,0;x,C,x,0,0,0,0,x,0,0,0,0;0,x,C,x,0,0,0,0,x,0,0,0;0,0,x,C,x,0,0,0,0,x,0,0;0,0,0,x,C,x,0,0,0,0,x,0;y 0 1,0,0,0,x,C,0,0,0,0,0,x;x,0,0,0,0,0,C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);0,x,0,0,0,0,p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,0,x,0,0,0,0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,0,x,0,0,0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,0,x,0,0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;0,0,0,0,0,x,p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16]); (M φ).det.re ≤ (M 0).det.re) →
  (let M (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 6⊕Fin 6) (Fin 6⊕Fin 6) ℂ:=
    let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;
    Matrix.fromBlocks !![C,x,0,0,0,y 0 (-1);x,C,x,0,0,0;0,x,C,x,0,0;0,0,x,C,x,0;0,0,0,x,C,x;y 0 1,0,0,0,x,C] (x•1) (x•1)
    !![C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16]
  (∀ (v:Fin 19→ℝ) (φ:Fin 7→ℝ),(∀ i,0 ≤ v i)→(∀ p∈([(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(10,12),(11,12),(13,15),(14,15),(16,18),(17,18)]:List (Fin 19×Fin 19)),(v p.2)^2 ≤ v p.1)→(∀ i,i≠0→ v i ≤ 1)→(M v φ).det.re ≤ (M v 0).det.re)) := by
  intro h
  dsimp only
  intro v φ hn hl hc
  let A6 (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 6) (Fin 6) ℂ := (let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1);x,C,x,0,0,0;0,x,C,x,0,0;0,0,x,C,x,0;0,0,0,x,C,x;y 0 1,0,0,0,x,C])
  let D6 (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 6) (Fin 6) ℂ := (let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16])
  let M12 (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ := (let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1),x,0,0,0,0,0;x,C,x,0,0,0,0,x,0,0,0,0;0,x,C,x,0,0,0,0,x,0,0,0;0,0,x,C,x,0,0,0,0,x,0,0;0,0,0,x,C,x,0,0,0,0,x,0;y 0 1,0,0,0,x,C,0,0,0,0,0,x;x,0,0,0,0,0,C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);0,x,0,0,0,0,p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,0,x,0,0,0,0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,0,x,0,0,0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,0,x,0,0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;0,0,0,0,0,x,p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16])
  let MB (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 6⊕Fin 6) (Fin 6⊕Fin 6) ℂ :=
    Matrix.fromBlocks (A6 v θ) ((Complex.I*(v 0:ℂ))•1) ((Complex.I*(v 0:ℂ))•1) (D6 v θ)
  have blocks (θ:Fin 7→ℝ):
      (M12 v θ).submatrix (finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12)=MB v θ := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · exact literal_block_TopLeft v θ i j
    · exact literal_block_TopRight v θ i j
    · exact literal_block_BottomLeft v θ i j
    · exact literal_block_BottomRight v θ i j
  have E (θ:Fin 7→ℝ):(MB v θ).det=(M12 v θ).det := by
    rw [←blocks θ,Matrix.det_submatrix_equiv_self]
  change (MB v φ).det.re ≤ (MB v 0).det.re
  rw [E φ,E 0]
  exact h v φ hn hl hc



/- Actual private proof source BenzenoidOriginalClosedSixRingPhysicalNoTopDefsAssemblySplitV3.lean fdbad7c7de36629f5c03650dd4be6b48fedbb342. -/
theorem main : H1 → H2 → H3 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro base ring spectral hscalar
  let V := ℤ×ℤ×Bool
  let C := ℤ×ℤ
  let lace (u v:V):Prop := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let closedSet (H:Finset (ℤ×ℤ))(C:Finset V):Prop :=
    (∀ a∈C,cellsOf a⊆H)∧∀ a∈C,∀ z:V,cellsOf z⊆H→ z∉C→(cellsOf a∩cellsOf z).card ≤ 1
  let literalRing (a b:ℤ):Finset V :=
    {(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  let fiveOrRingCondition (H:Finset (ℤ×ℤ)):Prop :=
    ∀ u v w z p:V,cellsOf u⊆H→ cellsOf v⊆H→ cellsOf w⊆H→ cellsOf z⊆H→ cellsOf p⊆H→
      u≠w→ v≠z→ u≠z→ lace u v→ lace v w→ lace w z→ p∉({u,v,w,z}:Finset V)→
      (lace u p∨lace v p∨lace w p∨lace z p)→
      closedSet H ({u,v,w,z,p}:Finset V)∨∃ a b:ℤ,closedSet H (literalRing a b)∧
        ({u,v,w,z,p}:Finset V)⊆literalRing a b
  let fiveClosedCondition (H:Finset (ℤ×ℤ)):Prop :=
    ∀ u v w z p:V,cellsOf u⊆H→ cellsOf v⊆H→ cellsOf w⊆H→ cellsOf z⊆H→ cellsOf p⊆H→
      u≠w→ v≠z→ u≠z→ lace u v→ lace v w→ lace w z→ p∉({u,v,w,z}:Finset V)→
      (lace u p∨lace v p∨lace w p∨lace z p)→ closedSet H ({u,v,w,z,p}:Finset V)
  let terminal (a b : ℤ) (s : Bool) : Fin 3→ V :=
    ![if s then (a-1,b,false) else (a,b+1,true),
      if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)]
  let unload (W : V→ V→ℝ) (r : V→ℝ) (u : V) : Prop :=
    r u=1 ∧ ∀ v,W u v=1 ∧ W v u=1
  let isProtected (H : Finset C) (W : V→ V→ℝ) (r : V→ℝ) : Prop :=
    ∀ a b s,cellsOf (a,b,s)⊆H → unload W r (a,b,s) ∧ ∀ k,unload W r (terminal a b s k)
  let loaded (H : Finset C) (θ : V→ V→ℝ) (W : V→ V→ℝ) (r : V→ℝ) (t : ℝ) :
      Matrix (verts H) (verts H) ℂ :=
    let d : Matrix (verts H) (verts H) ℂ := Matrix.diagonal (fun i => ((r i.val)^2:ℝ))
    let A : Matrix (verts H) (verts H) ℂ := fun i j => (W i.val j.val:ℂ)*hamiltonian H θ i j
    d + (Complex.I*(t:ℂ)) • A
  let good (H : Finset C) : Prop :=
    ∀ (θ : V→ V→ℝ),(∀ u v,θ v u= -θ u v)→
    ∀ (W W' : V→ V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→
      (∀ u v,0≤ W u v)→(∀ u v,W u v≤ W' u v)→
    ∀ (r r' : V→ℝ),(∀ u,1≤ r u)→(∀ u,r u≤ r' u)→
      isProtected H W r→ isProtected H W' r'→∀ t:ℝ,0<t→
      ‖(loaded H θ W r t).det‖≤‖(loaded H (fun _ _=>0) W' r' t).det‖
  have literalRing_card (a b:ℤ):(literalRing a b).card=6 := by
    classical
    change ({(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)} : Finset (ℤ×ℤ×Bool)).card=6
    repeat' rw [Finset.card_insert_of_notMem]
    all_goals first | decide | simp <;> omega
  have selected_five_extension_card {u v w z p : V}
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

  have closedSet_restrict_present {S H : Finset (ℤ×ℤ)}
      (hsub:S⊆H) {P C : Finset V} (hC:closedSet H C)
      (hPC:P⊆C) (hP:∀ x∈P,cellsOf x⊆S)
      (hcomplete:∀ x∈C,cellsOf x⊆S → x∈P) :
      closedSet S P := by
    exact literal_restrict_present
      (fun x : V=>cellsOf x⊆H) (fun x : V=>cellsOf x⊆S)
      (fun x y : V=>(cellsOf x∩cellsOf y).card≤1)
      (fun _ hx=>hx.trans hsub) hC hPC hP hcomplete

  /- If a genuine six-center closed ring loses one center while five
  selected full centers survive, they form a closed five-center cluster
  in the smaller physical region. The proof uses the real ring cardinality,
  not any artificial boundary restriction. -/
  have closedSixRing_five_restrict {S H : Finset (ℤ×ℤ)}
      (hsub:S⊆H) {a b : ℤ} {P : Finset V}
      (hC:closedSet H (literalRing a b))
      (hPC:P⊆literalRing a b) (hP:∀ x∈P,cellsOf x⊆S) (hcard:P.card=5) :
      closedSet S P ∨ closedSet S (literalRing a b) := by
    apply literal_one_point_extension_restrict
      (fun x : V=>cellsOf x⊆H) (fun x : V=>cellsOf x⊆S)
      (fun x y : V=>(cellsOf x∩cellsOf y).card≤1)
      (fun _ hx=>hx.trans hsub) hC hPC hP
    rw [literalRing_card,hcard]

  have fiveOrRingCondition_restrict {S H : Finset (ℤ×ℤ)}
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

  have fiveOrRingCondition_select {H : Finset (ℤ×ℤ)}
      (h:fiveOrRingCondition H) (hn:¬fiveClosedCondition H) :
      ∃ a b : ℤ,closedSet H (literalRing a b) := by
    by_contra hnR
    apply hn
    intro u v w z p hu hv hw hz hp huw hvz huz huv hvw hwz hpn hpa
    rcases h u v w z p hu hv hw hz hp huw hvz huz huv hvw hwz hpn hpa with C|⟨a,b,C,_⟩
    · exact C
    · exact (hnR ⟨a,b,C⟩).elim


  have hb : ∀ H:Finset C,IsBenzenoid H → fiveClosedCondition H → good H := base
  have hr : ∀ H:Finset C,IsBenzenoid H → ∀ a b:ℤ,
      closedSet H (literalRing a b) → (∀ K:Finset C,K⊆H → K.card<H.card → IsBenzenoid K → good K) → good H :=
    ring (literal_scalar_block_transport hscalar)
  have goal (K:Finset C)(hK:IsBenzenoid K)(hScope:fiveOrRingCondition K):good K := by
    induction hn:K.card using Nat.strong_induction_on generalizing K with
    | _ n ih=>
      by_cases hc:fiveClosedCondition K
      · exact hb K hK hc
      · obtain ⟨a,b,hC⟩:=fiveOrRingCondition_select hScope hc
        exact hr K hK a b hC (fun L hsub hlt hL=>
          ih L.card (by rw [←hn];exact hlt) L hL (fiveOrRingCondition_restrict hsub hScope) rfl)
  change ∀ H:Finset C,IsBenzenoid H → fiveOrRingCondition H → ∀ θ:V→ V→ℝ,
    (∀ u v,θ v u= -θ u v) → traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)
  intro H hB P θ hθ
  have h:good H:=goal H hB P
  let W:V→ V→ℝ:=fun _ _=>1
  let r:V→ℝ:=fun _=>1
  have hc:isProtected H W r := by
    intro a b s hu
    exact ⟨by simp [unload,W,r],fun _=>by simp [unload,W,r]⟩
  have ha := literal_hamiltonian_hermitian H θ hθ
  have hz := literal_hamiltonian_hermitian H (fun _ _=>0) (by simp)
  apply spectral (verts H) _ _ ha hz
  intro t ht
  have E (ψ:V→ V→ℝ):loaded H ψ W r t⁻¹=1+(Complex.I/(t:ℂ))•hamiltonian H ψ := by
    ext i j
    simp [loaded,W,r,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,div_eq_mul_inv]
    rfl
  rw [←E θ,←E (fun _ _=>0)]
  exact h θ hθ W W (by simp [W]) (by simp [W]) (by simp [W])
    (by simp) r r (by simp [r]) (by simp) hc hc _ (inv_pos.mpr ht)


end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
