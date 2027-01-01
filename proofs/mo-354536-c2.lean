import OMAStatements.S_mo_354536_c2

/-!
极分解与有限网格插值部分改编自 @connoranderson 的 mo-354536 证明
（Open Math Agents, Apache-2.0）。下面用字的有限枚举直接计算矩阵，
并给出迹检验的反例。
-/

namespace OMA.S_mo_354536_c2
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

private lemma perm_unitary {n} (σ : Perm n) : σ.permMatrix ℂ ∈ unitary (Mat n) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (σ.permMatrix ℂ)ᴴ * σ.permMatrix ℂ=1
  rw [Matrix.conjTranspose_permMatrix,← Matrix.permMatrix_mul,mul_inv_cancel,Matrix.permMatrix_one]

private lemma adjoint_inter {n} {X A P : Mat n} (ha : A ∈ unitary (Mat n))
    (hp : P ∈ unitary (Mat n)) (h : X*A=P*X) : A*star X=star X*P := by
  have hh := congrArg star h
  simp only [star_mul] at hh
  calc
    A*star X = (A*star X)*(star P*P) := by rw [hp.1,mul_one]
    _ = A*(star X*star P)*P := by simp only [mul_assoc]
    _ = A*(star A*star X)*P := by rw [←hh]
    _ = star X*P := by rw [←mul_assoc,ha.2,one_mul]

private lemma polar {n} {A B P Q X : Mat n} (ha : A ∈ unitary (Mat n)) (hb : B ∈ unitary (Mat n))
    (hp : P ∈ unitary (Mat n)) (hq : Q ∈ unitary (Mat n))
    (hx : IsUnit X) (h₁ : X*A=P*X) (h₂ : X*B=Q*X) :
    normalize X ∈ unitary (Mat n) ∧ normalize X * A * (normalize X)ᴴ = P ∧
      normalize X * B * (normalize X)ᴴ = Q := by
  let H := star X*X
  let S := CFC.sqrt H
  have hn : 0 ≤ H := star_mul_self_nonneg X
  have hsq : S*S=H := CFC.sqrt_mul_sqrt_self H hn
  have hs : IsUnit S := (CFC.isUnit_sqrt_iff H hn).mpr (hx.star.mul hx)
  have hd := (Matrix.isUnit_iff_isUnit_det S).mp hs
  have hself : Sᴴ=S := (CFC.sqrt_nonneg H).isSelfAdjoint
  have hunit : X*S⁻¹ ∈ unitary (Mat n) := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [star_mul]
    change S⁻¹ᴴ * star X * (X*S⁻¹)=1
    rw [Matrix.conjTranspose_nonsing_inv,hself]
    calc
      S⁻¹ * star X * (X*S⁻¹) = S⁻¹*H*S⁻¹ := by simp only [H,mul_assoc]
      _ = S⁻¹*(S*S)*S⁻¹ := by rw [hsq]
      _ = 1 := by rw [←mul_assoc,S.nonsing_inv_mul hd,one_mul,S.mul_nonsing_inv hd]
  have step (A P : Mat n) (hu : A ∈ unitary (Mat n)) (hv : P ∈ unitary (Mat n)) (h : X*A=P*X) :
      (X*S⁻¹)*A=P*(X*S⁻¹) := by
    have hc : Commute H A := by
      change (star X*X)*A=A*(star X*X)
      rw [mul_assoc,h,←mul_assoc,←adjoint_inter hu hv h,mul_assoc]
    have hsc : Commute S A := by
      dsimp only [S]
      rw [CFC.sqrt_eq_cfc]
      exact hc.cfc_nnreal _
    have hci : S⁻¹*A=A*S⁻¹ := by
      calc
        S⁻¹*A = S⁻¹*(A*S)*S⁻¹ := by simp only [mul_assoc,S.mul_nonsing_inv hd,mul_one]
        _ = S⁻¹*(S*A)*S⁻¹ := by rw [hsc.eq]
        _ = A*S⁻¹ := by rw [←mul_assoc,S.nonsing_inv_mul hd,one_mul]
    rw [mul_assoc,hci,←mul_assoc,h,mul_assoc]
  have conj (D T : Mat n) (h : (X*S⁻¹)*D=T*(X*S⁻¹)) :
      (X*S⁻¹)*D*(X*S⁻¹)ᴴ=T := by
    rw [h, Matrix.mul_assoc]
    change T*((X*S⁻¹)*star (X*S⁻¹))=T
    rw [hunit.2, Matrix.mul_one]
  exact ⟨hunit, conj A P (step A P ha hp h₁), conj B Q (step B Q hb hq h₂)⟩

open MvPolynomial Finset

private noncomputable def pencil {n d : ℕ} (v : Fin d → Mat n) : MvPolynomial (Fin d) ℂ :=
  (Matrix.of (fun i j => ∑ l, MvPolynomial.X l * MvPolynomial.C (v l i j))).det

private lemma eval_pencil {n d} (v : Fin d → Mat n) (x : Fin d → ℂ) :
    MvPolynomial.eval x (pencil v) = (∑ l, x l • v l).det := by
  rw [pencil,RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.map,Matrix.sum_apply,Matrix.smul_apply]

private lemma pencil_degree {n d} (v : Fin d → Mat n) : (pencil v).totalDegree ≤ n := by
  classical
  rw [pencil,Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  refine (totalDegree_mul ..).trans ?_
  have hc (k : ℤ) : (k : MvPolynomial (Fin d) ℂ).totalDegree=0 := by
    rw [← map_intCast (C : ℂ →+* MvPolynomial (Fin d) ℂ) k,totalDegree_C]
  rw [hc,zero_add]
  refine (totalDegree_finsetProd ..).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, (1:ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.of_apply]
      apply totalDegree_finsetSum_le
      intro l _
      simpa using totalDegree_mul (X l : MvPolynomial (Fin d) ℂ) (C (v l (σ i) i))
    _ = n := by simp

private lemma sampled {n d} (v : Fin d → Mat n) : pencil v ≠ 0 ↔
    ∃ x : Fin d → Fin (n+1), (∑ i, (x i : ℂ) • v i).det ≠ 0 := by
  classical
  constructor
  · intro hp
    let S : Finset ℂ := (univ : Finset (Fin (n+1))).image (fun i : Fin (n+1) => (i.val:ℂ))
    have on_grid (z : ℂ) (hz : z∈S) : ∃ j : Fin (n+1), (j:ℂ)=z := by
      simpa only [S,mem_image,mem_univ,true_and] using hz
    have hin : Function.Injective (fun i : Fin (n+1) => (i:ℂ)) := by
      intro i j h
      change (i.val:ℂ)=(j.val:ℂ) at h
      exact Fin.ext (by exact_mod_cast h)
    have hs : S.card=n+1 := by simp [S,Finset.card_image_of_injective _ hin]
    have ne : (S.card:ℚ≥0) ≠ 0 := by rw [hs];positivity
    by_contra! h
    have vanish (x : Fin d→ℂ) (hx : x∈Fintype.piFinset (fun _ : Fin d => S)) : eval x (pencil v)=0 := by
      have he (i : Fin d) : ∃ j : Fin (n+1), (j:ℂ)=x i := by
        exact on_grid _ ((Fintype.mem_piFinset (t:=fun _ : Fin d => S) (f:=x)).mp hx i)
      choose t ht using he
      rw [eval_pencil,← funext ht]
      exact h t
    have hz := schwartz_zippel_totalDegree hp S
    rw [Finset.filter_true_of_mem vanish] at hz
    rw [Fintype.card_piFinset_const,Nat.cast_pow,div_self (pow_ne_zero d ne)] at hz
    have hdeg : (S.card:ℚ≥0) ≤ (pencil v).totalDegree := by
      simpa using (le_div_iff₀ (pos_iff_ne_zero.mpr ne)).mp hz
    have hn := pencil_degree v
    have : S.card ≤ (pencil v).totalDegree := by exact_mod_cast hdeg
    omega
  · rintro ⟨x,h⟩ hz
    have he := eval_pencil v (fun i => (x i:ℂ))
    rw [hz,map_zero] at he
    exact h he.symm


section Search
variable {n : ℕ} {R : Type} [CommRing R]

private lemma map_perm (f : R →+* ℂ) (σ : Perm n) :
    f.mapMatrix (σ.permMatrix R) = σ.permMatrix ℂ := by
  ext i j
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, apply_ite f]

private lemma mapped_unit (f : R →+* ℂ) (hf : Function.Injective f) (X : Sq n R) :
    X.det ≠ 0 ↔ IsUnit (f.mapMatrix X) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    ← RingHom.map_det, ← map_zero f, Ne, Ne, hf.eq_iff]

private lemma mapped_eq (f : R →+* ℂ) (hf : Function.Injective f)
    (X A : Sq n R) (σ : Perm n) :
    X * A = σ.permMatrix R * X ↔
    f.mapMatrix X * f.mapMatrix A = σ.permMatrix ℂ * f.mapMatrix X := by
  have hi : Function.Injective (f.mapMatrix : Sq n R → Mat n) := Matrix.map_injective hf
  rw [← hi.eq_iff, map_mul, map_mul, map_perm]

variable [DecidableEq R]

private lemma certify (f : R →+* ℂ) (hf : Function.Injective f) (a b : Sq n R)
    (ha : a.map f ∈ unitary (Mat n)) (hb : b.map f ∈ unitary (Mat n))
    (c : Ticket n) (hc : c ∈ solve a b) :
    let U := normalize ((witness a b c).map f)
    U ∈ unitary (Mat n) ∧ U * a.map f * Uᴴ = c.1.permMatrix ℂ ∧
      U * b.map f * Uᴴ = c.2.1.permMatrix ℂ := by
  have h := (Finset.mem_filter.mp hc).2
  exact polar ha hb (perm_unitary _) (perm_unitary _) ((mapped_unit f hf _).mp h.1)
    ((mapped_eq f hf _ _ _).mp h.2.1) ((mapped_eq f hf _ _ _).mp h.2.2)

private lemma compatible (f : R →+* ℂ) (a b : Sq n R) (σ τ : Perm n) (U : Mat n)
    (hA : U * f.mapMatrix a = σ.permMatrix ℂ * U)
    (hB : U * f.mapMatrix b = τ.permMatrix ℂ * U) (k : ℕ) :
    ∀ p ∈ ball a b σ τ k, U * f.mapMatrix p.2 = p.1.permMatrix ℂ * U := by
  induction k with
  | zero => simp [ball]
  | succ k ih =>
    intro p hp
    rw [ball] at hp
    rcases mem_union.mp hp with hp | hp
    · exact ih p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      simp only [step, map_mul, Matrix.permMatrix_mul]
      rw [← mul_assoc, ih q hq, mul_assoc, hA, mul_assoc]
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      simp only [step, map_mul, Matrix.permMatrix_mul]
      rw [← mul_assoc, ih q hq, mul_assoc, hB, mul_assoc]

private lemma stable (a b : Sq n R) (σ τ : Perm n)
    (hi : ∀ k, Set.InjOn Prod.fst (↑(ball a b σ τ k) : Set (Perm n × Sq n R))) :
    ball a b σ τ (n.factorial + 1) = ball a b σ τ n.factorial := by
  have bound (k : ℕ) : (ball a b σ τ k).card ≤ n.factorial := by
    rw [← card_image_of_injOn (hi k)]
    simpa only [Perm, Fintype.card_perm, Fintype.card_fin] using
      card_le_univ ((ball a b σ τ k).image Prod.fst)
  have growth (k : ℕ) : ball a b σ τ (k+1) ≠ ball a b σ τ k →
      k+1 ≤ (ball a b σ τ k).card := by
    induction k with
    | zero => simp [ball]
    | succ k ih =>
      intro h
      have ne : ball a b σ τ (k+1) ≠ ball a b σ τ k := by
        intro e
        apply h
        rw [ball, e]
        exact e
      have sub : ball a b σ τ k ⊆ ball a b σ τ (k+1) := by
        rw [ball]; exact subset_union_left
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih ne)
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm ne⟩)))
  by_contra h
  exact Nat.not_succ_le_self _ ((growth _ h).trans (bound _))

section Averaging
omit [DecidableEq R]

private def avg (s : Finset (Perm n × Sq n R)) (X : Sq n R) : Sq n R :=
  ∑ p ∈ s, (p.1⁻¹).permMatrix R * X * p.2

private lemma avg_inter (s : Finset (Perm n × Sq n R))
    (hi : Set.InjOn Prod.fst (↑s : Set (Perm n × Sq n R))) (σ : Perm n) (a : Sq n R)
    (hs : ∀ p ∈ s, step σ a p ∈ s) (X : Sq n R) :
    avg s X * a = σ.permMatrix R * avg s X := by
  have hinj : Set.InjOn (step σ a) (↑s : Set (Perm n × Sq n R)) := by
    intro p hp q hq he
    exact hi hp hq (mul_left_cancel (a := σ) (congrArg Prod.fst he))
  have hmap : Set.MapsTo (step σ a) (↑s) (↑s) := fun p hp => hs p hp
  unfold avg
  rw [Finset.sum_mul, Finset.mul_sum]
  refine sum_nbij (step σ a) hs hinj (surjOn_of_injOn_of_card_le _ hmap hinj le_rfl) ?_
  intro p _
  simp only [step, _root_.mul_inv_rev, permMatrix_mul]
  have hσ : σ.permMatrix R * (σ⁻¹).permMatrix R = 1 := by
    rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  simp only [← mul_assoc, hσ, one_mul]

private lemma combine (s : Finset (Perm n × Sq n R))
    (hi : Set.InjOn Prod.fst (↑s : Set (Perm n × Sq n R))) (σ : Perm n) (a : Sq n R)
    (hs : ∀ p ∈ s, step σ a p ∈ s) (t : Fin (n*n) → Fin (n+1)) :
    let X := ∑ i : Fin (n*n), (t i : R) • avg s (cell i)
    X * a = σ.permMatrix R * X := by
  dsimp only
  rw [Finset.sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [Matrix.smul_mul, Matrix.mul_smul, avg_inter s hi σ a hs]

private lemma cell_sum (U : Mat n) :
    ∑ i : Fin (n*n), U (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 •
      (cell i : Mat n) = U := by
  let g := fun p : Fin n × Fin n => U p.1 p.2 • single p.1 p.2 (1 : ℂ)
  change ∑ i, g (finProdFinEquiv.symm i) = U
  rw [Equiv.sum_comp, Fintype.sum_prod_type]
  simpa only [g, Matrix.smul_single, smul_eq_mul, mul_one] using
    (Matrix.matrix_eq_sum_single U).symm

private lemma span_avg (f : R →+* ℂ) (s : Finset (Perm n × Sq n R)) (U : Mat n)
    (hc : ∀ p ∈ s, U * f.mapMatrix p.2 = p.1.permMatrix ℂ * U) :
    ∑ i : Fin (n*n), U (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 •
      f.mapMatrix (avg s (cell i)) = (s.card : ℂ) • U := by
  have em (i : Fin (n*n)) : f.mapMatrix (cell i : Sq n R) = cell i := by
    rw [RingHom.mapMatrix_apply, cell, Matrix.map_single, map_one]; rfl
  simp only [avg, map_sum, map_mul, map_perm, em, Finset.smul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Nat.cast_smul_eq_nsmul ℂ, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro p hp
  have mid (c : ℂ) (L M N : Mat n) : c • (L*M*N) = L*(c • M)*N := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  simp only [mid, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [cell_sum, mul_assoc, hc p hp, ← mul_assoc, ← permMatrix_mul, mul_inv_cancel,
    permMatrix_one, one_mul]

private lemma find_grid (f : R →+* ℂ) (s : Finset (Perm n × Sq n R)) (U : Mat n)
    (hu : IsUnit U) (hs : s.Nonempty)
    (hc : ∀ p ∈ s, U * f.mapMatrix p.2 = p.1.permMatrix ℂ * U) :
    ∃ t : Fin (n*n) → Fin (n+1),
      IsUnit (f.mapMatrix (∑ i : Fin (n*n), (t i : R) • avg s (cell i))) := by
  let v := fun i : Fin (n*n) => f.mapMatrix (avg s (cell i))
  have hp : pencil v ≠ 0 := by
    intro hz
    have he := eval_pencil v (fun i => U (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
    unfold v at he
    rw [hz, map_zero, span_avg f s U hc, Matrix.det_smul] at he
    have hn : (s.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
    exact mul_ne_zero (pow_ne_zero _ hn) ((Matrix.isUnit_iff_isUnit_det U).mp hu).ne_zero he.symm
  obtain ⟨t,ht⟩ := (sampled v).mp hp
  refine ⟨t, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simp only [Nat.cast_smul_eq_nsmul, map_sum, map_nsmul, v] at ht ⊢
  exact ht


end Averaging

private lemma complete_search (f : R →+* ℂ) (hf : Function.Injective f) (a b : Sq n R)
    (h : common (a.map f) (b.map f)) : (solve a b).Nonempty := by
  obtain ⟨U,σ,τ,h₁,h₂⟩ := h
  have hi (A P : Mat n) (he : (U:Mat n)*A*(U:Mat n)ᴴ=P) : (U:Mat n)*A=P*(U:Mat n) := by
    rw [←he,Matrix.mul_assoc _ (U:Mat n)ᴴ]
    change _=_*(star (U:Mat n)*(U:Mat n))
    rw [U.prop.1,Matrix.mul_one]
  have hc := compatible f a b σ τ U (hi _ _ h₁) (hi _ _ h₂)
  have inj (k : ℕ) : Set.InjOn Prod.fst (↑(ball a b σ τ k) : Set (Perm n × Sq n R)) := by
    intro p hp q hq he
    refine Prod.ext he ?_
    have hi' : Function.Injective (f.mapMatrix : Sq n R → Mat n) := Matrix.map_injective hf
    apply hi'
    apply (Unitary.isUnit_coe (U:=U)).mul_right_inj.mp
    rw [hc k p hp, hc k q hq, show p.1 = q.1 from he]
  let s := ball a b σ τ n.factorial
  have hs : s.Nonempty := by
    have hm (k : ℕ) : (1,1) ∈ ball a b σ τ k := by
      induction k with
      | zero => simp [ball]
      | succ k ih => rw [ball]; exact mem_union_left _ ih
    exact ⟨_, hm _⟩
  have hs' : s ∪ (s.image (step σ a) ∪ s.image (step τ b)) = s := stable a b σ τ inj
  obtain ⟨t,ht⟩ := find_grid f s U (Unitary.isUnit_coe (U:=U)) hs (hc _)
  refine ⟨(σ,τ,t), mem_filter.mpr ⟨mem_univ _, (mapped_unit f hf _).mpr ht, ?_, ?_⟩⟩
  · apply combine s (inj _) σ a _ t
    intro p hp
    rw [← hs']
    exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hp))
  · apply combine s (inj _) τ b _ t
    intro p hp
    rw [← hs']
    exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hp))

end Search

section Example

private def rot : Perm 4 := Equiv.swap 0 1 * Equiv.swap 1 2
private def flip : Perm 4 := Equiv.swap 0 1 * Equiv.swap 2 3

private noncomputable def D : Mat 4 :=
  !![-1/3, 2/3, 2/3, 0;
      2/3,-1/3, 2/3, 0;
      2/3, 2/3,-1/3, 0;
      0,   0,   0,   1]

private noncomputable def T : Mat 4 :=
  !![0,1,0,0; 0,0,1,0; 1,0,0,0; 0,0,0,1]

private noncomputable def L : Mat 4 :=
  !![2,0,1,0; 0,2,1,0; 0,1,-1,1; 0,-1,1,1]

private lemma rot_eq : rot.permMatrix ℂ = T := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma flip_eq : flip.permMatrix ℂ =
    !![0,1,0,0; 1,0,0,0; 0,0,0,1; 0,0,1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma dstar : Dᴴ = D := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [D, Matrix.conjTranspose_apply]

private lemma dsq : D * D = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [D, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private lemma dunit : D ∈ unitary (Mat 4) := by
  change Dᴴ * D = 1 ∧ D * Dᴴ = 1
  rw [dstar]
  exact ⟨dsq, dsq⟩

private lemma d_individual : individually D := by
  have hl : IsUnit L := by
    let Y : Mat 4 := !![1/2,-1/6,1/6,-1/6; 0,1/3,1/6,-1/6;
                        0,1/3,-1/3,1/3; 0,0,1/2,1/2]
    have hy : L * Y = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [L,Y,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hz
    have he := congrArg Matrix.det hy
    rw [Matrix.det_mul,hz,zero_mul,Matrix.det_one] at he
    exact zero_ne_one he
  have h : L * D = flip.permMatrix ℂ * L := by
    rw [flip_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [L,D,Matrix.mul_apply,Fin.sum_univ_succ]
  have h' := polar dunit dunit (perm_unitary flip) (perm_unitary flip) hl h h
  exact ⟨⟨normalize L,h'.1⟩,flip,h'.2.1⟩

private lemma tunit : T ∈ unitary (Mat 4) := rot_eq ▸ perm_unitary rot

private lemma tstar : Tᴴ = T * T := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [T,Matrix.conjTranspose_apply,Matrix.mul_apply,Fin.sum_univ_succ]

private lemma dt : D * T = T * D := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [D,T,Matrix.mul_apply,Fin.sum_univ_succ]

private lemma trDT : (D * T).trace = 3 := by
  norm_num [D,T,Matrix.trace,Matrix.diag,Fin.sum_univ_succ,Matrix.mul_apply]

private lemma no_three (σ : Perm 4) : (σ.permMatrix ℂ).trace ≠ 3 := by
  have e : Function.fixedPoints σ = (↑(σ.supportᶜ) : Set (Fin 4)) := by
    ext i
    simp [Function.fixedPoints,Function.IsFixedPt]
  rw [Matrix.trace_permutation, e, Set.ncard_coe_finset]
  intro h
  have h' : (σ.supportᶜ).card = 3 := by exact_mod_cast h
  have hs := Finset.card_add_card_compl σ.support
  rw [Fintype.card_fin] at hs
  exact σ.card_support_ne_one (by omega)

private lemma passes : serreTest D T := by
  classical
  let S : Finset (Mat 4) := {1, D, T, T*T, D*T, D*(T*T)}
  have td (X : Mat 4) : T * (D * X) = D * (T * X) := by
    rw [← mul_assoc, ← dt, mul_assoc]
  have dd (X : Mat 4) : D * (D * X) = X := by rw [← mul_assoc, dsq, one_mul]
  have cube : T * (T*T) = 1 := by
    rw [← tstar]
    exact tunit.2
  have dclosed : ∀ M ∈ S, D * M ∈ S := by
    intro M h
    simp only [S, mem_insert, mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [S, dd, dsq]
  have tclosed : ∀ M ∈ S, T * M ∈ S := by
    intro M h
    simp only [S, mem_insert, mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [S, td, ← dt, cube]
  refine ⟨S, by simp [S], Finset.card_le_six.trans (by decide), ?_⟩
  intro M h
  refine ⟨dclosed M h, tclosed M h, by rw [dstar]; exact dclosed M h,
    by rw [tstar,mul_assoc]; exact tclosed _ (tclosed M h), ?_⟩
  have trT : T.trace = 1 := by norm_num [T,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
  simp only [S,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨4, by simp⟩
  · exact ⟨0, by norm_num [D,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]⟩
  · exact ⟨1, by rw [trT, Nat.cast_one]⟩
  · exact ⟨1, by rw [← tstar, trace_conjTranspose,trT,star_one,Nat.cast_one]⟩
  · exact ⟨3, by norm_num [trDT]⟩
  · refine ⟨3, ?_⟩
    rw [← tstar, trace_mul_comm, ← dstar, ← conjTranspose_mul, trace_conjTranspose, trDT]
    norm_num

private lemma impossible : ¬ common D T := by
  rintro ⟨U,σ,τ,hD,hT⟩
  have hu : (U : Mat 4)ᴴ * (U : Mat 4) = 1 := U.prop.1
  apply no_three (τ * σ)
  rw [permMatrix_mul, ← hD, ← hT, mul_assoc, ← mul_assoc (U : Mat 4)ᴴ,
    ← mul_assoc (U : Mat 4)ᴴ, hu, one_mul, ← mul_assoc,
    Matrix.trace_mul_cycle, ← mul_assoc, hu, one_mul, trDT]

end Example

private lemma decision (n : ℕ) (R : Type) [CommRing R] [DecidableEq R] (f : R →+* ℂ)
    (hf : Function.Injective f) (a b : Sq n R)
    (ha : a.map f ∈ unitary (Mat n)) (hb : b.map f ∈ unitary (Mat n)) :
    (solve a b).Nonempty ↔ common (a.map f) (b.map f) := by
  refine ⟨?_, complete_search f hf a b⟩
  rintro ⟨c,hc⟩
  have h := certify f hf a b ha hb c hc
  exact ⟨⟨_,h.1⟩,c.1,c.2.1,h.2⟩

end OMA.S_mo_354536_c2

open OMA.S_mo_354536_c2

theorem OMA.solution : type_of% @OMA.S_mo_354536_c2.main := by
  constructor
  · intro n R _ _ f hf a b A B ha hb _ _
    exact ⟨decision n R f hf a b ha hb, certify f hf a b ha hb⟩
  · refine ⟨D,T,dunit,tunit,d_individual,?_,passes,impossible⟩
    exact ⟨1,rot,by simp [rot_eq]⟩
