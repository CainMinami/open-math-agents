import OMAStatements.S_mo_120030_c2
open Finset hiding diag
open OMA.S_mo_120030_c2
lemma expand_apply {n k} (c : Word n k → ℤ) (v : Fin k → V n) : expand c v = ∑ w, c w * ∏ i, v i (w i) := by
  simp [expand]
lemma expand_basis {n k} (c : Word n k → ℤ) (w : Word n k) : expand c (basis ∘ w) = c w := by
  classical
  rw [expand_apply, sum_eq_single w]
  · simp [basis]
  · intro u _ huw
    have ⟨i, hi⟩ : ∃ i, w i ≠ u i := by
      by_contra! h
      exact huw (funext h).symm
    have hz : (∏ j : Fin k, (basis ∘ w) j (u j)) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [basis, hi])
    rw [hz, mul_zero]
  · simp
lemma expand_repr {n k} (F : T n k) : expand (fun w => F (basis ∘ w)) = F := by
  classical
  apply MultilinearMap.ext
  intro v
  rw [expand_apply]
  conv_rhs => rw [show v = fun i => ∑ j : Fin n, v i j • basis j from by
    funext i l
    simp [basis, Finset.sum_apply, zsmul_eq_mul, mul_ite, sum_ite_eq']]
  rw [F.map_sum]
  apply sum_congr rfl
  intro w _
  rw [F.map_smul_univ]
  exact mul_comm _ _
lemma onto {n k} : Function.Surjective (@wt n k) := by
  intro a
  obtain ⟨w, _, h⟩ := mem_image.1 a.2
  exact ⟨w, Subtype.ext h⟩
lemma perm_weight {n k} (w : Word n k) (e : Equiv.Perm (Fin k)) : wt (w ∘ e) = wt w := by
  apply Subtype.ext
  funext j
  change (univ.filter (fun i => w (e i) = j)).card = (univ.filter (fun i => w i = j)).card
  apply card_bij (fun i _ => e i)
  · simp
  · intro a _ b _ h
    exact e.injective h
  · intro b hb
    exact ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩
lemma weight_perm {n k} (u w : Word n k) (h : wt u = wt w) : ∃ e : Equiv.Perm (Fin k), u = w ∘ e := by
  classical
  have hc (j : Fin n) : Fintype.card {i // u i = j} = Fintype.card {i // w i = j} := by
    simpa [wt, weight, Fintype.card_subtype] using congrArg (fun a : A n k => a.1 j) h
  let E (j : Fin n) := Fintype.equivOfCardEq (hc j)
  let e : Fin k ≃ Fin k := (Equiv.sigmaFiberEquiv u).symm.trans ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv w))
  exact ⟨e, funext fun i => ((E (u i) ⟨i, rfl⟩).2).symm⟩
lemma symm_coeff {n k} (c : Word n k → ℤ) : Symm (expand c) ↔ ∃ d : A n k → ℤ, ∀ w, c w = d (wt w) := by
  classical
  constructor
  · intro h
    choose r hr using @onto n k
    refine ⟨fun a => c (r a), fun w => ?_⟩
    obtain ⟨e, he⟩ := weight_perm w (r (wt w)) (hr (wt w)).symm
    have H := h e (basis ∘ r (wt w))
    change expand c (basis ∘ (r (wt w) ∘ e)) = _ at H
    rw [← he, expand_basis, expand_basis] at H
    exact H
  · rintro ⟨d, hd⟩ e v
    simp only [expand_apply]
    apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin n)))
    intro w
    change c w * (∏ i, v (e i) (w i)) = c (w ∘ e.symm) * (∏ i, v i (w (e.symm i)))
    rw [hd w, hd (w ∘ e.symm), perm_weight]
    congr 1
    exact Fintype.prod_equiv e _ _ (by simp)
lemma fiber_diag {n k} (c : Word n k → ℤ) (x : V n) : expand c (fun _ => x) = ∑ a : A n k, fiberSum c a * ∏ j, x j ^ a.1 j := by
  classical
  rw [expand_apply, ← sum_fiberwise univ wt]
  apply sum_congr rfl
  intro a _
  rw [fiberSum, sum_mul]
  apply sum_congr rfl
  intro w hw
  rw [← (mem_filter.1 hw).2]
  congr 1
  rw [← prod_fiberwise univ w]
  apply prod_congr rfl
  intro j _
  rw [prod_congr rfl (fun i hi => congrArg x (mem_filter.1 hi).2)]
  simp [wt, weight]
lemma fiber_const {n k} (d : A n k → ℤ) (a : A n k) : fiberSum (fun w => d (wt w)) a = ((fiber a).card : ℤ) * d a := by
  classical
  calc
    _ = ∑ _w ∈ fiber a, d a := sum_congr rfl (fun w hw => congrArg d (mem_filter.1 hw).2)
    _ = _ := by simp

noncomputable section
variable {n k : ℕ}
def act (g : AutV n) : S n k →ₗ[ℤ] S n k where
  toFun F := ⟨subst g⁻¹ F.val, fun e v => F.property e (fun i => g⁻¹ (v i))⟩
  map_add' _ _ := by apply Subtype.ext; apply MultilinearMap.ext; intro; rfl
  map_smul' _ _ := by apply Subtype.ext; apply MultilinearMap.ext; intro; rfl

def rep (n k : ℕ) : Representation ℤ (AutV n) (S n k) where
  toFun := act
  map_one' := by
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    apply MultilinearMap.ext
    intro v
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    apply MultilinearMap.ext
    intro v
    rfl

lemma entry (g : AutV n) (i j : Fin n) : tr g (basis i) j = g (basis j) i := by
  change dotProduct (basis i) (g (LinearMap.single ℤ (fun _ : Fin n => ℤ) j 1)) = _
  have h : LinearMap.single ℤ (fun _ : Fin n => ℤ) j 1 = basis j := by
    ext l
    simp [basis, Pi.single_apply, eq_comm]
  rw [h]
  simp [dotProduct, basis, ite_mul]

lemma coords (F : S n k) : ∃ d : Forms n k, ∀ w, coeff F.val w = d (wt w) :=
  (symm_coeff (coeff F.val)).mp (by rw [show expand (coeff F.val) = F.val from expand_repr _]; exact F.property)

def coordEquiv (n k : ℕ) : S n k ≃ₗ[ℤ] Forms n k := by
  let r := fun a : A n k => Classical.choose (onto a)
  have hr (a : A n k) : wt (r a) = a := Classical.choose_spec (onto a)
  let f : S n k →ₗ[ℤ] Forms n k :=
    { toFun := fun F a => coeff F.val (r a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective f
  constructor
  · intro F G h
    obtain ⟨d, hd⟩ := coords F
    obtain ⟨b, hb⟩ := coords G
    have eq (a : A n k) : d a = b a := by
      have H : coeff F.val (r a) = coeff G.val (r a) := congrFun h a
      rwa [hd, hb, hr] at H
    apply Subtype.ext
    calc
      F.val = expand (coeff F.val) := (expand_repr _).symm
      _ = expand (coeff G.val) := by congr 1; funext w; rw [hd, hb, eq]
      _ = G.val := expand_repr _
  · intro d
    refine ⟨⟨expand (fun w => d (wt w)), (symm_coeff _).2 ⟨d, fun _ => rfl⟩⟩, ?_⟩
    funext a
    change expand (fun w => d (wt w)) (basis ∘ r a) = d a
    rw [expand_basis, hr]

lemma coord_eq (F : S n k) (w : Word n k) :
    coordEquiv n k F (wt w) = coeff F.val w := by
  change coeff F.val (Classical.choose (onto (wt w))) = _
  obtain ⟨d, hd⟩ := coords F
  rw [hd, hd, Classical.choose_spec (onto (wt w))]

def pairing (n k : ℕ) : Forms n k ≃ₗ[ℤ] Module.Dual ℤ (S n k) :=
  (dotProductEquiv ℤ (A n k)).trans (coordEquiv n k).dualMap

lemma pair_sum (c : Word n k → ℤ) (F : S n k) :
    pairing n k (fiberSum c) F = ∑ w, c w * coeff F.val w := by
  change (∑ a, fiberSum c a * coordEquiv n k F a) = _
  rw [← sum_fiberwise univ wt (fun w => c w * coeff F.val w)]
  apply sum_congr rfl
  intro a _
  rw [fiberSum, sum_mul]
  apply sum_congr rfl
  intro w hw
  rw [← (mem_filter.1 hw).2, coord_eq]

lemma transform (g : AutV n) (H : T n k) :
    pairing n k (fiberSum (coeff (subst (tr g) H))) =
      (rep n k).dual g (pairing n k (fiberSum (coeff H))) := by
  apply LinearMap.ext
  intro F
  change _ = pairing n k (fiberSum (coeff H)) (rep n k g⁻¹ F)
  rw [pair_sum, pair_sum]
  have ex (M : T n k) (v : Fin k → V n) :
      M v = ∑ w, coeff M w * ∏ i, v i (w i) := by
    rw [← expand_apply]
    exact congrArg (fun L : T n k => L v) (expand_repr M).symm
  change (∑ w, H (fun i => tr g (basis (w i))) * coeff F.val w) =
    ∑ w, coeff H w * F.val (fun i => (g⁻¹)⁻¹ (basis (w i)))
  simp only [inv_inv, ex H, ex F.val, sum_mul, mul_sum, entry]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro u _
  ring

lemma diag_eq (F : S n k) (a : A n k) :
    diag F a = ((fiber a).card : ℤ) * coordEquiv n k F a := by
  unfold diag
  rw [show coeff F.val = fun w => coordEquiv n k F (wt w) from
    funext fun w => (coord_eq F w).symm, fiber_const]

theorem OMA.solution : type_of% @OMA.S_mo_120030_c2.main := by
  classical
  intro n k
  let _ : Module.IsReflexive ℤ (S n k) := Module.equiv (coordEquiv n k).symm
  refine ⟨rep n k, pairing n k, Module.evalEquiv ℤ (S n k), fun _ _ => rfl,
    fun _ _ => rfl, ?_, ?_, pair_sum, transform, ?_, ?_, ?_, ?_⟩
  · intro g F
    apply LinearMap.ext
    intro L
    change L (rep n k g F) = L (rep n k (g⁻¹)⁻¹ F)
    rw [inv_inv]
  · intro b
    choose r hr using @onto n k
    refine ⟨fun w => if w = r (wt w) then b (wt w) else 0, ?_⟩
    funext a
    unfold fiberSum
    rw [sum_eq_single (r a)]
    · simp [hr]
    · intro w hw h
      rw [(mem_filter.1 hw).2, if_neg h]
    · simp [fiber, hr]
  · intro g F
    change pairing n k (fiberSum (coeff (subst ((tr g)⁻¹)⁻¹ F.val))) = _
    rw [inv_inv]
    exact transform g F.val
  · intro H x
    have h := fiber_diag (coeff H) x
    rwa [show expand (coeff H) = H from expand_repr H] at h
  · intro F G h
    apply (coordEquiv n k).injective
    funext a
    obtain ⟨w, hw⟩ := onto a
    have hp : 0 < (fiber a).card := card_pos.mpr ⟨w, by simp [fiber, hw]⟩
    have he := congrFun h a
    rw [diag_eq, diag_eq] at he
    exact mul_left_cancel₀ (by positivity : ((fiber a).card : ℤ) ≠ 0) he
  · intro b
    constructor
    · rintro ⟨F, rfl⟩ a
      rw [diag_eq]
      exact dvd_mul_right _ _
    · intro h
      choose d hd using h
      refine ⟨(coordEquiv n k).symm d, ?_⟩
      funext a
      rw [diag_eq, LinearEquiv.apply_symm_apply, ← hd]
end
