import OMAStatements.S_mo_120030_c2
noncomputable section
open Finset hiding diag
open OMA.S_mo_120030_c2
variable {n k : ℕ}
lemma eval_eq (F : T n k) (v : Fin k → V n) : F v = ∑ w, coeff F w * ∏ i, v i (w i) :=
  (congrArg F <| funext fun i => pi_eq_sum_univ (v i)).trans <| (F.map_sum _).trans <|
    sum_congr rfl fun _ _ => (F.map_smul_univ _ _).trans (mul_comm _ _)
lemma expand_basis (c : Word n k → ℤ) (w : Word n k) : expand c (basis ∘ w) = c w := by
  simp [expand, basis, Fintype.prod_boole, ← funext_iff]
lemma onto : Function.Surjective (@wt n k) := fun a =>
  let ⟨w, _, h⟩ := mem_image.1 a.2
  ⟨w, Subtype.ext h⟩
lemma coeff_rep (F : S n k) (w : Word n k) : coeff F.1 (onto (wt w)).choose = coeff F.1 w := by
  have hc (j) : Fintype.card {i // w i = j} = Fintype.card {i // (onto (wt w)).choose i = j} := by
    simp only [Fintype.card_subtype]
    exact congrArg (·.1 j) (onto (wt w)).choose_spec.symm
  exact (F.2 (.ofFiberEquiv fun j => Fintype.equivOfCardEq (hc j)) _).symm.trans
    (congrArg (coeff F.1) <| funext <| Equiv.ofFiberEquiv_map _)
def rep (n k : ℕ) : Representation ℤ (AutV n) (S n k) where
  toFun g :=
    { toFun := fun F => ⟨subst g⁻¹ F.1, fun e v => F.2 e fun i => g⁻¹ (v i)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' _ _ := rfl
def coordEquiv (n k : ℕ) : S n k ≃ₗ[ℤ] Forms n k :=
  .ofBijective
    { toFun := fun F a => coeff F.1 (onto a).choose
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨fun F G h => Subtype.ext <| MultilinearMap.ext fun v => by
      have : coeff F.1 = coeff G.1 := funext fun w =>
        (coeff_rep F w).symm.trans <| (congrFun h _).trans (coeff_rep G w)
      rw [eval_eq F.1, this, ← eval_eq],
     fun d => ⟨⟨expand fun w => d (wt w), fun e v => by
        simp [expand]
        refine Fintype.sum_equiv (e.arrowCongr (.refl _)) _ _ fun w => congr_arg₂ (· * ·)
          (congrArg d <| Subtype.ext <| funext fun _ => ?_) (Fintype.prod_equiv e _ _ <| by simp)
        simp only [wt, weight]
        exact card_equiv e (by simp)⟩,
      funext fun a => by simp [coeff, expand_basis, (onto a).choose_spec]⟩⟩
def pairing (n k : ℕ) : Forms n k ≃ₗ[ℤ] Module.Dual ℤ (S n k) :=
  (dotProductEquiv ℤ (A n k)).trans (coordEquiv n k).dualMap
lemma pair_sum (c : Word n k → ℤ) (F : S n k) :
    pairing n k (fiberSum c) F = ∑ w, c w * coeff F.1 w := by
  change ∑ a, fiberSum c a * coordEquiv n k F a = _
  rw [← sum_fiberwise univ wt]
  exact sum_congr rfl fun a _ => .trans (sum_mul _ _ _) <|
    sum_congr rfl fun w hw => (mem_filter.1 hw).2 ▸ congrArg (c w * ·) (coeff_rep F w)
lemma transform (g : AutV n) (H : T n k) :
    pairing n k (fiberSum (coeff (subst (tr g) H))) =
      (rep n k).dual g (pairing n k (fiberSum (coeff H))) := by
  have entry (i j) : tr g (basis i) j = g (basis j) i := by
    change basis i ⬝ᵥ g (Pi.single j 1) = _
    rw [← show basis j = Pi.single j 1 by ext; simp [basis, Pi.single_apply, eq_comm]]
    simp [dotProduct, basis]
  refine LinearMap.ext fun F => ?_
  change _ = pairing n k (fiberSum (coeff H)) (rep n k g⁻¹ F)
  rw [pair_sum, pair_sum]
  change ∑ w, H (fun i => tr g (basis (w i))) * coeff F.1 w =
    ∑ w, coeff H w * F.1 (fun i => g (basis (w i)))
  simp only [eval_eq H, eval_eq F.1, sum_mul, mul_sum, entry]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma diag_eq (F : S n k) (a : A n k) : diag F a = (fiber a).card * coordEquiv n k F a :=
  (sum_eq_card_nsmul fun w hw => (mem_filter.1 hw).2 ▸ (coeff_rep F w).symm).trans (nsmul_eq_mul _ _)
theorem OMA.solution : type_of% @OMA.S_mo_120030_c2.main := by
  intro n k
  have := Module.equiv (coordEquiv n k).symm
  refine ⟨rep n k, pairing n k, Module.evalEquiv ℤ (S n k), fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun b => ?_, pair_sum, transform, fun g F => transform g F.1,
    fun H x => ?_, fun F G h => ?_, fun b => ⟨fun ⟨F, h⟩ a => h ▸ ⟨_, diag_eq F a⟩, fun h => ?_⟩⟩
  · choose r hr using @onto n k
    refine ⟨fun w => if w = r (wt w) then b (wt w) else 0, funext fun a => ?_⟩
    rw [fiberSum, sum_eq_single (r a)] <;> simp +contextual [fiber, hr]
  · rw [eval_eq H, ← sum_fiberwise univ wt]
    refine sum_congr rfl fun a _ => .trans (sum_congr rfl fun w hw => ?_) (sum_mul _ _ _).symm
    rw [← (mem_filter.1 hw).2, ← prod_fiberwise' univ w x]
    simp [wt, weight]
  · refine (coordEquiv n k).injective (funext fun a => ?_)
    obtain ⟨w, hw⟩ := onto a
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨w, ?_⟩))
      (by simpa only [diag_eq] using congrFun h a)
    simp [fiber, hw]
  · choose d hd using h
    exact ⟨(coordEquiv n k).symm d, funext fun a => by rw [diag_eq, LinearEquiv.apply_symm_apply, ← hd]⟩
end
