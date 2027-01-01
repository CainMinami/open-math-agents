import OMAStatements.S_mo_345230_c2

open OMA.S_mo_345230_c2 Finset MvPolynomial

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

omit [Fintype K] in
private theorem scale_eval {f : MvPolynomial (Fin (n+1)) K} {d : ℕ}
    (hf : f.IsHomogeneous d) (a : K) (x : Fin (n+1) → K) :
    eval (a • x) f = a ^ d * eval x f := by
  rw [eval_eq, eval_eq, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hd : ∑ i ∈ m.support, m i = d := by
    change m.degree = d
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, hd]
  ring

private theorem invert (χ : MulChar K ℂ) (e : ℂ) (ψ : AddChar K ℂ)
    (hp : ψ.IsPrimitive) (x : K) :
    (Fintype.card K : ℂ) * value χ e x =
      ∑ y : K, ψ (y * x) * (gaussSum χ (ψ.mulShift (-y)) + e) := by
  classical
  have h (y : K) : gaussSum χ (ψ.mulShift (-y)) + e =
      ∑ z : K, value χ e z * ψ (-y * z) := by
    unfold gaussSum
    simp only [AddChar.mulShift_apply]
    rw [← add_sum_erase _ _ (mem_univ (0 : K)), ← add_sum_erase _ (fun z => value χ e z * ψ (-y * z)) (mem_univ (0 : K))]
    simp only [MulChar.map_zero, zero_add, mul_zero, AddChar.map_zero_eq_one,
      mul_one, value]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun z hz => by rw [if_neg (mem_erase.mp hz).1]
  simp_rw [h, mul_sum]
  rw [sum_comm]
  have aux (y z : K) : ψ (y * x) * (value χ e z * ψ (-y * z)) =
      value χ e z * ψ (y * (x - z)) := by
    rw [mul_left_comm, ← AddChar.map_add_eq_mul, mul_sub, neg_mul, sub_eq_add_neg]
  simp_rw [aux, ← mul_sum, fun z => AddChar.sum_mulShift (x - z) hp, sub_eq_zero]
  simp [mul_comm]

private theorem invert_all (χ : Fin (n+1) → MulChar K ℂ) (e : Fin (n+1) → ℂ)
    (ψ : AddChar K ℂ) (hp : ψ.IsPrimitive) (x : Fin (n+1) → K) :
    (Fintype.card K : ℂ) ^ (n+1) * (∏ i, value (χ i) (e i) (x i)) =
      ∑ y : Fin (n+1) → K, ψ (∑ i, y i * x i) *
        ∏ i, (gaussSum (χ i) (ψ.mulShift (-y i)) + e i) := by
  classical
  have ph (y : Fin (n+1) → K) (s : Finset (Fin (n+1))) :
      ψ (∑ i ∈ s, y i * x i) = ∏ i ∈ s, ψ (y i * x i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]
  have hc : (Fintype.card K : ℂ) ^ (n+1) =
      ∏ _i : Fin (n+1), (Fintype.card K : ℂ) := by simp
  rw [hc, ← prod_mul_distrib]
  simp_rw [fun i => invert (χ i) (e i) ψ hp (x i)]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun y _ => by rw [prod_mul_distrib, ph]

private theorem scale_mem (V : Presentation K n) (a : K) (x : Fin (n+1) → K)
    (hx : x ∈ cone V) : a • x ∈ cone V := by
  classical
  simp only [cone, mem_filter, mem_univ, true_and] at hx ⊢
  intro f hf
  obtain ⟨d, hd⟩ := V.graded f hf
  rw [scale_eval hd, hx f hf, mul_zero]

private theorem coneSpectrum (V : Presentation K n) (ψ : AddChar K ℂ) (hp : ψ.IsPrimitive)
    (y : Fin (n+1) → K) :
    ((Fintype.card K : ℂ) - 1) * (∑ x ∈ cone V, ψ (∑ i, y i * x i)) =
      (Fintype.card K : ℂ) * sectionCount V y - (cone V).card := by
  classical
  let L := fun x : Fin (n+1) → K => ∑ i, y i * x i
  let S := ∑ x ∈ cone V, ψ (L x)
  have hs (a : K) : (∑ x ∈ cone V, ψ (a * L x)) =
      if a = 0 then ((cone V).card : ℂ) else S := by
    split_ifs with ha
    · simp [ha]
    refine sum_nbij' (fun x => a • x) (fun x => a⁻¹ • x)
      (fun x hx => scale_mem V a x hx) (fun x hx => scale_mem V a⁻¹ x hx)
      (fun x _ => inv_smul_smul₀ ha x) (fun x _ => smul_inv_smul₀ ha x) ?_
    intro x _
    simp only [L, mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm a]
  have h : (∑ a : K, ∑ x ∈ cone V, ψ (a * L x)) =
      (Fintype.card K : ℂ) * sectionCount V y := by
    rw [sum_comm]
    simp_rw [fun x => AddChar.sum_mulShift (L x) hp]
    simp only [apply_ite Nat.cast, Nat.cast_zero]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  simp_rw [hs] at h
  rw [← add_sum_erase _ _ (mem_univ (0 : K)), if_pos rfl] at h
  rw [sum_congr (s₂ := univ.erase (0 : K)) (g := fun _ => S) rfl
    (fun i hi => if_neg (mem_erase.mp hi).1), sum_const, nsmul_eq_mul,
    card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (Fintype.card_pos), Nat.cast_one] at h
  exact eq_sub_of_add_eq (by rw [add_comm]; exact h)

theorem OMA.solution : type_of% @OMA.S_mo_345230_c2.main := by
  classical
  intro K _ _ n V χ e _ ψ hp
  dsimp only
  rw [mul_assoc, mul_sum (s := cone V)]
  simp_rw [fun x => invert_all χ e ψ hp x]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul, ← mul_assoc, coneSpectrum V ψ hp y]
