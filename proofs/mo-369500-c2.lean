import OMAStatements.S_mo_369500_c2

open scoped Pointwise
open Finset
namespace OMA.S_mo_369500_c2
variable {p n : ℕ} [hp : Fact p.Prime]

private def upper : Submonoid (GLp p n) where
  carrier := {x | Unitriangular x}
  one_mem' := fun i j _ => Matrix.one_apply
  mul_mem' := by
    intro a b ha hb i j h
    change (a.val * b.val) i j = _
    rw [Matrix.mul_apply, sum_eq_single i]
    · rw [ha i i le_rfl, hb i j h, if_pos rfl, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hki | hik
      · rw [ha i k hki.le, if_neg hk.symm, zero_mul]
      · have hjk := h.trans_lt hik
        rw [hb k j hjk.le, if_neg hjk.ne', mul_zero]
    · simp

private def U : Subgroup (GLp p n) where
  toSubmonoid := upper
  inv_mem' := by
    intro a ha
    change a⁻¹ ∈ upper
    rw [← one_mul a⁻¹, ← pow_one a, ← pow_orderOf_eq_one a, ← pow_sub a (orderOf_pos a)]
    exact pow_mem ha _

private abbrev Entries (p n : ℕ) := (j : Fin n) → ↥(Iio j) → ZMod p

private def fill (f : Entries p n) : Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun i j => if h : i < j then f j ⟨i, mem_Iio.mpr h⟩ else if i = j then 1 else 0

private theorem fill_det (f : Entries p n) : (fill f).det = 1 := by
  have ht : (fill f).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [fill, h.not_gt, h.ne']
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [fill]

private noncomputable def entriesEquiv : ↥(U (p := p) (n := n)) ≃ Entries p n where
  toFun a j i := a.val.val i.val j
  invFun f := ⟨Matrix.GeneralLinearGroup.mk'' (fill f) (by rw [fill_det]; exact isUnit_one),
    by
      intro i j h
      change fill f i j = _
      simp [fill, h.not_gt]⟩
  left_inv a := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    change fill (fun j i => a.val.val i.val j) i j = a.val.val i j
    by_cases h : i < j
    · simp [fill, h]
    · simp [fill, h, show a.val.val i j = _ from a.property i j (le_of_not_gt h)]
  right_inv f := by
    funext j i
    change fill f i.val j = _
    simp [fill, mem_Iio.mp i.property]

private theorem card_U :
    Nat.card (U (p := p) (n := n)) = ∏ i : Fin n, p ^ i.val := by
  rw [Nat.card_congr entriesEquiv, Nat.card_eq_fintype_card]
  unfold Entries
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card, Fin.card_Iio]

private theorem sylow_U : ∃ P : Sylow p (GLp p n), P.toSubgroup = U := by
  have hcard := card_U (p := p) (n := n)
  have hgroup : IsPGroup p (U (p := p) (n := n)) := by
    rw [Finset.prod_pow_eq_pow_sum] at hcard
    exact IsPGroup.of_card hcard
  refine ⟨hgroup.toSylow ?_, rfl⟩
  have hi : (U (p := p) (n := n)).index = ∏ i : Fin n, (p ^ (n - i.val) - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥(U (p := p) (n := n))))
    rw [Subgroup.card_mul_index, hcard, ← prod_mul_distrib, Matrix.card_GL_field, ZMod.card]
    apply prod_congr rfl
    intro i _
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le i.isLt.le]
  rw [hi, Prime.dvd_finsetProd_iff hp.out.prime]
  rintro ⟨i, _, h⟩
  have hd : p ∣ p ^ (n - i.val) := dvd_pow_self _ (Nat.sub_pos_of_lt i.isLt).ne'
  exact hp.out.not_dvd_one ((Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hp.out.pos) hd).mp h)

private def adapted (A : Elementary p n) (g : GLp p n) : Prop :=
  A.val ≤ MulAut.conj g • U

private theorem bases_eq (A : Elementary p n) :
    bases A = Nat.card {g // adapted A g} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl _)
  intro g
  change _ ↔ A.val ≤ MulAut.conj g • U
  constructor
  · intro h x hx
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
    simpa only [MulAut.smul_def, MulAut.conj_apply, inv_inv] using
      (show g⁻¹ * x * g ∈ U from h x hx)
  · intro h x hx
    have hh := h hx
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv] at hh
    change g⁻¹ * x * g ∈ U
    simpa only [MulAut.smul_def, MulAut.conj_apply, inv_inv] using hh

private theorem bases_pos (A : Elementary p n) : 0 < bases A := by
  obtain ⟨P, hP⟩ := sylow_U (p := p) (n := n)
  obtain ⟨e⟩ := A.property
  have hc : Nat.card A.val = p ^ 2 := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (ZMod p × ZMod p) = _
    rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, pow_two]
  obtain ⟨Q, hQ⟩ := (show IsPGroup p A.val from IsPGroup.of_card hc).exists_le_sylow
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GLp p n) P Q
  rw [bases_eq]
  apply Nat.card_pos_iff.mpr
  rw [Sylow.coe_subgroup_smul, hP] at hQ
  exact ⟨⟨⟨g, hQ⟩⟩, inferInstance⟩

private def transport (g : GLp p n) : Elementary p n ≃ Elementary p n :=
  Equiv.subtypeEquiv (MulAction.toPerm (MulAut.conj g)) fun A => by
    let e := Subgroup.equivSMul (MulAut.conj g) A
    exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

private theorem bases_transport (g : GLp p n) (A : Elementary p n) :
    bases (transport g A) = bases A := by
  rw [bases_eq, bases_eq]
  symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.mulLeft g)
  intro k
  change (A.val ≤ MulAut.conj k • U) ↔
    MulAut.conj g • A.val ≤ MulAut.conj (g * k) • U
  rw [map_mul, mul_smul, Subgroup.pointwise_smul_le_pointwise_smul_iff]

open scoped Classical in
private theorem weighted [Fintype (Elementary p n)] [Fintype (LocalE p n)] (f : ℕ → ℚ) :
    (∑ A : Elementary p n, (bases A : ℚ) * f (bases A)) =
      (Nat.card (GLp p n) : ℚ) * ∑ A : LocalE p n, f (bases A.val) := by
  classical
  let _ : Fintype (GLp p n) := Fintype.ofFinite _
  calc
    _ = ∑ A : Elementary p n, ∑ g : GLp p n, if adapted A g then f (bases A) else 0 := by
      apply sum_congr rfl
      intro A _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 2
      rw [bases_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = ∑ _g : GLp p n, ∑ A : LocalE p n, f (bases A.val) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro g _
      rw [← Equiv.sum_comp (transport g)]
      let s := univ.filter fun A : Elementary p n => ∀ x ∈ A.val, Unitriangular x
      have hs : ∀ A : Elementary p n, A ∈ s ↔ ∀ x ∈ A.val, Unitriangular x :=
        fun A => by simp [s]
      rw [← sum_subtype s hs (fun A => f (bases A)), show s = _ from rfl, sum_filter]
      apply sum_congr rfl
      intro A _
      have ha : adapted (transport g A) g ↔ ∀ x ∈ A.val, Unitriangular x :=
        Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g) (S := A.val) (T := U)
      simp only [ha, bases_transport]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

end OMA.S_mo_369500_c2

open OMA.S_mo_369500_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_369500_c2.main := by
  intro p n hp
  classical
  let _ : Fintype (Elementary p n) := Fintype.ofFinite _
  let _ : Fintype (LocalE p n) := Fintype.ofFinite _
  refine ⟨bases_pos, ?_, ?_⟩
  · have hw := weighted (p := p) (n := n) (fun k => (1 : ℚ) / k)
    have h1 (A : Elementary p n) : (bases A : ℚ) * (1 / bases A) = 1 := by
      rw [one_div, mul_inv_cancel₀ (by exact_mod_cast (bases_pos A).ne')]
    simp only [h1, sum_const, card_univ, nsmul_eq_mul, mul_one, mul_sum,
      ← mul_div_assoc] at hw
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Nat.card_eq_fintype_card (α := LocalE p n), Nat.card_eq_fintype_card (α := Elementary p n)]
    linarith
  · have hw := weighted (p := p) (n := n) (fun _ => 1)
    simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at hw
    have he : (∑ A : Elementary p n, bases A) = Nat.card (GLp p n) * Fintype.card (LocalE p n) := by
      exact_mod_cast hw
    rw [he, Nat.mul_div_cancel_left _ Nat.card_pos, Nat.card_eq_fintype_card]
