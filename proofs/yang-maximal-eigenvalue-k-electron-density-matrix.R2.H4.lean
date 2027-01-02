-- Credit: @CainMinami
import OMAReductions.R_yang_maximal_eigenvalue_k_electron_density_matrix_R2

open scoped BigOperators

private def complEquiv {M p q : ℕ} (hpq : p + q = M) :
    {s : Finset (Fin M) // s.card = p} ≃ {t : Finset (Fin M) // t.card = q} where
  toFun s := ⟨s.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.prop]; omega⟩
  invFun t := ⟨t.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, t.prop]; omega⟩
  left_inv s := Subtype.ext (compl_compl s.val)
  right_inv t := Subtype.ext (compl_compl t.val)

private lemma disjoint_union_univ_iff_eq_compl {M p q : ℕ} (hpq : p + q = M)
    (s : {s : Finset (Fin M) // s.card = p}) (t : {t : Finset (Fin M) // t.card = q}) :
    (Disjoint s.val t.val ∧ s.val ∪ t.val = Finset.univ) ↔ t = complEquiv hpq s := by
  constructor
  · rintro ⟨hd, hu⟩
    apply Subtype.ext
    ext i
    simp only [complEquiv, Equiv.coe_fn_mk, Finset.mem_compl]
    constructor
    · exact fun hi => Finset.disjoint_right.mp hd hi
    · intro hi
      have hmem : i ∈ s.val ∪ t.val := by rw [hu]; exact Finset.mem_univ i
      exact (Finset.mem_union.mp hmem).resolve_left hi
  · rintro rfl
    exact ⟨disjoint_compl_right, Finset.union_compl s.val⟩

private lemma norm_pair_sum_sq_le {M p q : ℕ} (hpq : p + q = M)
    (a : {s : Finset (Fin M) // s.card = p} → ℂ)
    (b : {t : Finset (Fin M) // t.card = q} → ℂ)
    (w : {s : Finset (Fin M) // s.card = p} → {t : Finset (Fin M) // t.card = q} → ℂ)
    (hw : ∀ s t, ‖w s t‖ = 1)
    (ha : ∑ s, ‖a s‖ ^ 2 = 1) (hb : ∑ t, ‖b t‖ ^ 2 = 1) :
    ‖∑ s, ∑ t, if Disjoint s.val t.val ∧ s.val ∪ t.val = Finset.univ then
      w s t * a s * b t else 0‖ ^ 2 ≤ 1 := by
  classical
  have hsum :
      (∑ s, ∑ t, if Disjoint s.val t.val ∧ s.val ∪ t.val = Finset.univ then
        w s t * a s * b t else 0) =
      ∑ s, w s (complEquiv hpq s) * a s * b (complEquiv hpq s) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hinner :
        (∑ t, if Disjoint s.val t.val ∧ s.val ∪ t.val = Finset.univ then
          w s t * a s * b t else 0) =
        ∑ t, if t = complEquiv hpq s then w s t * a s * b t else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      exact if_congr (disjoint_union_univ_iff_eq_compl hpq s t) rfl rfl
    rw [hinner]
    simp
  rw [hsum]
  have htri : ‖∑ s, w s (complEquiv hpq s) * a s * b (complEquiv hpq s)‖ ≤
      ∑ s, ‖a s‖ * ‖b (complEquiv hpq s)‖ := by
    calc ‖∑ s, w s (complEquiv hpq s) * a s * b (complEquiv hpq s)‖
        ≤ ∑ s, ‖w s (complEquiv hpq s) * a s * b (complEquiv hpq s)‖ := norm_sum_le _ _
      _ = ∑ s, ‖a s‖ * ‖b (complEquiv hpq s)‖ := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [norm_mul, norm_mul, hw, one_mul]
  have hsq : ‖∑ s, w s (complEquiv hpq s) * a s * b (complEquiv hpq s)‖ ^ 2 ≤
      (∑ s, ‖a s‖ * ‖b (complEquiv hpq s)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ s, ‖a s‖ * ‖b (complEquiv hpq s)‖) ^ 2 ≤
      (∑ s, ‖a s‖ ^ 2) * (∑ s, ‖b (complEquiv hpq s)‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s => ‖a s‖) (fun s => ‖b (complEquiv hpq s)‖)
  have hre : ∑ s, ‖b (complEquiv hpq s)‖ ^ 2 = ∑ t, ‖b t‖ ^ 2 :=
    Equiv.sum_comp (complEquiv hpq) (fun t => ‖b t‖ ^ 2)
  rw [hre, ha, hb, mul_one] at hcs
  exact hsq.trans hcs

private lemma sum_card_zero {M : ℕ} {α : Type*} [AddCommMonoid α]
    (f : {s : Finset (Fin M) // s.card = 0} → α) :
    ∑ s, f s = f ⟨∅, Finset.card_empty⟩ := by
  have h : (Finset.univ : Finset {s : Finset (Fin M) // s.card = 0}) = {⟨∅, Finset.card_empty⟩} := by
    ext s
    simp [Subtype.ext_iff, Finset.card_eq_zero.mp s.prop]
  rw [h, Finset.sum_singleton]

theorem OMA.solution : OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R2.H4 := by
  unfold OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R2.H4
  dsimp only
  intro M p q r hM h0 x y z hx hy hz
  let e0 : {s : Finset (Fin M) // s.card = 0} := ⟨∅, Finset.card_empty⟩
  let inv (s t : Finset (Fin M)) := ∑ i ∈ s, (t.filter (fun j => j < i)).card
  rcases h0 with rfl | rfl | rfl
  · have hqr : q + r = M := by omega
    rw [sum_card_zero] at hx
    have hrew :
        (∑ s : {s : Finset (Fin M) // s.card = 0},
          ∑ t : {s : Finset (Fin M) // s.card = q},
          ∑ u : {s : Finset (Fin M) // s.card = r},
            if Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
                s.val ∪ t.val ∪ u.val = Finset.univ then
              (-1 : ℂ) ^ (inv s.val t.val + inv s.val u.val + inv t.val u.val) * x s * y t * z u
            else 0) =
        x e0 * ∑ t : {s : Finset (Fin M) // s.card = q},
          ∑ u : {s : Finset (Fin M) // s.card = r},
            if Disjoint t.val u.val ∧ t.val ∪ u.val = Finset.univ then
              ((-1 : ℂ) ^ (inv e0.val t.val + inv e0.val u.val + inv t.val u.val)) * y t * z u
            else 0 := by
      rw [sum_card_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_ite, mul_zero]
      refine if_congr (by simp) (by ring) rfl
    rw [hrew, norm_mul, mul_pow, hx, one_mul]
    exact norm_pair_sum_sq_le hqr y z
      (fun t u => (-1 : ℂ) ^ (inv e0.val t.val + inv e0.val u.val + inv t.val u.val))
      (fun _ _ => by simp) hy hz
  · have hpr : p + r = M := by omega
    rw [sum_card_zero] at hy
    have hrew :
        (∑ s : {s : Finset (Fin M) // s.card = p},
          ∑ t : {s : Finset (Fin M) // s.card = 0},
          ∑ u : {s : Finset (Fin M) // s.card = r},
            if Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
                s.val ∪ t.val ∪ u.val = Finset.univ then
              (-1 : ℂ) ^ (inv s.val t.val + inv s.val u.val + inv t.val u.val) * x s * y t * z u
            else 0) =
        y e0 * ∑ s : {s : Finset (Fin M) // s.card = p},
          ∑ u : {s : Finset (Fin M) // s.card = r},
            if Disjoint s.val u.val ∧ s.val ∪ u.val = Finset.univ then
              ((-1 : ℂ) ^ (inv s.val e0.val + inv s.val u.val + inv e0.val u.val)) * x s * z u
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [sum_card_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_ite, mul_zero]
      refine if_congr (by simp) (by ring) rfl
    rw [hrew, norm_mul, mul_pow, hy, one_mul]
    exact norm_pair_sum_sq_le hpr x z
      (fun s u => (-1 : ℂ) ^ (inv s.val e0.val + inv s.val u.val + inv e0.val u.val))
      (fun _ _ => by simp) hx hz
  · have hpq : p + q = M := by omega
    rw [sum_card_zero] at hz
    have hrew :
        (∑ s : {s : Finset (Fin M) // s.card = p},
          ∑ t : {s : Finset (Fin M) // s.card = q},
          ∑ u : {s : Finset (Fin M) // s.card = 0},
            if Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
                s.val ∪ t.val ∪ u.val = Finset.univ then
              (-1 : ℂ) ^ (inv s.val t.val + inv s.val u.val + inv t.val u.val) * x s * y t * z u
            else 0) =
        z e0 * ∑ s : {s : Finset (Fin M) // s.card = p},
          ∑ t : {s : Finset (Fin M) // s.card = q},
            if Disjoint s.val t.val ∧ s.val ∪ t.val = Finset.univ then
              ((-1 : ℂ) ^ (inv s.val t.val + inv s.val e0.val + inv t.val e0.val)) * x s * y t
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [sum_card_zero, mul_ite, mul_zero]
      refine if_congr (by simp) (by ring) rfl
    rw [hrew, norm_mul, mul_pow, hz, one_mul]
    exact norm_pair_sum_sq_le hpq x y
      (fun s t => (-1 : ℂ) ^ (inv s.val t.val + inv s.val e0.val + inv t.val e0.val))
      (fun _ _ => by simp) hx hy
