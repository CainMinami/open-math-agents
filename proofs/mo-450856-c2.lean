import OMAStatements.S_mo_450856_c2
import Mathlib

namespace K450856
open OMA.S_mo_450856_c2 MvPolynomial

lemma ev {N : ℕ} (a : Fin (N + 1) → ℂ) (e i : ℕ) (x : Fin (N + 1) → ℂ) :
    eval x (form a e i) = ∑ j, a j ^ i * x j ^ e := by
  simp [form]

/-- a nonzero vector killed by the first `c` power rows has more than `c` nonzero entries -/
lemma supp {N : ℕ} (a : Fin (N + 1) → ℂ) (ha : Function.Injective a) (c : ℕ) (y : Fin (N + 1) → ℂ)
    (hy : y ≠ 0) (h : ∀ i < c, ∑ j, a j ^ i * y j = 0) :
    c < (Finset.univ.filter fun j => y j ≠ 0).card := by
  classical
  by_contra hc
  obtain ⟨j0, hj0⟩ := Function.ne_iff.1 hy
  have hj0 : y j0 ≠ 0 := hj0
  set S := Finset.univ.filter fun j => y j ≠ 0 with hS
  have hmem : j0 ∈ S := by simp [hS, hj0]
  set q : Polynomial ℂ := ∏ j ∈ S.erase j0, (Polynomial.X - Polynomial.C (a j)) with hq
  have hdeg : q.natDegree < c := by
    rw [hq, Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.card_erase_of_mem hmem]
    have := Finset.card_pos.2 ⟨j0, hmem⟩
    omega
  have hz : ∑ j, q.eval (a j) * y j = 0 := by
    simp only [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := h i (by have := Finset.mem_range.1 hi; omega)
    calc ∑ j, q.coeff i * a j ^ i * y j = q.coeff i * ∑ j, a j ^ i * y j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_eq_single j0] at hz
  · rcases mul_eq_zero.1 hz with h1 | h1
    · rw [hq, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨j, hj, hj'⟩ := h1
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj'
      exact (Finset.mem_erase.1 hj).1 (ha hj').symm
    · exact hj0 h1
  · intro j _ hj
    by_cases hyj : y j = 0
    · rw [hyj, mul_zero]
    · have : j ∈ S.erase j0 := Finset.mem_erase.2 ⟨hj, by simp [hS, hyj]⟩
      rw [hq, Polynomial.eval_prod, Finset.prod_eq_zero this (by simp), zero_mul]
  · simp

lemma ker_ex {N : ℕ} (a : Fin (N + 1) → ℂ) (c : ℕ) (hc : c ≤ N) :
    ∃ y : Fin (N + 1) → ℂ, y ≠ 0 ∧ ∀ i < c, ∑ j, a j ^ i * y j = 0 := by
  let M : Matrix (Fin c) (Fin (N + 1)) ℂ := fun i j => a j ^ (i : ℕ)
  have h := LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) (by simp; omega)
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 h
  refine ⟨y, hy0, fun i hi => ?_⟩
  exact congrFun (LinearMap.mem_ker.1 hy) ⟨i, hi⟩

lemma roots (e : ℕ) (he : 1 ≤ e) {n : ℕ} (y : Fin n → ℂ) : ∃ r : Fin n → ℂ, ∀ j, r j ^ e = y j :=
  ⟨fun j => (IsAlgClosed.exists_pow_nat_eq (y j) he).choose,
    fun j => (IsAlgClosed.exists_pow_nat_eq (y j) he).choose_spec⟩

lemma grad {N : ℕ} (a : Fin (N + 1) → ℂ) (e i : ℕ) (x : Fin (N + 1) → ℂ) (j : Fin (N + 1)) :
    eval x (pderiv j (form a e i)) = a j ^ i * (e * x j ^ (e - 1)) := by
  classical
  unfold form
  rw [map_sum, map_sum, Finset.sum_eq_single j]
  · simp [pderiv_C_mul, Derivation.leibniz_pow]
  · intro b _ hb
    simp [pderiv_C_mul, Derivation.leibniz_pow, pderiv_X_of_ne hb]
  · simp

lemma indep {N : ℕ} (a : Fin (N + 1) → ℂ) (ha : Function.Injective a) (c e : ℕ) (he : 1 ≤ e)
    (x : Fin (N + 1) → ℂ) (hx : x ≠ 0) (h : IsZero a e c x) :
    LinearIndependent ℂ (fun (i : Fin c) (j : Fin (N + 1)) => eval x (pderiv j (form a e i))) := by
  classical
  have hs := supp a ha c (fun j => x j ^ e)
    (by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
      exact Function.ne_iff.2 ⟨j, pow_ne_zero _ hj⟩)
    (fun i hi => by rw [← ev]; exact h i hi)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set p : Polynomial ℂ := ∑ i : Fin c, Polynomial.C (g i) * Polynomial.X ^ (i : ℕ) with hp
  have hdeg : p.degree < c := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast i.2)
  have hp0 : p = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero
      ((Finset.univ.filter fun j => x j ^ e ≠ 0).image a) ?_ ?_
    · rw [Finset.card_image_of_injective _ ha]
      exact hdeg.trans (by exact_mod_cast hs)
    · intro t ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
      have hxj : x j ≠ 0 := by
        intro h0; have := (Finset.mem_filter.1 hj).2; apply this; rw [h0]; exact zero_pow (by omega)
      have h1 := congrFun hg j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, grad, Pi.zero_apply] at h1
      have h2 : (e : ℂ) * x j ^ (e - 1) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (by omega : e ≠ 0)) (pow_ne_zero _ hxj)
      apply mul_right_cancel₀ h2
      rw [zero_mul, ← h1, hp, Polynomial.eval_finset_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp; ring
  intro i
  have := congrArg (fun q => Polynomial.coeff q (i : ℕ)) hp0
  simpa [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj] using this

lemma zsmul {N : ℕ} (a : Fin (N + 1) → ℂ) (e c : ℕ) (x : Fin (N + 1) → ℂ) (t : ℂ) (h : IsZero a e c x) :
    IsZero a e c (t • x) := by
  intro i hi
  have := h i hi
  rw [ev] at this ⊢
  have e1 : ∀ j, a j ^ i * (t • x) j ^ e = t ^ e * (a j ^ i * x j ^ e) := fun j => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]; ring
  rw [Finset.sum_congr rfl fun j _ => e1 j, ← Finset.mul_sum, this, mul_zero]

lemma count (c e : ℕ) (a : Fin (c + 1) → ℂ) (he : 1 ≤ e) (ha : Function.Injective a) :
    {P : Projectivization ℂ (Fin (c + 1) → ℂ) | IsZero a e c P.rep}.ncard = e ^ c := by
  classical
  have he0 : e ≠ 0 := by omega
  haveI : NeZero e := ⟨he0⟩
  -- kernel vectors vanish as soon as one entry vanishes
  have full : ∀ y : Fin (c + 1) → ℂ, (∀ i < c, ∑ j, a j ^ i * y j = 0) → (∃ j, y j = 0) → y = 0 := by
    intro y hy ⟨j, hj⟩
    by_contra h0
    have h1 := supp a ha c y h0 hy
    have h2 : (Finset.univ.filter fun j => y j ≠ 0) ⊆ Finset.univ.erase j := fun i hi =>
      Finset.mem_erase.2 ⟨fun h => (Finset.mem_filter.1 hi).2 (h ▸ hj), Finset.mem_univ _⟩
    have h3 := Finset.card_le_card h2
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h3
    omega
  obtain ⟨w, hw0, hw⟩ := ker_ex a c le_rfl
  have hwj : ∀ j, w j ≠ 0 := fun j hj => hw0 (full w hw ⟨j, hj⟩)
  obtain ⟨r, hr⟩ := roots e he w
  have hrj : ∀ j, r j ≠ 0 := fun j hj => hwj j (by rw [← hr, hj, zero_pow he0])
  let V : (Fin c → rootsOfUnity e ℂ) → Fin (c + 1) → ℂ :=
    fun z j => r j * (Fin.cons (1 : ℂ) (fun i => ((z i : ℂˣ) : ℂ)) : Fin (c + 1) → ℂ) j
  have hV0 : ∀ z, V z 0 = r 0 := fun z => by simp [V]
  have hVs : ∀ z (i : Fin c), V z i.succ = r i.succ * ((z i : ℂˣ) : ℂ) := fun z i => by simp [V]
  have hVne : ∀ z, V z ≠ 0 := fun z h => hrj 0 (by rw [← hV0 z, h]; rfl)
  have hzu : ∀ (z : rootsOfUnity e ℂ), ((z : ℂˣ) : ℂ) ^ e = 1 := fun z => by
    have := (mem_rootsOfUnity e (z : ℂˣ)).1 z.2
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  have hVe : ∀ z j, V z j ^ e = w j := by
    intro z j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [hV0, hr]
    · rw [hVs, mul_pow, hr, hzu, mul_one]
  let Φ : (Fin c → rootsOfUnity e ℂ) → Projectivization ℂ (Fin (c + 1) → ℂ) := fun z => Projectivization.mk ℂ (V z) (hVne z)
  have hinj : Function.Injective Φ := by
    intro z z' h
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ (hVne z) (hVne z')).1 h
    have h0 := congrFun ht 0
    rw [Pi.smul_apply, hV0, hV0, smul_eq_mul] at h0
    have t1 : t = 1 := mul_right_cancel₀ (hrj 0) (by rw [h0, one_mul])
    rw [t1, one_smul] at ht
    funext i
    have h1 := congrFun ht i.succ
    rw [hVs, hVs] at h1
    exact Subtype.ext (Units.ext (mul_left_cancel₀ (hrj _) h1)).symm
  have hrange : {P : Projectivization ℂ (Fin (c + 1) → ℂ) | IsZero a e c P.rep} = Set.range Φ := by
    ext P
    constructor
    · intro hP
      have hP : IsZero a e c P.rep := hP
      set x := P.rep with hx
      have hxne : x ≠ 0 := P.rep_nonzero
      have hxk : ∀ i < c, ∑ j, a j ^ i * (fun j => x j ^ e) j = 0 := fun i hi => by rw [← ev]; exact hP i hi
      have hx0 : x 0 ≠ 0 := by
        intro h0
        have := full _ hxk ⟨0, by simp [h0, he0]⟩
        exact hxne (funext fun j => pow_eq_zero_iff he0 |>.1 (congrFun this j))
      have hprop : ∀ j, w 0 * x j ^ e = x 0 ^ e * w j := by
        have := full (fun j => w 0 * x j ^ e - x 0 ^ e * w j) (fun i hi => by
          have h1 := hxk i hi
          have h2 := hw i hi
          calc ∑ j, a j ^ i * (w 0 * x j ^ e - x 0 ^ e * w j)
              = w 0 * ∑ j, a j ^ i * x j ^ e - x 0 ^ e * ∑ j, a j ^ i * w j := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun j _ => by ring
            _ = 0 := by rw [h2]; simp only at h1; rw [h1]; ring) ⟨0, by ring⟩
        exact fun j => sub_eq_zero.1 (congrFun this j)
      have hu : ∀ i : Fin c, (r 0 * x i.succ / (x 0 * r i.succ)) ^ e = 1 := by
        intro i
        rw [div_pow, mul_pow, mul_pow, hr, hr, hprop, div_self]
        exact mul_ne_zero (pow_ne_zero _ hx0) (hwj _)
      refine ⟨fun i => rootsOfUnity.mkOfPowEq _ (hu i), ?_⟩
      rw [← P.mk_rep]
      refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨r 0 / x 0, ?_⟩
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [hV0]; change r 0 / x 0 * x 0 = r 0; exact div_mul_cancel₀ _ hx0
      · rw [hVs, rootsOfUnity.coe_mkOfPowEq]
        change r 0 / x 0 * x i.succ = _
        have := hrj i.succ
        field_simp
    · rintro ⟨z, rfl⟩
      obtain ⟨t, ht⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (V z) (hVne z)
      change IsZero a e c (Projectivization.mk ℂ (V z) (hVne z)).rep
      rw [← ht]
      refine zsmul a e c (V z) (t : ℂ) fun i hi => ?_
      rw [ev]
      simp only [hVe]
      exact hw i hi
  rw [hrange, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, Nat.card_fun, Nat.card_fin,
    Complex.card_rootsOfUnity]

end K450856

open K450856 in
theorem OMA.solution : type_of% @OMA.S_mo_450856_c2.main := by
  intro c e N a he hc ha
  refine ⟨fun i => ?_, ?_, indep a ha c e he, fun x ζ hζ h i hi => ?_, ?_⟩
  · unfold OMA.S_mo_450856_c2.form
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
    simpa using (MvPolynomial.isHomogeneous_C _ (a j ^ i)).mul ((MvPolynomial.isHomogeneous_X ℂ j).pow e)
  · obtain ⟨y, hy, h⟩ := ker_ex a c hc
    obtain ⟨r, hr⟩ := roots e he y
    refine ⟨r, ?_, fun i hi => ?_⟩
    · rintro rfl
      exact hy (funext fun j => by rw [← hr]; simp; omega)
    · rw [ev]; simp only [hr]; exact h i hi
  · have := h i hi
    rw [ev] at this ⊢
    simpa only [mul_pow, hζ, one_mul] using this
  · rintro rfl
    exact count N e a he ha
