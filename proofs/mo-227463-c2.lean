import OMAStatements.S_mo_227463_c2

open OMA.S_mo_227463_c2 Filter Topology
open Matrix hiding row
variable {M N T : ℕ}

private lemma simultaneous (P : Matrix (Fin N) (Fin T) ℝ → Prop)
    (hz : P 0)
    (hl : ∀ X Y, P X → P Y → ∀ r : ℝ, P ((1-r) • X + r • Y))
    (hw : ∀ e : Fin N ↪ Fin T, ∃ Y, P Y ∧ minor Y e = 1)
    (s : Finset (Fin N ↪ Fin T)) :
    ∃ X, P X ∧ ∀ e ∈ s, (minor X e).det ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, hz, by simp⟩
  | @insert e s _ ih =>
    obtain ⟨X, hx, hs⟩ := ih
    obtain ⟨Y, hy, he⟩ := hw e
    let L := fun r : ℝ => (1-r) • X + r • Y
    let D := fun f r => (minor (L r) f).det
    have ha (f) : AnalyticOnNhd ℝ (D f) Set.univ := by
      intro x _
      simp only [D, Matrix.det_apply', minor, of_apply, L, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    have good : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ f ∈ s, D f r ≠ 0 := by
      rw [Filter.eventually_all_finset]
      intro f hf
      exact ((ha f 0 (Set.mem_univ _)).continuousAt.eventually_ne
        (show D f 0 ≠ 0 by simpa [D, L] using hs f hf))
    obtain ⟨r, hr, hn⟩ : ∃ r, (∀ f ∈ s, D f r ≠ 0) ∧ D e r ≠ 0 := by
      by_contra! h
      have eq : D e = fun _ => 0 :=
        (ha e).eq_of_eventuallyEq analyticOnNhd_const (good.mono h)
      have := congrFun eq 1
      simp [D, L, he] at this
    refine ⟨L r, hl X Y hx hy r, fun f hf => ?_⟩
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact hn
    · exact hr f hf

private lemma sufficient (B : Fin T → Fin M → Bool) (hd : drops B N)
    (X : Matrix (Fin N) (Fin T) ℝ) (hg : ∀ e, (minor X e).det ≠ 0) :
    Function.Injective (stack B X).mulVec := by
  classical
  intro x y h
  let c := x - y
  have hc : stack B X *ᵥ c = 0 := by simp [c, mulVec_sub, h]
  by_contra hne
  let S := Finset.univ.filter fun t => c t ≠ 0
  have hs : S.Nonempty := by
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
    exact ⟨t, by simp [S, c, sub_ne_zero.mpr ht]⟩
  obtain ⟨e, i, hi, hn⟩ := hd S hs
  have ci : c (e i) ≠ 0 := (Finset.mem_filter.mp hi).2
  let b : Fin N → ℝ := fun k => if k = i then 1 else 0
  let v := (minor X e)⁻¹ *ᵥ b
  have hv : minor X e *ᵥ v = b := by
    unfold v
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hg e)), one_mulVec]
  let d := fun t => ∑ k, X k t * v k
  have de (k) : d (e k) = b k := congrFun hv k
  apply hn
  refine ⟨fun t => -(d t * c t) / c (e i), fun j => ?_⟩
  have z : ∑ t ∈ S, d t * c t * row B t j = 0 := by
    have zz (k) : ∑ t, X k t * row B t j * c t = 0 := congrFun hc (j,k)
    calc
      _ = ∑ t, d t * c t * row B t j := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro t _ ht
        simp [S] at ht
        simp [ht]
      _ = ∑ k, (∑ t, X k t * row B t j * c t) * v k := by
        simp only [d, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => by ring
      _ = 0 := by simp [zz]
  calc
    _ = ∑ t ∈ S, ((if t = e i then row B t j else 0) -
        d t * c t * row B t j / c (e i)) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t ∈ Set.range e
      · rw [if_pos ht]
        obtain ⟨k, rfl⟩ := ht
        simp only [de, e.injective.eq_iff]
        by_cases hk : k = i
        · subst k
          simp only [b, if_true, one_mul]
          field_simp
          ring
        · simp [b, hk]
      · rw [if_neg ht, if_neg (show t ≠ e i from fun eq => ht ⟨i, eq.symm⟩)]
        ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_div, z]; simp [hi]

theorem OMA.solution : type_of% @OMA.S_mo_227463_c2.main := by
  classical
  intro M N T B _ _
  refine ⟨sufficient B, ?_⟩
  intro hall
  by_contra h
  unfold drops at h
  push Not at h
  obtain ⟨S, hs, hS⟩ := h
  let P := fun X : Matrix (Fin N) (Fin T) ℝ =>
    ∀ i j, ∑ t ∈ S, X i t * row B t j = 0
  have hz : P 0 := by simp [P]
  have hl : ∀ X Y, P X → P Y → ∀ r : ℝ, P ((1-r) • X + r • Y) := by
    intro X Y hx hy r i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, hx i j, hy i j, mul_zero, add_zero]
  have hw : ∀ e : Fin N ↪ Fin T, ∃ Y, P Y ∧ minor Y e = 1 := by
    intro e
    have rep (i : Fin N) : ∃ a : Fin T → ℝ, ∀ j,
        (∑ t ∈ S, if t ∈ Set.range e then 0 else a t * row B t j) =
          if e i ∈ S then row B (e i) j else 0 := by
      by_cases hi : e i ∈ S
      · simpa only [if_pos hi] using hS e i hi
      · exact ⟨0, by simp [hi]⟩
    choose a ha using rep
    refine ⟨Matrix.of fun i t => (if t = e i then 1 else 0) -
      (if t ∈ Set.range e then 0 else a i t), ?_, ?_⟩
    · intro i j
      simp only [of_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', ha, sub_self]
    · ext k i
      simp [minor, Matrix.one_apply, e.injective.eq_iff]
  obtain ⟨X, hx, hg⟩ := simultaneous P hz hl hw Finset.univ
  let c : Fin T → ℝ := fun t => if t ∈ S then 1 else 0
  have eq : stack B X *ᵥ c = stack B X *ᵥ 0 := by
    rw [mulVec_zero]
    ext ⟨j,i⟩
    simpa [mulVec, dotProduct, stack, c, ← Finset.sum_filter] using hx i j
  obtain ⟨t, ht⟩ := hs
  have := congrFun (hall X (fun e => hg e (Finset.mem_univ _)) eq) t
  simp [c, ht] at this
