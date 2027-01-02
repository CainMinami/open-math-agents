import OMAStatements.S_mo_306305_c2

open MvPolynomial Finset
namespace OMA.S_mo_306305_c2

variable {K : Type} [Field K]

private noncomputable def line (t : K) : MvPolynomial (Fin 3) K :=
  C (t ^ 2) * X 0 - C t * X 1 + X 2

private theorem line_hom (t : K) : (line t).IsHomogeneous 1 :=
  ((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)).add
    (isHomogeneous_X _ _)

private theorem incidence {s : Finset K} (hs : s.card = 2) (t : K) :
    eval (point s) (line t) = 0 ↔ t ∈ s := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hs
  simp [line, point, hab, show t ^ 2 - t * (a + b) + a * b = (t - a) * (t - b) by ring,
    mul_eq_zero, sub_eq_zero]

/-- Degree-d monomials correspond to multisets of d variable indices. -/
private theorem count_bound {ι : Type} [Fintype ι] (p : ι → Fin 3 → K) (d : ℕ)
    (h : ∀ v : ι → K, ∃ f : MvPolynomial (Fin 3) K,
      f.IsHomogeneous d ∧ ∀ i, eval (p i) f = v i) :
    Fintype.card ι ≤ (d + 2).choose 2 := by
  let H := homogeneousSubmodule (Fin 3) K d
  let A : H →ₗ[K] (Sym (Fin 3) d → K) :=
    LinearMap.pi fun s => (lcoeff K s.val.toFinsupp).comp H.subtype
  have inj : Function.Injective A := by
    intro f g he
    apply Subtype.ext
    apply MvPolynomial.ext
    intro e
    by_cases hd : e.degree = d
    · have hc : e.toMultiset.card = d := (Finsupp.card_toMultiset e).trans hd
      have eq := congrFun he (⟨e.toMultiset, hc⟩ : Sym (Fin 3) d)
      change coeff e.toMultiset.toFinsupp f.val = coeff e.toMultiset.toFinsupp g.val at eq
      simpa only [Finsupp.toMultiset_toFinsupp] using eq
    · rw [IsHomogeneous.coeff_eq_zero (show f.val.IsHomogeneous d from f.property) hd,
          IsHomogeneous.coeff_eq_zero (show g.val.IsHomogeneous d from g.property) hd]
  let : Module.Finite K H := Module.Finite.of_injective A inj
  let E : H →ₗ[K] (ι → K) :=
    LinearMap.pi fun i => (aeval (p i)).toLinearMap.comp H.subtype
  have surj : Function.Surjective E := by
    intro v
    obtain ⟨f, hf, hv⟩ := h v
    exact ⟨⟨f, hf⟩, funext hv⟩
  have le := (LinearMap.finrank_le_finrank_of_surjective surj).trans
    (LinearMap.finrank_le_finrank_of_injective inj)
  rw [Module.finrank_pi, Module.finrank_pi, Sym.card_sym_eq_choose,
    Fintype.card_fin, show 3 + d - 1 = d + 2 by omega, Nat.choose_symm_add] at le
  exact le

omit [Field K] in
private theorem different_line {T : Finset K} {i j : ↥(T.powersetCard 2)} (hne : i ≠ j) :
    ∃ t ∈ i.val, t ∉ j.val := by
  apply Finset.not_subset.mp
  intro h
  exact hne (Subtype.ext (eq_of_subset_of_card_le h
    (le_of_eq ((mem_powersetCard.mp j.property).2.trans (mem_powersetCard.mp i.property).2.symm))))

/-- Omit the two lines of each node and multiply all remaining equations.
The power of the first coordinate raises the degree without changing values. -/
private theorem interpolate (T : Finset K) (d : ℕ) (hd : T.card - 2 ≤ d)
    (v : ↥(T.powersetCard 2) → K) :
    ∃ f : MvPolynomial (Fin 3) K, f.IsHomogeneous d ∧
      ∀ i : ↥(T.powersetCard 2), eval (point i.val) f = v i := by
  classical
  let I := T.powersetCard 2
  let P (i : ↥I) : MvPolynomial (Fin 3) K :=
    (∏ t ∈ T \ i.val, line t) * X 0 ^ (d - (T.card - 2))
  have hom (i : ↥I) : (P i).IsHomogeneous d := by
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp i.property
    have hp := IsHomogeneous.prod (T \ i.val) line (fun _ => 1) (fun t _ => line_hom t)
    simp only [sum_const, smul_eq_mul, mul_one, card_sdiff_of_subset hsub, hc] at hp
    simpa only [Nat.add_sub_of_le hd] using
      hp.mul (isHomogeneous_X_pow (R := K) (0 : Fin 3) (d - (T.card - 2)))
  have diag (i : ↥I) : eval (point i.val) (P i) ≠ 0 := by
    dsimp [P]
    rw [map_mul, map_prod, map_pow, eval_X, show point i.val 0 = 1 from rfl, one_pow, mul_one]
    apply Finset.prod_ne_zero_iff.mpr
    intro t ht
    exact mt (incidence (mem_powersetCard.mp i.property).2 t).mp (mem_sdiff.mp ht).2
  have off (i j : ↥I) (hne : i ≠ j) : eval (point i.val) (P j) = 0 := by
    obtain ⟨t, hi, hj⟩ := different_line hne
    have ht : t ∈ T \ j.val := mem_sdiff.mpr ⟨(mem_powersetCard.mp i.property).1 hi, hj⟩
    dsimp [P]
    rw [map_mul, map_prod, Finset.prod_eq_zero ht
      ((incidence (mem_powersetCard.mp i.property).2 t).mpr hi), zero_mul]
  refine ⟨∑ j : ↥I, C (v j / eval (point j.val) (P j)) * P j,
    IsHomogeneous.sum _ _ _ (fun j _ => (hom j).C_mul _), ?_⟩
  intro i
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_mul, eval_C, div_mul_cancel₀ _ (diag i)]
  · intro j _ hji
    rw [map_mul, off i j (Ne.symm hji), mul_zero]
  · simp

private theorem threshold (m d : ℕ) (h : m.choose 2 ≤ (d + 2).choose 2) : m - 2 ≤ d := by
  by_contra! hn
  have le := (Nat.choose_le_choose 2 (show d + 2 + 1 ≤ m by omega)).trans h
  rw [Nat.choose_succ_succ' (d + 2) 1, Nat.choose_one_right, show 1 + 1 = 2 by rfl] at le
  omega

private theorem improvement (m : ℕ) (hm : 3 ≤ m) : m - 2 < m.choose 2 - 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 3 + n = n + 2 + 1 by omega, Nat.choose_succ_succ' (n + 2) 1, Nat.choose_one_right,
      show 1 + 1 = 2 by rfl]
  have := Nat.choose_pos (show 2 ≤ n + 2 by omega)
  omega

end OMA.S_mo_306305_c2

open OMA.S_mo_306305_c2

theorem OMA.solution : type_of% @OMA.S_mo_306305_c2.main := by
  intro K _ T hT
  dsimp only
  refine ⟨card_powersetCard _ _, ?_, ?_, ?_, ?_⟩
  · rw [card_powersetCard]
    exact improvement _ hT
  · intro i h
    exact one_ne_zero (congrFun h 0 : (1 : K) = 0)
  · intro i j hne c h
    have hc : (1 : K) = c * 1 := congrFun h 0
    rw [mul_one] at hc
    rw [← hc, one_smul] at h
    obtain ⟨t, hi, hj⟩ := different_line hne
    have he := (incidence (mem_powersetCard.mp i.property).2 t).mpr hi
    rw [h] at he
    exact hj ((incidence (mem_powersetCard.mp j.property).2 t).mp he)
  · intro d
    constructor
    · intro h
      have le := count_bound (fun i : ↥(T.powersetCard 2) => point i.val) d h
      rw [Fintype.card_coe, card_powersetCard] at le
      exact threshold _ _ le
    · exact interpolate T d
