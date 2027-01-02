import OMAStatements.S_mo_214586_c2

open OMA.S_mo_214586_c2 Polynomial Polynomial.Gal

namespace MO214586

/- 五次式的 Eisenstein 判别和实根计数改编自 Mathlib 的
Archive/Wiedijk100Theorems/AbelRuffini.lean。
Copyright (c) 2021 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
-/
section Quintics
open Function Ideal
variable (R : Type*) [CommRing R] (a b : ℕ)

noncomputable def Φ : R[X] :=
  X ^ 5 - C (a : R) * X + C (b : R)

variable {R}

@[local simp]
theorem map_Phi {S : Type*} [CommRing S] (f : R →+* S) : (Φ R a b).map f = Φ S a b := by simp [Φ]

@[local simp]
theorem coeff_zero_Phi : (Φ R a b).coeff 0 = (b : R) := by simp [Φ, coeff_X_pow]

@[local simp]
theorem coeff_five_Phi : (Φ R a b).coeff 5 = 1 := by
  simp [Φ, -map_natCast]

variable [Nontrivial R]

theorem degree_Phi : (Φ R a b).degree = ((5 : ℕ) : WithBot ℕ) := by
  suffices degree (X ^ 5 - C (a : R) * X) = ((5 : ℕ) : WithBot ℕ) by
    rwa [Φ, degree_add_eq_left_of_degree_lt]
    convert! (degree_C_le (R := R)).trans_lt (WithBot.coe_lt_coe.mpr (show 0 < 5 by simp))
  rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  exact (degree_C_mul_X_le (a : R)).trans_lt (WithBot.coe_lt_coe.mpr (show 1 < 5 by simp))

theorem natDegree_Phi : (Φ R a b).natDegree = 5 :=
  natDegree_eq_of_degree_eq_some (degree_Phi a b)

theorem leadingCoeff_Phi : (Φ R a b).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, natDegree_Phi, coeff_five_Phi]

theorem monic_Phi : (Φ R a b).Monic :=
  leadingCoeff_Phi a b

theorem irreducible_Phi (p : ℕ) (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b) (hp2b : ¬p ^ 2 ∣ b) :
    Irreducible (Φ ℚ a b) := by
  rw [← map_Phi a b (Int.castRingHom ℚ), ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast]
  on_goal 1 =>
    apply irreducible_of_eisenstein_criterion
    · rwa [span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero), Int.prime_iff_natAbs_prime]
    · rw [leadingCoeff_Phi, mem_span_singleton]
      exact mod_cast mt Nat.dvd_one.mp hp.ne_one
    · intro n hn
      rw [mem_span_singleton]
      rw [degree_Phi] at hn; norm_cast at hn
      interval_cases n <;>
      simp +decide only [Φ, coeff_X_pow, coeff_C, Int.natCast_dvd_natCast.mpr,
        hpb, if_true, coeff_C_mul, if_false, coeff_X_zero, hpa, coeff_add, zero_add, mul_zero,
        coeff_sub, add_zero, zero_sub, dvd_neg, neg_zero, dvd_mul_of_dvd_left]
    · simp only [degree_Phi, ← WithBot.coe_zero]
      decide
    · rw [coeff_zero_Phi, span_singleton_pow, mem_span_singleton]
      exact mt Int.natCast_dvd_natCast.mp hp2b
  all_goals exact Monic.isPrimitive (monic_Phi a b)

theorem real_roots_Phi_le : Fintype.card ((Φ ℚ a b).rootSet ℝ) ≤ 3 := by
  rw [← map_Phi a b (algebraMap ℤ ℚ), Φ, ← one_mul (X ^ 5), ← C_1]
  apply (card_rootSet_le_derivative _).trans
    (Nat.succ_le_succ ((card_rootSet_le_derivative _).trans (Nat.succ_le_succ _)))
  suffices (Polynomial.rootSet (C (20 : ℚ) * X ^ 3) ℝ).Subsingleton by
    norm_num [Fintype.card_le_one_iff_subsingleton, ← mul_assoc, map_ofNat] at *
    exact this
  rw [rootSet_C_mul_X_pow] <;>
  norm_num

theorem real_roots_Phi_ge_aux (hab : b < a) :
    ∃ x y : ℝ, x ≠ y ∧ aeval x (Φ ℚ a b) = 0 ∧ aeval y (Φ ℚ a b) = 0 := by
  let f : ℝ → ℝ := fun x : ℝ => aeval x (Φ ℚ a b)
  have hf : f = fun x : ℝ => x ^ 5 - a * x + b := by simp [f, Φ]
  have hc : ∀ s : Set ℝ, ContinuousOn f s := fun s => (Φ ℚ a b).continuousOn_aeval
  have ha : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr (Nat.one_le_of_lt hab)
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  have hf0 : 0 ≤ f 0 := by simp [hf]
  by_cases hb : (1 : ℝ) - a + b < 0
  · have hf1 : f 1 < 0 := by simp [hf, hb]
    have hfa : 0 ≤ f a := by
      simp_rw [hf, ← sq]
      refine add_nonneg (sub_nonneg.mpr (pow_right_mono₀ ha ?_)) ?_ <;> norm_num
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Ico' hle (hc _) (Set.mem_Ioc.mpr ⟨hf1, hf0⟩)
    obtain ⟨y, ⟨hy1, -⟩, hy2⟩ := intermediate_value_Ioc ha (hc _) (Set.mem_Ioc.mpr ⟨hf1, hfa⟩)
    exact ⟨x, y, (hx1.trans hy1).ne, hx2, hy2⟩
  · replace hb : (b : ℝ) = a - 1 := by linarith [show (b : ℝ) + 1 ≤ a from mod_cast hab]
    have hf1 : f 1 = 0 := by simp [hf, hb]
    have hfa :=
      calc
        f (-a) = (a : ℝ) ^ 2 - (a : ℝ) ^ 5 + b := by
          norm_num [hf, ← sq, sub_eq_add_neg, add_comm, Odd.neg_pow (by decide : Odd 5)]
        _ ≤ (a : ℝ) ^ 2 - (a : ℝ) ^ 3 + (a - 1) := by gcongr <;> linarith
        _ = -((a : ℝ) - 1) ^ 2 * (a + 1) := by ring
        _ ≤ 0 := by nlinarith
    have ha' := neg_nonpos.mpr (hle.trans ha)
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Icc ha' (hc _) (Set.mem_Icc.mpr ⟨hfa, hf0⟩)
    exact ⟨x, 1, (hx1.trans_lt zero_lt_one).ne, hx2, hf1⟩

theorem real_roots_Phi_ge (hab : b < a) : 2 ≤ Fintype.card ((Φ ℚ a b).rootSet ℝ) := by
  have q_ne_zero : Φ ℚ a b ≠ 0 := (monic_Phi a b).ne_zero
  obtain ⟨x, y, hxy, hx, hy⟩ := real_roots_Phi_ge_aux a b hab
  have key : ↑({x, y} : Finset ℝ) ⊆ (Φ ℚ a b).rootSet ℝ := by
    simp [Set.insert_subset, mem_rootSet_of_ne q_ne_zero, hx, hy]
  convert! Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ key)
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_singleton,
    Finset.card_insert_of_notMem (mt Finset.mem_singleton.mp hxy)]

theorem complex_roots_Phi (h : (Φ ℚ a b).Separable) : Fintype.card ((Φ ℚ a b).rootSet ℂ) = 5 :=
  (card_rootSet_eq_natDegree h (IsAlgClosed.splits _)).trans (natDegree_Phi a b)

theorem quintic_bad (hab : b < a) (hir : Irreducible (Φ ℚ a b)) :
    ¬ Group.IsSolvable (Φ ℚ a b).Gal := by
  have := splits_ℚ_ℂ (p := Φ ℚ a b)
  have hc := complex_roots_Phi a b hir.separable
  have hu := real_roots_Phi_le a b
  have hl := real_roots_Phi_ge a b hab
  have h := galActionHom_bijective_of_prime_degree' hir
    (by rw [natDegree_Phi]; decide) (by omega) (by omega)
  intro hs
  refine Equiv.Perm.not_isSolvable _ (le_of_eq ?_) (Group.isSolvable_of_surjective h.2)
  rw_mod_cast [Cardinal.mk_fintype, hc]

end Quintics

/- 将 t⁴ + 1 = z² 的分母同时消去，得到 Fermat42 的整系数方程。 -/
theorem fourth_obstruction (t z : ℚ) (ht : t ≠ 0) (he : t ^ 4 + 1 = z ^ 2) : False := by
  have ht' : t.num ≠ 0 := by
    intro hn
    apply ht
    simpa [hn] using (Rat.num_div_den t).symm
  have td := t.den_ne_zero
  have zd := z.den_ne_zero
  apply not_fermat_42 (a := t.num * z.den) (b := (t.den : ℤ) * z.den)
    (c := z.num * (t.den : ℤ) ^ 2 * z.den) (by positivity) (by positivity)
  rw [← Rat.num_div_den t, ← Rat.num_div_den z] at he
  field_simp at he
  apply Int.cast_injective (α := ℚ)
  push_cast
  linear_combination (z.den : ℚ)^2 * he

theorem torsion_only (x : ℚ) (hx : x ∈ coordinates (cubic 1 0 (-4) 0)) :
    x = 0 ∨ x = 2 ∨ x = -2 := by
  obtain ⟨y, hy⟩ := hx
  norm_num [cubic] at hy
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  by_cases hy0 : y = 0
  · have hz : x * (x - 2) * (x - -2) = 0 := by rw [hy0] at hy; linear_combination -hy
    simp only [mul_eq_zero, sub_eq_zero, hx0, false_or] at hz
    exact Or.inr hz
  exfalso
  apply fourth_obstruction (2*x/y) (x*(x^2+4)/y^2) (by positivity)
  field_simp
  rw [show y ^ 4 = (x ^ 3 + -(4 * x))^2 by rw [← hy, ← pow_mul]]
  ring

theorem solvable_four : Group.IsSolvable (Equiv.Perm (Fin 4)) := by
  have hc : Nat.card (Fin 4) = 4 := by simp
  have : Group.IsSolvable (alternatingGroup (Fin 4)) := by
    apply (Group.isSolvable_iff_subgroup_quotient (commutator (alternatingGroup (Fin 4)))).mpr
    constructor
    · rw [← alternatingGroup.kleinFour_eq_commutator hc]
      have := alternatingGroup.kleinFour_isKleinFour hc
      exact Group.isSolvable_of_comm (mul_comm_of_exponent_two IsKleinFour.exponent_two)
    · apply Group.isSolvable_of_comm
      exact (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl).is_comm.comm
  exact Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 4)).subtype
    Equiv.Perm.sign (by rw [Subgroup.range_subtype]; exact le_rfl)

theorem small_gal (p : ℚ[X]) (hp : p.natDegree ≤ 4) : Group.IsSolvable p.Gal := by
  classical
  have := splits_ℚ_ℂ (p := p)
  have := solvable_four
  have bound := (p.ncard_rootSet_le ℂ).trans hp
  have emb : Nonempty (p.rootSet ℂ ↪ Fin 4) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin]
    simpa [Set.ncard, Nat.card_eq_fintype_card] using bound
  have : Group.IsSolvable (Equiv.Perm (p.rootSet ℂ)) :=
    Group.isSolvable_of_isSolvable_injective (Equiv.Perm.viaEmbeddingHom_injective emb.some)
  exact Group.isSolvable_of_isSolvable_injective (galActionHom_injective p ℂ)

/- 切线与三次曲线的第三个交点。m 为斜率，u 为新横坐标。 -/
theorem tangent_identity (a b c d x y m u : ℚ)
    (hy : y^2 = a*x^3 + b*x^2 + c*x + d)
    (hm : 2*y*m = 3*a*x^2 + 2*b*x + c)
    (hu : m^2 = a*u + b + 2*a*x) :
    (y + m*(u-x))^2 = a*u^3 + b*u^2 + c*u + d := by
  linear_combination hy + (u-x)*hm + (u-x)^2*hu

theorem doubling (a b c d : ℚ) (ha : a ≠ 0) (hs : (cubic a b c d).Separable) :
    ∃ g h : ℚ[X], transformation (cubic a b c d) g h ∧
      Group.IsSolvable g.Gal ∧ Group.IsSolvable h.Gal ∧ h.natDegree = 3 := by
  let F := cubic a b c d
  let L : ℚ[X] := C (4*b) + C (8*a)*X
  let g := (derivative F)^2 - L*F
  let h := C (4*a)*F
  have hd : F.natDegree = 3 := natDegree_cubic ha
  have hc : 4*a ≠ 0 := by positivity
  have hh : h.natDegree = 3 := (natDegree_C_mul hc).trans hd
  have hg : g.natDegree ≤ 4 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have hder := natDegree_derivative_le F
      apply natDegree_pow_le.trans
      omega
    · have hl : L.natDegree ≤ 1 := by
        unfold L
        rw [add_comm]
        exact natDegree_linear_le
      exact natDegree_mul_le.trans (by omega)
  refine ⟨g, h, ⟨?_, ?_, ?_, ?_⟩, small_gal g hg, small_gal h (by omega), hh⟩
  · intro hz
    rw [hz, natDegree_zero] at hh
    contradiction
  · have hu : IsUnit (C (4*a)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    dsimp only [h, g]
    rw [isCoprime_mul_unit_left_right hu, IsCoprime.sub_mul_right_left_iff]
    exact ((separable_def F).mp hs).symm.pow_left
  · omega
  · rintro x ⟨y, hy⟩ hne
    change y^2 = F.eval x at hy
    have hy0 : y ≠ 0 := by
      intro hz
      apply hne
      simp [h, ← hy, hz]
    let m := (derivative F).eval x / (2*y)
    let u := g.eval x / h.eval x
    refine ⟨y + m*(u-x), ?_⟩
    have hm : 2*y*m = 3*a*x^2 + 2*b*x + c := by
      dsimp only [m]
      rw [mul_div_cancel₀ _ (by positivity : 2*y ≠ 0)]
      simp [F, cubic]
      ring
    have hu : m^2 = a*u + b + 2*a*x := by
      dsimp only [m, u, g, h, L]
      simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_C, eval_X, ← hy]
      field_simp
      ring
    have hy' : y^2 = a*x^3 + b*x^2 + c*x + d := by simpa [F, cubic] using hy
    simpa only [cubic, eval_add, eval_mul, eval_pow, eval_C, eval_X] using
      tangent_identity a b c d x y m u hy' hm hu

theorem curve_separable : (cubic 1 0 (-4) 0).Separable := by
  refine ⟨C (-9/32) * X, C (3/32)*X^2 - C (1/4), ?_⟩
  apply Polynomial.funext
  intro x
  norm_num [cubic, derivative_X_pow]
  ring

/- 极点和不动点各自只有有限多个。 -/
theorem many_moved {F g h : ℚ[X]} (hinf : (coordinates F).Infinite)
    (ht : transformation F g h) (hd : h.natDegree = 3) :
    {x ∈ coordinates F | h.eval x ≠ 0 ∧ g.eval x / h.eval x ≠ x}.Infinite := by
  have hn : g - X*h ≠ 0 := by
    intro hz
    have hdvd : h ∣ g := (sub_eq_zero.mp hz).symm ▸ dvd_mul_left h X
    have hu := ht.2.1.symm.isUnit_of_dvd hdvd
    have := natDegree_eq_zero_of_isUnit hu
    omega
  have hfin := (finite_setOfPred_isRoot ht.1).union (finite_setOfPred_isRoot hn)
  apply (hinf.sdiff hfin).mono
  rintro x ⟨hx, he⟩
  have hx0 : h.eval x ≠ 0 := fun e => he (Or.inl e)
  refine ⟨hx, hx0, fun heq => he (Or.inr ?_)⟩
  change (g - X*h).eval x = 0
  rw [eval_sub, eval_mul, eval_X, (div_eq_iff hx0).mp heq, sub_self]

end MO214586

open MO214586

theorem OMA.solution : type_of% @OMA.S_mo_214586_c2.main := by
  constructor
  · let g := C (-3 : ℚ) * X * Φ ℚ 16 2
    let h := Φ ℚ 16 6
    have hi : Irreducible (Φ ℚ 16 2) := irreducible_Phi 16 2 2 (by decide)
      (by decide) (by decide) (by decide)
    have hj : Irreducible h := irreducible_Phi 16 6 2 (by decide)
      (by decide) (by decide) (by decide)
    have hdef : ∀ x ∈ coordinates (cubic 1 0 (-4) 0), h.eval x ≠ 0 := by
      intro x hx
      rcases torsion_only x hx with rfl | rfl | rfl <;> norm_num [h, Φ]
    refine ⟨1, 0, -4, 0, g, h, one_ne_zero, curve_separable,
      ⟨hj.ne_zero, ?_, ?_, ?_⟩, hdef, ?_, ?_, quintic_bad 16 6 (by decide) hj⟩
    · apply IsCoprime.mul_left
      · rw [isCoprime_mul_unit_left_left (isUnit_C.mpr (by norm_num : IsUnit (-3 : ℚ)))]
        refine ⟨C (1/6) * (C 16 - X^4), C (1/6), ?_⟩
        apply Polynomial.funext
        intro x
        norm_num [h, Φ]
        ring
      · refine ⟨C (-1/4), C (1/4), ?_⟩
        apply Polynomial.funext
        intro x
        norm_num [h, Φ]
        ring
    · apply le_max_of_le_right
      rw [show h.natDegree = 5 from natDegree_Phi 16 6]
      decide
    · intro x hx _
      refine ⟨0, ?_⟩
      rcases torsion_only x hx with rfl | rfl | rfl <;> norm_num [cubic, g, h, Φ]
    · exact ⟨2, ⟨0, by norm_num [cubic]⟩, by norm_num [g, h, Φ]⟩
    · intro hsol
      have gn : g ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) X_ne_zero) hi.ne_zero
      exact quintic_bad 16 2 (by decide) hi
        (Group.isSolvable_of_surjective (restrictDvd_surjective (dvd_mul_left _ _) gn))
  · intro a b c d ha hs hinf
    obtain ⟨g, h, ht, hg, hh, hd⟩ := doubling a b c d ha hs
    exact ⟨g, h, ht, hg, hh, many_moved hinf ht hd⟩
