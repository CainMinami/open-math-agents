import OMAStatements.S_mo_240153_c2
import Mathlib

open Polynomial OMA.S_mo_240153_c2

namespace Mo240153c2

variable {K : Type} [Field K]

lemma op_apply (a : ℕ →₀ K[X]) (f : K[X]) :
    op a f = ∑ j ∈ a.support, a j * derivative^[j] f := by
  simp [op, LinearMap.sum_apply, Module.End.pow_apply]

lemma shift_mem {a : ℕ →₀ K[X]} (ha : a ≠ 0) :
    ∃ j ∈ a.support, ((a j).natDegree : ℤ) - j = shift a := by
  have hne : ((fun j : ℕ => ((a j).natDegree : ℤ) - j) '' (a.support : Set ℕ)).Nonempty :=
    (Finset.coe_nonempty.2 (Finsupp.support_nonempty_iff.2 ha)).image _
  obtain ⟨j, hj, h⟩ := Int.csSup_mem hne (a.support.finite_toSet.image _).bddAbove
  exact ⟨j, hj, h⟩

lemma le_shift (a : ℕ →₀ K[X]) {j : ℕ} (hj : j ∈ a.support) :
    ((a j).natDegree : ℤ) ≤ j + shift a := by
  have := le_csSup (a.support.finite_toSet.image
    (fun j : ℕ => ((a j).natDegree : ℤ) - j)).bddAbove (Set.mem_image_of_mem _ hj)
  have h2 : ((a j).natDegree : ℤ) - j ≤ shift a := this
  omega

/-- The degree filtration: coefficients of `D f` at and above the expected top degree. -/
lemma coeff_op (a : ℕ →₀ K[X]) (f : K[X]) (k i : ℕ) (hf : f.natDegree ≤ k)
    (hi : (k : ℤ) + shift a ≤ i) :
    (op a f).coeff i = if (i : ℤ) = k + shift a then indicial a k * f.coeff k else 0 := by
  have key : ∀ j ∈ a.support, (a j * derivative^[j] f).coeff i =
      if (i : ℤ) = k + shift a then
        (if 0 ≤ (j : ℤ) + shift a then (a j).coeff ((j : ℤ) + shift a).toNat else 0) *
          (k.descFactorial j : K) * f.coeff k else 0 := by
    intro j hj
    have h1 := le_shift a hj
    have h0 : 0 ≤ (j : ℤ) + shift a := le_trans (by positivity) h1
    rw [if_pos h0]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = j + shift a := ⟨_, Int.toNat_of_nonneg h0⟩
    rw [← ht, Int.toNat_natCast]
    have h1' : (a j).natDegree ≤ t := by omega
    by_cases hjk : k < j
    · rw [iterate_derivative_eq_zero (lt_of_le_of_lt hf hjk), Nat.descFactorial_eq_zero_iff_lt.2 hjk]
      simp
    · push Not at hjk
      have h2 : (derivative^[j] f).natDegree ≤ k - j :=
        (natDegree_iterate_derivative f j).trans (Nat.sub_le_sub_right hf j)
      by_cases he : (i : ℤ) = k + shift a
      · rw [if_pos he]
        have : i = t + (k - j) := by omega
        rw [this, coeff_mul_add_eq_of_natDegree_le h1' h2, coeff_iterate_derivative,
          Nat.sub_add_cancel hjk, nsmul_eq_mul]
        ring
      · rw [if_neg he]
        apply coeff_eq_zero_of_natDegree_lt
        have := natDegree_mul_le_of_le h1' h2
        omega
  rw [op_apply, finsetSum_coeff, Finset.sum_congr rfl key]
  split_ifs
  · rw [indicial, Finset.sum_mul]
  · simp

lemma indicial_shift (a : ℕ →₀ K[X]) {k : ℕ} (h : indicial a k ≠ 0) : 0 ≤ (k : ℤ) + shift a := by
  by_contra hneg
  apply h
  refine Finset.sum_eq_zero fun j hj => ?_
  have h1 := le_shift a hj
  have : k < j := by omega
  rw [Nat.descFactorial_eq_zero_iff_lt.2 this]
  simp

lemma exists_bound [CharZero K] {a : ℕ →₀ K[X]} (ha : a ≠ 0) :
    ∃ N : ℕ, ∀ k ≥ N, indicial a k ≠ 0 := by
  classical
  let c : ℕ → K := fun j =>
    if 0 ≤ (j : ℤ) + shift a then (a j).coeff ((j : ℤ) + shift a).toNat else 0
  let φ : K[X] := ∑ j ∈ a.support, C (c j) * descPochhammer K j
  have hφ : ∀ k : ℕ, φ.eval (k : K) = indicial a k := by
    intro k
    simp only [φ, eval_finsetSum, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial]
    rfl
  have hex : ∃ j, j ∈ a.support ∧ c j ≠ 0 := by
    obtain ⟨j, hj, h⟩ := shift_mem ha
    refine ⟨j, hj, ?_⟩
    have h2 : (j : ℤ) + shift a = ((a j).natDegree : ℕ) := by omega
    simp only [c, h2, Int.toNat_natCast, Nat.cast_nonneg, if_true]
    exact leadingCoeff_ne_zero.2 (Finsupp.mem_support_iff.1 hj)
  have hφ0 : φ ≠ 0 := by
    intro h0
    have h1 := hφ (Nat.find hex)
    obtain ⟨hm, hc⟩ := Nat.find_spec hex
    rw [h0, eval_zero, indicial, Finset.sum_eq_single (Nat.find hex)] at h1
    · rw [Nat.descFactorial_self] at h1
      exact mul_ne_zero hc (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) h1.symm
    · intro j hj hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : c j = 0 := by
          by_contra hcj
          exact Nat.find_min hex hlt ⟨hj, hcj⟩
        change c j * _ = 0
        rw [this, zero_mul]
      · rw [Nat.descFactorial_eq_zero_iff_lt.2 hgt]
        simp
    · intro h
      exact absurd hm h
  have hfin : {k : ℕ | indicial a k = 0}.Finite := by
    refine Set.Finite.subset ((φ.roots.toFinset.finite_toSet).preimage
      (Nat.cast_injective (R := K)).injOn) fun k hk => ?_
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    rw [mem_roots hφ0, IsRoot, hφ]
    exact hk
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨B + 1, fun k hk h => ?_⟩
  have := hB (show k ∈ {k : ℕ | indicial a k = 0} from h)
  omega

section bounded
variable {a : ℕ →₀ K[X]} {N : ℕ} (hN : ∀ k ≥ N, indicial a k ≠ 0)
include hN

lemma low_of_low {h : K[X]} (hh : op a h ∈ degreeLT K ((N : ℤ) + shift a).toNat) :
    h ∈ degreeLT K N := by
  rw [mem_degreeLT] at hh ⊢
  by_contra hc
  have h0 : h ≠ 0 := by
    rintro rfl
    exact hc (by simp)
  have hk : N ≤ h.natDegree := by
    rw [← natDegree_lt_iff_degree_lt h0] at hc
    omega
  have hs := indicial_shift a (hN _ le_rfl)
  have hs' := indicial_shift a (hN _ hk)
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = h.natDegree + shift a := ⟨_, Int.toNat_of_nonneg hs'⟩
  have h1 := coeff_op a h h.natDegree i le_rfl hi.ge
  rw [if_pos hi, coeff_eq_zero_of_degree_lt] at h1
  · exact mul_ne_zero (hN _ hk) (leadingCoeff_ne_zero.2 h0) h1.symm
  · refine lt_of_lt_of_le hh ?_
    exact_mod_cast (show ((N : ℤ) + shift a).toNat ≤ i by omega)

lemma op_low {h : K[X]} (hh : h ∈ degreeLT K N) :
    op a h ∈ degreeLT K ((N : ℤ) + shift a).toNat := by
  rw [mem_degreeLT] at hh ⊢
  have hs := indicial_shift a (hN _ le_rfl)
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    have : h = 0 := by
      rw [← degree_eq_bot]
      simpa using hh
    simp [this]
  · have h1 : h.natDegree ≤ N - 1 := by
      by_cases hz : h = 0
      · simp [hz]
      · rw [← natDegree_lt_iff_degree_lt hz] at hh
        omega
    rw [coeff_op a h (N - 1) i h1 (by omega), if_neg (by omega)]

lemma reduce (F : K[X]) :
    ∃ r ∈ degreeLT K ((N : ℤ) + shift a).toNat, F - r ∈ LinearMap.range (op a) := by
  have hs := indicial_shift a (hN _ le_rfl)
  have main : ∀ e : ℕ, ∀ F : K[X], F.degree < e →
      ∃ r ∈ degreeLT K ((N : ℤ) + shift a).toNat, F - r ∈ LinearMap.range (op a) := by
    intro e
    induction e with
    | zero =>
      intro F hF
      have : F = 0 := by
        rw [← degree_eq_bot]
        simpa using hF
      exact ⟨0, Submodule.zero_mem _, by simp [this]⟩
    | succ e ih =>
      intro F hF
      by_cases he : e < ((N : ℤ) + shift a).toNat
      · refine ⟨F, mem_degreeLT.2 (lt_of_lt_of_le hF ?_), by simp⟩
        exact_mod_cast he
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = e - shift a := ⟨_, Int.toNat_of_nonneg (by omega)⟩
        have hkN : N ≤ k := by omega
        let m : K[X] := monomial k (F.coeff e / indicial a k)
        have hm : m.natDegree ≤ k := natDegree_monomial_le _
        have hlt : (F - op a m).degree < e := by
          rw [degree_lt_iff_coeff_zero]
          intro i hi
          rw [coeff_sub, coeff_op a m k i hm (by omega)]
          split_ifs with h
          · have : i = e := by omega
            subst this
            simp only [m, coeff_monomial, if_true]
            field_simp [hN k hkN]
            simp
          · rw [coeff_eq_zero_of_degree_lt, sub_zero]
            refine lt_of_lt_of_le hF ?_
            exact_mod_cast (show e + 1 ≤ i by omega)
        obtain ⟨r, hr, g, hg⟩ := ih _ hlt
        exact ⟨r, hr, g + m, by rw [map_add, hg]; ring⟩
  by_cases h0 : F = 0
  · exact ⟨0, Submodule.zero_mem _, by simp [h0]⟩
  · exact main (F.natDegree + 1) F ((natDegree_lt_iff_degree_lt h0).1 (Nat.lt_succ_self _))

end bounded

lemma finrank_low (n : ℕ) : Module.finrank K (degreeLT K n) = n := by
  rw [(degreeLTEquiv K n).finrank_eq]
  simp

instance finite_low (n : ℕ) : FiniteDimensional K (degreeLT K n) :=
  Module.Finite.equiv (degreeLTEquiv K n).symm

end Mo240153c2

open Mo240153c2 in
theorem OMA.solution : type_of% @OMA.S_mo_240153_c2.main := by
  intro K _ _ a ha
  have hker : ∀ N : ℕ, (∀ k ≥ N, indicial a k ≠ 0) → LinearMap.ker (op a) ≤ degreeLT K N := by
    intro N hN h hh
    refine low_of_low hN ?_
    rw [LinearMap.mem_ker.1 hh]
    exact Submodule.zero_mem _
  obtain ⟨N, hN⟩ := exists_bound ha
  have hs := indicial_shift a (hN _ le_rfl)
  refine ⟨⟨N, hN⟩, fun N hN => ⟨indicial_shift a (hN _ le_rfl), hker N hN, fun F hF => ⟨?_, ?_⟩⟩, ?_⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h, low_of_low hN hF, rfl⟩
  · rintro ⟨h, _, rfl⟩
    exact ⟨h, rfl⟩
  set M := ((N : ℤ) + shift a).toNat with hM
  let q : degreeLT K M →ₗ[K] K[X] ⧸ LinearMap.range (op a) :=
    (LinearMap.range (op a)).mkQ ∘ₗ (degreeLT K M).subtype
  let D' : degreeLT K N →ₗ[K] degreeLT K M :=
    ((op a) ∘ₗ (degreeLT K N).subtype).codRestrict _ fun h => op_low hN h.2
  have hq : LinearMap.range q = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨F, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨r, hr, h⟩ := reduce hN F
    refine ⟨⟨r, hr⟩, ?_⟩
    change Submodule.Quotient.mk r = Submodule.Quotient.mk F
    exact ((Submodule.Quotient.eq _).2 h).symm
  have hqk : LinearMap.ker q = LinearMap.range D' := by
    ext ⟨F, hF⟩
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    have : q ⟨F, hF⟩ = 0 ↔ F ∈ LinearMap.range (op a) := Submodule.Quotient.mk_eq_zero _
    rw [this]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨⟨h, low_of_low hN hF⟩, rfl⟩
    · rintro ⟨h, hh⟩
      exact ⟨h.1, congrArg Subtype.val hh⟩
  have hfk : FiniteDimensional K (LinearMap.ker (op a)) :=
    Submodule.finiteDimensional_of_le (hker N hN)
  refine ⟨Module.Finite.of_surjective q (LinearMap.range_eq_top.1 hq), hfk, ?_⟩
  have e1 := q.finrank_range_add_finrank_ker
  have e2 := D'.finrank_range_add_finrank_ker
  have e3 : Module.finrank K (LinearMap.ker D') = Module.finrank K (LinearMap.ker (op a)) := by
    have : (LinearMap.ker D').map (degreeLT K N).subtype = LinearMap.ker (op a) := by
      ext h
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact congrArg Subtype.val (LinearMap.mem_ker.1 hg)
      · intro hh
        exact ⟨⟨h, hker N hN hh⟩, LinearMap.mem_ker.2 (Subtype.ext hh), rfl⟩
    rw [← this, Submodule.finrank_map_subtype_eq]
  rw [hq, finrank_top, hqk, finrank_low] at e1
  rw [e3, finrank_low] at e2
  omega
