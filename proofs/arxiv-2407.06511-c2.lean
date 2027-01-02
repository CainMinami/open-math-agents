import OMAStatements.S_arxiv_2407_06511_c2
import Mathlib

namespace Y6_06511
open OMA.S_arxiv_2407_06511_c2 MvPolynomial
open scoped Pointwise

lemma simplex_eq (n : ℕ) : simplex n = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro x (rfl | ⟨i, rfl⟩)
      · simp
      · refine ⟨fun j => ?_, by simp⟩
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
    · intro x hx y hy a b ha hb hab
      refine ⟨fun i => ?_, ?_⟩
      · have := mul_nonneg ha (hx.1 i)
        have := mul_nonneg hb (hy.1 i)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        nlinarith [hx.2, hy.2]
  · rintro x ⟨h0, h1⟩
    have hc := convex_convexHull ℝ (insert (0 : Fin n → ℝ) (Set.range fun i => Pi.single i 1))
    have := hc.sum_mem (t := Finset.univ) (w := fun o : Option (Fin n) => o.elim (1 - ∑ i, x i) x)
      (z := fun o : Option (Fin n) => o.elim 0 fun i => Pi.single i 1)
      (by rintro (_ | i) -
          · simpa using h1
          · exact h0 i) (by simp [Fintype.sum_option])
      (by rintro (_ | i) -
          · exact subset_convexHull _ _ (Set.mem_insert _ _)
          · exact subset_convexHull _ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    have e : ∑ o : Option (Fin n), (o.elim (1 - ∑ i, x i) x : ℝ) • (o.elim 0 fun i => Pi.single i 1 : Fin n → ℝ) = x := by
      rw [Fintype.sum_option]
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e] at this
    exact this

/-- Exponents of degree at most `d`. -/
def B (n d : ℕ) : Finset (Fin n →₀ ℕ) := (Finset.range (d + 1)).biUnion fun e => Finset.finsuppAntidiag Finset.univ e

lemma mem_B (n d : ℕ) (s : Fin n →₀ ℕ) : s ∈ B n d ↔ ∑ i, s i ≤ d := by
  simp [B, Finset.mem_finsuppAntidiag]

lemma card_B (n d : ℕ) : (B n d).card = ∑ e ∈ Finset.range (d + 1), (n + e - 1).choose e := by
  rw [B, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.card_finsuppAntidiag_nat_eq_choose]; simp
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs ht
    rw [Finset.mem_finsuppAntidiag] at hs ht
    exact hab (hs.1.symm.trans ht.1)

lemma pts (n m : ℕ) (x : Fin n → ℝ) :
    x ∈ latticePoints (simplex n) m ↔ ∃ s ∈ B n m, x = fun i => (s i : ℝ) := by
  have hz : x ∈ (m : ℝ) • simplex n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hne : (simplex n).Nonempty := ⟨0, subset_convexHull _ _ (Set.mem_insert _ _)⟩
      rw [Nat.cast_zero, Set.zero_smul_set hne, Set.mem_zero]
      constructor
      · rintro rfl; simp
      · rintro ⟨h0, h1⟩
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).1 (le_antisymm h1 (Finset.sum_nonneg fun i _ => h0 i))
        funext i; exact this i (Finset.mem_univ i)
    · have hm' : (0:ℝ) < m := by exact_mod_cast hm
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hm'.ne', simplex_eq]
      simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      refine and_congr (forall_congr' fun i => ?_) ?_
      · rw [mul_nonneg_iff_of_pos_left (inv_pos.2 hm')]
      · rw [inv_mul_le_iff₀ hm', mul_one]
  constructor
  · rintro ⟨h, hk⟩
    obtain ⟨h0, h1⟩ := hz.1 h
    choose k hk using hk
    have hk0 : ∀ i, 0 ≤ k i := fun i => by have := h0 i; rw [hk i] at this; exact_mod_cast this
    have e : ∀ i, x i = ((k i).toNat : ℝ) := fun i => by
      rw [hk i]; exact_mod_cast (Int.toNat_of_nonneg (hk0 i)).symm
    refine ⟨Finsupp.equivFunOnFinite.symm fun i => (k i).toNat, ?_, ?_⟩
    · rw [mem_B]
      simp only [e] at h1
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      exact_mod_cast h1
    · funext i; simpa using e i
  · rintro ⟨s, hs, rfl⟩
    rw [mem_B] at hs
    exact ⟨hz.2 ⟨fun i => Nat.cast_nonneg _, by simp only; exact_mod_cast hs⟩, fun i => ⟨s i, by simp⟩⟩

noncomputable def eqv (n m : ℕ) : B n m ≃ latticePoints (simplex n) m :=
  Equiv.ofBijective (fun s => ⟨fun i => (s.1 i : ℝ), (pts n m _).2 ⟨s.1, s.2, rfl⟩⟩) ⟨by
    intro s t e
    apply Subtype.ext
    ext i
    have h : ((s.1 i : ℕ) : ℝ) = (t.1 i : ℕ) := congrFun (congrArg Subtype.val e) i
    exact_mod_cast h, by
    rintro ⟨x, hx⟩
    obtain ⟨s, hs, rfl⟩ := (pts n m x).1 hx
    exact ⟨⟨s, hs⟩, rfl⟩⟩

lemma res_inj (n m : ℕ) (f : MvPolynomial (Fin n) ℝ) (hf : f.totalDegree ≤ m)
    (h0 : res (latticePoints (simplex n) m) f = 0) : f = 0 := by
  by_contra hne
  obtain ⟨t, ht, htd⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.2 hne) fun s => s.sum fun _ e => e
  have hdeg : f.totalDegree = t.degree := by rw [totalDegree, htd]; rfl
  obtain ⟨s, hs, hev⟩ := combinatorial_nullstellensatz_exists_eval_nonzero f t (mem_support_iff.1 ht) hdeg
    (fun i => (Finset.range (t i + 1)).image fun k : ℕ => (k : ℝ))
    (fun i => by rw [Finset.card_image_of_injective _ Nat.cast_injective]; simp)
  simp only [Finset.mem_image, Finset.mem_range] at hs
  choose k hk hks using hs
  have hmem : s ∈ latticePoints (simplex n) m := by
    refine (pts n m s).2 ⟨Finsupp.equivFunOnFinite.symm k, ?_, by funext i; simp [hks]⟩
    rw [mem_B]
    refine le_trans ?_ (hdeg ▸ hf)
    rw [Finsupp.degree_eq_sum]
    exact Finset.sum_le_sum fun i _ => by simpa using Nat.lt_succ_iff.1 (hk i)
  have := congrFun h0 ⟨s, hmem⟩
  apply hev
  simpa [res, aeval_eq_eval] using this

lemma finrank_deg (n d : ℕ) : Module.finrank ℝ (restrictTotalDegree (Fin n) ℝ d) = (B n d).card := by
  rw [restrictTotalDegree, Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _), ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_)
  rw [mem_B, Set.mem_ofPred_eq, Finsupp.sum_fintype _ _ fun _ => rfl]

lemma h_le (n m d : ℕ) (hd : d ≤ m) : h (latticePoints (simplex n) m) d = (B n d).card := by
  rw [h, ← finrank_deg, ← LinearMap.range_domRestrict]
  refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun p hp => Subtype.ext ?_)
  exact res_inj n m p.1 (((mem_restrictTotalDegree _ _ _).1 p.2).trans hd) hp

lemma h_ge (n m d : ℕ) (hd : m ≤ d) : h (latticePoints (simplex n) m) d = (B n m).card := by
  have : Finite (latticePoints (simplex n) m) := Finite.of_equiv _ (eqv n m)
  apply le_antisymm
  · refine (Submodule.finrank_le _).trans ?_
    have := Fintype.ofFinite (latticePoints (simplex n) m)
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, ← Nat.card_congr (eqv n m), Nat.card_eq_finsetCard]
  · rw [← h_le n m m le_rfl]
    refine Submodule.finrank_mono (Submodule.map_mono fun p hp => ?_)
    rw [mem_restrictTotalDegree] at hp ⊢
    exact hp.trans hd

lemma hilb_eq (n m d : ℕ) : hilb (latticePoints (simplex n) m) d = if d ≤ m then ((n + d - 1).choose d : ℤ) else 0 := by
  cases d with
  | zero => rw [hilb, h_le n m 0 (Nat.zero_le _), card_B]; simp
  | succ d =>
    rw [hilb]
    split_ifs with hd
    · rw [h_le n m _ hd, h_le n m d (by omega), card_B, card_B, Finset.sum_range_succ _ (d + 1)]
      push_cast; ring
    · rw [h_ge n m _ (by omega), h_ge n m d (by omega), sub_self]

open PowerSeries in
lemma series (n : ℕ) : (PowerSeries.mk fun m => PowerSeries.C (((n + m - 1).choose m : ℕ) : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ m) *
    (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) ^ n = 1 := by
  simp only [← Nat.multichoose_eq]
  induction n with
  | zero =>
    ext m : 1
    rw [pow_zero, mul_one, coeff_mk, PowerSeries.coeff_one]
    cases m <;> simp
  | succ n ih =>
    have step : (PowerSeries.mk fun m => PowerSeries.C (((n + 1).multichoose m : ℕ) : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ m) *
        (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) =
        PowerSeries.mk fun m => PowerSeries.C ((n.multichoose m : ℕ) : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ m := by
      ext m : 1
      rw [mul_sub, mul_one, map_sub, ← mul_assoc]
      cases m with
      | zero => simp
      | succ m =>
        rw [coeff_succ_mul_X, coeff_mul_C, coeff_mk, coeff_mk, coeff_mk, Nat.multichoose_succ_succ]
        push_cast; rw [map_add]; ring
    rw [pow_succ', ← mul_assoc, step, ih]

open PowerSeries in
lemma ehr (n : ℕ) : qEhrhart (simplex n) * ((1 - PowerSeries.X) * (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) ^ n) = 1 := by
  have e : ∀ m, coeff m (qEhrhart (simplex n)) = PowerSeries.mk fun d => if d ≤ m then ((n + d - 1).choose d : ℤ) else 0 := by
    intro m
    rw [qEhrhart, coeff_mk]; congr 1; funext d; exact hilb_eq n m d
  have step : qEhrhart (simplex n) * (1 - PowerSeries.X) =
      PowerSeries.mk fun m => PowerSeries.C (((n + m - 1).choose m : ℕ) : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ m := by
    ext m : 1
    rw [mul_sub, mul_one, map_sub, coeff_mk]
    cases m with
    | zero =>
      rw [coeff_zero_mul_X, sub_zero, e]
      ext d
      cases d <;> simp
    | succ m =>
      rw [coeff_succ_mul_X, e, e]
      ext d
      rw [map_sub, coeff_mk, coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      rcases lt_trichotomy d (m + 1) with hd | rfl | hd
      · rw [if_pos hd.le, if_pos (by omega), if_neg hd.ne]; simp
      · simp
      · rw [if_neg (by omega), if_neg (by omega), if_neg hd.ne']; simp
  rw [← mul_assoc, step, series n]

end Y6_06511

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_06511_c2.main := fun n =>
  ⟨Y6_06511.hilb_eq n, Y6_06511.ehr n⟩
