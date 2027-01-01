import OMAStatements.S_mo_467091_c2

open scoped BigOperators
open Polynomial

namespace OMA.P_mo_467091_c2

open OMA.S_mo_467091_c2

/-! ### Section 1: Parent `A₂` inversion counts and `Polynomial` root helper -/

lemma parent_A2 : ∀ k : Fin 4,
    ((Finset.univ : Finset (Fin 3 → Fin 3)).filter
      (fun p => Function.Injective p ∧ inversions p = k.val)).card =
        if k.val = 0 ∨ k.val = 3 then 1 else 2 := by
  decide

lemma poly_eq_zero_of_natDegree_le_of_roots {K : Type*} [Field K] {f : Polynomial K}
    {d : ℕ} {S : Finset K} (hdeg : f.natDegree ≤ d) (hcard : d < S.card)
    (hroots : ∀ a ∈ S, f.eval a = 0) : f = 0 := by
  classical
  by_contra hne
  have hsub : S ⊆ f.roots.toFinset := fun a ha =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hroots a ha))
  have h1 : S.card ≤ f.roots.toFinset.card := Finset.card_le_card hsub
  have h2 : f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
  have h3 : f.roots.card ≤ f.natDegree := Polynomial.card_roots' f
  omega

lemma poly_eq_of_natDegree_le_of_lead_of_roots {K : Type*} [Field K] {f : Polynomial K}
    {d : ℕ} {S : Finset K} (hdeg : f.natDegree ≤ d) (hcard : S.card = d)
    (hlead : f.coeff d = 0) (hroots : ∀ a ∈ S, f.eval a = 0) : f = 0 := by
  have hlt : f.natDegree < d ∨ f = 0 := by
    by_cases hf : f = 0
    · exact Or.inr hf
    · left
      by_contra hge
      have heq : f.natDegree = d := by omega
      have hlc : f.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq, hlead]
      exact hf (Polynomial.leadingCoeff_eq_zero.mp hlc)
  rcases hlt with hlt | hf
  · by_cases hd : d = 0
    · omega
    · exact poly_eq_zero_of_natDegree_le_of_roots (by omega : f.natDegree ≤ d - 1) (by omega) hroots
  · exact hf

lemma poly_prod_natDegree_le {K ι : Type*} [Field K] (s : Finset ι) (f : ι → Polynomial K)
    (b : ι → ℕ) (hb : ∀ i ∈ s, (f i).natDegree ≤ b i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    exact le_trans Polynomial.natDegree_mul_le
      (add_le_add (hb a (Finset.mem_insert_self a t))
        (ih fun i hi => hb i (Finset.mem_insert_of_mem hi)))

lemma poly_prod_coeff_top {K ι : Type*} [Field K] (s : Finset ι) (f : ι → Polynomial K)
    (b : ι → ℕ) (hb : ∀ i ∈ s, (f i).natDegree ≤ b i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, b i) = ∏ i ∈ s, (f i).coeff (b i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, Finset.prod_insert hat]
    have h1 := hb a (Finset.mem_insert_self a t)
    have h2 := poly_prod_natDegree_le t f b (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    rw [Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (b a, ∑ i ∈ t, b i)]
    · rw [ih (fun i hi => hb i (Finset.mem_insert_of_mem hi))]
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have : b a < p.1 ∨ ∑ i ∈ t, b i < p.2 := by
        by_contra h; push Not at h
        exact hne (Prod.ext (by omega) (by omega))
      rcases this with hgt | hgt
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 hgt), zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h2 hgt), mul_zero]
    · intro hnot
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl : (b a, ∑ i ∈ t, b i) ∈ _) hnot

lemma poly_sum_natDegree_le {K ι : Type*} [Field K] (s : Finset ι) (f : ι → Polynomial K)
    (d : ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (hf a (Finset.mem_insert_self a t))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma poly_eq_zero_of_eval_compl {K : Type*} [Field K] [Infinite K] {f : Polynomial K}
    {B : Finset K} (h : ∀ a : K, a ∉ B → f.eval a = 0) : f = 0 := by
  classical
  by_contra hne
  have hfin : (Set.univ \ (B : Set K)).Finite :=
    (f.roots.toFinset.finite_toSet).subset fun a ha =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (h a ha.2))
  have hu : (Set.univ : Set K) ⊆ (Set.univ \ (B : Set K)) ∪ (B : Set K) :=
    fun a _ => by by_cases hb : a ∈ B; exact Or.inr hb; exact Or.inl ⟨trivial, hb⟩
  exact Set.infinite_univ ((hfin.union B.finite_toSet).subset hu)

lemma poly_int_eq_of_eval_rat_set {p q : Polynomial ℤ} {S : Set ℚ} (hS : S.Infinite)
    (h : ∀ r ∈ S, Polynomial.eval₂ (Int.castRingHom ℚ) r p = Polynomial.eval₂ (Int.castRingHom ℚ) r q) :
    p = q := by
  have hmap : p.map (Int.castRingHom ℚ) = q.map (Int.castRingHom ℚ) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hS.mono fun r hr => ?_)
    change Polynomial.eval r (p.map (Int.castRingHom ℚ)) = Polynomial.eval r (q.map (Int.castRingHom ℚ))
    rw [Polynomial.eval_map, Polynomial.eval_map]
    exact h r hr
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hmap

/-! ### Section 2: Permutation peeling `insPerm` and inversion/sign identities -/

/-- Explicit `insPerm`: sends `i₀ ↦ 0` and `i₀.succAbove k ↦ (p' k).succ`. -/
def insPerm {n : ℕ} (i₀ : Fin (n + 1)) (p' : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (Equiv.Perm.decomposeFin.symm (0, p'.symm)).symm * Fin.cycleRange i₀

lemma insPerm_apply_self {n : ℕ} (i₀ : Fin (n + 1)) (p' : Equiv.Perm (Fin n)) :
    insPerm i₀ p' i₀ = 0 := by
  change (Equiv.Perm.decomposeFin.symm (0, p'.symm)).symm (Fin.cycleRange i₀ i₀) = 0
  rw [Fin.cycleRange_self]
  exact (Equiv.symm_apply_eq _).mpr (by simp [Equiv.Perm.decomposeFin_symm_apply_zero])

lemma insPerm_apply_succAbove {n : ℕ} (i₀ : Fin (n + 1)) (p' : Equiv.Perm (Fin n)) (k : Fin n) :
    insPerm i₀ p' (i₀.succAbove k) = (p' k).succ := by
  change (Equiv.Perm.decomposeFin.symm (0, p'.symm)).symm (Fin.cycleRange i₀ (i₀.succAbove k)) = (p' k).succ
  rw [Fin.cycleRange_succAbove]
  exact (Equiv.symm_apply_eq _).mpr (by simp [Equiv.Perm.decomposeFin_symm_apply_succ])

def insPerm_equiv (n : ℕ) :
    (Fin (n + 1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun pair := insPerm pair.1 pair.2
  invFun w := (w.symm 0, (Equiv.Perm.decomposeFin (Fin.cycleRange (w.symm 0) * w.symm)).2.symm)
  left_inv := fun ⟨i₀, p'⟩ => by
    have hi : (insPerm i₀ p').symm 0 = i₀ := by rw [Equiv.symm_apply_eq, insPerm_apply_self]
    refine Prod.ext hi ?_
    dsimp only
    rw [hi]
    have hq : Fin.cycleRange i₀ * (insPerm i₀ p').symm = Equiv.Perm.decomposeFin.symm (0, p'.symm) := by
      dsimp only [insPerm]
      change Fin.cycleRange i₀ * ((Equiv.Perm.decomposeFin.symm (0, p'.symm)).symm * Fin.cycleRange i₀)⁻¹ = _
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      exact Equiv.ext fun x => rfl
    change (Equiv.Perm.decomposeFin (Fin.cycleRange i₀ * (insPerm i₀ p').symm)).2.symm = p'
    rw [hq, Equiv.apply_symm_apply]
    simp
  right_inv w := by
    let i₀ := w.symm 0
    let q := Fin.cycleRange i₀ * w.symm
    have hq0 : (Equiv.Perm.decomposeFin q).1 = 0 := by
      have hz := Equiv.Perm.decomposeFin_symm_apply_zero (Equiv.Perm.decomposeFin q).1 (Equiv.Perm.decomposeFin q).2
      rw [Prod.mk.eta, Equiv.symm_apply_apply] at hz
      have hqw : q 0 = 0 := by
        change Fin.cycleRange i₀ (w.symm 0) = 0
        exact Fin.cycleRange_self i₀
      exact hz.symm.trans hqw
    have hdec : Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin q).2) = q := by
      rw [← hq0, Prod.mk.eta, Equiv.symm_apply_apply]
    dsimp only [insPerm]
    change (Equiv.Perm.decomposeFin.symm (0, ((Equiv.Perm.decomposeFin q).2.symm).symm)).symm * Fin.cycleRange i₀ = w
    rw [Equiv.symm_symm, hdec]
    change (Fin.cycleRange i₀ * w.symm)⁻¹ * Fin.cycleRange i₀ = w
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact Equiv.ext fun x => rfl

lemma sign_insPerm {n : ℕ} (i₀ : Fin (n + 1)) (p' : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (insPerm i₀ p') = (-1 : ℤˣ) ^ i₀.val * Equiv.Perm.sign p' := by
  dsimp only [insPerm]
  rw [map_mul, Equiv.Perm.sign_symm, Equiv.Perm.decomposeFin.symm_sign, Equiv.Perm.sign_symm,
    Fin.sign_cycleRange]
  simp [mul_comm]

/-- Split `pairsLt (n + 1)` into pairs containing `i₀` (before/after) and lifted `pairsLt n`. -/
lemma pairsLt_split_prod {M : Type*} [CommMonoid M] {n : ℕ} (i₀ : Fin (n + 1))
    (f : Fin (n + 1) × Fin (n + 1) → M) :
    (∏ ij ∈ pairsLt (n + 1), f ij) =
      (∏ a ∈ Finset.univ.filter (· < i₀), f (a, i₀)) *
      (∏ b ∈ Finset.univ.filter (i₀ < ·), f (i₀, b)) *
      (∏ ij ∈ pairsLt n, f (i₀.succAbove ij.1, i₀.succAbove ij.2)) := by
  have hdisj1 : Disjoint
      ((Finset.univ.filter (· < i₀)).image fun a => (a, i₀))
      ((Finset.univ.filter (i₀ < ·)).image fun b => (i₀, b)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, heq⟩
    have := (Prod.mk.inj heq).1
    have hlt := (Finset.mem_filter.mp ha).2
    subst this; exact lt_irrefl _ hlt
  have hdisj2 : Disjoint
      (((Finset.univ.filter (· < i₀)).image fun a => (a, i₀)) ∪
        ((Finset.univ.filter (i₀ < ·)).image fun b => (i₀, b)))
      ((pairsLt n).image fun ij => (i₀.succAbove ij.1, i₀.succAbove ij.2)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨⟨u, v⟩, _, rfl⟩
    rcases Finset.mem_union.mp hx1 with h | h
    · rcases Finset.mem_image.mp h with ⟨a, _, heq⟩
      exact Fin.succAbove_ne i₀ v (Prod.mk.inj heq).2.symm
    · rcases Finset.mem_image.mp h with ⟨b, _, heq⟩
      exact Fin.succAbove_ne i₀ u (Prod.mk.inj heq).1.symm
  have hpart : pairsLt (n + 1) =
      (((Finset.univ.filter (· < i₀)).image fun a => (a, i₀)) ∪
        ((Finset.univ.filter (i₀ < ·)).image fun b => (i₀, b))) ∪
      ((pairsLt n).image fun ij => (i₀.succAbove ij.1, i₀.succAbove ij.2)) := by
    ext ⟨u, v⟩
    simp only [pairsLt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · intro hlt
      by_cases hv : v = i₀
      · subst hv; exact Or.inl (Or.inl ⟨u, hlt, rfl⟩)
      · by_cases hu : u = i₀
        · subst hu; exact Or.inl (Or.inr ⟨v, hlt, rfl⟩)
        · obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hu
          obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq hv
          exact Or.inr ⟨(u', v'), (Fin.succAbove_lt_succAbove_iff).mp hlt, rfl⟩
    · rintro ((⟨a, ha, heq⟩ | ⟨b, hb, heq⟩) | ⟨⟨u', v'⟩, hlt, heq⟩)
      · cases heq; exact ha
      · cases heq; exact hb
      · cases heq; exact Fin.succAbove_lt_succAbove_iff.mpr hlt
  rw [hpart, Finset.prod_union hdisj2, Finset.prod_union hdisj1]
  congr 1
  · congr 1
    · exact Finset.prod_image fun _ _ _ _ h => (Prod.mk.inj h).1
    · exact Finset.prod_image fun _ _ _ _ h => (Prod.mk.inj h).2
  · exact Finset.prod_image fun _ _ _ _ h => Prod.ext
      (Fin.succAbove_right_injective (Prod.mk.inj h).1)
      (Fin.succAbove_right_injective (Prod.mk.inj h).2)

lemma card_filter_lt_fin {n : ℕ} (i₀ : Fin (n + 1)) :
    (Finset.univ.filter (fun a : Fin (n + 1) => a < i₀)).card = i₀.val := by
  have heq : Finset.univ.filter (fun a : Fin (n + 1) => a < i₀) = Finset.Iio i₀ := by
    ext a; simp
  rw [heq, Fin.card_Iio]

lemma card_filter_gt_fin {n : ℕ} (i₀ : Fin (n + 1)) :
    (Finset.univ.filter (fun b : Fin (n + 1) => i₀ < b)).card = n - i₀.val := by
  have h1 : (Finset.univ.filter (fun b : Fin (n + 1) => i₀ < b)) = Finset.Ioi i₀ := by
    ext b; simp
  rw [h1, Fin.card_Ioi]; omega

lemma invPerm_insPerm {n : ℕ} (i₀ : Fin (n + 1)) (p' : Equiv.Perm (Fin n)) :
    invPerm (insPerm i₀ p') = i₀.val + invPerm p' := by
  have hsplit := pairsLt_split_prod (M := Multiplicative ℕ) i₀
    (fun ij => Multiplicative.ofAdd (if insPerm i₀ p' ij.2 < insPerm i₀ p' ij.1 then 1 else 0))
  have hsum : invPerm (insPerm i₀ p') =
      (∑ a ∈ Finset.univ.filter (· < i₀), if insPerm i₀ p' i₀ < insPerm i₀ p' a then 1 else 0) +
      (∑ b ∈ Finset.univ.filter (i₀ < ·), if insPerm i₀ p' b < insPerm i₀ p' i₀ then 1 else 0) +
      (∑ ij ∈ pairsLt n,
        if insPerm i₀ p' (i₀.succAbove ij.2) < insPerm i₀ p' (i₀.succAbove ij.1) then 1 else 0) := by
    have h0 : invPerm (insPerm i₀ p') =
        ∑ ij ∈ pairsLt (n + 1), if insPerm i₀ p' ij.2 < insPerm i₀ p' ij.1 then 1 else 0 := by
      simp only [invPerm, pairsLt, Finset.sum_boole, Nat.cast_id]
      congr 1; ext ⟨u, v⟩; simp
    rw [h0]
    exact congrArg Multiplicative.toAdd hsplit
  rw [hsum]
  have h1 : (∑ a ∈ Finset.univ.filter (· < i₀), if insPerm i₀ p' i₀ < insPerm i₀ p' a then 1 else 0) = i₀.val := by
    have : ∀ a ∈ Finset.univ.filter (· < i₀), insPerm i₀ p' i₀ < insPerm i₀ p' a := fun a ha => by
      rw [insPerm_apply_self]
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt (Finset.mem_filter.mp ha).2)
      rw [insPerm_apply_succAbove]
      exact Fin.succ_pos _
    calc _ = ∑ _a ∈ Finset.univ.filter (· < i₀), 1 := Finset.sum_congr rfl fun a ha => if_pos (this a ha)
      _ = i₀.val := by simp [card_filter_lt_fin]
  have h2 : (∑ b ∈ Finset.univ.filter (i₀ < ·), if insPerm i₀ p' b < insPerm i₀ p' i₀ then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun b _ => by rw [insPerm_apply_self]; exact if_neg (Fin.not_lt_zero _)
  have h3 : (∑ ij ∈ pairsLt n,
      if insPerm i₀ p' (i₀.succAbove ij.2) < insPerm i₀ p' (i₀.succAbove ij.1) then 1 else 0) = invPerm p' := by
    simp only [insPerm_apply_succAbove, Fin.succ_lt_succ_iff, invPerm, pairsLt, Finset.sum_boole, Nat.cast_id]
    congr 1; ext ⟨u, v⟩; simp
  rw [h1, h2, h3]; omega

/-! ### Section 3: Type `A_{n-1}` Macdonald-Weyl-denominator & Chevalley-Solomon -/

lemma sum_perm_q_ins {R : Type*} [CommRing R] {n : ℕ} (q : R) :
    (∑ w : Equiv.Perm (Fin (n + 1)), q ^ invPerm w) =
      (∑ k ∈ Finset.range (n + 1), q ^ k) * ∑ p' : Equiv.Perm (Fin n), q ^ invPerm p' := by
  rw [← Equiv.sum_comp (insPerm_equiv n), Fintype.sum_prod_type]
  change (∑ i₀ : Fin (n + 1), ∑ p' : Equiv.Perm (Fin n), q ^ invPerm (insPerm i₀ p')) = _
  simp_rw [invPerm_insPerm, pow_add, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k => q ^ k) (n + 1)

lemma macdonaldA_alt {K : Type*} [Field K] {n : ℕ} (q : K) (x : Fin n → K) (σ : Equiv.Perm (Fin n)) :
    (∑ w : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign w : ℤ) : K) * ∏ ij ∈ pairsLt n, (x (σ (w ij.1)) - q * x (σ (w ij.2)))) =
      ((Equiv.Perm.sign σ : ℤ) : K) *
        ∑ w : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign w : ℤ) : K) * ∏ ij ∈ pairsLt n, (x (w ij.1) - q * x (w ij.2)) := by
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft σ⁻¹)]
  refine Finset.sum_congr rfl fun w _ => ?_
  change ((Equiv.Perm.sign (σ⁻¹ * w) : ℤ) : K) * ∏ ij ∈ pairsLt n, (x (σ ((σ⁻¹ * w) ij.1)) - q * x (σ ((σ⁻¹ * w) ij.2))) =
    ((Equiv.Perm.sign σ : ℤ) : K) * (((Equiv.Perm.sign w : ℤ) : K) * ∏ ij ∈ pairsLt n, (x (w ij.1) - q * x (w ij.2)))
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  have hsgn : (Equiv.Perm.sign (σ⁻¹ * w) : ℤ) = (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign w : ℤ) := by
    rw [map_mul, Equiv.Perm.sign_inv]; push_cast; rfl
  rw [← mul_assoc]
  congr 1
  change ((Equiv.Perm.sign (σ⁻¹ * w) : ℤ) : K) = _
  rw [hsgn]; push_cast; rfl

lemma macdonaldA_vanish_eq_cz {K : Type*} [Field K] [CharZero K] {n : ℕ} (q : K) (x : Fin n → K)
    {a b : Fin n} (hab : a ≠ b) (heq : x a = x b) :
    (∑ w : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign w : ℤ) : K) * ∏ ij ∈ pairsLt n, (x (w ij.1) - q * x (w ij.2))) = 0 := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap a b
  have hcomp : ∀ i, x (σ i) = x i := fun i => by
    dsimp [σ]
    by_cases ha : i = a
    · subst ha; rw [Equiv.swap_apply_left, heq]
    · by_cases hb : i = b
      · subst hb; rw [Equiv.swap_apply_right, heq]
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  have h := macdonaldA_alt q x σ
  have hsig : ((Equiv.Perm.sign σ : ℤ) : K) = -1 := by
    simp [σ, Equiv.Perm.sign_swap hab]
  simp only [hcomp, hsig] at h
  have h2 : (2 : K) * ∑ w : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign w : ℤ) : K) * ∏ ij ∈ pairsLt n, (x (w ij.1) - q * x (w ij.2)) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

lemma macdonaldA_identity {K : Type*} [Field K] [CharZero K] (n : ℕ) (q : K) (x : Fin n → K) :
    (∑ w : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign w : ℤ) : K) * ∏ ij ∈ pairsLt n, (x (w ij.1) - q * x (w ij.2))) =
      (∑ w : Equiv.Perm (Fin n), q ^ invPerm w) * ∏ ij ∈ pairsLt n, (x ij.1 - x ij.2) := by
  classical
  induction n with
  | zero =>
    simp [pairsLt, invPerm]
  | succ n ih =>
    by_cases hdup : ∃ a b : Fin (n + 1), a ≠ b ∧ x a = x b
    · obtain ⟨a, b, hab, heq⟩ := hdup
      rw [macdonaldA_vanish_eq_cz q x hab heq]
      have hv0 : ∏ ij ∈ pairsLt (n + 1), (x ij.1 - x ij.2) = 0 := by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact Finset.prod_eq_zero (i := (a, b))
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩, hlt⟩)
            (sub_eq_zero.mpr heq)
        · exact Finset.prod_eq_zero (i := (b, a))
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ b, Finset.mem_univ a⟩, hgt⟩)
            (sub_eq_zero.mpr heq.symm)
      rw [hv0, mul_zero]
    · push Not at hdup
      let x' : Fin n → K := fun k => x k.succ
      let lhsPoly : Polynomial K :=
        ∑ w : Equiv.Perm (Fin (n + 1)),
          Polynomial.C ((Equiv.Perm.sign w : ℤ) : K) *
            ∏ ij ∈ pairsLt (n + 1),
              ((if w ij.1 = 0 then Polynomial.X else Polynomial.C (x (w ij.1))) -
                Polynomial.C q * (if w ij.2 = 0 then Polynomial.X else Polynomial.C (x (w ij.2))))
      let rhsPoly : Polynomial K :=
        Polynomial.C (∑ w : Equiv.Perm (Fin (n + 1)), q ^ invPerm w) *
          (∏ k : Fin n, (Polynomial.X - Polynomial.C (x' k))) *
          Polynomial.C (∏ ij ∈ pairsLt n, (x' ij.1 - x' ij.2))
      have heval_l : ∀ t : K, lhsPoly.eval t =
          ∑ w : Equiv.Perm (Fin (n + 1)),
            ((Equiv.Perm.sign w : ℤ) : K) *
              ∏ ij ∈ pairsLt (n + 1), (Fin.cons (α := fun _ => K) t x' (w ij.1) - q * Fin.cons (α := fun _ => K) t x' (w ij.2)) := fun t => by
        simp only [lhsPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_sub]
        refine Finset.sum_congr rfl fun w _ => congrArg _ (Finset.prod_congr rfl fun ij _ => ?_)
        congr 1
        · cases h1 : w ij.1 using Fin.cases with
          | zero => simp
          | succ k => simp [x']
        · congr 1
          cases h2 : w ij.2 using Fin.cases with
          | zero => simp
          | succ k => simp [x']
      have heval_r : ∀ t : K, rhsPoly.eval t =
          (∑ w : Equiv.Perm (Fin (n + 1)), q ^ invPerm w) *
            ∏ ij ∈ pairsLt (n + 1), (Fin.cons (α := fun _ => K) t x' ij.1 - Fin.cons (α := fun _ => K) t x' ij.2) := fun t => by
        simp only [rhsPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X, mul_assoc]
        congr 1
        rw [pairsLt_split_prod (0 : Fin (n + 1)) (fun ij => Fin.cons (α := fun _ => K) t x' ij.1 - Fin.cons (α := fun _ => K) t x' ij.2)]
        have h1 : (Finset.univ.filter (fun a : Fin (n + 1) => a < 0)) = ∅ := by ext a; simp
        have h2 : (∏ b ∈ Finset.univ.filter ((0 : Fin (n + 1)) < ·),
            (Fin.cons (α := fun _ => K) t x' 0 - Fin.cons (α := fun _ => K) t x' b)) = ∏ k : Fin n, (t - x' k) := by
          refine Finset.prod_bij (fun b hb => b.pred (ne_of_gt (Finset.mem_filter.mp hb).2))
            (fun _ _ => Finset.mem_univ _)
            (fun b1 hb1 b2 hb2 h => Fin.pred_inj.mp h)
            (fun k _ => ⟨k.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos k⟩, Fin.pred_succ k⟩)
            (fun b hb => by
              have hne : b ≠ 0 := ne_of_gt (Finset.mem_filter.mp hb).2
              obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hne
              simp)
        rw [h1, Finset.prod_empty, one_mul]
        change (∏ x : Fin n, (t - x' x)) * ∏ ij ∈ pairsLt n, (x' ij.1 - x' ij.2) =
          (∏ b ∈ Finset.univ.filter ((0 : Fin (n + 1)) < ·),
            (Fin.cons (α := fun _ => K) t x' 0 - Fin.cons (α := fun _ => K) t x' b)) *
          ∏ ij ∈ pairsLt n,
            (Fin.cons (α := fun _ => K) t x' (Fin.succAbove 0 ij.1) - Fin.cons (α := fun _ => K) t x' (Fin.succAbove 0 ij.2))
        rw [h2]
        simp [Fin.succAbove_zero]
      have hdeg_l : lhsPoly.natDegree ≤ n :=
        poly_sum_natDegree_le _ _ n fun w _ => by
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, zero_add]
          let i₀ := w.symm 0
          rw [pairsLt_split_prod i₀]
          have hba : ∀ a ∈ Finset.univ.filter (· < i₀),
              ((if w a = 0 then (Polynomial.X : Polynomial K) else Polynomial.C (x (w a))) -
                Polynomial.C q * (if w i₀ = 0 then Polynomial.X else Polynomial.C (x (w i₀)))).natDegree ≤ 1 := fun a ha => by
            have ha0 : w a ≠ 0 := fun h => (ne_of_lt (Finset.mem_filter.mp ha).2) (w.injective (h.trans (Equiv.apply_symm_apply w 0).symm))
            rw [if_neg ha0, if_pos (Equiv.apply_symm_apply w 0)]
            exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by
              refine le_trans Polynomial.natDegree_mul_le ?_; simp))
          have hbb : ∀ b ∈ Finset.univ.filter (i₀ < ·),
              ((if w i₀ = 0 then (Polynomial.X : Polynomial K) else Polynomial.C (x (w i₀))) -
                Polynomial.C q * (if w b = 0 then Polynomial.X else Polynomial.C (x (w b)))).natDegree ≤ 1 := fun b hb => by
            have hb0 : w b ≠ 0 := fun h => (ne_of_gt (Finset.mem_filter.mp hb).2) (w.injective (h.trans (Equiv.apply_symm_apply w 0).symm))
            rw [if_pos (Equiv.apply_symm_apply w 0), if_neg hb0]
            exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le Polynomial.natDegree_X_le (by rw [← map_mul, Polynomial.natDegree_C]; exact Nat.zero_le _))
          have hbc : ∀ ij ∈ pairsLt n,
              ((if w (i₀.succAbove ij.1) = 0 then (Polynomial.X : Polynomial K) else Polynomial.C (x (w (i₀.succAbove ij.1)))) -
                Polynomial.C q * (if w (i₀.succAbove ij.2) = 0 then Polynomial.X else Polynomial.C (x (w (i₀.succAbove ij.2))))).natDegree ≤ 0 := fun ij _ => by
            have h1 : w (i₀.succAbove ij.1) ≠ 0 := fun h => Fin.succAbove_ne i₀ ij.1 (w.injective (h.trans (Equiv.apply_symm_apply w 0).symm))
            have h2 : w (i₀.succAbove ij.2) ≠ 0 := fun h => Fin.succAbove_ne i₀ ij.2 (w.injective (h.trans (Equiv.apply_symm_apply w 0).symm))
            rw [if_neg h1, if_neg h2]
            exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by rw [Polynomial.natDegree_C]) (by rw [← map_mul, Polynomial.natDegree_C]))
          have hA : (∏ a ∈ Finset.univ.filter (· < i₀),
              ((if w (a, i₀).1 = 0 then (Polynomial.X : Polynomial K) else Polynomial.C (x (w (a, i₀).1))) -
                Polynomial.C q * (if w (a, i₀).2 = 0 then Polynomial.X else Polynomial.C (x (w (a, i₀).2))))).natDegree ≤ i₀.val := by
            simpa [card_filter_lt_fin] using poly_prod_natDegree_le _ _ (fun _ => 1) hba
          have hB : (∏ b ∈ Finset.univ.filter (i₀ < ·),
              ((if w (i₀, b).1 = 0 then (Polynomial.X : Polynomial K) else Polynomial.C (x (w (i₀, b).1))) -
                Polynomial.C q * (if w (i₀, b).2 = 0 then Polynomial.X else Polynomial.C (x (w (i₀, b).2))))).natDegree ≤ n - i₀.val := by
            simpa [card_filter_gt_fin] using poly_prod_natDegree_le _ _ (fun _ => 1) hbb
          have hC := poly_prod_natDegree_le _ _ (fun _ => 0) hbc
          simp only [Finset.sum_const, smul_eq_mul, mul_zero] at hC
          refine le_trans Polynomial.natDegree_mul_le ?_
          refine le_trans (add_le_add Polynomial.natDegree_mul_le hC) ?_
          have := i₀.isLt; omega
      have hdeg_r : rhsPoly.natDegree ≤ n := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, add_zero]
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]
        have := poly_prod_natDegree_le Finset.univ (fun k : Fin n => Polynomial.X - Polynomial.C (x' k)) (fun _ => 1)
          (fun k _ => Polynomial.natDegree_X_sub_C_le _)
        simpa using this
      have hcoeff_l : lhsPoly.coeff n =
          (∑ k ∈ Finset.range (n + 1), q ^ k) *
            ∑ p' : Equiv.Perm (Fin n),
              ((Equiv.Perm.sign p' : ℤ) : K) * ∏ ij ∈ pairsLt n, (x' (p' ij.1) - q * x' (p' ij.2)) := by
        rw [show lhsPoly.coeff n = ∑ w : Equiv.Perm (Fin (n + 1)),
            ((Equiv.Perm.sign w : ℤ) : K) *
              (∏ ij ∈ pairsLt (n + 1),
                ((if w ij.1 = 0 then (Polynomial.X : Polynomial K) else Polynomial.C (x (w ij.1))) -
                  Polynomial.C q * (if w ij.2 = 0 then Polynomial.X else Polynomial.C (x (w ij.2))))).coeff n by
          simp [lhsPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]]
        rw [← Equiv.sum_comp (insPerm_equiv n), Fintype.sum_prod_type]
        have hterm : ∀ (i₀ : Fin (n + 1)) (p' : Equiv.Perm (Fin n)),
            ((Equiv.Perm.sign (insPerm i₀ p') : ℤ) : K) *
              (∏ ij ∈ pairsLt (n + 1),
                ((if insPerm i₀ p' ij.1 = 0 then (Polynomial.X : Polynomial K) else Polynomial.C (x (insPerm i₀ p' ij.1))) -
                  Polynomial.C q * (if insPerm i₀ p' ij.2 = 0 then Polynomial.X else Polynomial.C (x (insPerm i₀ p' ij.2))))).coeff n =
            q ^ i₀.val * (((Equiv.Perm.sign p' : ℤ) : K) *
              ∏ ij ∈ pairsLt n, (x' (p' ij.1) - q * x' (p' ij.2))) := fun i₀ p' => by
          let w := insPerm i₀ p'
          let f : Fin (n + 1) × Fin (n + 1) → Polynomial K := fun ij =>
            (if w ij.1 = 0 then Polynomial.X else Polynomial.C (x (w ij.1))) -
              Polynomial.C q * (if w ij.2 = 0 then Polynomial.X else Polynomial.C (x (w ij.2)))
          let deg : Fin (n + 1) × Fin (n + 1) → ℕ := fun ij =>
            if ij.1 = i₀ ∨ ij.2 = i₀ then 1 else 0
          have hdeg_f : ∀ ij ∈ pairsLt (n + 1), (f ij).natDegree ≤ deg ij := fun ij hij => by
            have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
            dsimp only [f, deg]
            by_cases h1 : ij.1 = i₀
            · have h2 : ij.2 ≠ i₀ := ne_of_gt (h1 ▸ hlt)
              have hw1 : w ij.1 = 0 := h1 ▸ insPerm_apply_self i₀ p'
              have hw2 : w ij.2 ≠ 0 := fun h => h2 (w.injective (h.trans (insPerm_apply_self i₀ p').symm))
              rw [if_pos (Or.inl h1), if_pos hw1, if_neg hw2]
              exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le Polynomial.natDegree_X_le (by rw [← map_mul, Polynomial.natDegree_C]; exact Nat.zero_le _))
            · by_cases h2 : ij.2 = i₀
              · have hw1 : w ij.1 ≠ 0 := fun h => h1 (w.injective (h.trans (insPerm_apply_self i₀ p').symm))
                have hw2 : w ij.2 = 0 := h2 ▸ insPerm_apply_self i₀ p'
                rw [if_pos (Or.inr h2), if_neg hw1, if_pos hw2]
                exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _) (le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)))
              · have hw1 : w ij.1 ≠ 0 := fun h => h1 (w.injective (h.trans (insPerm_apply_self i₀ p').symm))
                have hw2 : w ij.2 ≠ 0 := fun h => h2 (w.injective (h.trans (insPerm_apply_self i₀ p').symm))
                simp only [h1, h2, or_self, hw1, hw2, ↓reduceIte]
                exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by rw [Polynomial.natDegree_C]) (by rw [← map_mul, Polynomial.natDegree_C]))
          have hsum_deg : ∑ ij ∈ pairsLt (n + 1), deg ij = n := by
            have h0 := pairsLt_split_prod (M := Multiplicative ℕ) i₀ (fun ij => Multiplicative.ofAdd (deg ij))
            have h1 := congrArg Multiplicative.toAdd h0
            simp only [toAdd_prod, toAdd_ofAdd] at h1
            have ha : (∑ a ∈ Finset.univ.filter (· < i₀), deg (a, i₀)) = i₀.val := by
              simp [deg, card_filter_lt_fin]
            have hb : (∑ b ∈ Finset.univ.filter (i₀ < ·), deg (i₀, b)) = n - i₀.val := by
              simp [deg, card_filter_gt_fin]
            have hc : (∑ ij ∈ pairsLt n, deg (i₀.succAbove ij.1, i₀.succAbove ij.2)) = 0 :=
              Finset.sum_eq_zero fun ij _ => by simp [deg, Fin.succAbove_ne]
            calc ∑ ij ∈ pairsLt (n + 1), deg ij
                = (∑ a ∈ Finset.univ.filter (· < i₀), deg (a, i₀)) +
                  (∑ b ∈ Finset.univ.filter (i₀ < ·), deg (i₀, b)) +
                  (∑ ij ∈ pairsLt n, deg (i₀.succAbove ij.1, i₀.succAbove ij.2)) := h1
              _ = i₀.val + (n - i₀.val) + 0 := by rw [ha, hb, hc]
              _ = n := by omega
          have htop := poly_prod_coeff_top (pairsLt (n + 1)) f deg hdeg_f
          rw [hsum_deg] at htop
          change ((Equiv.Perm.sign w : ℤ) : K) * (∏ ij ∈ pairsLt (n + 1), f ij).coeff n = _
          rw [htop, pairsLt_split_prod i₀]
          have hpa : (∏ a ∈ Finset.univ.filter (· < i₀), (f (a, i₀)).coeff (deg (a, i₀))) = (-q) ^ i₀.val := by
            calc _ = ∏ _a ∈ Finset.univ.filter (· < i₀), (-q) := Finset.prod_congr rfl fun a ha => by
                  have ha0 : w a ≠ 0 := fun h => ne_of_lt (Finset.mem_filter.mp ha).2 (w.injective (h.trans (insPerm_apply_self i₀ p').symm))
                  simp [f, deg, ha0, insPerm_apply_self, w]
              _ = (-q) ^ i₀.val := by simp [card_filter_lt_fin]
          have hpb : (∏ b ∈ Finset.univ.filter (i₀ < ·), (f (i₀, b)).coeff (deg (i₀, b))) = 1 :=
            Finset.prod_eq_one fun b hb => by
              have hb0 : w b ≠ 0 := fun h => ne_of_gt (Finset.mem_filter.mp hb).2 (w.injective (h.trans (insPerm_apply_self i₀ p').symm))
              simp [f, deg, hb0, insPerm_apply_self, w]
          have hpc : (∏ ij ∈ pairsLt n, (f (i₀.succAbove ij.1, i₀.succAbove ij.2)).coeff (deg (i₀.succAbove ij.1, i₀.succAbove ij.2))) =
              ∏ ij ∈ pairsLt n, (x' (p' ij.1) - q * x' (p' ij.2)) :=
            Finset.prod_congr rfl fun ij _ => by
              simp [f, deg, Fin.succAbove_ne, w, insPerm_apply_succAbove, x', Fin.succ_ne_zero]
          rw [hpa, hpb, hpc, mul_one]
          have hsgn : ((Equiv.Perm.sign w : ℤ) : K) = ((-1 : K) ^ i₀.val) * ((Equiv.Perm.sign p' : ℤ) : K) := by
            change ((Equiv.Perm.sign (insPerm i₀ p') : ℤ) : K) = _
            rw [sign_insPerm]; push_cast; rfl
          have hneg : ((-1 : K) ^ i₀.val) * (-q) ^ i₀.val = q ^ i₀.val := by rw [← mul_pow]; simp
          rw [hsgn]
          calc ((-1 : K) ^ i₀.val * ((Equiv.Perm.sign p' : ℤ) : K)) *
                ((-q) ^ i₀.val * ∏ ij ∈ pairsLt n, (x' (p' ij.1) - q * x' (p' ij.2)))
              = (((-1 : K) ^ i₀.val) * (-q) ^ i₀.val) *
                (((Equiv.Perm.sign p' : ℤ) : K) * ∏ ij ∈ pairsLt n, (x' (p' ij.1) - q * x' (p' ij.2))) := by ring
            _ = q ^ i₀.val * (((Equiv.Perm.sign p' : ℤ) : K) * ∏ ij ∈ pairsLt n, (x' (p' ij.1) - q * x' (p' ij.2))) := by rw [hneg]
        trans (∑ i₀ : Fin (n + 1), ∑ p' : Equiv.Perm (Fin n),
            q ^ i₀.val * (((Equiv.Perm.sign p' : ℤ) : K) * ∏ ij ∈ pairsLt n, (x' (p' ij.1) - q * x' (p' ij.2))))
        · exact Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun p' _ => hterm i₀ p'
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun k => q ^ k) (n + 1)
      have hcoeff_r : rhsPoly.coeff n =
          (∑ w : Equiv.Perm (Fin (n + 1)), q ^ invPerm w) * ∏ ij ∈ pairsLt n, (x' ij.1 - x' ij.2) := by
        dsimp only [rhsPoly]
        rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]
        have htop := poly_prod_coeff_top (Finset.univ : Finset (Fin n))
          (fun k => Polynomial.X - Polynomial.C (x' k)) (fun _ => 1)
          (fun k _ => Polynomial.natDegree_X_sub_C_le _)
        have hc1 : ∀ i : Fin n, (Polynomial.X - Polynomial.C (x' i)).coeff 1 = 1 := fun i => by
          simp [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          hc1, Finset.prod_const_one] at htop
        rw [htop, mul_one]
      have hlead : (lhsPoly - rhsPoly).coeff n = 0 := by
        rw [Polynomial.coeff_sub, hcoeff_l, hcoeff_r, ih x', sum_perm_q_ins q]; ring
      have hroots : ∀ a ∈ (Finset.univ.image x'), (lhsPoly - rhsPoly).eval a = 0 := fun a ha => by
        rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
        rw [Polynomial.eval_sub, heval_l, heval_r]
        have hl0 := macdonaldA_vanish_eq_cz q (Fin.cons (x' k) x') (a := 0) (b := k.succ)
          (Fin.succ_ne_zero k).symm (by simp)
        have hr0 : ∏ ij ∈ pairsLt (n + 1), (Fin.cons (α := fun _ => K) (x' k) x' ij.1 - Fin.cons (α := fun _ => K) (x' k) x' ij.2) = 0 :=
          Finset.prod_eq_zero (i := ((0 : Fin (n + 1)), k.succ))
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, Fin.succ_pos k⟩) (by simp)
        rw [hl0, hr0, mul_zero, sub_self]
      have hcard : (Finset.univ.image x').card = n := by
        rw [Finset.card_image_of_injective _ fun i j hij =>
          Fin.succ_injective n (by by_contra hne; exact hdup i.succ j.succ hne hij)]
        simp
      have hzero := poly_eq_of_natDegree_le_of_lead_of_roots
        (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_l hdeg_r)) hcard hlead hroots
      have := congrArg (Polynomial.eval (x 0)) hzero
      have hcons : Fin.cons (α := fun _ => K) (x 0) x' = x := Fin.cons_self_tail x
      rw [Polynomial.eval_sub, Polynomial.eval_zero, heval_l, heval_r, hcons] at this
      exact sub_eq_zero.mp this

lemma macdonaldA_vanish_spec {n : ℕ} {K : Type*} [Field K] [CharZero K] (q : K)
    (w : Equiv.Perm (Fin n)) (hw : w ≠ 1) :
    (∏ ij ∈ pairsLt n, (q ^ (w ij.1).val - q * q ^ (w ij.2).val)) = 0 := by
  have hinv_ne : w.symm ≠ 1 := fun h => hw (Equiv.ext fun x => by
    have := congrArg (fun e : Equiv.Perm (Fin n) => e (w x)) h
    simpa using this.symm)
  have hex : ∃ m : ℕ, ∃ hm : m + 1 < n, w.symm ⟨m + 1, hm⟩ < w.symm ⟨m, by omega⟩ := by
    by_contra hall; push Not at hall
    have hmono : ∀ a b : Fin n, a ≤ b → w.symm a ≤ w.symm b := by
      intro a b hab
      obtain ⟨d, hd⟩ : ∃ d : ℕ, b.val = a.val + d := ⟨b.val - a.val, by omega⟩
      induction d generalizing b with
      | zero =>
        have : a = b := Fin.ext (by omega)
        subst this; exact le_rfl
      | succ d ih =>
        have hlt : a.val + d < n := by omega
        have hstep := hall (a.val + d) (by omega)
        have hprev := ih ⟨a.val + d, hlt⟩ (Fin.mk_le_mk.mpr (by omega)) rfl
        have hb_eq : b = ⟨a.val + d + 1, by omega⟩ := Fin.ext (by omega)
        rw [hb_eq]; exact le_trans hprev hstep
    have hstrict : StrictMono w.symm := fun a b hab =>
      lt_of_le_of_ne (hmono a b hab.le) fun h => ne_of_lt hab (w.symm.injective h)
    have hge : ∀ a : Fin n, a.val ≤ (w.symm a).val := fun a => by
      cases n with
      | zero => exact Fin.elim0 a
      | succ m =>
        induction a using Fin.induction with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have hlt_k : (w.symm k.castSucc).val < (w.symm k.succ).val := hstrict k.castSucc_lt_succ
          have ih_k : k.val ≤ (w.symm k.castSucc).val := ih
          exact Nat.succ_le_of_lt (lt_of_le_of_lt ih_k hlt_k)
    have hsum : ∑ a : Fin n, (w.symm a).val = ∑ a : Fin n, a.val :=
      Equiv.sum_comp w.symm (fun a : Fin n => a.val)
    have hid : ∀ a : Fin n, w.symm a = a := fun a => Fin.ext <| by
      by_contra hne
      have hgt : a.val < (w.symm a).val := lt_of_le_of_ne (hge a) (Ne.symm hne)
      have := Finset.sum_lt_sum (s := Finset.univ) (fun b _ => hge b) ⟨a, Finset.mem_univ a, hgt⟩
      omega
    exact hinv_ne (Equiv.ext hid)
  obtain ⟨m, hm, hlt⟩ := hex
  let i := w.symm ⟨m + 1, hm⟩
  let j := w.symm ⟨m, by omega⟩
  refine Finset.prod_eq_zero (i := (i, j))
    (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hlt⟩) ?_
  change q ^ (w (w.symm ⟨m + 1, hm⟩)).val - q * q ^ (w (w.symm ⟨m, by omega⟩)).val = 0
  simp only [Equiv.apply_symm_apply, pow_succ', sub_self]

lemma poincareA_eq_prod (n : ℕ) (hn : 1 ≤ n) :
    poincareA n = ∏ i ∈ Finset.Ico 1 n, qInt i := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [poincareA, invPerm, Finset.Ico_self, Finset.prod_empty]
      rw [Finset.sum_eq_single 1]
      · have hemp : ((Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin 1 × Fin 1 => ij.1 < ij.2 ∧ (1 : Equiv.Perm (Fin 1)) ij.2 < (1 : Equiv.Perm (Fin 1)) ij.1)) = ∅ := by
          ext ⟨a, b⟩; simp [Subsingleton.elim a b]
        rw [hemp, Finset.card_empty, pow_zero]
      · intro w _ hne; exact absurd (Equiv.ext fun x => Fin.ext (by have := x.isLt; have := (w x).isLt; omega)) hne
      · intro h; exact absurd (Finset.mem_univ 1) h
    | succ k =>
      have hstep : poincareA (k + 2) = qInt (k + 1) * poincareA (k + 1) := by
        dsimp only [poincareA, qInt]
        rw [← Equiv.sum_comp (insPerm_equiv (k + 1)), Fintype.sum_prod_type]
        change (∑ i₀ : Fin (k + 2), ∑ p' : Equiv.Perm (Fin (k + 1)), X ^ invPerm (insPerm i₀ p')) = _
        simp_rw [invPerm_insPerm, pow_add, ← Finset.mul_sum]
        rw [← Finset.sum_mul]
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun j => X ^ j) (k + 2)
      rw [hstep, ih (by omega), Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1), mul_comm]

lemma chevalley_solomon_A (n : ℕ) :
    poincareA n * (∏ ij ∈ pairsLt n, (1 - X ^ (ij.2.val - ij.1.val))) =
      ∏ ij ∈ pairsLt n, (1 - X ^ (ij.2.val - ij.1.val + 1)) := by
  refine poly_int_eq_of_eval_rat_set (S := {r : ℚ | ∃ m : ℕ, 2 ≤ m ∧ r = (m : ℚ)}) ?_ ?_
  · refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((m + 2 : ℕ) : ℚ))
      (fun a b h => by dsimp only at h; exact Nat.add_right_cancel (by exact_mod_cast h))
      (fun m => ⟨m + 2, by omega, by push_cast; rfl⟩)
  · rintro q ⟨m, hm, rfl⟩
    have hq_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have hq_gt1 : (1 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 1 < m)
    have hq_ne : (m : ℚ) ≠ 0 := hq_pos.ne'
    have hmac := macdonaldA_identity n (m : ℚ) (fun i : Fin n => (m : ℚ) ^ i.val)
    have hsum_eq : (∑ w : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign w : ℤ) : ℚ) *
          ∏ ij ∈ pairsLt n, ((m : ℚ) ^ (w ij.1).val - (m : ℚ) * (m : ℚ) ^ (w ij.2).val)) =
        ∏ ij ∈ pairsLt n, ((m : ℚ) ^ ij.1.val - (m : ℚ) * (m : ℚ) ^ ij.2.val) := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro w _ hne
        rw [macdonaldA_vanish_spec (m : ℚ) w hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_eq] at hmac
    have hfac_n : (∏ ij ∈ pairsLt n, ((m : ℚ) ^ ij.1.val - (m : ℚ) * (m : ℚ) ^ ij.2.val)) =
        (∏ ij ∈ pairsLt n, (m : ℚ) ^ ij.1.val) *
          ∏ ij ∈ pairsLt n, (1 - (m : ℚ) ^ (ij.2.val - ij.1.val + 1)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ij hij => ?_
      have hlt : ij.1.val < ij.2.val := (Finset.mem_filter.mp hij).2
      rw [mul_sub, mul_one, ← pow_add, ← pow_succ']
      congr 2; omega
    have hfac_d : (∏ ij ∈ pairsLt n, ((m : ℚ) ^ ij.1.val - (m : ℚ) ^ ij.2.val)) =
        (∏ ij ∈ pairsLt n, (m : ℚ) ^ ij.1.val) *
          ∏ ij ∈ pairsLt n, (1 - (m : ℚ) ^ (ij.2.val - ij.1.val)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ij hij => ?_
      have hlt : ij.1.val < ij.2.val := (Finset.mem_filter.mp hij).2
      rw [mul_sub, mul_one, ← pow_add]
      congr 2; omega
    rw [hfac_n, hfac_d] at hmac
    have hnz : (∏ ij ∈ pairsLt n, (m : ℚ) ^ ij.1.val) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hq_ne
    have hcanc : (∑ w : Equiv.Perm (Fin n), (m : ℚ) ^ invPerm w) *
        ∏ ij ∈ pairsLt n, (1 - (m : ℚ) ^ (ij.2.val - ij.1.val)) =
        ∏ ij ∈ pairsLt n, (1 - (m : ℚ) ^ (ij.2.val - ij.1.val + 1)) := by
      exact (mul_left_cancel₀ hnz (by rw [← mul_assoc, mul_comm (∏ ij ∈ pairsLt n, (m : ℚ) ^ ij.1.val), mul_assoc]; exact hmac.symm))
    simp only [poincareA, Polynomial.eval₂_mul, Polynomial.eval₂_finsetSum, Polynomial.eval₂_finsetProd,
      Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X_pow]
    exact hcanc

/-! ### Section 4: Signed permutations, root evaluation, and `lengthB`/`lengthD` -/

lemma evalRoot_stdE {K : Type*} [Field K] {n : ℕ} (z : Fin n → K) (i : Fin n) :
    evalRoot z (stdE i) = z i := by
  dsimp [evalRoot, stdE]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma evalRoot_add {K : Type*} [Field K] {n : ℕ} {z : Fin n → K} (hz : ∀ i, z i ≠ 0)
    (u v : Fin n → ℤ) :
    evalRoot z (fun k => u k + v k) = evalRoot z u * evalRoot z v := by
  dsimp [evalRoot]; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hz i) _ _

lemma evalRoot_sub {K : Type*} [Field K] {n : ℕ} {z : Fin n → K} (hz : ∀ i, z i ≠ 0)
    (u v : Fin n → ℤ) :
    evalRoot z (fun k => u k - v k) = evalRoot z u * (evalRoot z v)⁻¹ := by
  dsimp [evalRoot]; rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [zpow_sub₀ (hz i), div_eq_mul_inv]

lemma evalRoot_neg {K : Type*} [Field K] {n : ℕ} (z : Fin n → K) (v : Fin n → ℤ) :
    evalRoot z (fun k => -v k) = (evalRoot z v)⁻¹ := by
  dsimp [evalRoot]; rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_neg (z i) (v i)

lemma evalRoot_signedAct_stdE {K : Type*} [Field K] {n : ℕ} (z : Fin n → K)
    (w : Equiv.Perm (Fin n) × (Fin n → Bool)) (i : Fin n) :
    evalRoot z (signedAct w (stdE i)) = if w.2 i then (z (w.1 i))⁻¹ else z (w.1 i) := by
  dsimp [evalRoot, signedAct, stdE]
  rw [Finset.prod_eq_single (w.1 i)]
  · simp only [Equiv.symm_apply_apply, ↓reduceIte]
    cases w.2 i <;> simp
  · intro k _ hne
    have hsym : w.1.symm k ≠ i := fun h => hne (by rw [← h, Equiv.apply_symm_apply])
    cases w.2 (w.1.symm k) <;> simp [hsym]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma signedAct_neg {n : ℕ} (w : Equiv.Perm (Fin n) × (Fin n → Bool)) (v : Fin n → ℤ) :
    signedAct w (fun k => -v k) = fun k => -signedAct w v k := by
  funext k; dsimp [signedAct]; cases w.2 (w.1.symm k) <;> simp

lemma signedAct_add {n : ℕ} (w : Equiv.Perm (Fin n) × (Fin n → Bool)) (u v : Fin n → ℤ) :
    signedAct w (fun k => u k + v k) = fun k => signedAct w u k + signedAct w v k := by
  funext k; dsimp [signedAct]; cases w.2 (w.1.symm k) <;> simp; ring

lemma signedAct_sub {n : ℕ} (w : Equiv.Perm (Fin n) × (Fin n → Bool)) (u v : Fin n → ℤ) :
    signedAct w (fun k => u k - v k) = fun k => signedAct w u k - signedAct w v k := by
  funext k; dsimp [signedAct]; cases w.2 (w.1.symm k) <;> simp; ring

lemma posRootsD_prod {M : Type*} [CommMonoid M] {n : ℕ} (f : (Fin n → ℤ) → M) :
    (∏ α ∈ posRootsD n, f α) =
      (∏ ij ∈ pairsLt n, f (fun k => stdE ij.1 k - stdE ij.2 k)) *
      (∏ ij ∈ pairsLt n, f (fun k => stdE ij.1 k + stdE ij.2 k)) := by
  have hdisj : Disjoint
      ((pairsLt n).image (fun ij => fun k => stdE ij.1 k - stdE ij.2 k))
      ((pairsLt n).image (fun ij => fun k => stdE ij.1 k + stdE ij.2 k)) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rcases Finset.mem_image.mp h1 with ⟨⟨i, j⟩, hij, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hab, heq⟩
    have hlt : i < j := (Finset.mem_filter.mp hij).2
    have hne : i ≠ j := ne_of_lt hlt
    have hv := congrFun heq j
    simp only [stdE, ↓reduceIte, if_neg hne.symm, zero_sub] at hv
    split_ifs at hv <;> omega
  have hinj_sub : Set.InjOn (fun ij : Fin n × Fin n => fun k => stdE ij.1 k - stdE ij.2 k) (pairsLt n) := by
    intro ⟨i, j⟩ hij ⟨a, b⟩ hab heq
    have hne1 : i ≠ j := ne_of_lt (Finset.mem_filter.mp hij).2
    have hne2 : a ≠ b := ne_of_lt (Finset.mem_filter.mp hab).2
    have hi : (1 : ℤ) = (if i = a then 1 else 0) - (if i = b then 1 else 0) := by
      have := congrFun heq i; simp [stdE, hne1] at this; exact this
    have hj : (-1 : ℤ) = (if j = a then 1 else 0) - (if j = b then 1 else 0) := by
      have := congrFun heq j; simp [stdE, hne1.symm] at this; exact this
    have hia : i = a := by by_contra h; rw [if_neg h] at hi; split_ifs at hi <;> omega
    have hjb : j = b := by by_contra h; rw [if_neg h] at hj; split_ifs at hj <;> omega
    exact Prod.ext hia hjb
  have hinj_add : Set.InjOn (fun ij : Fin n × Fin n => fun k => stdE ij.1 k + stdE ij.2 k) (pairsLt n) := by
    intro ⟨i, j⟩ hij ⟨a, b⟩ hab heq
    have hlt1 : i < j := (Finset.mem_filter.mp hij).2
    have hlt2 : a < b := (Finset.mem_filter.mp hab).2
    have hi : (1 : ℤ) = (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
      have := congrFun heq i; simp [stdE, ne_of_lt hlt1] at this; exact this
    have hj : (1 : ℤ) = (if j = a then 1 else 0) + (if j = b then 1 else 0) := by
      have := congrFun heq j; simp [stdE, ne_of_gt hlt1] at this; exact this
    have hia_or : i = a ∨ i = b := by by_contra h; push Not at h; simp [h] at hi
    have hja_or : j = a ∨ j = b := by by_contra h; push Not at h; simp [h] at hj
    rcases hia_or with rfl | rfl <;> rcases hja_or with rfl | rfl
    · exact absurd hlt1 (lt_irrefl _)
    · rfl
    · exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
    · exact absurd hlt1 (lt_irrefl _)
  rw [posRootsD, Finset.prod_union hdisj, Finset.prod_image hinj_sub, Finset.prod_image hinj_add]

lemma posRootsB_prod {M : Type*} [CommMonoid M] {n : ℕ} (f : (Fin n → ℤ) → M) :
    (∏ α ∈ posRootsB n, f α) =
      (∏ i : Fin n, f (stdE i)) * (∏ α ∈ posRootsD n, f α) := by
  have hdisj : Disjoint (Finset.univ.image (fun i : Fin n => stdE i)) (posRootsD n) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    have hsum_e : ∑ k : Fin n, |stdE i k| = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [stdE]
      · intro k _ hne; simp [stdE, hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    rcases Finset.mem_union.mp h2 with hsub | hadd
    · rcases Finset.mem_image.mp hsub with ⟨⟨a, b⟩, hab, heq⟩
      have hne : a ≠ b := ne_of_lt (Finset.mem_filter.mp hab).2
      have hsum2 : ∑ k : Fin n, |(fun k => stdE a k - stdE b k) k| = 2 := by
        rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _) (fun k _ hk => by
          have ha : k ≠ a := fun h => hk (by simp [h])
          have hb : k ≠ b := fun h => hk (by simp [h])
          simp [stdE, ha, hb])]
        rw [Finset.sum_pair hne]; simp [stdE, hne, hne.symm]
      have hsum_eq := congrArg (fun u : Fin n → ℤ => ∑ k : Fin n, |u k|) heq
      dsimp only at hsum_eq
      rw [hsum2, hsum_e] at hsum_eq; omega
    · rcases Finset.mem_image.mp hadd with ⟨⟨a, b⟩, hab, heq⟩
      have hne : a ≠ b := ne_of_lt (Finset.mem_filter.mp hab).2
      have hsum2 : ∑ k : Fin n, |(fun k => stdE a k + stdE b k) k| = 2 := by
        rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _) (fun k _ hk => by
          have ha : k ≠ a := fun h => hk (by simp [h])
          have hb : k ≠ b := fun h => hk (by simp [h])
          simp [stdE, ha, hb])]
        rw [Finset.sum_pair hne]; simp [stdE, hne, hne.symm]
      have hsum_eq := congrArg (fun u : Fin n → ℤ => ∑ k : Fin n, |u k|) heq
      dsimp only at hsum_eq
      rw [hsum2, hsum_e] at hsum_eq; omega
  have hinj_e : Set.InjOn (fun i : Fin n => stdE i) (Finset.univ : Finset (Fin n)) := by
    intro i _ j _ heq
    have := congrFun heq i; simp [stdE] at this
    by_contra hne; simp [hne] at this
  have hrew : posRootsB n = (Finset.univ.image (fun i : Fin n => stdE i)) ∪ posRootsD n := by
    dsimp [posRootsB, posRootsD]; rw [Finset.union_assoc]
  rw [hrew, Finset.prod_union hdisj, Finset.prod_image hinj_e]

/-- Signed coordinate value: `if b then -(p.val + 1) else (p.val + 1)`, ordered as `e_0 > e_1 > ... > 0 > ... > -e_0`. -/
lemma mem_posRootsD_signed_sub {n : ℕ} (w : Equiv.Perm (Fin n) × (Fin n → Bool)) {i j : Fin n} (hij : i ≠ j) :
    signedAct w (fun k => stdE i k - stdE j k) ∈ posRootsD n ↔
      (w.1 i < w.1 j ∧ w.2 i = false) ∨ (w.1 j < w.1 i ∧ w.2 j = true) := by
  have hv : ∀ k : Fin n, signedAct w (fun k => stdE i k - stdE j k) k =
      (if w.2 i then -(if k = w.1 i then (1 : ℤ) else 0) else (if k = w.1 i then 1 else 0)) -
      (if w.2 j then -(if k = w.1 j then (1 : ℤ) else 0) else (if k = w.1 j then 1 else 0)) := fun k => by
    rw [signedAct_sub]; dsimp [signedAct, stdE]
    by_cases h1 : w.1.symm k = i
    · have hk1 : k = w.1 i := by rw [← h1, Equiv.apply_symm_apply]
      have h2 : w.1.symm k ≠ j := h1 ▸ hij
      have hk2 : k ≠ w.1 j := fun h => hij (h1.symm.trans (by rw [h, Equiv.symm_apply_apply]))
      rw [h1, if_pos hk1, if_neg hk2]; cases w.2 i <;> simp [hij]
    · have hk1 : k ≠ w.1 i := fun h => h1 (by rw [h, Equiv.symm_apply_apply])
      by_cases h2 : w.1.symm k = j
      · have hk2 : k = w.1 j := by rw [← h2, Equiv.apply_symm_apply]
        rw [h2, if_neg hk1, if_pos hk2]; cases w.2 j <;> simp [hij.symm]
      · have hk2 : k ≠ w.1 j := fun h => h2 (by rw [h, Equiv.symm_apply_apply])
        rw [if_neg hk1, if_neg hk2]; cases w.2 (w.1.symm k) <;> simp [h1, h2]
  have hne : w.1 i ≠ w.1 j := fun h => hij (w.1.injective h)
  constructor
  · intro hmem
    rcases Finset.mem_union.mp hmem with hsub | hadd
    · rcases Finset.mem_image.mp hsub with ⟨⟨a, b⟩, hab, heq⟩
      have hlt : a < b := (Finset.mem_filter.mp hab).2
      have ha : (fun k => stdE a k - stdE b k) a = 1 := by simp [stdE, ne_of_lt hlt]
      have hval := (congrFun heq a).trans (hv a)
      dsimp only at hval
      change stdE a a - stdE b a = _ at hval
      rw [show stdE a a - stdE b a = 1 by simp [stdE, ne_of_lt hlt]] at hval
      by_cases h1 : a = w.1 i
      · subst h1
        have h1ne : w.1 i ≠ w.1 j := hne
        simp only [↓reduceIte, if_neg h1ne, sub_zero] at hval
        have hsi : w.2 i = false := by
          cases h : w.2 i
          · rfl
          · rw [h] at hval; simp at hval
        have hvalb := (congrFun heq b).trans (hv b)
        dsimp only at hvalb
        change stdE (w.1 i) b - stdE b b = _ at hvalb
        rw [show stdE (w.1 i) b - stdE b b = -1 by simp [stdE, ne_of_gt hlt]] at hvalb
        rw [if_neg (ne_of_gt hlt), hsi] at hvalb
        have hbj : b = w.1 j := by
          by_contra h; rw [if_neg h] at hvalb; cases w.2 j <;> simp at hvalb
        subst hbj; exact Or.inl ⟨hlt, hsi⟩
      · by_cases h2 : a = w.1 j
        · subst h2
          simp only [if_neg hne.symm, ↓reduceIte, zero_sub] at hval
          have hsj : w.2 j = true := by
            cases h : w.2 j
            · rw [h] at hval; simp at hval
            · rfl
          have hvalb := (congrFun heq b).trans (hv b)
          dsimp only at hvalb
          change stdE (w.1 j) b - stdE b b = _ at hvalb
          rw [show stdE (w.1 j) b - stdE b b = -1 by simp [stdE, ne_of_gt hlt]] at hvalb
          rw [if_neg (ne_of_gt hlt), hsj] at hvalb
          have hbi : b = w.1 i := by
            by_contra h; rw [if_neg h] at hvalb; cases w.2 i <;> simp at hvalb
          subst hbi; exact Or.inr ⟨hlt, hsj⟩
        · simp [h1, h2] at hval
    · rcases Finset.mem_image.mp hadd with ⟨⟨a, b⟩, hab, heq⟩
      have hlt : a < b := (Finset.mem_filter.mp hab).2
      have hvala := (congrFun heq a).trans (hv a)
      have hvalb := (congrFun heq b).trans (hv b)
      dsimp only at hvala hvalb
      change stdE a a + stdE b a = _ at hvala
      change stdE a b + stdE b b = _ at hvalb
      rw [show stdE a a + stdE b a = 1 by simp [stdE, ne_of_lt hlt]] at hvala
      rw [show stdE a b + stdE b b = 1 by simp [stdE, ne_of_gt hlt]] at hvalb
      by_cases h1 : a = w.1 i
      · subst h1
        simp only [↓reduceIte, if_neg hne, sub_zero] at hvala
        have hsi : w.2 i = false := by
          cases h : w.2 i
          · rfl
          · rw [h] at hvala; simp at hvala
        have hbj : b = w.1 j := by
          by_contra h; rw [if_neg (ne_of_gt hlt), if_neg h, hsi] at hvalb; cases w.2 j <;> simp at hvalb
        exact Or.inl ⟨by rwa [← hbj], hsi⟩
      · by_cases h2 : a = w.1 j
        · subst h2
          simp only [if_neg hne.symm, ↓reduceIte, zero_sub] at hvala
          have hsj : w.2 j = true := by
            cases h : w.2 j
            · rw [h] at hvala; simp at hvala
            · rfl
          have hbi : b = w.1 i := by
            by_contra h; rw [if_neg (ne_of_gt hlt), if_neg h, hsj] at hvalb; cases w.2 i <;> simp at hvalb
          exact Or.inr ⟨by rwa [← hbi], hsj⟩
        · simp [h1, h2] at hvala
  · rintro (⟨hlt, hsi⟩ | ⟨hlt, hsj⟩)
    · cases hsj : w.2 j
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(w.1 i, w.1 j),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩,
          funext fun k => by rw [hv k, hsi, hsj]; simp [stdE]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(w.1 i, w.1 j),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩,
          funext fun k => by rw [hv k, hsi, hsj]; simp [stdE]⟩)
    · cases hsi : w.2 i
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(w.1 j, w.1 i),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩,
          funext fun k => by rw [hv k, hsi, hsj]; simp [stdE]; ring⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(w.1 j, w.1 i),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩,
          funext fun k => by rw [hv k, hsi, hsj]; simp [stdE]; ring⟩)

lemma mem_posRootsD_signed_add {n : ℕ} (w : Equiv.Perm (Fin n) × (Fin n → Bool)) {i j : Fin n} (hij : i ≠ j) :
    signedAct w (fun k => stdE i k + stdE j k) ∈ posRootsD n ↔
      (w.1 i < w.1 j ∧ w.2 i = false) ∨ (w.1 j < w.1 i ∧ w.2 j = false) := by
  have heq : signedAct w (fun k => stdE i k + stdE j k) =
      signedAct (w.1, fun t => if t = j then !w.2 t else w.2 t) (fun k => stdE i k - stdE j k) := by
    funext k
    dsimp [signedAct, stdE]
    by_cases hk : w.1.symm k = j
    · rw [hk, if_pos rfl, if_neg hij.symm]
      by_cases hb : w.2 j = true <;> simp [hb]
    · rw [if_neg hk]
      by_cases hi : w.1.symm k = i
      · simp only [hi, hij, ↓reduceIte, add_zero, sub_zero]
      · simp [hi, hk]
  rw [heq, mem_posRootsD_signed_sub _ hij]
  simp [hij]

lemma mem_posRootsB_iff_D {n : ℕ} {v : Fin n → ℤ} (hsum : ∑ k : Fin n, |v k| = 2) :
    v ∈ posRootsB n ↔ v ∈ posRootsD n := by
  dsimp [posRootsB, posRootsD]
  rw [Finset.union_assoc]
  constructor
  · intro h
    rcases Finset.mem_union.mp h with he | hd
    · rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      have : ∑ k : Fin n, |stdE i k| = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [stdE]
        · intro k _ hne; simp [stdE, hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      omega
    · exact hd
  · exact Finset.mem_union_right _

lemma abs_sum_signedAct {n : ℕ} (w : Equiv.Perm (Fin n) × (Fin n → Bool)) (v : Fin n → ℤ) :
    ∑ k : Fin n, |signedAct w v k| = ∑ k : Fin n, |v k| := by
  calc ∑ k : Fin n, |signedAct w v k|
      = ∑ k : Fin n, |v (w.1.symm k)| := Finset.sum_congr rfl fun k _ => by
          dsimp [signedAct]; cases w.2 (w.1.symm k) <;> simp
    _ = ∑ k : Fin n, |v k| := Equiv.sum_comp w.1.symm (fun k => |v k|)

lemma mem_posRootsB_signed_e {n : ℕ} (w : Equiv.Perm (Fin n) × (Fin n → Bool)) (i : Fin n) :
    signedAct w (stdE i) ∈ posRootsB n ↔ w.2 i = false := by
  have hsum1 : ∑ k : Fin n, |signedAct w (stdE i) k| = 1 := by
    rw [abs_sum_signedAct, Finset.sum_eq_single i]
    · simp [stdE]
    · intro k _ hne; simp [stdE, hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  constructor
  · intro hmem
    rcases Finset.mem_union.mp (by rwa [posRootsB, Finset.union_assoc] at hmem) with he | hd
    · rcases Finset.mem_image.mp he with ⟨j, _, heq⟩
      have hval := congrFun heq (w.1 i)
      dsimp [signedAct, stdE] at hval
      simp only [Equiv.symm_apply_apply] at hval
      cases hs : w.2 i
      · rfl
      · rw [hs] at hval
        by_cases hji : w.1 i = j
        · simp [hji] at hval
        · simp [hji] at hval
    · rcases Finset.mem_union.mp hd with hs | ha
      · rcases Finset.mem_image.mp hs with ⟨⟨a, b⟩, hab, heq⟩
        have hne : a ≠ b := ne_of_lt (Finset.mem_filter.mp hab).2
        have h2 : ∑ k : Fin n, |(fun k => stdE a k - stdE b k) k| = 2 := by
          rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _) (fun k _ hk => by
            simp [stdE, show k ≠ a from fun h => hk (by simp [h]), show k ≠ b from fun h => hk (by simp [h])])]
          rw [Finset.sum_pair hne]; simp [stdE, hne, hne.symm]
        have hsum_eq := congrArg (fun u : Fin n → ℤ => ∑ k, |u k|) heq
        dsimp only at hsum_eq; rw [h2, hsum1] at hsum_eq; omega
      · rcases Finset.mem_image.mp ha with ⟨⟨a, b⟩, hab, heq⟩
        have hne : a ≠ b := ne_of_lt (Finset.mem_filter.mp hab).2
        have h2 : ∑ k : Fin n, |(fun k => stdE a k + stdE b k) k| = 2 := by
          rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _) (fun k _ hk => by
            simp [stdE, show k ≠ a from fun h => hk (by simp [h]), show k ≠ b from fun h => hk (by simp [h])])]
          rw [Finset.sum_pair hne]; simp [stdE, hne, hne.symm]
        have hsum_eq := congrArg (fun u : Fin n → ℤ => ∑ k, |u k|) heq
        dsimp only at hsum_eq; rw [h2, hsum1] at hsum_eq; omega
  · intro hs
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w.1 i, Finset.mem_univ _,
      funext fun k => by
        dsimp [signedAct, stdE]
        by_cases hk : k = w.1 i
        · subst hk; simp [hs]
        · have : w.1.symm k ≠ i := fun h => hk (by rw [← h, Equiv.apply_symm_apply])
          cases w.2 (w.1.symm k) <;> simp [hk, this]⟩))

lemma lengthD_eq_sum {n : ℕ} (w : Equiv.Perm (Fin n) × (Fin n → Bool)) :
    lengthD w =
      (∑ ij ∈ pairsLt n, if (w.1 ij.1 < w.1 ij.2 ∧ w.2 ij.1 = false) ∨ (w.1 ij.2 < w.1 ij.1 ∧ w.2 ij.2 = true) then 0 else 1) +
      (∑ ij ∈ pairsLt n, if (w.1 ij.1 < w.1 ij.2 ∧ w.2 ij.1 = false) ∨ (w.1 ij.2 < w.1 ij.1 ∧ w.2 ij.2 = false) then 0 else 1) := by
  have hprod := posRootsD_prod (M := Multiplicative ℕ)
    (fun α => Multiplicative.ofAdd (if α ∈ (posRootsD n).filter (fun α => signedAct w α ∉ posRootsD n) then (1 : ℕ) else 0))
  have h0 : lengthD w = ∑ α ∈ posRootsD n,
      if signedAct w α ∉ posRootsD n then 1 else 0 := by
    rw [lengthD, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [h0]
  have h1 := congrArg Multiplicative.toAdd hprod
  simp only [toAdd_mul, toAdd_prod, toAdd_ofAdd] at h1
  have hl : (∑ α ∈ posRootsD n, if α ∈ (posRootsD n).filter (fun α => signedAct w α ∉ posRootsD n) then 1 else 0) =
      ∑ α ∈ posRootsD n, if signedAct w α ∉ posRootsD n then 1 else 0 :=
    Finset.sum_congr rfl fun α hα => by simp [hα]
  rw [← hl, h1]
  refine congrArg₂ (fun a b : ℕ => a + b) ?_ ?_
  · refine Finset.sum_congr rfl fun ij hij => ?_
    by_cases hp : signedAct w (fun k => stdE ij.1 k - stdE ij.2 k) ∈ posRootsD n
    · have hmem : (fun k => stdE ij.1 k - stdE ij.2 k) ∈ posRootsD n :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ij, hij, rfl⟩)
      have hcond := (mem_posRootsD_signed_sub w (ne_of_lt (Finset.mem_filter.mp hij).2)).mp hp
      simp [hmem, hp, hcond]
    · have hmem : (fun k => stdE ij.1 k - stdE ij.2 k) ∈ posRootsD n :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ij, hij, rfl⟩)
      have hcond := fun h => hp ((mem_posRootsD_signed_sub w (ne_of_lt (Finset.mem_filter.mp hij).2)).mpr h)
      simp [hmem, hp]; cases h1 : w.2 ij.1 <;> cases h2 : w.2 ij.2 <;> simp_all
  · refine Finset.sum_congr rfl fun ij hij => ?_
    by_cases hp : signedAct w (fun k => stdE ij.1 k + stdE ij.2 k) ∈ posRootsD n
    · have hmem : (fun k => stdE ij.1 k + stdE ij.2 k) ∈ posRootsD n :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ij, hij, rfl⟩)
      have hcond := (mem_posRootsD_signed_add w (ne_of_lt (Finset.mem_filter.mp hij).2)).mp hp
      simp [hmem, hp, hcond]
    · have hmem : (fun k => stdE ij.1 k + stdE ij.2 k) ∈ posRootsD n :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ij, hij, rfl⟩)
      have hcond := fun h => hp ((mem_posRootsD_signed_add w (ne_of_lt (Finset.mem_filter.mp hij).2)).mpr h)
      simp [hmem, hp]; cases h1 : w.2 ij.1 <;> cases h2 : w.2 ij.2 <;> simp_all

lemma lengthB_eq_add_lengthD {n : ℕ} (w : Equiv.Perm (Fin n) × (Fin n → Bool)) :
    lengthB w = (∑ i : Fin n, if w.2 i = true then 1 else 0) + lengthD w := by
  have hprod := posRootsB_prod (M := Multiplicative ℕ)
    (fun α => Multiplicative.ofAdd (if signedAct w α ∉ posRootsB n then (1 : ℕ) else 0))
  have h1 := congrArg Multiplicative.toAdd hprod
  simp only [toAdd_mul, toAdd_prod, toAdd_ofAdd] at h1
  have h0 : lengthB w = ∑ α ∈ posRootsB n, if signedAct w α ∉ posRootsB n then 1 else 0 := by
    rw [lengthB, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [h0, h1]
  refine congrArg₂ (fun a b : ℕ => a + b) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hm : w.2 i = true
    · have hnm : signedAct w (stdE i) ∉ posRootsB n := fun h => by
        have := (mem_posRootsB_signed_e w i).mp h; simp [hm] at this
      simp [hm, hnm]
    · have hmb : signedAct w (stdE i) ∈ posRootsB n :=
        (mem_posRootsB_signed_e w i).mpr (by cases hb : w.2 i <;> simp_all)
      simp [hm, hmb]
  · have h0d : lengthD w = ∑ α ∈ posRootsD n, if signedAct w α ∉ posRootsD n then 1 else 0 := by
      rw [lengthD, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [h0d]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hsum2 : ∑ k : Fin n, |α k| = 2 := by
      rcases Finset.mem_union.mp hα with hs | ha
      · rcases Finset.mem_image.mp hs with ⟨⟨a, b⟩, hab, rfl⟩
        have hne : a ≠ b := ne_of_lt (Finset.mem_filter.mp hab).2
        rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _) (fun k _ hk => by
          simp [stdE, show k ≠ a from fun h => hk (by simp [h]), show k ≠ b from fun h => hk (by simp [h])])]
        rw [Finset.sum_pair hne]; simp [stdE, hne, hne.symm]
      · rcases Finset.mem_image.mp ha with ⟨⟨a, b⟩, hab, rfl⟩
        have hne : a ≠ b := ne_of_lt (Finset.mem_filter.mp hab).2
        rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _) (fun k _ hk => by
          simp [stdE, show k ≠ a from fun h => hk (by simp [h]), show k ≠ b from fun h => hk (by simp [h])])]
        rw [Finset.sum_pair hne]; simp [stdE, hne, hne.symm]
    by_cases hm : signedAct w α ∈ posRootsD n
    · have hmb : signedAct w α ∈ posRootsB n := (mem_posRootsB_iff_D (by rw [abs_sum_signedAct, hsum2])).mpr hm
      simp [hm, hmb]
    · have hnm : signedAct w α ∉ posRootsB n := fun h => hm ((mem_posRootsB_iff_D (by rw [abs_sum_signedAct, hsum2])).mp h)
      simp [hm, hnm]

/-- Insert sign `b₀` at `i₀` and keep `s'` at `i₀.succAbove k`. -/
def insBool {n : ℕ} (i₀ : Fin (n + 1)) (b₀ : Bool) (s' : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k => Fin.cons (α := fun _ => Bool) b₀ s' (Fin.cycleRange i₀ k)

lemma insBool_self {n : ℕ} (i₀ : Fin (n + 1)) (b₀ : Bool) (s' : Fin n → Bool) :
    insBool i₀ b₀ s' i₀ = b₀ := by
  dsimp [insBool]; rw [Fin.cycleRange_self]; rfl

lemma insBool_succAbove {n : ℕ} (i₀ : Fin (n + 1)) (b₀ : Bool) (s' : Fin n → Bool) (k : Fin n) :
    insBool i₀ b₀ s' (i₀.succAbove k) = s' k := by
  dsimp [insBool]; rw [Fin.cycleRange_succAbove]; rfl

def insSignedEquiv (n : ℕ) :
    (Fin (n + 1) × Bool × (Equiv.Perm (Fin n) × (Fin n → Bool))) ≃
      (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool)) where
  toFun := fun ⟨i₀, b₀, p', s'⟩ => (insPerm i₀ p', insBool i₀ b₀ s')
  invFun := fun ⟨w, s⟩ =>
    let i₀ := w.symm 0
    (i₀, s i₀, (Equiv.Perm.decomposeFin (Fin.cycleRange i₀ * w.symm)).2.symm, fun k => s (i₀.succAbove k))
  left_inv := fun ⟨i₀, b₀, p', s'⟩ => by
    have hi : (insPerm i₀ p').symm 0 = i₀ := by rw [Equiv.symm_apply_eq, insPerm_apply_self]
    refine Prod.ext hi (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp only; rw [hi, insBool_self]
    · dsimp only; rw [hi]
      have hq : Fin.cycleRange i₀ * (insPerm i₀ p').symm = Equiv.Perm.decomposeFin.symm (0, p'.symm) := by
        dsimp only [insPerm]
        change Fin.cycleRange i₀ * ((Equiv.Perm.decomposeFin.symm (0, p'.symm)).symm * Fin.cycleRange i₀)⁻¹ = _
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]; exact Equiv.ext fun _ => rfl
      rw [hq, Equiv.apply_symm_apply]; simp
    · funext k; dsimp only; rw [hi, insBool_succAbove]
  right_inv := fun ⟨w, s⟩ => by
    refine Prod.ext ?_ ?_
    · let i₀ := w.symm 0
      let q := Fin.cycleRange i₀ * w.symm
      have hq0 : (Equiv.Perm.decomposeFin q).1 = 0 := by
        have hz := Equiv.Perm.decomposeFin_symm_apply_zero (Equiv.Perm.decomposeFin q).1 (Equiv.Perm.decomposeFin q).2
        rw [Prod.mk.eta, Equiv.symm_apply_apply] at hz
        exact hz.symm.trans (Fin.cycleRange_self i₀)
      have hdec : Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin q).2) = q := by
        rw [← hq0, Prod.mk.eta, Equiv.symm_apply_apply]
      dsimp only [insPerm]
      change (Equiv.Perm.decomposeFin.symm (0, ((Equiv.Perm.decomposeFin q).2.symm).symm)).symm * Fin.cycleRange i₀ = w
      rw [Equiv.symm_symm, hdec]
      change (Fin.cycleRange i₀ * w.symm)⁻¹ * Fin.cycleRange i₀ = w
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact Equiv.ext fun _ => rfl
    · funext k; dsimp [insBool]
      by_cases hk : k = w.symm 0
      · subst hk; rw [Fin.cycleRange_self]; rfl
      · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hk
        rw [← hm, Fin.cycleRange_succAbove]; rfl

lemma negCount_insBool {n : ℕ} (i₀ : Fin (n + 1)) (b₀ : Bool) (s' : Fin n → Bool) :
    (Finset.univ.filter (fun i : Fin (n + 1) => insBool i₀ b₀ s' i = true)).card =
      (if b₀ then 1 else 0) + (Finset.univ.filter (fun k : Fin n => s' k = true)).card := by
  have h1 : (Finset.univ.filter (fun i : Fin (n + 1) => insBool i₀ b₀ s' i = true)).card =
      ∑ i : Fin (n + 1), if insBool i₀ b₀ s' i = true then 1 else 0 := by simp
  have h2 : (Finset.univ.filter (fun k : Fin n => s' k = true)).card =
      ∑ k : Fin n, if s' k = true then 1 else 0 := by simp
  rw [h1, h2, Fin.sum_univ_succAbove _ i₀, insBool_self]
  simp_rw [insBool_succAbove]

lemma lengthD_ins {n : ℕ} (i₀ : Fin (n + 1)) (b₀ : Bool) (p' : Equiv.Perm (Fin n)) (s' : Fin n → Bool) :
    lengthD (insPerm i₀ p', insBool i₀ b₀ s') =
      i₀.val + (if b₀ then 2 * (n - i₀.val) else 0) + lengthD (p', s') := by
  let w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool) := (insPerm i₀ p', insBool i₀ b₀ s')
  have hD : ∀ (m : ℕ) (u : Equiv.Perm (Fin m) × (Fin m → Bool)),
      lengthD u = ∑ ij ∈ pairsLt m, if u.1 ij.1 < u.1 ij.2 then (if u.2 ij.1 = true then 2 else 0) else 1 := fun m u => by
    rw [lengthD_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hne : u.1 ij.1 ≠ u.1 ij.2 := fun h => ne_of_lt (Finset.mem_filter.mp hij).2 (u.1.injective h)
    by_cases hlt : u.1 ij.1 < u.1 ij.2
    · rw [if_pos hlt]; have hnl : ¬(u.1 ij.2 < u.1 ij.1) := not_lt_of_gt hlt
      cases u.2 ij.1 <;> simp [hlt, hnl]
    · have hgt : u.1 ij.2 < u.1 ij.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      rw [if_neg hlt]; cases u.2 ij.2 <;> simp [hlt, hgt]
  rw [hD (n + 1) w, hD n (p', s')]
  have hsplit := congrArg Multiplicative.toAdd (pairsLt_split_prod (M := Multiplicative ℕ) i₀
    (fun ij => Multiplicative.ofAdd (if w.1 ij.1 < w.1 ij.2 then (if w.2 ij.1 = true then 2 else 0) else 1)))
  simp only [toAdd_mul, toAdd_prod, toAdd_ofAdd] at hsplit
  rw [hsplit]
  have ha : (∑ a ∈ Finset.univ.filter (· < i₀),
      if w.1 a < w.1 i₀ then (if w.2 a = true then 2 else 0) else 1) = i₀.val := by
    calc _ = ∑ _a ∈ Finset.univ.filter (· < i₀), 1 := Finset.sum_congr rfl fun a _ => by
          simp [w, insPerm_apply_self]
      _ = i₀.val := by simp [card_filter_lt_fin]
  have hb : (∑ b ∈ Finset.univ.filter (i₀ < ·),
      if w.1 i₀ < w.1 b then (if w.2 i₀ = true then 2 else 0) else 1) =
      if b₀ then 2 * (n - i₀.val) else 0 := by
    calc _ = ∑ _b ∈ Finset.univ.filter (i₀ < ·), (if b₀ then 2 else 0) :=
          Finset.sum_congr rfl fun b hb => by
            obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt (Finset.mem_filter.mp hb).2)
            simp [w, insPerm_apply_self, insPerm_apply_succAbove, insBool_self, Fin.succ_pos]
      _ = (n - i₀.val) * (if b₀ then 2 else 0) := by simp [card_filter_gt_fin]
      _ = if b₀ then 2 * (n - i₀.val) else 0 := by cases b₀ <;> simp; ring
  have hc : (∑ ij ∈ pairsLt n,
      if w.1 (i₀.succAbove ij.1) < w.1 (i₀.succAbove ij.2) then (if w.2 (i₀.succAbove ij.1) = true then 2 else 0) else 1) =
      ∑ ij ∈ pairsLt n, if p' ij.1 < p' ij.2 then (if s' ij.1 = true then 2 else 0) else 1 :=
    Finset.sum_congr rfl fun ij _ => by simp [w, insPerm_apply_succAbove, insBool_succAbove]
  rw [ha, hb, hc]

lemma lengthB_ins {n : ℕ} (i₀ : Fin (n + 1)) (b₀ : Bool) (p' : Equiv.Perm (Fin n)) (s' : Fin n → Bool) :
    lengthB (insPerm i₀ p', insBool i₀ b₀ s') =
      (if b₀ then 2 * n + 1 - i₀.val else i₀.val) + lengthB (p', s') := by
  rw [lengthB_eq_add_lengthD, lengthB_eq_add_lengthD, lengthD_ins]
  have hnc := negCount_insBool i₀ b₀ s'
  have h1 : (∑ i : Fin (n + 1), if insBool i₀ b₀ s' i = true then 1 else 0) =
      (Finset.univ.filter (fun i : Fin (n + 1) => insBool i₀ b₀ s' i = true)).card := by simp
  have h2 : (∑ i : Fin n, if s' i = true then 1 else 0) =
      (Finset.univ.filter (fun i : Fin n => s' i = true)).card := by simp
  rw [h1, h2, hnc]
  have := i₀.isLt
  cases b₀ <;> simp <;> omega

lemma signB_ins {n : ℕ} (i₀ : Fin (n + 1)) (b₀ : Bool) (p' : Equiv.Perm (Fin n)) (s' : Fin n → Bool) :
    signB (insPerm i₀ p', insBool i₀ b₀ s') =
      ((-1 : ℤ) ^ (i₀.val + if b₀ then 1 else 0)) * signB (p', s') := by
  dsimp [signB]
  rw [sign_insPerm, negCount_insBool, pow_add]
  have : ((if b₀ then 1 else 0 : ℕ) : ℕ) = if b₀ then 1 else 0 := rfl
  push_cast; ring

lemma poincareB_succ (n : ℕ) :
    poincareB (n + 1) = qInt (2 * n + 1) * poincareB n := by
  dsimp only [poincareB]
  rw [← Equiv.sum_comp (insSignedEquiv n)]
  change (∑ t : Fin (n + 1) × Bool × (Equiv.Perm (Fin n) × (Fin n → Bool)),
      (X : Polynomial ℤ) ^ lengthB (insPerm t.1 t.2.2.1, insBool t.1 t.2.1 t.2.2.2)) = _
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ (i₀ : Fin (n + 1)) (b₀ : Bool),
      (∑ p' : Equiv.Perm (Fin n), ∑ s' : Fin n → Bool, (X : Polynomial ℤ) ^ lengthB (insPerm i₀ p', insBool i₀ b₀ s')) =
        (X : Polynomial ℤ) ^ (if b₀ then 2 * n + 1 - i₀.val else i₀.val) *
          ∑ w' : Equiv.Perm (Fin n) × (Fin n → Bool), (X : Polynomial ℤ) ^ lengthB w' := fun i₀ b₀ => by
    let f : Equiv.Perm (Fin n) × (Fin n → Bool) → Polynomial ℤ :=
      fun w' => (X : Polynomial ℤ) ^ lengthB (insPerm i₀ w'.1, insBool i₀ b₀ w'.2)
    have hf : (∑ p' : Equiv.Perm (Fin n), ∑ s' : Fin n → Bool, f (p', s')) = ∑ w', f w' :=
      (Fintype.sum_prod_type f).symm
    refine hf.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w' _ => by dsimp only [f]; rw [lengthB_ins, pow_add]
  simp_rw [hinner, ← Finset.sum_mul]
  refine congrArg₂ (· * ·) ?_ (Fintype.sum_prod_type _)
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.sum_add_distrib, qInt]
  have hA : ∑ i₀ : Fin (n + 1), X ^ i₀.val = ∑ k ∈ Finset.range (n + 1), (X : Polynomial ℤ) ^ k :=
    Fin.sum_univ_eq_sum_range (fun k => X ^ k) (n + 1)
  have hB : ∑ i₀ : Fin (n + 1), X ^ (2 * n + 1 - i₀.val) =
      ∑ k ∈ Finset.range (n + 1), (X : Polynomial ℤ) ^ (n + 1 + k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (X : Polynomial ℤ) ^ (2 * n + 1 - k)) (n + 1)]
    refine Finset.sum_bij (fun k hk => n - k)
      (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun k1 hk1 k2 hk2 h => by have := Finset.mem_range.mp hk1; have := Finset.mem_range.mp hk2; omega)
      (fun j hj => ⟨n - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun k hk => by have := Finset.mem_range.mp hk; congr 1; omega)
  rw [add_comm, hA, hB, show 2 * n + 1 + 1 = (n + 1) + (n + 1) by omega, Finset.sum_range_add (fun k => (X : Polynomial ℤ) ^ k) (n + 1) (n + 1)]

lemma poincareB_eq_prod (n : ℕ) :
    poincareB n = ∏ i ∈ Finset.Icc 1 n, qInt (2 * i - 1) := by
  induction n with
  | zero =>
    simp [poincareB, lengthB, posRootsB, pairsLt]
  | succ n ih =>
    rw [poincareB_succ, ih, show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext i; simp; omega, Finset.prod_insert (by simp)]
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

lemma flipLast_preserves_D {n : ℕ} (hn : 1 ≤ n) (w : Equiv.Perm (Fin n) × (Fin n → Bool)) :
    let w' : Equiv.Perm (Fin n) × (Fin n → Bool) :=
      (w.1, fun i => if w.1 i = ⟨n - 1, by omega⟩ then !w.2 i else w.2 i)
    lengthD w' = lengthD w ∧ signD w' = signD w ∧
      (Finset.univ.filter (fun i : Fin n => w'.2 i = true)).card % 2 ≠
        (Finset.univ.filter (fun i : Fin n => w.2 i = true)).card % 2 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let i₀ : Fin n := w.1.symm last
  let w' : Equiv.Perm (Fin n) × (Fin n → Bool) :=
    (w.1, fun i => if w.1 i = last then !w.2 i else w.2 i)
  have hlen : lengthD w' = lengthD w := by
    have hD : ∀ u : Equiv.Perm (Fin n) × (Fin n → Bool),
        lengthD u = ∑ ij ∈ pairsLt n, if u.1 ij.1 < u.1 ij.2 then (if u.2 ij.1 = true then 2 else 0) else 1 := fun u => by
      rw [lengthD_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hne : u.1 ij.1 ≠ u.1 ij.2 := fun h => ne_of_lt (Finset.mem_filter.mp hij).2 (u.1.injective h)
      by_cases hlt : u.1 ij.1 < u.1 ij.2
      · rw [if_pos hlt]; have hnl : ¬(u.1 ij.2 < u.1 ij.1) := not_lt_of_gt hlt
        cases u.2 ij.1 <;> simp [hlt, hnl]
      · have hgt : u.1 ij.2 < u.1 ij.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        rw [if_neg hlt]; cases u.2 ij.2 <;> simp [hlt, hgt]
    rw [hD w', hD w]
    refine Finset.sum_congr rfl fun ij _ => ?_
    dsimp [w']
    by_cases hlt : w.1 ij.1 < w.1 ij.2
    · have hne_last : w.1 ij.1 ≠ last := fun h => by
        have := h ▸ hlt; change n - 1 < (w.1 ij.2).val at this; omega
      simp [hlt, hne_last]
    · simp [hlt]
  have hpar : (Finset.univ.filter (fun i : Fin n => w'.2 i = true)).card % 2 ≠
      (Finset.univ.filter (fun i : Fin n => w.2 i = true)).card % 2 := by
    have h1 : (Finset.univ.filter (fun i : Fin n => w'.2 i = true)).card =
        ∑ i : Fin n, if w'.2 i = true then 1 else 0 := by simp
    have h2 : (Finset.univ.filter (fun i : Fin n => w.2 i = true)).card =
        ∑ i : Fin n, if w.2 i = true then 1 else 0 := by simp
    have hdiff : ∑ i : Fin n, (if w'.2 i = true then 1 else 0) =
        (∑ i ∈ Finset.univ.erase i₀, if w.2 i = true then 1 else 0) + (if (!w.2 i₀) = true then 1 else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hne : w.1 i ≠ last := fun h => (Finset.mem_erase.mp hi).1 (w.1.injective (h.trans (Equiv.apply_symm_apply w.1 last).symm))
        simp [w', hne]
      · simp [w', i₀]
    have hdiff2 : ∑ i : Fin n, (if w.2 i = true then 1 else 0) =
        (∑ i ∈ Finset.univ.erase i₀, if w.2 i = true then 1 else 0) + (if w.2 i₀ = true then 1 else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_comm]
    rw [h1, h2, hdiff, hdiff2]
    cases w.2 i₀ <;> simp <;> omega
  exact ⟨hlen, rfl, hpar⟩

def flipLastEquiv {n : ℕ} (hn : 1 ≤ n) :
    (Equiv.Perm (Fin n) × (Fin n → Bool)) ≃ (Equiv.Perm (Fin n) × (Fin n → Bool)) where
  toFun w := (w.1, fun i => if w.1 i = ⟨n - 1, by omega⟩ then !w.2 i else w.2 i)
  invFun w := (w.1, fun i => if w.1 i = ⟨n - 1, by omega⟩ then !w.2 i else w.2 i)
  left_inv w := Prod.ext rfl (funext fun i => by by_cases h : w.1 i = ⟨n - 1, by omega⟩ <;> simp [h])
  right_inv w := Prod.ext rfl (funext fun i => by by_cases h : w.1 i = ⟨n - 1, by omega⟩ <;> simp [h])

lemma poincareD_odd_eq_even {n : ℕ} (hn : 1 ≤ n) :
    (∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) × (Fin n → Bool) =>
        ¬ Even (Finset.univ.filter (fun i : Fin n => w.2 i = true)).card), X ^ lengthD w) =
      poincareD n := by
  dsimp only [poincareD, weylD]
  refine Finset.sum_bij (fun w _ => flipLastEquiv hn w)
    (fun w hw => by
      have hne : (Finset.univ.filter (fun i : Fin n => (flipLastEquiv hn w).2 i = true)).card % 2 ≠
          (Finset.univ.filter (fun i : Fin n => w.2 i = true)).card % 2 := (flipLast_preserves_D hn w).2.2
      have hodd : ¬ Even (Finset.univ.filter (fun i : Fin n => w.2 i = true)).card := (Finset.mem_filter.mp hw).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [Nat.even_iff] at hodd ⊢; omega)
    (fun _ _ _ _ h => (flipLastEquiv hn).injective h)
    (fun w hw => ⟨flipLastEquiv hn w, by
      have hne : (Finset.univ.filter (fun i : Fin n => (flipLastEquiv hn w).2 i = true)).card % 2 ≠
          (Finset.univ.filter (fun i : Fin n => w.2 i = true)).card % 2 := (flipLast_preserves_D hn w).2.2
      have hev : Even (Finset.univ.filter (fun i : Fin n => w.2 i = true)).card := (Finset.mem_filter.mp hw).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [Nat.even_iff] at hev ⊢; omega, (flipLastEquiv hn).left_inv w⟩)
    (fun w _ => congrArg (fun k => (X : Polynomial ℤ) ^ k) (flipLast_preserves_D hn w).1.symm)

lemma qInt_mul_one_add (n : ℕ) (hn : 1 ≤ n) :
    (1 + (X : Polynomial ℤ) ^ n) * qInt (n - 1) = qInt (2 * n - 1) := by
  dsimp only [qInt]
  rw [add_mul, one_mul, Finset.mul_sum]
  have h1 : (∑ k ∈ Finset.range (n - 1 + 1), (X : Polynomial ℤ) ^ n * X ^ k) =
      ∑ k ∈ Finset.range n, (X : Polynomial ℤ) ^ (n + k) := by
    rw [show n - 1 + 1 = n by omega]
    exact Finset.sum_congr rfl fun k _ => (pow_add X n k).symm
  rw [h1, show n - 1 + 1 = n by omega, show 2 * n - 1 + 1 = n + n by omega, Finset.sum_range_add]

lemma poincareD_succ {n : ℕ} (hn : 1 ≤ n) :
    poincareD (n + 1) = (1 + X ^ n) * qInt n * poincareD n := by
  dsimp only [poincareD, weylD]
  rw [Finset.sum_filter]
  rw [← Equiv.sum_comp (insSignedEquiv n)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ (i₀ : Fin (n + 1)) (b₀ : Bool),
      (∑ p' : Equiv.Perm (Fin n), ∑ s' : Fin n → Bool,
        if Even (Finset.univ.filter (fun i : Fin (n + 1) => (insSignedEquiv n (i₀, b₀, p', s')).2 i = true)).card
        then X ^ lengthD (insSignedEquiv n (i₀, b₀, p', s')) else 0) =
      X ^ (i₀.val + if b₀ then 2 * (n - i₀.val) else 0) * poincareD n := fun i₀ b₀ => by
    simp only [insSignedEquiv, Equiv.coe_fn_mk]
    have hnc := negCount_insBool i₀ b₀
    have hld := lengthD_ins i₀ b₀
    have hterm_eq : ∀ (p' : Equiv.Perm (Fin n)) (s' : Fin n → Bool),
        (if Even (Finset.univ.filter (fun i : Fin (n + 1) => insBool i₀ b₀ s' i = true)).card
         then (X : Polynomial ℤ) ^ lengthD (insPerm i₀ p', insBool i₀ b₀ s') else 0) =
        (if Even ((if b₀ then 1 else 0) + (Finset.univ.filter (fun k : Fin n => s' k = true)).card)
         then X ^ ((i₀.val + if b₀ then 2 * (n - i₀.val) else 0) + lengthD (p', s')) else 0) := fun p' s' => by
      rw [hld p' s']
      have hc : (Finset.univ.filter (fun i : Fin (n + 1) => insBool i₀ b₀ s' i = true)).card =
          (if b₀ then 1 else 0) + (Finset.univ.filter (fun k : Fin n => s' k = true)).card := by
        convert hnc s'
      rw [hc]
    trans (∑ p' : Equiv.Perm (Fin n), ∑ s' : Fin n → Bool,
        if Even ((if b₀ then 1 else 0) + (Finset.univ.filter (fun k : Fin n => s' k = true)).card)
        then (X : Polynomial ℤ) ^ ((i₀.val + if b₀ then 2 * (n - i₀.val) else 0) + lengthD (p', s')) else 0)
    · exact Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun s' _ => hterm_eq p' s'
    cases b₀
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
      calc _ = ∑ w' : Equiv.Perm (Fin n) × (Fin n → Bool),
              if Even (Finset.univ.filter (fun k : Fin n => w'.2 k = true)).card
              then X ^ (i₀.val + lengthD w') else 0 := (Fintype.sum_prod_type _).symm
        _ = ∑ w' ∈ weylD n, X ^ (i₀.val + lengthD w') := by
              rw [← Finset.sum_filter]; rfl
        _ = X ^ i₀.val * poincareD n := by
              simp_rw [pow_add, ← Finset.mul_sum]; rfl
    · simp only [↓reduceIte]
      have hodd_iff : ∀ s' : Fin n → Bool,
          Even (1 + (Finset.univ.filter (fun k : Fin n => s' k = true)).card) ↔
            ¬ Even (Finset.univ.filter (fun k : Fin n => s' k = true)).card := fun s' => by
        rw [Nat.even_iff, Nat.even_iff]; omega
      simp_rw [hodd_iff]
      calc _ = ∑ w' : Equiv.Perm (Fin n) × (Fin n → Bool),
              if ¬ Even (Finset.univ.filter (fun k : Fin n => w'.2 k = true)).card
              then X ^ (i₀.val + 2 * (n - i₀.val) + lengthD w') else 0 := (Fintype.sum_prod_type _).symm
        _ = ∑ w' ∈ Finset.univ.filter (fun w' : Equiv.Perm (Fin n) × (Fin n → Bool) =>
              ¬ Even (Finset.univ.filter (fun k : Fin n => w'.2 k = true)).card),
              X ^ (i₀.val + 2 * (n - i₀.val) + lengthD w') := (Finset.sum_filter _ _).symm
        _ = X ^ (i₀.val + 2 * (n - i₀.val)) * poincareD n := by
              simp_rw [pow_add, ← Finset.mul_sum]
              exact congrArg _ (poincareD_odd_eq_even hn)
  trans (∑ i₀ : Fin (n + 1), ∑ b₀ : Bool,
      X ^ (i₀.val + if b₀ then 2 * (n - i₀.val) else 0) * poincareD n)
  · exact Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun b₀ _ => hinner i₀ b₀
  simp_rw [← Finset.sum_mul]
  congr 1
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_zero, Finset.sum_add_distrib, qInt]
  have hA : ∑ i₀ : Fin (n + 1), X ^ i₀.val = ∑ k ∈ Finset.range (n + 1), (X : Polynomial ℤ) ^ k :=
    Fin.sum_univ_eq_sum_range (fun k => X ^ k) (n + 1)
  have hB : ∑ i₀ : Fin (n + 1), X ^ (i₀.val + 2 * (n - i₀.val)) =
      X ^ n * ∑ k ∈ Finset.range (n + 1), (X : Polynomial ℤ) ^ k := by
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (X : Polynomial ℤ) ^ (k + 2 * (n - k))) (n + 1)]
    refine Finset.sum_bij (fun k hk => n - k)
      (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun k1 hk1 k2 hk2 h => by have := Finset.mem_range.mp hk1; have := Finset.mem_range.mp hk2; omega)
      (fun j hj => ⟨n - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun k hk => by rw [← pow_add]; congr 1; have := Finset.mem_range.mp hk; omega)
  rw [add_comm, hA, hB]; ring

lemma poincareD_eq_prod (n : ℕ) (hn : 2 ≤ n) :
    poincareD n = qInt (n - 1) * ∏ i ∈ Finset.Icc 1 (n - 1), qInt (2 * i - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        -- n = 2: D₂ = {(1, FF), (swap, FF), (1, TT), (swap, TT)}, lengths 0, 1, 1, 2
        have h1 : poincareD 2 = (1 + X ^ 1) * qInt 1 * poincareD 1 := poincareD_succ (by omega)
        have hp1 : poincareD 1 = 1 := by
          dsimp [poincareD, weylD, lengthD, posRootsD, pairsLt]
          rw [Finset.sum_eq_single (1, fun _ => false)]
          · have hpd : (Finset.univ.filter (fun ij : Fin 1 × Fin 1 => ij.1 < ij.2)) = ∅ := by
              ext ⟨a, b⟩; simp [Fin.ext (by omega : a.val = b.val)]
            simp [hpd]
          · intro ⟨p, s⟩ hs hne
            exfalso
            have hp : p = 1 := Subsingleton.elim _ _
            have h0 : (Finset.univ.filter (fun i : Fin 1 => s i = true)).card = 0 := by
              have hev := (Finset.mem_filter.mp hs).2
              have hle : (Finset.univ.filter (fun i : Fin 1 => s i = true)).card ≤ 1 := by
                simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin 1 => s i = true))
              dsimp only at hev; rw [Nat.even_iff] at hev; omega
            have hs0 : s = fun _ => false := funext fun i => by
              have hmem_e := Finset.card_eq_zero.mp h0
              by_contra h
              have hmem : i ∈ Finset.univ.filter (fun j : Fin 1 => s j = true) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases hb : s i <;> simp_all⟩
              rw [hmem_e] at hmem; exact absurd hmem (Finset.notMem_empty _)
            exact hne (Prod.ext hp hs0)
          · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        rw [h1, hp1, mul_one]; simp only [qInt, Finset.Icc_self, Finset.prod_singleton, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one, mul_one, Nat.reduceSub, Nat.reduceMul]; ring
      | succ m =>
        rw [poincareD_succ (by omega), ih (by omega)]
        rw [show m + 1 + 1 + 1 - 1 = m + 2 by omega, show m + 1 + 1 - 1 = m + 1 by omega]
        rw [show Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) by ext i; simp; omega,
          Finset.prod_insert (by simp)]
        have hq := qInt_mul_one_add (m + 2) (by omega)
        calc (1 + X ^ (m + 2)) * qInt (m + 2) *
              (qInt (m + 1) * ∏ i ∈ Finset.Icc 1 (m + 1), qInt (2 * i - 1))
            = qInt (m + 2) * ((1 + X ^ (m + 2)) * qInt (m + 1)) *
              ∏ i ∈ Finset.Icc 1 (m + 1), qInt (2 * i - 1) := by ring
          _ = qInt (m + 2) * qInt (2 * (m + 2) - 1) *
              ∏ i ∈ Finset.Icc 1 (m + 1), qInt (2 * i - 1) := by
                rw [show (1 + (X : Polynomial ℤ) ^ (m + 2)) * qInt (m + 1) = qInt (2 * (m + 2) - 1) from hq]
          _ = qInt (m + 2) * (qInt (2 * (m + 2) - 1) *
              ∏ i ∈ Finset.Icc 1 (m + 1), qInt (2 * i - 1)) := by ring

/-! ### Section 5: Height products & Chevalley-Solomon in `ℤ[X]` for `A, B, D` -/

lemma qInt_mul_one_sub (d : ℕ) :
    qInt d * (1 - (X : Polynomial ℤ)) = 1 - X ^ (d + 1) := by
  dsimp [qInt]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, add_mul, ih]; ring

lemma height_prod_A (n : ℕ) (hn : 1 ≤ n) :
    (∏ i ∈ Finset.Ico 1 n, qInt i) * (∏ ij ∈ pairsLt n, (1 - (X : Polynomial ℤ) ^ (ij.2.val - ij.1.val))) =
      ∏ ij ∈ pairsLt n, (1 - (X : Polynomial ℤ) ^ (ij.2.val - ij.1.val + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [Finset.Ico_self, Finset.prod_empty, one_mul]
      have hemp : pairsLt 1 = ∅ := by ext ⟨a, b⟩; simp [pairsLt]
      simp [hemp]
    | succ k =>
      have hsplit1 : (∏ ij ∈ pairsLt (k + 2), (1 - (X : Polynomial ℤ) ^ (ij.2.val - ij.1.val))) =
          (∏ a : Fin (k + 1), (1 - X ^ (k + 1 - a.val))) *
          (∏ ij ∈ pairsLt (k + 1), (1 - X ^ (ij.2.val - ij.1.val))) := by
        rw [pairsLt_split_prod (Fin.last (k + 1))]
        have hgt : Finset.univ.filter (fun b : Fin (k + 2) => Fin.last (k + 1) < b) = ∅ := by
          ext b; simp [not_lt_of_ge (Fin.le_last b)]
        rw [hgt, Finset.prod_empty, mul_one]
        congr 1
        · refine Finset.prod_bij (fun a ha => ⟨a.val, by have := (Finset.mem_filter.mp ha).2; exact this⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a1 _ a2 _ h => Fin.ext (Fin.mk.inj h))
            (fun j _ => ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last j⟩, Fin.ext rfl⟩)
            (fun a _ => by simp [Fin.last])
        · exact Finset.prod_congr rfl fun ij _ => by simp [Fin.succAbove_last]
      have hsplit2 : (∏ ij ∈ pairsLt (k + 2), (1 - (X : Polynomial ℤ) ^ (ij.2.val - ij.1.val + 1))) =
          (∏ a : Fin (k + 1), (1 - X ^ (k + 1 - a.val + 1))) *
          (∏ ij ∈ pairsLt (k + 1), (1 - X ^ (ij.2.val - ij.1.val + 1))) := by
        rw [pairsLt_split_prod (Fin.last (k + 1))]
        have hgt : Finset.univ.filter (fun b : Fin (k + 2) => Fin.last (k + 1) < b) = ∅ := by
          ext b; simp [not_lt_of_ge (Fin.le_last b)]
        rw [hgt, Finset.prod_empty, mul_one]
        congr 1
        · refine Finset.prod_bij (fun a ha => ⟨a.val, by have := (Finset.mem_filter.mp ha).2; exact this⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a1 _ a2 _ h => Fin.ext (Fin.mk.inj h))
            (fun j _ => ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last j⟩, Fin.ext rfl⟩)
            (fun a _ => by simp [Fin.last])
        · exact Finset.prod_congr rfl fun ij _ => by simp [Fin.succAbove_last]
      have htel : qInt (k + 1) * (∏ a : Fin (k + 1), (1 - (X : Polynomial ℤ) ^ (k + 1 - a.val))) =
          ∏ a : Fin (k + 1), (1 - (X : Polynomial ℤ) ^ (k + 1 - a.val + 1)) := by
        have hrev1 : (∏ a : Fin (k + 1), (1 - (X : Polynomial ℤ) ^ (k + 1 - a.val))) =
            ∏ j ∈ Finset.range (k + 1), (1 - (X : Polynomial ℤ) ^ (j + 1)) := by
          rw [Fin.prod_univ_eq_prod_range (fun m => 1 - (X : Polynomial ℤ) ^ (k + 1 - m)) (k + 1)]
          refine Finset.prod_bij (fun m hm => k - m)
            (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
            (fun m1 hm1 m2 hm2 h => by have := Finset.mem_range.mp hm1; have := Finset.mem_range.mp hm2; omega)
            (fun j hj => ⟨k - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
              by have := Finset.mem_range.mp hj; omega⟩)
            (fun m hm => by congr 2; have := Finset.mem_range.mp hm; omega)
        have hrev2 : (∏ a : Fin (k + 1), (1 - (X : Polynomial ℤ) ^ (k + 1 - a.val + 1))) =
            ∏ j ∈ Finset.range (k + 1), (1 - (X : Polynomial ℤ) ^ (j + 2)) := by
          rw [Fin.prod_univ_eq_prod_range (fun m => 1 - (X : Polynomial ℤ) ^ (k + 1 - m + 1)) (k + 1)]
          refine Finset.prod_bij (fun m hm => k - m)
            (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
            (fun m1 hm1 m2 hm2 h => by have := Finset.mem_range.mp hm1; have := Finset.mem_range.mp hm2; omega)
            (fun j hj => ⟨k - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
              by have := Finset.mem_range.mp hj; omega⟩)
            (fun m hm => by congr 2; have := Finset.mem_range.mp hm; omega)
        rw [hrev1, hrev2]
        have hshift : ∀ r : ℕ, (1 - (X : Polynomial ℤ)) * (∏ j ∈ Finset.range r, (1 - (X : Polynomial ℤ) ^ (j + 2))) =
            (1 - (X : Polynomial ℤ) ^ (r + 1)) * (∏ j ∈ Finset.range r, (1 - (X : Polynomial ℤ) ^ (j + 1))) := fun r => by
          induction r with
          | zero => simp
          | succ r ihr =>
            rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, ihr]; ring
        have hstep := hshift (k + 1)
        rw [← qInt_mul_one_sub (k + 1)] at hstep
        have hne : (1 - (X : Polynomial ℤ)) ≠ 0 := fun h => by
          have := congrArg (Polynomial.eval 0) h; simp at this
        exact mul_left_cancel₀ hne (by linear_combination -hstep)
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1), hsplit1, hsplit2]
      calc (∏ i ∈ Finset.Ico 1 (k + 1), qInt i) * qInt (k + 1) *
            ((∏ a : Fin (k + 1), (1 - X ^ (k + 1 - a.val))) *
              ∏ ij ∈ pairsLt (k + 1), (1 - X ^ (ij.2.val - ij.1.val)))
          = (qInt (k + 1) * ∏ a : Fin (k + 1), (1 - X ^ (k + 1 - a.val))) *
            ((∏ i ∈ Finset.Ico 1 (k + 1), qInt i) *
              ∏ ij ∈ pairsLt (k + 1), (1 - X ^ (ij.2.val - ij.1.val))) := by ring
        _ = (∏ a : Fin (k + 1), (1 - X ^ (k + 1 - a.val + 1))) *
            ∏ ij ∈ pairsLt (k + 1), (1 - X ^ (ij.2.val - ij.1.val + 1)) := by rw [htel, ih (by omega)]

lemma htB_e {n : ℕ} (i : Fin n) : htB (stdE i) = n - i.val := by
  dsimp [htB, stdE]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma htB_sub {n : ℕ} {i j : Fin n} (hij : i < j) :
    htB (fun k => stdE i k - stdE j k) = j.val - i.val := by
  dsimp [htB, stdE]
  rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _) (fun k _ hk => by
    simp [show k ≠ i from fun h => hk (by simp [h]), show k ≠ j from fun h => hk (by simp [h])])]
  rw [Finset.sum_pair (ne_of_lt hij)]
  simp only [↓reduceIte, if_neg (ne_of_lt hij), if_neg (ne_of_gt hij), sub_zero, zero_sub, mul_one, mul_neg]
  have := i.isLt; have := j.isLt; change i.val < j.val at hij; omega

lemma htB_add {n : ℕ} {i j : Fin n} (hij : i < j) :
    htB (fun k => stdE i k + stdE j k) = 2 * n - i.val - j.val := by
  dsimp [htB, stdE]
  rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _) (fun k _ hk => by
    simp [show k ≠ i from fun h => hk (by simp [h]), show k ≠ j from fun h => hk (by simp [h])])]
  rw [Finset.sum_pair (ne_of_lt hij)]
  simp only [↓reduceIte, if_neg (ne_of_lt hij), if_neg (ne_of_gt hij), add_zero, zero_add, mul_one]
  have := i.isLt; have := j.isLt; change i.val < j.val at hij; omega

lemma htD_sub {n : ℕ} {i j : Fin n} (hij : i < j) :
    htD (fun k => stdE i k - stdE j k) = j.val - i.val := by
  dsimp [htD, stdE]
  rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _) (fun k _ hk => by
    simp [show k ≠ i from fun h => hk (by simp [h]), show k ≠ j from fun h => hk (by simp [h])])]
  rw [Finset.sum_pair (ne_of_lt hij)]
  simp only [↓reduceIte, if_neg (ne_of_lt hij), if_neg (ne_of_gt hij), sub_zero, zero_sub, mul_one, mul_neg]
  have := i.isLt; have := j.isLt; change i.val < j.val at hij; omega

lemma htD_add {n : ℕ} {i j : Fin n} (hij : i < j) :
    htD (fun k => stdE i k + stdE j k) = 2 * n - 2 - i.val - j.val := by
  dsimp [htD, stdE]
  rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _) (fun k _ hk => by
    simp [show k ≠ i from fun h => hk (by simp [h]), show k ≠ j from fun h => hk (by simp [h])])]
  rw [Finset.sum_pair (ne_of_lt hij)]
  simp only [↓reduceIte, if_neg (ne_of_lt hij), if_neg (ne_of_gt hij), add_zero, zero_add, mul_one]
  have := i.isLt; have := j.isLt; change i.val < j.val at hij; omega

/-- General telescoping lemma: `qInt (2*n + 1) * (1 - X) * ...` for `B_{n+1}` and `D_{n+1}`. -/
lemma telescope_one_sub (a b : ℕ) (hab : a ≤ b) :
    (1 - (X : Polynomial ℤ) ^ a) * (∏ k ∈ Finset.Ico a b, (1 - (X : Polynomial ℤ) ^ (k + 1))) =
      (1 - (X : Polynomial ℤ) ^ b) * (∏ k ∈ Finset.Ico a b, (1 - (X : Polynomial ℤ) ^ k)) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; simp
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; simp
    · rw [Finset.prod_Ico_succ_top (by omega : a ≤ b), Finset.prod_Ico_succ_top (by omega : a ≤ b),
        ← mul_assoc, ih (by omega)]; ring

lemma height_prod_B' (n : ℕ) :
    poincareB n * (∏ α ∈ posRootsB n, (1 - (X : Polynomial ℤ) ^ htB α)) =
      ∏ α ∈ posRootsB n, (1 - (X : Polynomial ℤ) ^ (htB α + 1)) := by
  induction n with
  | zero =>
    simp only [posRootsB, pairsLt, Finset.univ_eq_empty, Finset.empty_product, Finset.filter_empty,
      Finset.image_empty, Finset.empty_union, Finset.prod_empty, mul_one, poincareB]
    rw [Finset.sum_eq_single (1, fun _ => false)]
    · have hemp : ((posRootsB 0).filter (fun α => signedAct (1, fun _ => false) α ∉ posRootsB 0)) = ∅ := by
        ext α; simp [posRootsB, pairsLt]
      rw [lengthB, hemp, Finset.card_empty, pow_zero]
    · intro ⟨p, s⟩ _ hne; exact absurd (Prod.ext (Equiv.ext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ n ih =>
    have hD_split : ∀ (c : ℕ),
        (∏ α ∈ posRootsB (n + 1), (1 - (X : Polynomial ℤ) ^ (htB α + c))) =
          (∏ k ∈ Finset.Ico 1 (2 * n + 2), (1 - X ^ (k + c))) *
          (∏ α ∈ posRootsB n, (1 - X ^ (htB α + c))) := fun c => by
      rw [posRootsB_prod, posRootsD_prod, posRootsB_prod, posRootsD_prod]
      have h0e : (∏ i : Fin (n + 1), (1 - (X : Polynomial ℤ) ^ (htB (stdE i) + c))) =
          (1 - X ^ (n + 1 + c)) * ∏ i : Fin n, (1 - X ^ (htB (stdE i) + c)) := by
        rw [Fin.prod_univ_succ]; simp [htB_e]
      have h0s : (∏ ij ∈ pairsLt (n + 1), (1 - (X : Polynomial ℤ) ^ (htB (fun k => stdE ij.1 k - stdE ij.2 k) + c))) =
          (∏ k ∈ Finset.Ico 1 (n + 1), (1 - X ^ (k + c))) *
          (∏ ij ∈ pairsLt n, (1 - X ^ (htB (fun k => stdE ij.1 k - stdE ij.2 k) + c))) := by
        rw [pairsLt_split_prod (0 : Fin (n + 1))]
        have h1 : Finset.univ.filter (fun a : Fin (n + 1) => a < 0) = ∅ := by ext a; simp
        rw [h1, Finset.prod_empty, one_mul]
        congr 1
        · refine Finset.prod_bij (fun b _ => b.val)
            (fun b hb => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hb).2, b.isLt⟩)
            (fun b1 _ b2 _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
            (fun b hb => by rw [htB_sub (Finset.mem_filter.mp hb).2]; simp)
        · refine Finset.prod_congr rfl fun ij hij => by
            have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
            simp only [Fin.succAbove_zero]
            rw [htB_sub (Fin.succ_lt_succ_iff.mpr hlt), htB_sub hlt]; simp
      have h0a : (∏ ij ∈ pairsLt (n + 1), (1 - (X : Polynomial ℤ) ^ (htB (fun k => stdE ij.1 k + stdE ij.2 k) + c))) =
          (∏ k ∈ Finset.Ico (n + 2) (2 * n + 2), (1 - X ^ (k + c))) *
          (∏ ij ∈ pairsLt n, (1 - X ^ (htB (fun k => stdE ij.1 k + stdE ij.2 k) + c))) := by
        rw [pairsLt_split_prod (0 : Fin (n + 1))]
        have h1 : Finset.univ.filter (fun a : Fin (n + 1) => a < 0) = ∅ := by ext a; simp
        rw [h1, Finset.prod_empty, one_mul]
        congr 1
        · refine Finset.prod_bij (fun b _ => 2 * (n + 1) - b.val)
            (fun b hb => Finset.mem_Ico.mpr ⟨by have := b.isLt; omega,
              by have := (Finset.mem_filter.mp hb).2; change 0 < b.val at this; omega⟩)
            (fun b1 hb1 b2 hb2 h => Fin.ext (by have := b1.isLt; have := b2.isLt; omega))
            (fun k hk => ⟨⟨2 * (n + 1) - k, by have := Finset.mem_Ico.mp hk; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 0 < 2 * (n + 1) - k; have := Finset.mem_Ico.mp hk; omega⟩,
              by have := Finset.mem_Ico.mp hk; dsimp; omega⟩)
            (fun b hb => by rw [htB_add (Finset.mem_filter.mp hb).2]; simp)
        · refine Finset.prod_congr rfl fun ij hij => by
            have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
            simp only [Fin.succAbove_zero]
            rw [htB_add (Fin.succ_lt_succ_iff.mpr hlt), htB_add hlt]; congr 2; simp; omega
      rw [h0e, h0s, h0a]
      have hico : (∏ k ∈ Finset.Ico 1 (2 * n + 2), (1 - (X : Polynomial ℤ) ^ (k + c))) =
          (∏ k ∈ Finset.Ico 1 (n + 1), (1 - X ^ (k + c))) * (1 - X ^ (n + 1 + c)) *
          (∏ k ∈ Finset.Ico (n + 2) (2 * n + 2), (1 - X ^ (k + c))) := by
        rw [← Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1),
          Finset.prod_Ico_consecutive (f := fun k => 1 - (X : Polynomial ℤ) ^ (k + c)) (by omega : 1 ≤ n + 2) (by omega : n + 2 ≤ 2 * n + 2)]
      rw [hico]; ring
    have h0 := hD_split 0
    have h1 := hD_split 1
    simp only [add_zero] at h0
    have htel : qInt (2 * n + 1) * (∏ k ∈ Finset.Ico 1 (2 * n + 2), (1 - (X : Polynomial ℤ) ^ k)) =
        ∏ k ∈ Finset.Ico 1 (2 * n + 2), (1 - (X : Polynomial ℤ) ^ (k + 1)) := by
      have ht := telescope_one_sub 1 (2 * n + 2) (by omega)
      rw [pow_one, ← qInt_mul_one_sub (2 * n + 1)] at ht
      have hne : (1 - (X : Polynomial ℤ)) ≠ 0 := fun h => by
        have := congrArg (Polynomial.eval 0) h; simp at this
      exact mul_left_cancel₀ hne (by linear_combination -ht)
    rw [poincareB_succ, h0, h1]
    calc qInt (2 * n + 1) * poincareB n *
          ((∏ k ∈ Finset.Ico 1 (2 * n + 2), (1 - X ^ k)) * ∏ α ∈ posRootsB n, (1 - X ^ htB α))
        = (qInt (2 * n + 1) * ∏ k ∈ Finset.Ico 1 (2 * n + 2), (1 - X ^ k)) *
          (poincareB n * ∏ α ∈ posRootsB n, (1 - X ^ htB α)) := by ring
      _ = (∏ k ∈ Finset.Ico 1 (2 * n + 2), (1 - X ^ (k + 1))) *
          ∏ α ∈ posRootsB n, (1 - X ^ (htB α + 1)) := by rw [htel, ih]

lemma height_prod_D (n : ℕ) (hn : 2 ≤ n) :
    poincareD n * (∏ α ∈ posRootsD n, (1 - (X : Polynomial ℤ) ^ htD α)) =
      ∏ α ∈ posRootsD n, (1 - (X : Polynomial ℤ) ^ (htD α + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ k =>
      have hD_split : ∀ (c : ℕ),
          (∏ α ∈ posRootsD (k + 2), (1 - (X : Polynomial ℤ) ^ (htD α + c))) =
            (1 - X ^ (k + 1 + c)) *
            (∏ j ∈ Finset.Ico 1 (2 * k + 2), (1 - X ^ (j + c))) *
            (∏ α ∈ posRootsD (k + 1), (1 - X ^ (htD α + c))) := fun c => by
        rw [posRootsD_prod, posRootsD_prod]
        have h0s : (∏ ij ∈ pairsLt (k + 2), (1 - (X : Polynomial ℤ) ^ (htD (fun t => stdE ij.1 t - stdE ij.2 t) + c))) =
            (∏ j ∈ Finset.Ico 1 (k + 2), (1 - X ^ (j + c))) *
            (∏ ij ∈ pairsLt (k + 1), (1 - X ^ (htD (fun t => stdE ij.1 t - stdE ij.2 t) + c))) := by
          rw [pairsLt_split_prod (0 : Fin (k + 2))]
          have h1 : Finset.univ.filter (fun a : Fin (k + 2) => a < 0) = ∅ := by ext a; simp
          rw [h1, Finset.prod_empty, one_mul]
          congr 1
          · refine Finset.prod_bij (fun b _ => b.val)
              (fun b hb => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hb).2, b.isLt⟩)
              (fun b1 _ b2 _ h => Fin.ext h)
              (fun j hj => ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hj).1⟩, rfl⟩)
              (fun b hb => by rw [htD_sub (Finset.mem_filter.mp hb).2]; simp)
          · refine Finset.prod_congr rfl fun ij hij => by
              have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
              simp only [Fin.succAbove_zero]
              rw [htD_sub (Fin.succ_lt_succ_iff.mpr hlt), htD_sub hlt]; simp
        have h0a : (∏ ij ∈ pairsLt (k + 2), (1 - (X : Polynomial ℤ) ^ (htD (fun t => stdE ij.1 t + stdE ij.2 t) + c))) =
            (∏ j ∈ Finset.Ico (k + 1) (2 * k + 2), (1 - X ^ (j + c))) *
            (∏ ij ∈ pairsLt (k + 1), (1 - X ^ (htD (fun t => stdE ij.1 t + stdE ij.2 t) + c))) := by
          rw [pairsLt_split_prod (0 : Fin (k + 2))]
          have h1 : Finset.univ.filter (fun a : Fin (k + 2) => a < 0) = ∅ := by ext a; simp
          rw [h1, Finset.prod_empty, one_mul]
          congr 1
          · refine Finset.prod_bij (fun b _ => 2 * (k + 1) - b.val)
              (fun b hb => Finset.mem_Ico.mpr ⟨by have := b.isLt; omega,
                by have := (Finset.mem_filter.mp hb).2; change 0 < b.val at this; omega⟩)
              (fun b1 hb1 b2 hb2 h => Fin.ext (by have := b1.isLt; have := b2.isLt; omega))
              (fun j hj => ⟨⟨2 * (k + 1) - j, by have := Finset.mem_Ico.mp hj; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 0 < 2 * (k + 1) - j; have := Finset.mem_Ico.mp hj; omega⟩,
                by have := Finset.mem_Ico.mp hj; dsimp; omega⟩)
              (fun b hb => by rw [htD_add (Finset.mem_filter.mp hb).2]; exact congrArg (fun m => 1 - (X : Polynomial ℤ) ^ (m + c)) (by rw [Fin.val_zero]; omega))
          · refine Finset.prod_congr rfl fun ij hij => by
              have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
              simp only [Fin.succAbove_zero]
              rw [htD_add (Fin.succ_lt_succ_iff.mpr hlt), htD_add hlt]; congr 2; simp; omega
        rw [h0s, h0a]
        have hico : (∏ j ∈ Finset.Ico 1 (k + 2), (1 - (X : Polynomial ℤ) ^ (j + c))) *
            (∏ j ∈ Finset.Ico (k + 1) (2 * k + 2), (1 - (X : Polynomial ℤ) ^ (j + c))) =
            (1 - X ^ (k + 1 + c)) * (∏ j ∈ Finset.Ico 1 (2 * k + 2), (1 - X ^ (j + c))) := by
          rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1)]
          have hcons := Finset.prod_Ico_consecutive (f := fun j => 1 - (X : Polynomial ℤ) ^ (j + c))
            (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ 2 * k + 2)
          calc (∏ j ∈ Finset.Ico 1 (k + 1), (1 - (X : Polynomial ℤ) ^ (j + c))) * (1 - (X : Polynomial ℤ) ^ (k + 1 + c)) *
                (∏ j ∈ Finset.Ico (k + 1) (2 * k + 2), (1 - (X : Polynomial ℤ) ^ (j + c)))
              = (1 - (X : Polynomial ℤ) ^ (k + 1 + c)) *
                ((∏ j ∈ Finset.Ico 1 (k + 1), (1 - (X : Polynomial ℤ) ^ (j + c))) *
                  ∏ j ∈ Finset.Ico (k + 1) (2 * k + 2), (1 - (X : Polynomial ℤ) ^ (j + c))) := by ring
            _ = _ := by rw [hcons]
        rw [mul_assoc (∏ j ∈ Finset.Ico 1 (k + 2), _), mul_left_comm (∏ ij ∈ pairsLt (k + 1), _),
          ← mul_assoc (∏ j ∈ Finset.Ico 1 (k + 2), _), hico]
      cases k with
      | zero =>
        rw [poincareD_eq_prod 2 (by omega)]
        rw [posRootsD_prod]
        have hpair : pairsLt 2 = {(0, 1)} := by ext ⟨a, b⟩; simp [pairsLt]; omega
        have hrhs : (∏ α ∈ posRootsD 2, (1 - (X : Polynomial ℤ) ^ (htD α + 1))) =
            (∏ ij ∈ pairsLt 2, (1 - X ^ (htD (fun t => stdE ij.1 t - stdE ij.2 t) + 1))) *
            (∏ ij ∈ pairsLt 2, (1 - X ^ (htD (fun t => stdE ij.1 t + stdE ij.2 t) + 1))) := posRootsD_prod _
        rw [hrhs, hpair, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton]
        simp only [qInt, Finset.Icc_self, Finset.prod_singleton, htD_sub (show (0 : Fin 2) < 1 by decide), htD_add (show (0 : Fin 2) < 1 by decide), Fin.val_zero, Fin.val_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one, mul_one, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd]
        ring
      | succ m =>
        have h0 := hD_split 0
        have h1 := hD_split 1
        simp only [add_zero] at h0
        have htel : (1 + (X : Polynomial ℤ) ^ (m + 2)) * qInt (m + 2) *
            ((1 - X ^ (m + 2)) * ∏ j ∈ Finset.Ico 1 (2 * m + 4), (1 - X ^ j)) =
            (1 - X ^ (m + 2 + 1)) * ∏ j ∈ Finset.Ico 1 (2 * m + 4), (1 - X ^ (j + 1)) := by
          have ht := telescope_one_sub 1 (2 * m + 4) (by omega)
          have hq : (1 + (X : Polynomial ℤ) ^ (m + 2)) * qInt (m + 2) * (1 - X) * (1 - X ^ (m + 2)) =
              (1 - X ^ (2 * m + 4)) * (1 - X ^ (m + 3)) := by
            have h1' := qInt_mul_one_sub (m + 2)
            rw [mul_assoc (1 + X ^ (m + 2)), h1']; ring
          have hne : (1 - (X : Polynomial ℤ)) ≠ 0 := fun h => by
            have := congrArg (Polynomial.eval 0) h; simp at this
          refine mul_left_cancel₀ hne ?_
          rw [pow_one] at ht
          calc (1 - X) * ((1 + X ^ (m + 2)) * qInt (m + 2) *
                ((1 - X ^ (m + 2)) * ∏ j ∈ Finset.Ico 1 (2 * m + 4), (1 - X ^ j)))
              = ((1 + X ^ (m + 2)) * qInt (m + 2) * (1 - X) * (1 - X ^ (m + 2))) *
                ∏ j ∈ Finset.Ico 1 (2 * m + 4), (1 - X ^ j) := by ring
            _ = (1 - X ^ (m + 3)) *
                ((1 - X ^ (2 * m + 4)) * ∏ j ∈ Finset.Ico 1 (2 * m + 4), (1 - X ^ j)) := by rw [hq]; ring
            _ = (1 - X ^ (m + 3)) *
                ((1 - X) * ∏ j ∈ Finset.Ico 1 (2 * m + 4), (1 - X ^ (j + 1))) := by rw [← ht]
            _ = (1 - X) * ((1 - X ^ (m + 2 + 1)) * ∏ j ∈ Finset.Ico 1 (2 * m + 4), (1 - X ^ (j + 1))) := by ring
        rw [poincareD_succ (by omega), h0, h1]
        have hih := ih (by omega)
        calc (1 + X ^ (m + 2)) * qInt (m + 2) * poincareD (m + 2) *
              ((1 - X ^ (m + 2)) * (∏ j ∈ Finset.Ico 1 (2 * m + 4), (1 - X ^ j)) *
                ∏ α ∈ posRootsD (m + 2), (1 - X ^ htD α))
            = ((1 + X ^ (m + 2)) * qInt (m + 2) *
                ((1 - X ^ (m + 2)) * ∏ j ∈ Finset.Ico 1 (2 * m + 4), (1 - X ^ j))) *
              (poincareD (m + 2) * ∏ α ∈ posRootsD (m + 2), (1 - X ^ htD α)) := by ring
          _ = (1 - X ^ (m + 2 + 1)) * (∏ j ∈ Finset.Ico 1 (2 * m + 4), (1 - X ^ (j + 1))) *
              ∏ α ∈ posRootsD (m + 2), (1 - X ^ (htD α + 1)) := by rw [htel, hih]

/-! ### Section 6: Symmetric Macdonald-Weyl-denominator identities for `B_n` and `D_n` -/

lemma macB_lhs_eq {K : Type*} [Field K] {n : ℕ} (q : K) (z : Fin n → K) (hz : ∀ i, z i ≠ 0)
    (w : Equiv.Perm (Fin n) × (Fin n → Bool)) :
    (∏ α ∈ posRootsB n, (evalRoot z (signedAct w α) - q * (evalRoot z (signedAct w α))⁻¹)) =
      let y : Fin n → K := fun i => if w.2 i then (z (w.1 i))⁻¹ else z (w.1 i)
      (∏ i : Fin n, (y i - q * (y i)⁻¹)) *
      (∏ ij ∈ pairsLt n, (y ij.1 * (y ij.2)⁻¹ - q * (y ij.2 * (y ij.1)⁻¹))) *
      (∏ ij ∈ pairsLt n, (y ij.1 * y ij.2 - q * (y ij.1 * y ij.2)⁻¹)) := by
  dsimp only
  rw [posRootsB_prod, posRootsD_prod, ← mul_assoc]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun i _ => by rw [evalRoot_signedAct_stdE]
    · refine Finset.prod_congr rfl fun ij _ => by
        rw [signedAct_sub, evalRoot_sub hz, evalRoot_signedAct_stdE, evalRoot_signedAct_stdE]
        have hy1 : (if w.2 ij.1 then (z (w.1 ij.1))⁻¹ else z (w.1 ij.1)) ≠ 0 := by
          cases w.2 ij.1 <;> simp [hz]
        have hy2 : (if w.2 ij.2 then (z (w.1 ij.2))⁻¹ else z (w.1 ij.2)) ≠ 0 := by
          cases w.2 ij.2 <;> simp [hz]
        field_simp [hy1, hy2]
  · refine Finset.prod_congr rfl fun ij _ => by
      rw [signedAct_add, evalRoot_add hz, evalRoot_signedAct_stdE, evalRoot_signedAct_stdE]

lemma macD_lhs_eq {K : Type*} [Field K] {n : ℕ} (q : K) (z : Fin n → K) (hz : ∀ i, z i ≠ 0)
    (w : Equiv.Perm (Fin n) × (Fin n → Bool)) :
    (∏ α ∈ posRootsD n, (evalRoot z (signedAct w α) - q * (evalRoot z (signedAct w α))⁻¹)) =
      let y : Fin n → K := fun i => if w.2 i then (z (w.1 i))⁻¹ else z (w.1 i)
      (∏ ij ∈ pairsLt n, (y ij.1 * (y ij.2)⁻¹ - q * (y ij.2 * (y ij.1)⁻¹))) *
      (∏ ij ∈ pairsLt n, (y ij.1 * y ij.2 - q * (y ij.1 * y ij.2)⁻¹)) := by
  dsimp only
  rw [posRootsD_prod]
  congr 1
  · refine Finset.prod_congr rfl fun ij _ => by
      rw [signedAct_sub, evalRoot_sub hz, evalRoot_signedAct_stdE, evalRoot_signedAct_stdE]
      have hy1 : (if w.2 ij.1 then (z (w.1 ij.1))⁻¹ else z (w.1 ij.1)) ≠ 0 := by
        cases w.2 ij.1 <;> simp [hz]
      have hy2 : (if w.2 ij.2 then (z (w.1 ij.2))⁻¹ else z (w.1 ij.2)) ≠ 0 := by
        cases w.2 ij.2 <;> simp [hz]
      field_simp [hy1, hy2]
  · refine Finset.prod_congr rfl fun ij _ => by
      rw [signedAct_add, evalRoot_add hz, evalRoot_signedAct_stdE, evalRoot_signedAct_stdE]

/-- Action of a signed permutation `σ` on the argument `z` flips `macB` and `macD` by `sign`. -/
noncomputable def signedMul {n : ℕ} (σ w : Equiv.Perm (Fin n) × (Fin n → Bool)) :
    Equiv.Perm (Fin n) × (Fin n → Bool) :=
  (σ.1 * w.1, fun i => Bool.xor (σ.2 (w.1 i)) (w.2 i))

noncomputable def signedMul_equiv {n : ℕ} (σ : Equiv.Perm (Fin n) × (Fin n → Bool)) :
    (Equiv.Perm (Fin n) × (Fin n → Bool)) ≃ (Equiv.Perm (Fin n) × (Fin n → Bool)) where
  toFun := signedMul σ
  invFun := signedMul (σ.1⁻¹, fun k => σ.2 (σ.1⁻¹ k))
  left_inv := fun ⟨p, s⟩ => Prod.ext (by simp [signedMul]) (funext fun i => by
    dsimp [signedMul]; change Bool.xor (σ.2 (σ.1⁻¹ (σ.1 (p i)))) (Bool.xor (σ.2 (p i)) (s i)) = s i
    rw [show σ.1⁻¹ (σ.1 (p i)) = p i from show (σ.1⁻¹ * σ.1) (p i) = p i by rw [inv_mul_cancel]; rfl]; cases σ.2 (p i) <;> cases s i <;> rfl)
  right_inv := fun ⟨p, s⟩ => Prod.ext (by simp [signedMul]) (funext fun i => by
    dsimp [signedMul]; change Bool.xor (σ.2 (σ.1⁻¹ (p i))) (Bool.xor (σ.2 (σ.1⁻¹ (p i))) (s i)) = s i
    cases σ.2 (σ.1⁻¹ (p i)) <;> cases s i <;> rfl)

lemma signedMul_eval_y {K : Type*} [Field K] {n : ℕ} (z : Fin n → K)
    (σ w : Equiv.Perm (Fin n) × (Fin n → Bool)) (i : Fin n) :
    let z' : Fin n → K := fun k => if σ.2 k then (z (σ.1 k))⁻¹ else z (σ.1 k)
    (if w.2 i then (z' (w.1 i))⁻¹ else z' (w.1 i)) =
      (if (signedMul σ w).2 i then (z ((signedMul σ w).1 i))⁻¹ else z ((signedMul σ w).1 i)) := by
  dsimp [signedMul]
  change (if w.2 i then (if σ.2 (w.1 i) then (z (σ.1 (w.1 i)))⁻¹ else z (σ.1 (w.1 i)))⁻¹
          else if σ.2 (w.1 i) then (z (σ.1 (w.1 i)))⁻¹ else z (σ.1 (w.1 i))) =
    if Bool.xor (σ.2 (w.1 i)) (w.2 i) then (z (σ.1 (w.1 i)))⁻¹ else z (σ.1 (w.1 i))
  cases σ.2 (w.1 i) <;> cases w.2 i <;> simp

lemma signB_signedMul {n : ℕ} (σ w : Equiv.Perm (Fin n) × (Fin n → Bool)) :
    signB (signedMul σ w) = signB σ * signB w := by
  dsimp [signB, signedMul]
  rw [map_mul]
  have hpow : (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin n => Bool.xor (σ.2 (w.1 i)) (w.2 i) = true)).card =
      (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin n => σ.2 i = true)).card *
      (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin n => w.2 i = true)).card := by
    have hxor : ∀ a b : Bool, (-1 : ℤ) ^ (if Bool.xor a b then 1 else 0) =
        (-1 : ℤ) ^ (if a then 1 else 0) * (-1 : ℤ) ^ (if b then 1 else 0) := by decide
    have h1 : ∀ f : Fin n → Bool, (-1 : ℤ) ^ (Finset.univ.filter (fun i => f i = true)).card =
        ∏ i : Fin n, (-1 : ℤ) ^ (if f i then 1 else 0) := fun f => by
      rw [Finset.prod_pow_eq_pow_sum]; simp
    rw [h1, h1, h1]
    have hcomp : (∏ i : Fin n, (-1 : ℤ) ^ (if σ.2 (w.1 i) then 1 else 0)) =
        ∏ i : Fin n, (-1 : ℤ) ^ (if σ.2 i then 1 else 0) :=
      Equiv.prod_comp w.1 (fun i => (-1 : ℤ) ^ (if σ.2 i then 1 else 0))
    rw [← hcomp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hxor _ _
  rw [hpow]; push_cast; ring

lemma macB_alt {K : Type*} [Field K] {n : ℕ} (q : K) (z : Fin n → K) (hz : ∀ i, z i ≠ 0)
    (σ : Equiv.Perm (Fin n) × (Fin n → Bool)) :
    let z' : Fin n → K := fun k => if σ.2 k then (z (σ.1 k))⁻¹ else z (σ.1 k)
    (∑ w : Equiv.Perm (Fin n) × (Fin n → Bool),
        (signB w : K) * ∏ α ∈ posRootsB n, (evalRoot z' (signedAct w α) - q * (evalRoot z' (signedAct w α))⁻¹)) =
      (signB σ : K) * ∑ w : Equiv.Perm (Fin n) × (Fin n → Bool),
        (signB w : K) * ∏ α ∈ posRootsB n, (evalRoot z (signedAct w α) - q * (evalRoot z (signedAct w α))⁻¹) := by
  dsimp only
  have hz' : ∀ k, (if σ.2 k then (z (σ.1 k))⁻¹ else z (σ.1 k)) ≠ 0 := fun k => by
    cases σ.2 k <;> simp [hz]
  rw [Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (signedMul_equiv σ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  dsimp only [signedMul_equiv, Equiv.coe_fn_mk]
  have hsq : (signB σ : K) * (signB σ : K) = 1 := by
    dsimp only [signB]
    have h1 : ((Equiv.Perm.sign σ.1 : ℤ) : K) * ((Equiv.Perm.sign σ.1 : ℤ) : K) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ.1) with h | h <;> simp [h]
    have h2 : ((-1 : K) ^ (Finset.univ.filter (fun i : Fin n => σ.2 i = true)).card) *
        ((-1 : K) ^ (Finset.univ.filter (fun i : Fin n => σ.2 i = true)).card) = 1 := by
      rw [← mul_pow]; norm_num
    push_cast
    calc (((Equiv.Perm.sign σ.1 : ℤ) : K) * (-1 : K) ^ _) * (((Equiv.Perm.sign σ.1 : ℤ) : K) * (-1 : K) ^ _)
        = (((Equiv.Perm.sign σ.1 : ℤ) : K) * ((Equiv.Perm.sign σ.1 : ℤ) : K)) * ((-1 : K) ^ _ * (-1 : K) ^ _) := by ring
      _ = 1 := by rw [h1, h2, mul_one]
  have hs : (signB σ : K) * (signB (signedMul σ w) : K) = (signB w : K) := by
    rw [signB_signedMul]; push_cast; rw [← mul_assoc, hsq, one_mul]
  rw [← mul_assoc, hs]
  congr 1
  rw [macB_lhs_eq q _ hz' w, macB_lhs_eq q z hz (signedMul σ w)]
  dsimp only
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact Finset.prod_congr rfl fun i _ => by rw [signedMul_eval_y z σ w i]
  · exact Finset.prod_congr rfl fun ij _ => by rw [signedMul_eval_y z σ w ij.1, signedMul_eval_y z σ w ij.2]
  · exact Finset.prod_congr rfl fun ij _ => by rw [signedMul_eval_y z σ w ij.1, signedMul_eval_y z σ w ij.2]

lemma macD_alt {K : Type*} [Field K] {n : ℕ} (q : K) (z : Fin n → K) (hz : ∀ i, z i ≠ 0)
    (σ : Equiv.Perm (Fin n) × (Fin n → Bool)) (hσ : σ ∈ weylD n) :
    let z' : Fin n → K := fun k => if σ.2 k then (z (σ.1 k))⁻¹ else z (σ.1 k)
    (∑ w ∈ weylD n,
        (signD w : K) * ∏ α ∈ posRootsD n, (evalRoot z' (signedAct w α) - q * (evalRoot z' (signedAct w α))⁻¹)) =
      (signD σ : K) * ∑ w ∈ weylD n,
        (signD w : K) * ∏ α ∈ posRootsD n, (evalRoot z (signedAct w α) - q * (evalRoot z (signedAct w α))⁻¹) := by
  dsimp only
  have hz' : ∀ k, (if σ.2 k then (z (σ.1 k))⁻¹ else z (σ.1 k)) ≠ 0 := fun k => by
    cases σ.2 k <;> simp [hz]
  have hmem_mul : ∀ w, signedMul σ w ∈ weylD n ↔ w ∈ weylD n := fun w => by
    simp only [weylD, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpow := congrArg (·) (signB_signedMul σ w)
    have hparity : ∀ u : Equiv.Perm (Fin n) × (Fin n → Bool),
        Even (Finset.univ.filter (fun i : Fin n => u.2 i = true)).card ↔
          (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin n => u.2 i = true)).card = 1 := fun u => by
      rw [neg_one_pow_eq_one_iff_even (by norm_num)]
    have hmul : (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin n => (signedMul σ w).2 i = true)).card =
        (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin n => σ.2 i = true)).card *
        (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin n => w.2 i = true)).card := by
      have h1 : ∀ f : Fin n → Bool, (-1 : ℤ) ^ (Finset.univ.filter (fun i => f i = true)).card =
          ∏ i : Fin n, (-1 : ℤ) ^ (if f i then 1 else 0) := fun f => by
        rw [Finset.prod_pow_eq_pow_sum]; simp
      rw [h1, h1, h1]
      have hcomp := Equiv.prod_comp w.1 (fun i => (-1 : ℤ) ^ (if σ.2 i then 1 else 0))
      rw [← hcomp, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by cases h1 : σ.2 (w.1 i) <;> cases h2 : w.2 i <;> simp [signedMul, h1, h2]
    have hσ1 : (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin n => σ.2 i = true)).card = 1 :=
      (hparity σ).mp (Finset.mem_filter.mp hσ).2
    rw [hparity, hparity, hmul, hσ1, one_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun w _ => signedMul σ w)
    (fun w hw => (hmem_mul w).mpr hw)
    (fun x _ y _ h => by
      have hlx := (signedMul_equiv σ).left_inv x
      have hly := (signedMul_equiv σ).left_inv y
      rw [← hlx, ← hly]
      exact congrArg (signedMul_equiv σ).invFun h)
    (fun w hw => ⟨(signedMul_equiv σ).symm w,
      (hmem_mul ((signedMul_equiv σ).symm w)).mp (by
        have hr : signedMul σ ((signedMul_equiv σ).symm w) = w := by
          simpa only [signedMul_equiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] using (signedMul_equiv σ).right_inv w
        rwa [hr]),
      by simpa only [signedMul_equiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] using (signedMul_equiv σ).right_inv w⟩)
    (fun w _ => ?_)
  have hsq : (signD σ : K) * (signD σ : K) = 1 := by
    dsimp only [signD]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ.1) with h | h <;> simp [h]
  have hs : (signD σ : K) * (signD (signedMul σ w) : K) = (signD w : K) := by
    have hm : (signD (signedMul σ w) : K) = (signD σ : K) * (signD w : K) := by
      dsimp [signD, signedMul]; rw [map_mul]; push_cast; rfl
    rw [hm, ← mul_assoc, hsq, one_mul]
  rw [← mul_assoc, hs]
  congr 1
  rw [macD_lhs_eq q _ hz' w, macD_lhs_eq q z hz (signedMul σ w)]
  dsimp only
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun ij _ => by rw [signedMul_eval_y z σ w ij.1, signedMul_eval_y z σ w ij.2])
    (Finset.prod_congr rfl fun ij _ => by rw [signedMul_eval_y z σ w ij.1, signedMul_eval_y z σ w ij.2])

/-- Factor of `B_{n+1}` LHS for `(i₀, b₀, p', s')` as a `Polynomial K` in `t = z 0`, cleared by `t^(2n+1)`. -/
noncomputable def macB_ins_poly {K : Type*} [Field K] {n : ℕ} (q : K) (z' : Fin n → K)
    (i₀ : Fin (n + 1)) (b₀ : Bool) (p' : Equiv.Perm (Fin n)) (s' : Fin n → Bool) : Polynomial K :=
  let y' : Fin n → K := fun k => if s' k then (z' (p' k))⁻¹ else z' (p' k)
  let fSelf : Polynomial K :=
    if b₀ then 1 - Polynomial.C q * Polynomial.X ^ 2
    else Polynomial.X ^ 2 - Polynomial.C q
  let fLt : Fin n → Polynomial K := fun k =>
    (Polynomial.C (y' k) - Polynomial.C (q * (y' k)⁻¹) * Polynomial.X ^ 2) *
    (Polynomial.C (y' k) * Polynomial.X ^ 2 - Polynomial.C (q * (y' k)⁻¹))
  let fGt : Fin n → Polynomial K := fun k =>
    if b₀ then
      (Polynomial.C ((y' k)⁻¹) - Polynomial.C (q * y' k) * Polynomial.X ^ 2) *
      (Polynomial.C (y' k) - Polynomial.C (q * (y' k)⁻¹) * Polynomial.X ^ 2)
    else
      (Polynomial.C ((y' k)⁻¹) * Polynomial.X ^ 2 - Polynomial.C (q * y' k)) *
      (Polynomial.C (y' k) * Polynomial.X ^ 2 - Polynomial.C (q * (y' k)⁻¹))
  let fRest : K :=
    (∏ k : Fin n, (y' k - q * (y' k)⁻¹)) *
    (∏ ij ∈ pairsLt n, (y' ij.1 * (y' ij.2)⁻¹ - q * (y' ij.2 * (y' ij.1)⁻¹))) *
    (∏ ij ∈ pairsLt n, (y' ij.1 * y' ij.2 - q * (y' ij.1 * y' ij.2)⁻¹))
  Polynomial.C fRest * fSelf *
    (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀), fLt k) *
    (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k), fGt k)

lemma macB_ins_poly_eval {K : Type*} [Field K] {n : ℕ} (q : K) (z' : Fin n → K) (hz' : ∀ k, z' k ≠ 0)
    (i₀ : Fin (n + 1)) (b₀ : Bool) (p' : Equiv.Perm (Fin n)) (s' : Fin n → Bool)
    {t : K} (ht : t ≠ 0) :
    (macB_ins_poly q z' i₀ b₀ p' s').eval t =
      t ^ (2 * n + 1) * ∏ α ∈ posRootsB (n + 1),
        (evalRoot (Fin.cons t z') (signedAct (insPerm i₀ p', insBool i₀ b₀ s') α) -
          q * (evalRoot (Fin.cons t z') (signedAct (insPerm i₀ p', insBool i₀ b₀ s') α))⁻¹) := by
  have hz : ∀ i : Fin (n + 1), Fin.cons (α := fun _ => K) t z' i ≠ 0 := Fin.cases ht hz'
  rw [macB_lhs_eq q (Fin.cons t z') hz]
  let y : Fin (n + 1) → K := fun i =>
    if insBool i₀ b₀ s' i then (Fin.cons (α := fun _ => K) t z' (insPerm i₀ p' i))⁻¹ else Fin.cons (α := fun _ => K) t z' (insPerm i₀ p' i)
  let y' : Fin n → K := fun k => if s' k then (z' (p' k))⁻¹ else z' (p' k)
  have hy0 : y i₀ = if b₀ then t⁻¹ else t := by simp [y, insBool_self, insPerm_apply_self]
  have hyk : ∀ k : Fin n, y (i₀.succAbove k) = y' k := fun k => by
    simp [y, y', insBool_succAbove, insPerm_apply_succAbove]
  have hy'_ne : ∀ k : Fin n, y' k ≠ 0 := fun k => by dsimp only [y']; cases s' k <;> simp [hz']
  -- Split the three products at `i₀`.
  have hp1 : (∏ i : Fin (n + 1), (y i - q * (y i)⁻¹)) =
      (y i₀ - q * (y i₀)⁻¹) * ∏ k : Fin n, (y' k - q * (y' k)⁻¹) := by
    rw [Fin.prod_univ_succAbove _ i₀]; simp_rw [hyk]
  have hp2 := pairsLt_split_prod i₀ (fun ij => y ij.1 * (y ij.2)⁻¹ - q * (y ij.2 * (y ij.1)⁻¹))
  have hp3 := pairsLt_split_prod i₀ (fun ij => y ij.1 * y ij.2 - q * (y ij.1 * y ij.2)⁻¹)
  simp_rw [hyk] at hp2 hp3
  have hreidx_lt : ∀ f : Fin (n + 1) → K,
      (∏ a ∈ Finset.univ.filter (· < i₀), f a) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀), f (i₀.succAbove k) := fun f =>
    (Finset.prod_bij (fun k _ => i₀.succAbove k)
      (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h => Fin.succAbove_right_injective h)
      (fun a ha => by
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt (Finset.mem_filter.mp ha).2)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩)
      (fun _ _ => rfl)).symm
  have hreidx_gt : ∀ f : Fin (n + 1) → K,
      (∏ b ∈ Finset.univ.filter (i₀ < ·), f b) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k), f (i₀.succAbove k) := fun f =>
    (Finset.prod_bij (fun k _ => i₀.succAbove k)
      (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h => Fin.succAbove_right_injective h)
      (fun b hb => by
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt (Finset.mem_filter.mp hb).2)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩)
      (fun _ _ => rfl)).symm
  dsimp only
  rw [hp1, hp2, hp3, hreidx_lt, hreidx_gt, hreidx_lt, hreidx_gt]
  simp_rw [hyk]
  have hcard_tot : (Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀)).card +
      (Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k)).card = n := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun k => i₀.succAbove k < i₀)
    have hfeq : Finset.univ.filter (fun k : Fin n => ¬ i₀.succAbove k < i₀) =
        Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h) (Fin.succAbove_ne i₀ k).symm, fun h => not_lt_of_gt h⟩
    rw [hfeq, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hpow_split : t ^ (2 * n + 1) = t *
      (∏ _k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀), t ^ 2) *
      (∏ _k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k), t ^ 2) := by
    simp only [Finset.prod_const, ← pow_mul, mul_assoc, ← pow_add, ← pow_succ']
    congr 1; omega
  have hself : t * (y i₀ - q * (y i₀)⁻¹) = (if b₀ then 1 - q * t ^ 2 else t ^ 2 - q) := by
    rw [hy0]; cases b₀ <;> simp <;> field_simp [ht]
  have hlt_eq : ∀ k : Fin n,
      t ^ 2 * ((y' k * (y i₀)⁻¹ - q * (y i₀ * (y' k)⁻¹)) * (y' k * y i₀ - q * (y' k * y i₀)⁻¹)) =
        (y' k - q * (y' k)⁻¹ * t ^ 2) * (y' k * t ^ 2 - q * (y' k)⁻¹) := fun k => by
    rw [hy0]; cases b₀ <;> simp <;> field_simp [ht, hy'_ne k] <;> ring
  have hgt_eq : ∀ k : Fin n,
      t ^ 2 * ((y i₀ * (y' k)⁻¹ - q * (y' k * (y i₀)⁻¹)) * (y i₀ * y' k - q * (y i₀ * y' k)⁻¹)) =
        (if b₀ then ((y' k)⁻¹ - q * y' k * t ^ 2) * (y' k - q * (y' k)⁻¹ * t ^ 2)
         else ((y' k)⁻¹ * t ^ 2 - q * y' k) * (y' k * t ^ 2 - q * (y' k)⁻¹)) := fun k => by
    rw [hy0]; cases b₀ <;> simp <;> field_simp [ht, hy'_ne k] <;> ring
  simp only [macB_ins_poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hs_ev : (if b₀ then 1 - Polynomial.C q * Polynomial.X ^ 2 else Polynomial.X ^ 2 - Polynomial.C q).eval t =
      if b₀ then 1 - q * t ^ 2 else t ^ 2 - q := by cases b₀ <;> simp
  have hl_ev : (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀),
      ((Polynomial.C (y' k) - Polynomial.C (q * (y' k)⁻¹) * Polynomial.X ^ 2).eval t *
        (Polynomial.C (y' k) * Polynomial.X ^ 2 - Polynomial.C (q * (y' k)⁻¹)).eval t)) =
      ∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀),
        ((y' k - q * (y' k)⁻¹ * t ^ 2) * (y' k * t ^ 2 - q * (y' k)⁻¹)) :=
    Finset.prod_congr rfl fun k _ => by simp
  have hg_ev : (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k),
      (if b₀ then
        (Polynomial.C ((y' k)⁻¹) - Polynomial.C (q * y' k) * Polynomial.X ^ 2) *
        (Polynomial.C (y' k) - Polynomial.C (q * (y' k)⁻¹) * Polynomial.X ^ 2)
      else
        (Polynomial.C ((y' k)⁻¹) * Polynomial.X ^ 2 - Polynomial.C (q * y' k)) *
        (Polynomial.C (y' k) * Polynomial.X ^ 2 - Polynomial.C (q * (y' k)⁻¹))).eval t) =
      ∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k),
        (if b₀ then ((y' k)⁻¹ - q * y' k * t ^ 2) * (y' k - q * (y' k)⁻¹ * t ^ 2)
         else ((y' k)⁻¹ * t ^ 2 - q * y' k) * (y' k * t ^ 2 - q * (y' k)⁻¹)) :=
    Finset.prod_congr rfl fun k _ => by cases b₀ <;> simp
  dsimp only [y'] at hl_ev hg_ev
  rw [hs_ev, hl_ev, hg_ev, hpow_split]
  have hml := Finset.prod_mul_distrib (s := Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀))
    (f := fun _ => t ^ 2)
    (g := fun k => (y' k * (y i₀)⁻¹ - q * (y i₀ * (y' k)⁻¹)) * (y' k * y i₀ - q * (y' k * y i₀)⁻¹))
  have hmg := Finset.prod_mul_distrib (s := Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k))
    (f := fun _ => t ^ 2)
    (g := fun k => (y i₀ * (y' k)⁻¹ - q * (y' k * (y i₀)⁻¹)) * (y i₀ * y' k - q * (y i₀ * y' k)⁻¹))
  have hpl : (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀),
        ((y' k - q * (y' k)⁻¹ * t ^ 2) * (y' k * t ^ 2 - q * (y' k)⁻¹))) =
      (∏ _k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀), t ^ 2) *
      (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀), (y' k * (y i₀)⁻¹ - q * (y i₀ * (y' k)⁻¹))) *
      (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀), (y' k * y i₀ - q * (y' k * y i₀)⁻¹)) := by
    rw [mul_assoc, ← Finset.prod_mul_distrib, ← hml]
    exact Finset.prod_congr rfl fun k _ => (hlt_eq k).symm
  have hpg : (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k),
        (if b₀ then ((y' k)⁻¹ - q * y' k * t ^ 2) * (y' k - q * (y' k)⁻¹ * t ^ 2)
         else ((y' k)⁻¹ * t ^ 2 - q * y' k) * (y' k * t ^ 2 - q * (y' k)⁻¹))) =
      (∏ _k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k), t ^ 2) *
      (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k), (y i₀ * (y' k)⁻¹ - q * (y' k * (y i₀)⁻¹))) *
      (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k), (y i₀ * y' k - q * (y i₀ * y' k)⁻¹)) := by
    rw [mul_assoc, ← Finset.prod_mul_distrib, ← hmg]
    exact Finset.prod_congr rfl fun k _ => (hgt_eq k).symm
  rw [hpl, hpg, ← hself]; ring

lemma macB_ins_poly_deg_and_lead {K : Type*} [Field K] {n : ℕ} (q : K) (z' : Fin n → K) (hz' : ∀ k, z' k ≠ 0)
    (i₀ : Fin (n + 1)) (b₀ : Bool) (p' : Equiv.Perm (Fin n)) (s' : Fin n → Bool) :
    (macB_ins_poly q z' i₀ b₀ p' s').natDegree ≤ 4 * n + 2 ∧
    (macB_ins_poly q z' i₀ b₀ p' s').coeff (4 * n + 2) =
      (if b₀ then (-q) ^ (2 * n + 1 - i₀.val) else (-q) ^ i₀.val) *
        ∏ α ∈ posRootsB n, (evalRoot z' (signedAct (p', s') α) - q * (evalRoot z' (signedAct (p', s') α))⁻¹) := by
  let y' : Fin n → K := fun k => if s' k then (z' (p' k))⁻¹ else z' (p' k)
  have hy'_ne : ∀ k : Fin n, y' k ≠ 0 := fun k => by dsimp only [y']; cases s' k <;> simp [hz']
  let sLt := Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀)
  let sGt := Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k)
  have hcardLt : sLt.card = i₀.val := by
    rw [show sLt.card = (Finset.univ.filter (fun a : Fin (n + 1) => a < i₀)).card from
      Finset.card_bij (fun k _ => i₀.succAbove k)
        (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ _ _ h => Fin.succAbove_right_injective h)
        (fun a ha => by
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt (Finset.mem_filter.mp ha).2)
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩),
      card_filter_lt_fin]
  have hcardGt : sGt.card = n - i₀.val := by
    rw [show sGt.card = (Finset.univ.filter (fun b : Fin (n + 1) => i₀ < b)).card from
      Finset.card_bij (fun k _ => i₀.succAbove k)
        (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ _ _ h => Fin.succAbove_right_injective h)
        (fun b hb => by
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt (Finset.mem_filter.mp hb).2)
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩),
      card_filter_gt_fin]
  have hlin_deg : ∀ a b : K, (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b).natDegree ≤ 2 := fun a b =>
    le_trans (Polynomial.natDegree_add_le _ _) (max_le
      (le_trans Polynomial.natDegree_mul_le (by simp [Polynomial.natDegree_X_pow])) (by simp))
  have hlin_deg' : ∀ a b : K, (Polynomial.C a - Polynomial.C b * Polynomial.X ^ 2).natDegree ≤ 2 := fun a b =>
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp)
      (le_trans Polynomial.natDegree_mul_le (by simp [Polynomial.natDegree_X_pow])))
  have hlin_deg'' : ∀ a b : K, (Polynomial.C a * Polynomial.X ^ 2 - Polynomial.C b).natDegree ≤ 2 := fun a b =>
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le
      (le_trans Polynomial.natDegree_mul_le (by simp [Polynomial.natDegree_X_pow])) (by simp))
  have hlin_c1 : ∀ a b : K, (Polynomial.C a - Polynomial.C b * Polynomial.X ^ 2).coeff 2 = -b := fun a b => by
    simp [Polynomial.coeff_X_pow]
  have hlin_c2 : ∀ a b : K, (Polynomial.C a * Polynomial.X ^ 2 - Polynomial.C b).coeff 2 = a := fun a b => by
    simp [Polynomial.coeff_X_pow]
  let fSelf : Polynomial K := if b₀ then 1 - Polynomial.C q * Polynomial.X ^ 2 else Polynomial.X ^ 2 - Polynomial.C q
  let fLt : Fin n → Polynomial K := fun k =>
    (Polynomial.C (y' k) - Polynomial.C (q * (y' k)⁻¹) * Polynomial.X ^ 2) *
    (Polynomial.C (y' k) * Polynomial.X ^ 2 - Polynomial.C (q * (y' k)⁻¹))
  let fGt : Fin n → Polynomial K := fun k =>
    if b₀ then
      (Polynomial.C ((y' k)⁻¹) - Polynomial.C (q * y' k) * Polynomial.X ^ 2) *
      (Polynomial.C (y' k) - Polynomial.C (q * (y' k)⁻¹) * Polynomial.X ^ 2)
    else
      (Polynomial.C ((y' k)⁻¹) * Polynomial.X ^ 2 - Polynomial.C (q * y' k)) *
      (Polynomial.C (y' k) * Polynomial.X ^ 2 - Polynomial.C (q * (y' k)⁻¹))
  have hdSelf : fSelf.natDegree ≤ 2 := by
    dsimp [fSelf]; cases b₀
    · simpa using hlin_deg'' 1 q
    · simpa using hlin_deg' 1 q
  have hcSelf : fSelf.coeff 2 = if b₀ then -q else 1 := by
    dsimp [fSelf]; cases b₀ <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hdLt : ∀ k ∈ sLt, (fLt k).natDegree ≤ 4 := fun k _ =>
    le_trans Polynomial.natDegree_mul_le (add_le_add (hlin_deg' _ _) (hlin_deg'' _ _))
  have hmul_c4 : ∀ (p r : Polynomial K), p.natDegree ≤ 2 → r.natDegree ≤ 2 →
      (p * r).coeff 4 = p.coeff 2 * r.coeff 2 := fun p r hp hr => by
    have := poly_prod_coeff_top (Finset.univ : Finset (Fin 2)) (fun j => if j = 0 then p else r) (fun _ => 2)
      (fun j _ => by fin_cases j <;> assumption)
    simpa [Fin.prod_univ_two, Fin.sum_univ_two] using this
  have hcLt : ∀ k ∈ sLt, (fLt k).coeff 4 = -q := fun k _ => by
    change ((Polynomial.C (y' k) - Polynomial.C (q * (y' k)⁻¹) * Polynomial.X ^ 2) *
      (Polynomial.C (y' k) * Polynomial.X ^ 2 - Polynomial.C (q * (y' k)⁻¹))).coeff 4 = -q
    rw [hmul_c4 _ _ (hlin_deg' _ _) (hlin_deg'' _ _), hlin_c1, hlin_c2]; field_simp [hy'_ne k]
  have hdGt : ∀ k ∈ sGt, (fGt k).natDegree ≤ 4 := fun k _ => by
    dsimp [fGt]; cases b₀
    · exact le_trans Polynomial.natDegree_mul_le (add_le_add (hlin_deg'' _ _) (hlin_deg'' _ _))
    · exact le_trans Polynomial.natDegree_mul_le (add_le_add (hlin_deg' _ _) (hlin_deg' _ _))
  have hcGt : ∀ k ∈ sGt, (fGt k).coeff 4 = if b₀ then q ^ 2 else 1 := fun k _ => by
    dsimp [fGt]
    by_cases hb : b₀ = true
    · rw [if_pos hb, if_pos hb, hmul_c4 _ _ (hlin_deg' _ _) (hlin_deg' _ _), hlin_c1, hlin_c1]; field_simp [hy'_ne k]
    · rw [if_neg hb, if_neg hb, hmul_c4 _ _ (hlin_deg'' _ _) (hlin_deg'' _ _), hlin_c2, hlin_c2]; simp [hy'_ne k]
  have hdeg_pLt := poly_prod_natDegree_le sLt fLt (fun _ => 4) hdLt
  have hdeg_pGt := poly_prod_natDegree_le sGt fGt (fun _ => 4) hdGt
  simp only [Finset.sum_const, smul_eq_mul, hcardLt, hcardGt] at hdeg_pLt hdeg_pGt
  have htot_deg : 2 + i₀.val * 4 + (n - i₀.val) * 4 = 4 * n + 2 := by have := i₀.isLt; omega
  have hmul3 := poly_prod_coeff_top (Finset.univ : Finset (Fin 3))
    (fun j => match j with | 0 => fSelf | 1 => ∏ k ∈ sLt, fLt k | 2 => ∏ k ∈ sGt, fGt k)
    (fun j => match j with | 0 => 2 | 1 => i₀.val * 4 | 2 => (n - i₀.val) * 4)
    (fun j _ => by fin_cases j; exact hdSelf; exact hdeg_pLt; exact hdeg_pGt)
  simp only [Fin.prod_univ_three, Fin.sum_univ_three] at hmul3
  have hc_pLt := poly_prod_coeff_top sLt fLt (fun _ => 4) hdLt
  have hc_pGt := poly_prod_coeff_top sGt fGt (fun _ => 4) hdGt
  simp only [Finset.sum_const, smul_eq_mul, hcardLt, hcardGt] at hc_pLt hc_pGt
  refine ⟨?_, ?_⟩
  · change (Polynomial.C _ * fSelf * (∏ k ∈ sLt, fLt k) * (∏ k ∈ sGt, fGt k)).natDegree ≤ 4 * n + 2
    refine le_trans Polynomial.natDegree_mul_le ?_
    refine le_trans (add_le_add Polynomial.natDegree_mul_le hdeg_pGt) ?_
    have h0 : (Polynomial.C ((∏ k : Fin n, (y' k - q * (y' k)⁻¹)) *
        (∏ ij ∈ pairsLt n, (y' ij.1 * (y' ij.2)⁻¹ - q * (y' ij.2 * (y' ij.1)⁻¹))) *
        (∏ ij ∈ pairsLt n, (y' ij.1 * y' ij.2 - q * (y' ij.1 * y' ij.2)⁻¹))) * fSelf).natDegree ≤ 2 :=
      le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, zero_add]; exact hdSelf)
    refine le_trans (add_le_add (add_le_add h0 hdeg_pLt) le_rfl) ?_
    omega
  · change (Polynomial.C _ * fSelf * (∏ k ∈ sLt, fLt k) * (∏ k ∈ sGt, fGt k)).coeff (4 * n + 2) = _
    rw [show Polynomial.C _ * fSelf * (∏ k ∈ sLt, fLt k) * (∏ k ∈ sGt, fGt k) =
      Polynomial.C _ * (fSelf * (∏ k ∈ sLt, fLt k) * (∏ k ∈ sGt, fGt k)) by ring,
      Polynomial.coeff_C_mul, show 4 * n + 2 = 2 + i₀.val * 4 + (n - i₀.val) * 4 by omega,
      hmul3, hcSelf, hc_pLt, hc_pGt, Finset.prod_congr rfl hcLt, Finset.prod_congr rfl hcGt,
      Finset.prod_const, Finset.prod_const, hcardLt, hcardGt]
    rw [macB_lhs_eq q z' hz' (p', s')]
    cases b₀
    · simp only [Bool.false_eq_true, ↓reduceIte, one_pow, one_mul, mul_one]; ring
    · simp only [↓reduceIte]
      have hpow : (-q) * (-q) ^ i₀.val * (q ^ 2) ^ (n - i₀.val) = (-q) ^ (2 * n + 1 - i₀.val) := by
        rw [show (q ^ 2) ^ (n - i₀.val) = (-q) ^ (2 * (n - i₀.val)) by rw [← neg_sq q, pow_mul],
          ← pow_succ', ← pow_add]
        congr 1; have := i₀.isLt; omega
      rw [← hpow]; ring

lemma macB_neg_coord_prod {K : Type*} [Field K] {n : ℕ}
    (w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool)) (a : Fin (n + 1)) :
    ∏ α ∈ posRootsB (n + 1), (-1 : K) ^ (signedAct w α a) = -1 := by
  let j0 := w.1.symm a
  have h1 : ∏ k : Fin (n + 1), (-1 : K) ^ (signedAct w (stdE k) a) = -1 := by
    rw [Finset.prod_eq_single j0]
    · dsimp only [signedAct, stdE, j0]
      rw [if_pos rfl]
      by_cases hb : w.2 (w.1.symm a) = true <;> simp [hb]
    · intro k _ hne
      dsimp only [signedAct, stdE, j0]
      rw [if_neg (Ne.symm hne)]
      by_cases hb : w.2 (w.1.symm a) = true <;> simp [hb]
    · intro h; exact absurd (Finset.mem_univ j0) h
  have h23 : ∀ sgn : ℤ, (sgn = 1 ∨ sgn = -1) →
      ∏ ij ∈ pairsLt (n + 1), (-1 : K) ^ (signedAct w (fun k => stdE ij.1 k + sgn * stdE ij.2 k) a) =
        (-1 : K) ^ n := fun sgn hsgn => by
    have hterm : ∀ ij ∈ pairsLt (n + 1),
        (-1 : K) ^ (signedAct w (fun k => stdE ij.1 k + sgn * stdE ij.2 k) a) =
          if ij.1 = j0 ∨ ij.2 = j0 then -1 else 1 := fun ij hij => by
      have hne : ij.1 ≠ ij.2 := ne_of_lt (Finset.mem_filter.mp hij).2
      dsimp only [signedAct, stdE, j0]
      by_cases ha1 : ij.1 = w.1.symm a
      · have ha2 : w.1.symm a ≠ ij.2 := ha1 ▸ hne
        rw [if_pos (Or.inl ha1), if_pos ha1.symm, if_neg ha2]
        by_cases hb : w.2 (w.1.symm a) = true <;> simp [hb]
      · by_cases ha2 : ij.2 = w.1.symm a
        · rw [if_pos (Or.inr ha2), if_neg (Ne.symm ha1), if_pos ha2.symm]
          rcases hsgn with rfl | rfl <;> (generalize w.2 (w.1.symm a) = b; cases b <;> simp)
        · conv_rhs => rw [if_neg (fun h => h.elim ha1 ha2)]
          rw [if_neg (Ne.symm ha1), if_neg (Ne.symm ha2)]
          generalize w.2 (w.1.symm a) = b; cases b <;> simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    rw [show (pairsLt (n + 1)).filter (fun ij => ij.1 = j0 ∨ ij.2 = j0) =
      ((Finset.univ.filter (· < j0)).image fun x => (x, j0)) ∪
      ((Finset.univ.filter (j0 < ·)).image fun x => (j0, x)) by
        ext ⟨x, y⟩; simp only [pairsLt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hlt, rfl | rfl⟩; exact Or.inr ⟨y, hlt, rfl⟩; exact Or.inl ⟨x, hlt, rfl⟩
        · rintro (⟨u, hu, heq⟩ | ⟨v, hv, heq⟩); cases heq; exact ⟨hu, Or.inr rfl⟩; cases heq; exact ⟨hv, Or.inl rfl⟩,
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨y, _, heq⟩
        exact lt_irrefl j0 ((Prod.mk.inj heq).1 ▸ (Finset.mem_filter.mp hx).2)),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      card_filter_lt_fin, card_filter_gt_fin]
    have := j0.isLt; omega
  rw [posRootsB_prod, posRootsD_prod, h1]
  have h2 := h23 (-1) (Or.inr rfl)
  have h3 := h23 1 (Or.inl rfl)
  simp only [neg_one_mul, ← sub_eq_add_neg, one_mul] at h2 h3
  rw [h2, h3, ← mul_pow]; norm_num

lemma macdonaldB_identity {K : Type*} [Field K] [CharZero K] (n : ℕ) (q : K) (z : Fin n → K)
    (hz : ∀ i : Fin n, z i ≠ 0) :
    (∑ w : Equiv.Perm (Fin n) × (Fin n → Bool),
        (signB w : K) * ∏ α ∈ posRootsB n, (evalRoot z (signedAct w α) - q * (evalRoot z (signedAct w α))⁻¹)) =
      (∑ w : Equiv.Perm (Fin n) × (Fin n → Bool), q ^ lengthB w) *
        ∏ α ∈ posRootsB n, (evalRoot z α - (evalRoot z α)⁻¹) := by
  classical
  induction n with
  | zero =>
    rw [show (Finset.univ : Finset (Equiv.Perm (Fin 0) × (Fin 0 → Bool))) = {(1, fun _ => false)} by
      ext ⟨p, s⟩; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Prod.ext (Equiv.ext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)]
    simp [posRootsB, pairsLt, signB, lengthB]
  | succ n ih =>
    -- First prove for generic `z` with `z i ^ 2 ≠ 1` and pairwise distinct `{z i ^ 2, (z i ^ 2)⁻¹}`!
    let Good : (Fin (n + 1) → K) → Prop := fun u =>
      (∀ i, u i ≠ 0) ∧ (∀ i, u i ^ 2 ≠ 1) ∧
      (∀ i j, i ≠ j → u i ^ 2 ≠ u j ^ 2 ∧ u i ^ 2 * u j ^ 2 ≠ 1)
    have hvanish_bad : ∀ u : Fin (n + 1) → K, (∀ i, u i ≠ 0) → ¬ Good u →
        (∑ w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool),
          (signB w : K) * ∏ α ∈ posRootsB (n + 1), (evalRoot u (signedAct w α) - q * (evalRoot u (signedAct w α))⁻¹)) = 0 ∧
        (∏ α ∈ posRootsB (n + 1), (evalRoot u α - (evalRoot u α)⁻¹)) = 0 := by
      intro u hu hbad
      dsimp only [Good] at hbad; push Not at hbad
      by_cases h1 : ∃ i, u i ^ 2 = 1
      · obtain ⟨i, hi⟩ := h1
        let σ : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool) := (1, fun k => k = i)
        have hu' : ∀ k, (if σ.2 k then (u (σ.1 k))⁻¹ else u (σ.1 k)) = u k := fun k => by
          dsimp [σ]; by_cases hk : k = i
          · subst hk; simp only [decide_true, ↓reduceIte]; field_simp [hu k]; linear_combination -hi
          · simp [hk]
        have halt := macB_alt q u hu σ
        simp only [hu'] at halt
        have hsig : (signB σ : K) = -1 := by
          dsimp [signB, σ]; simp [Finset.filter_eq']
        rw [hsig] at halt
        have hL0 : (∑ w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool),
            (signB w : K) * ∏ α ∈ posRootsB (n + 1),
              (evalRoot u (signedAct w α) - q * (evalRoot u (signedAct w α))⁻¹)) = 0 :=
          (mul_eq_zero.mp (by linear_combination halt :
            (2 : K) * ∑ w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool),
              (signB w : K) * ∏ α ∈ posRootsB (n + 1),
                (evalRoot u (signedAct w α) - q * (evalRoot u (signedAct w α))⁻¹) = 0)).resolve_left two_ne_zero
        have hD0 : (∏ α ∈ posRootsB (n + 1), (evalRoot u α - (evalRoot u α)⁻¹)) = 0 := by
          rw [posRootsB_prod]
          refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) ?_) _
          rw [evalRoot_stdE]; field_simp [hu i]; linear_combination hi
        exact ⟨hL0, hD0⟩
      · classical
        push Not at h1
        obtain ⟨i, j, hij, hrel⟩ := hbad hu h1
        let sflag : Bool := decide (u i ^ 2 * u j ^ 2 = 1)
        let σ : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool) :=
          (Equiv.swap i j, fun k => sflag && (k = i || k = j))
        have hrel' : (sflag = false ∧ u i ^ 2 = u j ^ 2) ∨ (sflag = true ∧ u i ^ 2 * u j ^ 2 = 1) := by
          by_cases hm : u i ^ 2 * u j ^ 2 = 1
          · exact Or.inr ⟨by simp [sflag, hm], hm⟩
          · exact Or.inl ⟨by simp [sflag, hm], by by_contra hne; exact hm (hrel hne)⟩
        have hsig : (signB σ : K) = -1 := by
          dsimp [signB, σ]
          rw [Equiv.Perm.sign_swap hij]
          rcases hrel' with ⟨hs, _⟩ | ⟨hs, _⟩
          · simp [hs]
          · simp only [hs, Bool.true_and]
            have hset : Finset.univ.filter (fun k : Fin (n + 1) => decide (k = i) || decide (k = j)) = {i, j} := by
              ext k; simp
            rw [show (Finset.univ.filter (fun k : Fin (n + 1) => (decide (k = i) || decide (k = j)) = true)) = {i, j} by
              ext k; simp]
            rw [Finset.card_pair hij]; norm_num
        have hu_eq : u i = u j ∨ u i = -u j ∨ u i * u j = 1 ∨ u i * u j = -1 := by
          rcases hrel' with ⟨_, heq⟩ | ⟨_, heq⟩
          · rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
          · have : (u i * u j) ^ 2 = 1 := by linear_combination heq
            rcases sq_eq_one_iff.mp this with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
        -- Flip sign of `i` and/or `j` to make `σ` fix `u` (note flipping 2 signs leaves sign -1!).
        by_cases heq1 : u i = u j
        · let τ : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool) := (Equiv.swap i j, fun _ => false)
          have huτ : ∀ k, (if τ.2 k then (u (τ.1 k))⁻¹ else u (τ.1 k)) = u k := fun k => by
            dsimp [τ]; by_cases ha : k = i; subst ha; simp [heq1.symm]; by_cases hb : k = j; subst hb; simp [heq1]; simp [Equiv.swap_apply_of_ne_of_ne ha hb]
          have halt := macB_alt q u hu τ
          simp only [huτ, show (signB τ : K) = -1 by dsimp [signB, τ]; simp [Equiv.Perm.sign_swap hij]] at halt
          have hL0 := (mul_eq_zero.mp (by linear_combination halt : (2 : K) * _ = 0)).resolve_left two_ne_zero
          have hD0 : (∏ α ∈ posRootsB (n + 1), (evalRoot u α - (evalRoot u α)⁻¹)) = 0 := by
            rw [posRootsB_prod, posRootsD_prod]
            refine mul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · exact Finset.prod_eq_zero (i := (i, j))
                (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hlt⟩)
                (by rw [evalRoot_sub hu, evalRoot_stdE, evalRoot_stdE, heq1]; simp [hu j])
            · exact Finset.prod_eq_zero (i := (j, i))
                (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ i⟩, hgt⟩)
                (by rw [evalRoot_sub hu, evalRoot_stdE, evalRoot_stdE, heq1]; simp [hu j])
          exact ⟨hL0, hD0⟩
        · by_cases heq2 : u i = -u j
          · -- Even simpler: swap `i, j` and flip `i, j`? Wait, `u_i = -u_j` gives `sign = -1` under `swap` alone because `f(-u) = -f(u)`!
            -- Notice flipping `i` replaces `u i ↦ u i⁻¹`, not `-u i`! Instead note `evalRoot` only flips sign under `u i ↦ -u i`:
            -- `macB` term for `u i ↦ -u i` flips EVERY factor containing `u i` (there are `1 + 2n` of them, ODD!)!
            -- Wait: let's just write the 3-line parity lemma `macB_neg_coord`!
            have hneg_coord : ∀ (v : Fin (n + 1) → K), (∀ k, v k ≠ 0) → ∀ a : Fin (n + 1),
                (∑ w, (signB w : K) * ∏ α ∈ posRootsB (n + 1),
                  (evalRoot (Function.update v a (-v a)) (signedAct w α) -
                    q * (evalRoot (Function.update v a (-v a)) (signedAct w α))⁻¹)) =
                -(∑ w, (signB w : K) * ∏ α ∈ posRootsB (n + 1),
                  (evalRoot v (signedAct w α) - q * (evalRoot v (signedAct w α))⁻¹)) := fun v hv a => by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [← mul_neg]
              congr 1
              have hfac : ∀ α ∈ posRootsB (n + 1),
                  evalRoot (Function.update v a (-v a)) (signedAct w α) =
                    ((-1 : K) ^ (signedAct w α a)) * evalRoot v (signedAct w α) := fun α _ => by
                dsimp [evalRoot]
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
                  ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
                  Function.update_self, show -v a = (-1 : K) * v a by ring, mul_zpow, mul_assoc]
                congr 1; congr 1
                exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
              have hsign_fac : ∀ α ∈ posRootsB (n + 1),
                  (evalRoot (Function.update v a (-v a)) (signedAct w α) -
                    q * (evalRoot (Function.update v a (-v a)) (signedAct w α))⁻¹) =
                  ((-1 : K) ^ (signedAct w α a)) * (evalRoot v (signedAct w α) - q * (evalRoot v (signedAct w α))⁻¹) := fun α hα => by
                rw [hfac α hα, mul_inv, show ((-1 : K) ^ (signedAct w α a))⁻¹ = (-1 : K) ^ (signedAct w α a) by
                  rw [← zpow_neg]
                  rcases Int.even_or_odd (signedAct w α a) with he | ho
                  · rw [he.neg_one_zpow, he.neg.neg_one_zpow]
                  · rw [ho.neg_one_zpow, ho.neg.neg_one_zpow]]
                ring
              rw [Finset.prod_congr rfl hsign_fac, Finset.prod_mul_distrib]
              suffices hprod_m : ∏ α ∈ posRootsB (n + 1), (-1 : K) ^ (signedAct w α a) = -1 by
                rw [hprod_m, neg_one_mul]
              exact macB_neg_coord_prod w a
            have hv := hneg_coord (Function.update u i (u j)) (fun k => by
              by_cases hk : k = i
              · subst hk; simp [hu j]
              · simp [hk, hu k]) i
            have heq_upd : Function.update (Function.update u i (u j)) i (-Function.update u i (u j) i) = u := by
              funext k; by_cases hk : k = i
              · subst hk; simp [heq2]
              · simp [hk]
            rw [heq_upd] at hv
            let τ : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool) := (Equiv.swap i j, fun _ => false)
            have huτ : ∀ k, (if τ.2 k then (Function.update u i (u j) (τ.1 k))⁻¹ else Function.update u i (u j) (τ.1 k)) =
                Function.update u i (u j) k := fun k => by
              dsimp [τ]; by_cases ha : k = i
              · subst ha; simp [hij.symm]
              · by_cases hb : k = j
                · subst hb; simp [ha]
                · simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]
            have halt := macB_alt q (Function.update u i (u j)) (fun k => by
              by_cases hk : k = i
              · subst hk; simp [hu j]
              · simp [hk, hu k]) τ
            simp only [huτ, show (signB τ : K) = -1 by dsimp [signB, τ]; simp [Equiv.Perm.sign_swap hij]] at halt
            have hL1 := (mul_eq_zero.mp (by linear_combination halt : (2 : K) * _ = 0)).resolve_left two_ne_zero
            rw [hL1, neg_zero] at hv
            have hD0 : (∏ α ∈ posRootsB (n + 1), (evalRoot u α - (evalRoot u α)⁻¹)) = 0 := by
              rw [posRootsB_prod, posRootsD_prod]
              refine mul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
              rcases lt_or_gt_of_ne hij with hlt | hgt
              · exact Finset.prod_eq_zero (i := (i, j))
                  (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hlt⟩)
                  (by rw [evalRoot_sub hu, evalRoot_stdE, evalRoot_stdE, heq2]; field_simp [hu j]; norm_num)
              · exact Finset.prod_eq_zero (i := (j, i))
                  (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ i⟩, hgt⟩)
                  (by rw [evalRoot_sub hu, evalRoot_stdE, evalRoot_stdE, heq2]; field_simp [hu j]; norm_num)
            exact ⟨hv, hD0⟩
          · -- `u i * u j = ±1`: use `swap i j` + flip BOTH `i` and `j`!
            have hneg_coord_eq : ∀ (v : Fin (n + 1) → K), (∀ k, v k ≠ 0) → ∀ a : Fin (n + 1),
                (∑ w, (signB w : K) * ∏ α ∈ posRootsB (n + 1),
                  (evalRoot (Function.update v a (-v a)) (signedAct w α) -
                    q * (evalRoot (Function.update v a (-v a)) (signedAct w α))⁻¹)) =
                -(∑ w, (signB w : K) * ∏ α ∈ posRootsB (n + 1),
                  (evalRoot v (signedAct w α) - q * (evalRoot v (signedAct w α))⁻¹)) := by
              intro v hv a; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun w _ => ?_
              rw [← mul_neg]; congr 1
              have hsign_fac : ∀ α ∈ posRootsB (n + 1),
                  (evalRoot (Function.update v a (-v a)) (signedAct w α) -
                    q * (evalRoot (Function.update v a (-v a)) (signedAct w α))⁻¹) =
                  ((-1 : K) ^ (signedAct w α a)) * (evalRoot v (signedAct w α) - q * (evalRoot v (signedAct w α))⁻¹) := fun α _ => by
                have hf : evalRoot (Function.update v a (-v a)) (signedAct w α) =
                    ((-1 : K) ^ (signedAct w α a)) * evalRoot v (signedAct w α) := by
                  dsimp [evalRoot]
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
                    Function.update_self, show -v a = (-1 : K) * v a by ring, mul_zpow, mul_assoc]
                  congr 1; congr 1
                  exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
                rw [hf, mul_inv, show ((-1 : K) ^ (signedAct w α a))⁻¹ = (-1 : K) ^ (signedAct w α a) by
                  rw [← zpow_neg]; rcases Int.even_or_odd (signedAct w α a) with he | ho
                  · rw [he.neg_one_zpow, he.neg.neg_one_zpow]
                  · rw [ho.neg_one_zpow, ho.neg.neg_one_zpow]]; ring
              rw [Finset.prod_congr rfl hsign_fac, Finset.prod_mul_distrib]
              suffices hprod_m : ∏ α ∈ posRootsB (n + 1), (-1 : K) ^ (signedAct w α a) = -1 by rw [hprod_m, neg_one_mul]
              exact macB_neg_coord_prod w a
            have hmul_pm : u i * u j = 1 ∨ u i * u j = -1 := by
              rcases hu_eq with h | h | h | h
              · exact absurd h heq1
              · exact absurd h heq2
              · exact Or.inl h
              · exact Or.inr h
            let τ : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool) := (Equiv.swap i j, fun k => k = i || k = j)
            have hsigτ : (signB τ : K) = -1 := by
              dsimp [signB, τ]; rw [Equiv.Perm.sign_swap hij]
              have hset : Finset.univ.filter (fun k : Fin (n + 1) => decide (k = i) || decide (k = j)) = {i, j} := by
                ext k; simp
              rw [hset, Finset.card_pair hij]; norm_num
            have hD0 : (∏ α ∈ posRootsB (n + 1), (evalRoot u α - (evalRoot u α)⁻¹)) = 0 := by
              rw [posRootsB_prod, posRootsD_prod]
              refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
              rcases lt_or_gt_of_ne hij with hlt | hgt
              · exact Finset.prod_eq_zero (i := (i, j))
                  (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hlt⟩)
                  (by rw [evalRoot_add hu, evalRoot_stdE, evalRoot_stdE]
                      rcases hmul_pm with h | h <;> rw [h] <;> norm_num)
              · exact Finset.prod_eq_zero (i := (j, i))
                  (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ i⟩, hgt⟩)
                  (by rw [evalRoot_add hu, evalRoot_stdE, evalRoot_stdE, mul_comm]
                      rcases hmul_pm with h | h <;> rw [h] <;> norm_num)
            rcases hmul_pm with hp | hm
            · have huτ : ∀ k, (if τ.2 k then (u (τ.1 k))⁻¹ else u (τ.1 k)) = u k := fun k => by
                dsimp [τ]; by_cases ha : k = i
                · subst ha; simp; field_simp [hu k, hu j]; linear_combination hp.symm
                · by_cases hb : k = j
                  · subst hb; simp; field_simp [hu k, hu i]; linear_combination hp.symm
                  · simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]
              have halt := macB_alt q u hu τ
              simp only [huτ, hsigτ] at halt
              exact ⟨(mul_eq_zero.mp (by linear_combination halt : (2 : K) * _ = 0)).resolve_left two_ne_zero, hD0⟩
            · let u' := Function.update u i (-u i)
              have hu'_nz : ∀ k, u' k ≠ 0 := fun k => by
                by_cases hk : k = i
                · subst hk; simp [u', hu k]
                · simp [u', hk, hu k]
              have huτ : ∀ k, (if τ.2 k then (u' (τ.1 k))⁻¹ else u' (τ.1 k)) = u' k := fun k => by
                dsimp [τ]; by_cases ha : k = i
                · subst ha; simp only [Bool.true_or, decide_true, ↓reduceIte, Equiv.swap_apply_left, Function.update_of_ne hij.symm, Function.update_self, u']
                  exact inv_eq_of_mul_eq_one_right (by linear_combination -hm)
                · by_cases hb : k = j
                  · subst hb; simp only [Bool.or_true, decide_true, ↓reduceIte, Equiv.swap_apply_right, Function.update_self, Function.update_of_ne hij.symm, u']
                    exact inv_eq_of_mul_eq_one_right (by linear_combination -hm)
                  · simp [u', ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]
              have halt := macB_alt q u' hu'_nz τ
              simp only [huτ, hsigτ] at halt
              have hL1 := (mul_eq_zero.mp (by linear_combination halt : (2 : K) * _ = 0)).resolve_left two_ne_zero
              have hneg := hneg_coord_eq u hu i
              change _ = _ at hneg
              rw [show Function.update u i (-u i) = u' from rfl] at hneg
              rw [hL1] at hneg
              exact ⟨by linear_combination hneg, hD0⟩
    -- Stronger generic set adding `u i ^ 2 ≠ -1` so all `4n + 2` roots are distinct even over `ℂ`.
    let GoodS : (m : ℕ) → (Fin m → K) → Prop := fun m u =>
      (∀ i : Fin m, u i ≠ 0) ∧ (∀ i : Fin m, u i ^ 2 ≠ 1) ∧ (∀ i : Fin m, u i ^ 2 ≠ -1) ∧
      (∀ i j : Fin m, i ≠ j → u i ^ 2 ≠ u j ^ 2 ∧ u i ^ 2 * u j ^ 2 ≠ 1)
    have hdenomB_perm : ∀ (σ : Equiv.Perm (Fin (n + 1))) (u : Fin (n + 1) → K), (∀ i, u i ≠ 0) →
        (∏ α ∈ posRootsB (n + 1), (evalRoot (u ∘ σ) α - (evalRoot (u ∘ σ) α)⁻¹)) =
          ((Equiv.Perm.sign σ : ℤ) : K) * ∏ α ∈ posRootsB (n + 1), (evalRoot u α - (evalRoot u α)⁻¹) := by
      intro σ u hu
      have hfac : ∀ v : Fin (n + 1) → K, (∀ i, v i ≠ 0) →
          (∏ α ∈ posRootsB (n + 1), (evalRoot v α - (evalRoot v α)⁻¹)) =
            (∏ i : Fin (n + 1), (v i - (v i)⁻¹)) *
            (∏ ij ∈ pairsLt (n + 1), (v ij.1 * (v ij.2)⁻¹ - v ij.2 * (v ij.1)⁻¹)) *
            (∏ ij ∈ pairsLt (n + 1), (v ij.1 * v ij.2 - (v ij.1 * v ij.2)⁻¹)) := fun v hv => by
        have h := macB_lhs_eq (1 : K) v hv (1, fun _ => false)
        have hact : ∀ α : Fin (n + 1) → ℤ, signedAct (1, fun _ => false) α = α := fun α => by
          funext k; simp [signedAct]; rfl
        simpa [hact] using h
      have hinv1 : (∏ i : Fin (n + 1), (u (σ i) - (u (σ i))⁻¹)) = ∏ i : Fin (n + 1), (u i - (u i)⁻¹) :=
        Equiv.prod_comp σ (fun i => u i - (u i)⁻¹)
      have hinv3 : (∏ ij ∈ pairsLt (n + 1), (u (σ ij.1) * u (σ ij.2) - (u (σ ij.1) * u (σ ij.2))⁻¹)) =
          ∏ ij ∈ pairsLt (n + 1), (u ij.1 * u ij.2 - (u ij.1 * u ij.2)⁻¹) := by
        let g : Fin (n + 1) × Fin (n + 1) → K := fun ij =>
          if ij.1 < ij.2 then u ij.1 * u ij.2 - (u ij.1 * u ij.2)⁻¹ else u ij.2 * u ij.1 - (u ij.2 * u ij.1)⁻¹
        refine Finset.prod_bij (fun ij _ => if σ ij.1 < σ ij.2 then (σ ij.1, σ ij.2) else (σ ij.2, σ ij.1))
          (fun ij hij => by
            have hne : σ ij.1 ≠ σ ij.2 := fun h => ne_of_lt (Finset.mem_filter.mp hij).2 (σ.injective h)
            split_ifs with h
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, lt_of_le_of_ne (not_lt.mp h) hne.symm⟩)
          (fun a ha b hb heq => by
            have ha' : a.1 < a.2 := (Finset.mem_filter.mp ha).2
            have hb' : b.1 < b.2 := (Finset.mem_filter.mp hb).2
            split_ifs at heq with h1 h2
            · exact Prod.ext (σ.injective (Prod.mk.inj heq).1) (σ.injective (Prod.mk.inj heq).2)
            · have e1 := σ.injective (Prod.mk.inj heq).1
              have e2 := σ.injective (Prod.mk.inj heq).2
              omega
            · have e1 := σ.injective (Prod.mk.inj heq).1
              have e2 := σ.injective (Prod.mk.inj heq).2
              omega
            · exact Prod.ext (σ.injective (Prod.mk.inj heq).2) (σ.injective (Prod.mk.inj heq).1))
          (fun y hy => by
            have hy' : y.1 < y.2 := (Finset.mem_filter.mp hy).2
            by_cases hlt : σ.symm y.1 < σ.symm y.2
            · exact ⟨(σ.symm y.1, σ.symm y.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩,
                by simp [hy']⟩
            · have hne : σ.symm y.1 ≠ σ.symm y.2 := fun h => ne_of_lt hy' (σ.symm.injective h)
              exact ⟨(σ.symm y.2, σ.symm y.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩,
                by simp [not_lt_of_gt hy']⟩)
          (fun ij _ => by split_ifs <;> ring)
      have hmid_neg : ∀ v : Fin (n + 1) → K, (∀ i, v i ≠ 0) →
          (∏ ij ∈ pairsLt (n + 1), (v ij.1 * (v ij.2)⁻¹ - v ij.2 * (v ij.1)⁻¹)) =
            (-1 : K) ^ (pairsLt (n + 1)).card *
              ((∏ i : Fin (n + 1), (v i)⁻¹) ^ n * (Matrix.vandermonde (fun i => v i ^ 2)).det) := fun v hv => by
        rw [Matrix.det_vandermonde]
        have hcard_lt : ∀ i : Fin (n + 1),
            (Finset.univ.filter (fun j : Fin (n + 1) => i < j)).card + (Finset.univ.filter (fun j : Fin (n + 1) => j < i)).card = n := fun i => by
          rw [card_filter_gt_fin, card_filter_lt_fin]; have := i.isLt; omega
        have hpow : (∏ i : Fin (n + 1), (v i)⁻¹) ^ n = ∏ ij ∈ pairsLt (n + 1), (v ij.1 * v ij.2)⁻¹ := by
          rw [show (∏ ij ∈ pairsLt (n + 1), (v ij.1 * v ij.2)⁻¹) =
              (∏ ij ∈ pairsLt (n + 1), (v ij.1)⁻¹) * (∏ ij ∈ pairsLt (n + 1), (v ij.2)⁻¹) by
            rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => mul_inv _ _]
          have hA : (∏ ij ∈ pairsLt (n + 1), (v ij.1)⁻¹) =
              ∏ i : Fin (n + 1), (v i)⁻¹ ^ (Finset.univ.filter (fun j : Fin (n + 1) => i < j)).card := by
            rw [show pairsLt (n + 1) = (Finset.univ : Finset (Fin (n + 1))).biUnion (fun i => (Finset.univ.filter (i < ·)).image fun j => (i, j)) by ext ⟨i, j⟩; simp [pairsLt]]
            rw [Finset.prod_biUnion (fun i1 _ i2 _ hne => Finset.disjoint_left.mpr fun x h1 h2 => by
              rcases Finset.mem_image.mp h1 with ⟨j1, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨j2, _, heq⟩; exact hne (Prod.mk.inj heq).1.symm)]
            exact Finset.prod_congr rfl fun i _ => by rw [Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]; dsimp only; exact Finset.prod_const _
          have hB : (∏ ij ∈ pairsLt (n + 1), (v ij.2)⁻¹) =
              ∏ i : Fin (n + 1), (v i)⁻¹ ^ (Finset.univ.filter (fun j : Fin (n + 1) => j < i)).card := by
            rw [show pairsLt (n + 1) = (Finset.univ : Finset (Fin (n + 1))).biUnion (fun j => (Finset.univ.filter (· < j)).image fun i => (i, j)) by ext ⟨i, j⟩; simp [pairsLt]]
            rw [Finset.prod_biUnion (fun j1 _ j2 _ hne => Finset.disjoint_left.mpr fun x h1 h2 => by
              rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨i2, _, heq⟩; exact hne (Prod.mk.inj heq).2.symm)]
            exact Finset.prod_congr rfl fun j _ => by rw [Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]; dsimp only; exact Finset.prod_const _
          rw [hA, hB, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
          exact Finset.prod_congr rfl fun i _ => by rw [← pow_add, hcard_lt i]
        have hvd : (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (v j ^ 2 - v i ^ 2)) =
            ∏ ij ∈ pairsLt (n + 1), (v ij.2 ^ 2 - v ij.1 ^ 2) := by
          rw [show pairsLt (n + 1) = (Finset.univ : Finset (Fin (n + 1))).biUnion (fun i => (Finset.Ioi i).image fun j => (i, j)) by ext ⟨i, j⟩; simp [pairsLt]]
          rw [Finset.prod_biUnion (fun i1 _ i2 _ hne => Finset.disjoint_left.mpr fun x h1 h2 => by
            rcases Finset.mem_image.mp h1 with ⟨j1, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨j2, _, heq⟩; exact hne (Prod.mk.inj heq).1.symm)]
          exact Finset.prod_congr rfl fun i _ => (Finset.prod_image (f := fun x : Fin _ × Fin _ => v x.2 ^ 2 - v x.1 ^ 2) (fun _ _ _ _ h => (Prod.mk.inj h).2)).symm
        rw [hpow, hvd, ← Finset.prod_mul_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun ij _ => by field_simp [hv ij.1, hv ij.2]; ring
      rw [hfac (u ∘ σ) (fun i => hu (σ i)), hfac u hu]; dsimp only [Function.comp_apply]; rw [hinv1, hinv3]
      have hp_inv : (∏ i : Fin (n + 1), (u (σ i))⁻¹) = ∏ i : Fin (n + 1), (u i)⁻¹ :=
        Equiv.prod_comp σ (fun i => (u i)⁻¹)
      have hdet_perm : (Matrix.vandermonde (fun i => (u (σ i)) ^ 2)).det =
          ((Equiv.Perm.sign σ : ℤ) : K) * (Matrix.vandermonde (fun i => u i ^ 2)).det := by
        rw [show Matrix.vandermonde (fun i => (u (σ i)) ^ 2) = (Matrix.vandermonde (fun i => u i ^ 2)).submatrix σ id by ext i j; rfl, Matrix.det_permute]
      have h2 : (∏ ij ∈ pairsLt (n + 1), (u (σ ij.1) * (u (σ ij.2))⁻¹ - u (σ ij.2) * (u (σ ij.1))⁻¹)) =
          ((Equiv.Perm.sign σ : ℤ) : K) * ∏ ij ∈ pairsLt (n + 1), (u ij.1 * (u ij.2)⁻¹ - u ij.2 * (u ij.1)⁻¹) := by
        have hm1 := hmid_neg (u ∘ σ) (fun i => hu (σ i)); dsimp only [Function.comp_apply] at hm1
        rw [hm1, hmid_neg u hu, hp_inv, hdet_perm]; ring
      rw [h2]; ring
    have hgoodS : ∀ z' : Fin n → K, GoodS n z' → ∀ t : K, t ≠ 0 →
        (∑ w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool),
            (signB w : K) * ∏ α ∈ posRootsB (n + 1),
              (evalRoot (Fin.cons t z') (signedAct w α) - q * (evalRoot (Fin.cons t z') (signedAct w α))⁻¹)) =
          (∑ w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool), q ^ lengthB w) *
            ∏ α ∈ posRootsB (n + 1), (evalRoot (Fin.cons t z') α - (evalRoot (Fin.cons t z') α)⁻¹) := by
      intro z' hz'G t0 ht0
      have hz' : ∀ k, z' k ≠ 0 := hz'G.1
      let lhsP : Polynomial K :=
        ∑ w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool),
          let inv := (insSignedEquiv n).symm w
          Polynomial.C (signB w : K) * macB_ins_poly q z' inv.1 inv.2.1 inv.2.2.1 inv.2.2.2
      let rhsP : Polynomial K :=
        Polynomial.C (∑ w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool), q ^ lengthB w) *
          macB_ins_poly 1 z' 0 false 1 (fun _ => false)
      have hev_l : ∀ t : K, t ≠ 0 → lhsP.eval t = t ^ (2 * n + 1) *
          ∑ w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool),
            (signB w : K) * ∏ α ∈ posRootsB (n + 1),
              (evalRoot (Fin.cons t z') (signedAct w α) - q * (evalRoot (Fin.cons t z') (signedAct w α))⁻¹) := by
        intro t ht
        simp only [lhsP, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [macB_ins_poly_eval q z' hz' _ _ _ _ ht]
        have hr := (insSignedEquiv n).right_inv w
        change (insPerm ((insSignedEquiv n).symm w).1 ((insSignedEquiv n).symm w).2.2.1,
          insBool ((insSignedEquiv n).symm w).1 ((insSignedEquiv n).symm w).2.1 ((insSignedEquiv n).symm w).2.2.2) = w at hr
        rw [hr]; ring
      have hev_r : ∀ t : K, t ≠ 0 → rhsP.eval t = t ^ (2 * n + 1) *
          ((∑ w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool), q ^ lengthB w) *
            ∏ α ∈ posRootsB (n + 1), (evalRoot (Fin.cons t z') α - (evalRoot (Fin.cons t z') α)⁻¹)) := by
        intro t ht
        simp only [rhsP, Polynomial.eval_mul, Polynomial.eval_C]
        rw [macB_ins_poly_eval 1 z' hz' 0 false 1 (fun _ => false) ht]
        have hid : (insPerm (0 : Fin (n + 1)) 1, insBool 0 false (fun _ : Fin n => false)) = (1, fun _ => false) := by
          refine Prod.ext (Equiv.ext fun i => Fin.cases (by simp [insPerm_apply_self]) (fun k => by
            simpa [Fin.succAbove_zero] using insPerm_apply_succAbove (0 : Fin (n + 1)) 1 k) i)
            (funext fun i => Fin.cases (by simp [insBool_self]) (fun k => by
              simpa [Fin.succAbove_zero] using insBool_succAbove (0 : Fin (n + 1)) false (fun _ => false) k) i)
        have hact_id : ∀ α : Fin (n + 1) → ℤ, signedAct (1, fun _ => false) α = α := fun α => by
          funext k; simp [signedAct]; rfl
        rw [hid]; simp_rw [hact_id, one_mul]; ring
      have hdeg_l : lhsP.natDegree ≤ 4 * n + 2 :=
        poly_sum_natDegree_le _ _ _ fun w _ =>
          le_trans Polynomial.natDegree_mul_le (by
            rw [Polynomial.natDegree_C, zero_add]
            exact (macB_ins_poly_deg_and_lead q z' hz' _ _ _ _).1)
      have hdeg_r : rhsP.natDegree ≤ 4 * n + 2 :=
        le_trans Polynomial.natDegree_mul_le (by
          rw [Polynomial.natDegree_C, zero_add]
          exact (macB_ins_poly_deg_and_lead 1 z' hz' 0 false 1 (fun _ => false)).1)
      have hlead_l : lhsP.coeff (4 * n + 2) =
          (∑ k ∈ Finset.range (2 * n + 2), q ^ k) *
            ∑ w' : Equiv.Perm (Fin n) × (Fin n → Bool),
              (signB w' : K) * ∏ α ∈ posRootsB n, (evalRoot z' (signedAct w' α) - q * (evalRoot z' (signedAct w' α))⁻¹) := by
        simp only [lhsP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
        rw [← Equiv.sum_comp (insSignedEquiv n)]
        simp_rw [Equiv.symm_apply_apply]
        simp only [Fintype.sum_prod_type, insSignedEquiv, Equiv.coe_fn_mk]
        have hterm : ∀ (i₀ : Fin (n + 1)) (b₀ : Bool) (p' : Equiv.Perm (Fin n)) (s' : Fin n → Bool),
            (signB (insPerm i₀ p', insBool i₀ b₀ s') : K) * (macB_ins_poly q z' i₀ b₀ p' s').coeff (4 * n + 2) =
            q ^ (if b₀ then 2 * n + 1 - i₀.val else i₀.val) *
              ((signB (p', s') : K) * ∏ α ∈ posRootsB n, (evalRoot z' (signedAct (p', s') α) - q * (evalRoot z' (signedAct (p', s') α))⁻¹)) := by
          intro i₀ b₀ p' s'
          rw [(macB_ins_poly_deg_and_lead q z' hz' i₀ b₀ p' s').2, signB_ins]
          push_cast
          cases b₀
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            have hneg : ((-1 : K) ^ i₀.val) * (-q) ^ i₀.val = q ^ i₀.val := by rw [← mul_pow]; simp
            calc ((-1 : K) ^ i₀.val * (signB (p', s') : K)) * ((-q) ^ i₀.val * ∏ α ∈ posRootsB n, (evalRoot z' (signedAct (p', s') α) - q * (evalRoot z' (signedAct (p', s') α))⁻¹))
                = (((-1 : K) ^ i₀.val) * (-q) ^ i₀.val) * ((signB (p', s') : K) * ∏ α ∈ posRootsB n, (evalRoot z' (signedAct (p', s') α) - q * (evalRoot z' (signedAct (p', s') α))⁻¹)) := by ring
              _ = _ := by rw [hneg]
          · simp only [↓reduceIte]
            have hneg : ((-1 : K) ^ (i₀.val + 1)) * (-q) ^ (2 * n + 1 - i₀.val) = q ^ (2 * n + 1 - i₀.val) := by
              rw [show (-q) ^ (2 * n + 1 - i₀.val) = (-1 : K) ^ (2 * n + 1 - i₀.val) * q ^ (2 * n + 1 - i₀.val) by rw [← mul_pow]; simp,
                ← mul_assoc, ← pow_add, show i₀.val + 1 + (2 * n + 1 - i₀.val) = 2 * (n + 1) by have := i₀.isLt; omega,
                pow_mul]; norm_num
            calc ((-1 : K) ^ (i₀.val + 1) * (signB (p', s') : K)) * ((-q) ^ (2 * n + 1 - i₀.val) * ∏ α ∈ posRootsB n, (evalRoot z' (signedAct (p', s') α) - q * (evalRoot z' (signedAct (p', s') α))⁻¹))
                = (((-1 : K) ^ (i₀.val + 1)) * (-q) ^ (2 * n + 1 - i₀.val)) * ((signB (p', s') : K) * ∏ α ∈ posRootsB n, (evalRoot z' (signedAct (p', s') α) - q * (evalRoot z' (signedAct (p', s') α))⁻¹)) := by ring
              _ = _ := by rw [hneg]
        simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.sum_add_distrib]
          have hA := Fin.sum_univ_eq_sum_range (fun k => q ^ k) (n + 1)
          have hB : ∑ i₀ : Fin (n + 1), q ^ (2 * n + 1 - i₀.val) = ∑ k ∈ Finset.range (n + 1), q ^ (n + 1 + k) := by
            rw [Fin.sum_univ_eq_sum_range (fun k => q ^ (2 * n + 1 - k)) (n + 1)]
            exact Finset.sum_bij (fun k _ => n - k)
              (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
              (fun k1 hk1 k2 hk2 h => by have := Finset.mem_range.mp hk1; have := Finset.mem_range.mp hk2; omega)
              (fun j hj => ⟨n - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by have := Finset.mem_range.mp hj; omega⟩)
              (fun k hk => by congr 1; have := Finset.mem_range.mp hk; omega)
          rw [add_comm, hA, hB, show 2 * n + 2 = (n + 1) + (n + 1) by omega, Finset.sum_range_add (fun k => q ^ k) (n + 1) (n + 1)]
      have hlead_r : rhsP.coeff (4 * n + 2) =
          (∑ w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool), q ^ lengthB w) *
            ∏ α ∈ posRootsB n, (evalRoot z' α - (evalRoot z' α)⁻¹) := by
        dsimp only [rhsP]; rw [Polynomial.coeff_C_mul, (macB_ins_poly_deg_and_lead 1 z' hz' 0 false 1 (fun _ => false)).2]
        have hact_id : ∀ α : Fin n → ℤ, signedAct (1, fun _ => false) α = α := fun α => by funext k; simp [signedAct]; rfl
        simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_zero, pow_zero, one_mul, hact_id]
      have hP_step : (∑ w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool), q ^ lengthB w) =
          (∑ k ∈ Finset.range (2 * n + 2), q ^ k) * ∑ w' : Equiv.Perm (Fin n) × (Fin n → Bool), q ^ lengthB w' := by
        have hp := congrArg (Polynomial.eval₂ (Int.castRingHom K) q) (poincareB_succ n)
        simpa [poincareB, qInt, Polynomial.eval₂_mul, Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow] using hp
      have hlead : (lhsP - rhsP).coeff (4 * n + 2) = 0 := by
        rw [Polynomial.coeff_sub, hlead_l, hlead_r, ih z' hz', hP_step]; ring
      let S : Finset K := {1, -1} ∪ (Finset.univ.image z') ∪ (Finset.univ.image (fun k => -z' k)) ∪
        (Finset.univ.image (fun k => (z' k)⁻¹)) ∪ (Finset.univ.image (fun k => -(z' k)⁻¹))
      have hnz_k : ∀ k : Fin n, z' k ^ 2 ≠ 1 := hz'G.2.1
      have hnm1_k : ∀ k : Fin n, z' k ^ 2 ≠ -1 := hz'G.2.2.1
      have hne_z : ∀ k : Fin n, z' k ≠ 1 ∧ z' k ≠ -1 ∧ (z' k)⁻¹ ≠ 1 ∧ (z' k)⁻¹ ≠ -1 := fun k =>
        ⟨fun h => hnz_k k (by rw [h]; norm_num), fun h => hnz_k k (by rw [h]; norm_num),
          fun h => hnz_k k (by have hz1 : z' k = 1 := (by simpa using congrArg Inv.inv h); rw [hz1]; norm_num),
          fun h => hnz_k k (by have hz1 : z' k = -1 := (by simpa using congrArg Inv.inv h); rw [hz1]; norm_num)⟩
      have hinj : ∀ a b : Fin n, a ≠ b → z' a ≠ z' b ∧ z' a ≠ -z' b ∧ z' a ≠ (z' b)⁻¹ ∧ z' a ≠ -(z' b)⁻¹ := fun a b hab => by
        have ⟨h1, h2⟩ := hz'G.2.2.2 a b hab
        exact ⟨fun h => h1 (by rw [h]), fun h => h1 (by rw [h]; ring),
          fun h => h2 (by rw [h]; field_simp [hz' b]), fun h => h2 (by rw [h]; field_simp [hz' b])⟩
      have hcard : S.card = 4 * n + 2 := by
        have hd1 : Disjoint ({1, -1} : Finset K) (Finset.univ.image z') := Finset.disjoint_right.mpr fun x hx h1 => by
          rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h | h; exact (hne_z k).1 h; exact (hne_z k).2.1 h
        have hd2 : Disjoint ({1, -1} ∪ Finset.univ.image z') (Finset.univ.image fun k => -z' k) := Finset.disjoint_right.mpr fun x hx h1 => by
          rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
          rcases Finset.mem_union.mp h1 with h | h
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h; exact (hne_z k).2.1 (by linear_combination -h); exact (hne_z k).1 (by linear_combination -h)
          · rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
            by_cases hkj : k = j
            · subst hkj; exact hz' k ((mul_eq_zero.mp (by linear_combination hj : (2 : K) * z' k = 0)).resolve_left two_ne_zero)
            · exact (hinj j k (Ne.symm hkj)).2.1 hj
        have hd3 : Disjoint ({1, -1} ∪ Finset.univ.image z' ∪ Finset.univ.image fun k => -z' k)
            (Finset.univ.image fun k => (z' k)⁻¹) := Finset.disjoint_right.mpr fun x hx h1 => by
          rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
          rcases Finset.mem_union.mp h1 with h | h
          · rcases Finset.mem_union.mp h with h | h
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h; exact (hne_z k).2.2.1 h; exact (hne_z k).2.2.2 h
            · rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
              by_cases hkj : k = j
              · subst hkj; exact hnz_k k (by field_simp [hz' k] at hj; linear_combination hj)
              · exact (hinj j k (Ne.symm hkj)).2.2.1 hj
          · rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
            by_cases hkj : k = j
            · subst hkj; exact hnm1_k k (by field_simp [hz' k] at hj; linear_combination -hj)
            · exact (hinj j k (Ne.symm hkj)).2.2.2 (by linear_combination -hj)
        have hd4 : Disjoint ({1, -1} ∪ Finset.univ.image z' ∪ Finset.univ.image (fun k => -z' k) ∪ Finset.univ.image (fun k => (z' k)⁻¹))
            (Finset.univ.image fun k => -(z' k)⁻¹) := Finset.disjoint_right.mpr fun x hx h1 => by
          rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
          rcases Finset.mem_union.mp h1 with h | h
          · rcases Finset.mem_union.mp h with h | h
            · rcases Finset.mem_union.mp h with h | h
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with h | h
                · exact (hne_z k).2.2.2 (by linear_combination -h)
                · exact (hne_z k).2.2.1 (by linear_combination -h)
              · rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
                by_cases hkj : k = j
                · subst hkj; exact hnm1_k k (by field_simp [hz' k] at hj; linear_combination hj)
                · exact (hinj j k (Ne.symm hkj)).2.2.2 hj
            · rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
              by_cases hkj : k = j
              · subst hkj; exact hnz_k k (by field_simp [hz' k] at hj; linear_combination -hj)
              · exact (hinj j k (Ne.symm hkj)).2.2.1 (by linear_combination -hj)
          · rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
            by_cases hkj : k = j
            · subst hkj; exact inv_ne_zero (hz' k) ((mul_eq_zero.mp (by linear_combination hj : (2 : K) * (z' k)⁻¹ = 0)).resolve_left two_ne_zero)
            · have heq : z' j = -z' k := by
                have := congrArg Inv.inv hj; simp only [inv_neg, inv_inv] at this; linear_combination this
              exact (hinj j k (Ne.symm hkj)).2.1 heq
        have hc0 : ({1, -1} : Finset K).card = 2 := by
          rw [Finset.card_pair]; intro h; exact two_ne_zero (by linear_combination h : (2 : K) = 0)
        have hc1 : (Finset.univ.image z').card = n := by
          rw [Finset.card_image_of_injective _ (fun a b h => by by_contra hne; exact (hinj a b hne).1 h)]; simp
        have hc2 : (Finset.univ.image fun k => -z' k).card = n := by
          rw [Finset.card_image_of_injective _ (fun a b h => by by_contra hne; exact (hinj a b hne).1 (by linear_combination -h))]; simp
        have hc3 : (Finset.univ.image fun k => (z' k)⁻¹).card = n := by
          rw [Finset.card_image_of_injective _ (fun a b h => by by_contra hne; exact (hinj a b hne).1 (inv_injective h))]; simp
        have hc4 : (Finset.univ.image fun k => -(z' k)⁻¹).card = n := by
          rw [Finset.card_image_of_injective _ (fun a b h => by by_contra hne; exact (hinj a b hne).1 (inv_injective (by linear_combination -h)))]; simp
        change ({1, -1} ∪ Finset.univ.image z' ∪ Finset.univ.image (fun k => -z' k) ∪
          Finset.univ.image (fun k => (z' k)⁻¹) ∪ Finset.univ.image (fun k => -(z' k)⁻¹)).card = 4 * n + 2
        rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
          Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hc0, hc1, hc2, hc3, hc4]
        omega
      have hroots : ∀ a ∈ S, (lhsP - rhsP).eval a = 0 := fun a ha => by
        have ha_ne : a ≠ 0 := by
          simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at ha
          rcases ha with ((((rfl | rfl) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
          · exact one_ne_zero
          · exact neg_ne_zero.mpr one_ne_zero
          · exact hz' k
          · exact neg_ne_zero.mpr (hz' k)
          · exact inv_ne_zero (hz' k)
          · exact neg_ne_zero.mpr (inv_ne_zero (hz' k))
        have hbad : ¬ Good (Fin.cons a z') := by
          intro hG
          simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at ha
          rcases ha with ((((rfl | rfl) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
          · exact hG.2.1 0 (by simp)
          · exact hG.2.1 0 (by simp)
          · exact (hG.2.2 0 k.succ (Fin.succ_ne_zero k).symm).1 (by simp)
          · exact (hG.2.2 0 k.succ (Fin.succ_ne_zero k).symm).1 (by simp)
          · exact (hG.2.2 0 k.succ (Fin.succ_ne_zero k).symm).2 (by simp [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (hz' k))])
          · exact (hG.2.2 0 k.succ (Fin.succ_ne_zero k).symm).2 (by simp [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (hz' k))])
        have ⟨hL, hR⟩ := hvanish_bad (Fin.cons a z') (Fin.cases ha_ne hz') hbad
        rw [Polynomial.eval_sub, hev_l a ha_ne, hev_r a ha_ne, hL, hR, mul_zero, mul_zero, mul_zero, sub_self]
      have hzero := poly_eq_of_natDegree_le_of_lead_of_roots
        (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_l hdeg_r)) hcard hlead hroots
      have hev := congrArg (Polynomial.eval t0) hzero
      rw [Polynomial.eval_sub, Polynomial.eval_zero, hev_l t0 ht0, hev_r t0 ht0] at hev
      have ht_pow : t0 ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ ht0
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by rwa [mul_sub])).resolve_left ht_pow)
    -- Lift from `GoodS (n + 1)` to arbitrary nonzero `z : Fin (n + 1) → K` by freeing coordinates one by one.
    let diff : (Fin (n + 1) → K) → K := fun u =>
      (∑ w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool),
          (signB w : K) * ∏ α ∈ posRootsB (n + 1), (evalRoot u (signedAct w α) - q * (evalRoot u (signedAct w α))⁻¹)) -
        (∑ w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool), q ^ lengthB w) *
          ∏ α ∈ posRootsB (n + 1), (evalRoot u α - (evalRoot u α)⁻¹)
    let GoodTail : ℕ → (Fin (n + 1) → K) → Prop := fun k u =>
      (∀ i : Fin (n + 1), u i ≠ 0) ∧
      (∀ i : Fin (n + 1), i.val < k → u i ^ 2 ≠ 1 ∧ u i ^ 2 ≠ -1) ∧
      (∀ i j : Fin (n + 1), i.val < k → j.val < k → i ≠ j → u i ^ 2 ≠ u j ^ 2 ∧ u i ^ 2 * u j ^ 2 ≠ 1)
    have hpoly_coord : ∀ (u : Fin (n + 1) → K) (i : Fin (n + 1)), (∀ j, u j ≠ 0) →
        ∃ p : Polynomial K, ∀ t : K, t ≠ 0 → p.eval t = t ^ (2 * n + 1) * diff (Function.update u i t) := by
      intro u i hu
      let σp : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
      let z' : Fin n → K := fun k => u (σp k.succ)
      have hz' : ∀ k, z' k ≠ 0 := fun k => hu (σp k.succ)
      let lhsP : Polynomial K :=
        ∑ w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool),
          let inv := (insSignedEquiv n).symm w
          Polynomial.C (signB w : K) * macB_ins_poly q z' inv.1 inv.2.1 inv.2.2.1 inv.2.2.2
      let rhsP : Polynomial K :=
        Polynomial.C (∑ w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool), q ^ lengthB w) *
          macB_ins_poly 1 z' 0 false 1 (fun _ => false)
      refine ⟨Polynomial.C ((Equiv.Perm.sign σp : ℤ) : K) * (lhsP - rhsP), fun t ht => ?_⟩
      have hupd : ∀ j : Fin (n + 1), Function.update u i t j = Fin.cons (α := fun _ => K) t z' (σp j) := fun j => by
        by_cases hj : j = i
        · subst hj; simp [σp]
        · have hs0 : σp j ≠ 0 := fun h => hj (by have h' := congrArg σp h; simp only [σp, Equiv.swap_apply_self, Equiv.swap_apply_left] at h'; exact h')
          rw [Function.update_of_ne hj]
          have h1 : Fin.cons (α := fun _ => K) t z' (σp j) = z' ((σp j).pred hs0) := by
            conv_lhs => rw [← Fin.succ_pred (σp j) hs0]
            exact Fin.cons_succ (α := fun _ => K) t z' _
          rw [h1]; dsimp only [z']; rw [Fin.succ_pred]
          exact congrArg u (Equiv.swap_apply_self 0 i j).symm
      have hvt_nz : ∀ j : Fin (n + 1), Fin.cons (α := fun _ => K) t z' j ≠ 0 := Fin.cases ht hz'
      have haltL := macB_alt q (Fin.cons t z') hvt_nz (σp, fun _ => false)
      have hsig_eq : (signB (σp, fun _ => false) : K) = ((Equiv.Perm.sign σp : ℤ) : K) := by simp [signB]
      have hL : (∑ w, (signB w : K) * ∏ α ∈ posRootsB (n + 1),
          (evalRoot (Function.update u i t) (signedAct w α) - q * (evalRoot (Function.update u i t) (signedAct w α))⁻¹)) =
          ((Equiv.Perm.sign σp : ℤ) : K) * ∑ w, (signB w : K) * ∏ α ∈ posRootsB (n + 1),
            (evalRoot (Fin.cons t z') (signedAct w α) - q * (evalRoot (Fin.cons t z') (signedAct w α))⁻¹) := by
        have := haltL
        simp only [Bool.false_eq_true, ↓reduceIte, hsig_eq] at this
        have hf : (fun k => Fin.cons (α := fun _ => K) t z' (σp k)) = Function.update u i t := funext fun k => (hupd k).symm
        simpa [hf] using this
      have hR := hdenomB_perm σp (Fin.cons t z') hvt_nz
      have hf : (Fin.cons t z' ∘ σp) = Function.update u i t := funext fun k => (hupd k).symm
      rw [hf] at hR
      have hev_l : lhsP.eval t = t ^ (2 * n + 1) * ∑ w, (signB w : K) * ∏ α ∈ posRootsB (n + 1),
          (evalRoot (Fin.cons t z') (signedAct w α) - q * (evalRoot (Fin.cons t z') (signedAct w α))⁻¹) := by
        simp only [lhsP, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [macB_ins_poly_eval q z' hz' _ _ _ _ ht]
        have hr := (insSignedEquiv n).right_inv w
        change (insPerm ((insSignedEquiv n).symm w).1 ((insSignedEquiv n).symm w).2.2.1,
          insBool ((insSignedEquiv n).symm w).1 ((insSignedEquiv n).symm w).2.1 ((insSignedEquiv n).symm w).2.2.2) = w at hr
        rw [hr]; ring
      have hev_r : rhsP.eval t = t ^ (2 * n + 1) *
          ((∑ w : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool), q ^ lengthB w) *
            ∏ α ∈ posRootsB (n + 1), (evalRoot (Fin.cons t z') α - (evalRoot (Fin.cons t z') α)⁻¹)) := by
        simp only [rhsP, Polynomial.eval_mul, Polynomial.eval_C]
        rw [macB_ins_poly_eval 1 z' hz' 0 false 1 (fun _ => false) ht]
        have hid : (insPerm (0 : Fin (n + 1)) 1, insBool 0 false (fun _ : Fin n => false)) = (1, fun _ => false) := by
          refine Prod.ext (Equiv.ext fun j => Fin.cases (by simp [insPerm_apply_self]) (fun k => by
            simpa [Fin.succAbove_zero] using insPerm_apply_succAbove (0 : Fin (n + 1)) 1 k) j)
            (funext fun j => Fin.cases (by simp [insBool_self]) (fun k => by
              simpa [Fin.succAbove_zero] using insBool_succAbove (0 : Fin (n + 1)) false (fun _ => false) k) j)
        have hact_id : ∀ α : Fin (n + 1) → ℤ, signedAct (1, fun _ => false) α = α := fun α => by
          funext k; simp [signedAct]; rfl
        rw [hid]; simp_rw [hact_id, one_mul]; ring
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, hev_l, hev_r]
      dsimp only [diff]; rw [hL, hR]; ring
    have hlift : ∀ r : ℕ, r ≤ n + 1 → ∀ u : Fin (n + 1) → K, GoodTail (n + 1 - r) u → diff u = 0 := by
      intro r
      induction r with
      | zero =>
        intro _ u hG
        simp only [Nat.sub_zero] at hG
        have hz'G : GoodS n (fun k => u k.succ) :=
          ⟨fun k => hG.1 k.succ,
            fun k => (hG.2.1 k.succ k.succ.isLt).1,
            fun k => (hG.2.1 k.succ k.succ.isLt).2,
            fun i j hij => hG.2.2 i.succ j.succ i.succ.isLt j.succ.isLt (fun h => hij (Fin.succ_injective n h))⟩
        have heq := hgoodS (fun k => u k.succ) hz'G (u 0) (hG.1 0)
        have hcons : Fin.cons (α := fun _ => K) (u 0) (fun k => u k.succ) = u := Fin.cons_self_tail u
        rw [hcons] at heq
        exact sub_eq_zero.mpr heq
      | succ r ihr =>
        intro hr u hG
        let k : ℕ := n - r
        have hk_lt : k < n + 1 := by omega
        have htail_eq : n + 1 - (r + 1) = k := by omega
        have htail_prev : n + 1 - r = k + 1 := by omega
        rw [htail_eq] at hG
        obtain ⟨p, hp⟩ := hpoly_coord u ⟨k, hk_lt⟩ hG.1
        let prev : Finset (Fin (n + 1)) := Finset.univ.filter (fun i : Fin (n + 1) => i.val < k)
        let B : Finset K := ({0, 1, -1} : Finset K) ∪ (Polynomial.X ^ 2 + 1 : Polynomial K).roots.toFinset ∪
          (prev.image u) ∪ (prev.image fun i => -u i) ∪ (prev.image fun i => (u i)⁻¹) ∪ (prev.image fun i => -(u i)⁻¹)
        have hzero : p = 0 := poly_eq_zero_of_eval_compl (B := B) fun t htB => by
          simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Multiset.mem_toFinset,
            Finset.mem_image, prev, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_and] at htB
          have ht0 : t ≠ 0 := htB.1.1.1.1.1.1
          have ht1 : t ≠ 1 := htB.1.1.1.1.1.2.1
          have htm1 : t ≠ -1 := htB.1.1.1.1.1.2.2
          have htsq1 : t ^ 2 ≠ 1 := fun h => by rcases sq_eq_one_iff.mp h with rfl | rfl; exact ht1 rfl; exact htm1 rfl
          have htsqm1 : t ^ 2 ≠ -1 := fun h => htB.1.1.1.1.2 (by
            rw [Polynomial.mem_roots (show (Polynomial.X ^ 2 + 1 : Polynomial K) ≠ 0 by
              intro hz0; have := congrArg (Polynomial.eval 0) hz0; simp at this)]
            simp [h])
          have hupdG : GoodTail (n + 1 - r) (Function.update u ⟨k, hk_lt⟩ t) := by
            rw [htail_prev]
            refine ⟨fun i => by by_cases hi : i = ⟨k, hk_lt⟩; subst hi; simp [ht0]; simp [hi, hG.1 i],
              fun i hi => by
                by_cases he : i = ⟨k, hk_lt⟩
                · subst he; simp [htsq1, htsqm1]
                · rw [Function.update_of_ne he]
                  exact hG.2.1 i (by have : i.val ≠ k := fun h => he (Fin.ext h); omega),
              fun i j hi hj hij => by
                by_cases h1 : i = ⟨k, hk_lt⟩
                · have h2 : j ≠ ⟨k, hk_lt⟩ := h1 ▸ hij.symm
                  have hjl : j.val < k := by have : j.val ≠ k := fun h => h2 (Fin.ext h); omega
                  subst h1; rw [Function.update_self, Function.update_of_ne h2]
                  refine ⟨fun heq => ?_, fun heq => ?_⟩
                  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
                    · exact htB.1.1.1.2 j hjl h.symm
                    · exact htB.1.1.2 j hjl (by linear_combination -h)
                  · have hmul : (t * u j) ^ 2 = 1 := by linear_combination heq
                    rcases sq_eq_one_iff.mp hmul with h | h
                    · exact htB.1.2 j hjl (by field_simp [hG.1 j] at h ⊢; linear_combination -h)
                    · exact htB.2 j hjl (by field_simp [hG.1 j] at h ⊢; linear_combination -h)
                · by_cases h2 : j = ⟨k, hk_lt⟩
                  · have hil : i.val < k := by have : i.val ≠ k := fun h => h1 (Fin.ext h); omega
                    subst h2; rw [Function.update_self, Function.update_of_ne h1]
                    refine ⟨fun heq => ?_, fun heq => ?_⟩
                    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
                      · exact htB.1.1.1.2 i hil h
                      · exact htB.1.1.2 i hil (by linear_combination -h)
                    · have hmul : (u i * t) ^ 2 = 1 := by linear_combination heq
                      rcases sq_eq_one_iff.mp hmul with h | h
                      · exact htB.1.2 i hil (by field_simp [hG.1 i] at h ⊢; linear_combination -h)
                      · exact htB.2 i hil (by field_simp [hG.1 i] at h ⊢; linear_combination -h)
                  · rw [Function.update_of_ne h1, Function.update_of_ne h2]
                    exact hG.2.2 i j
                      (by have : i.val ≠ k := fun h => h1 (Fin.ext h); omega)
                      (by have : j.val ≠ k := fun h => h2 (Fin.ext h); omega) hij⟩
          rw [hp t ht0, ihr (by omega) _ hupdG, mul_zero]
        have hev := hp (u ⟨k, hk_lt⟩) (hG.1 ⟨k, hk_lt⟩)
        rw [hzero, Polynomial.eval_zero, Function.update_eq_self] at hev
        exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ (hG.1 ⟨k, hk_lt⟩))
    exact sub_eq_zero.mp (hlift (n + 1) le_rfl z ⟨hz, fun _ hi => by omega, fun _ _ hi _ _ => by omega⟩)

/-! ### Section 7: `B_n` vanishing spec, `D_n` Macdonald identity & vanishing spec -/

lemma strictMono_fin_eq_id {n : ℕ} (f : Equiv.Perm (Fin n))
    (hstep : ∀ m : ℕ, ∀ hm : m + 1 < n, f ⟨m, by omega⟩ < f ⟨m + 1, hm⟩) : f = 1 := by
  have hmono : ∀ a b : Fin n, a ≤ b → f a ≤ f b := by
    intro a b hab
    obtain ⟨d, hd⟩ : ∃ d : ℕ, b.val = a.val + d := ⟨b.val - a.val, by omega⟩
    induction d generalizing b with
    | zero =>
      have : a = b := Fin.ext (by omega)
      subst this; exact le_rfl
    | succ d ih =>
      have hlt : a.val + d < n := by omega
      have hs := hstep (a.val + d) (by omega)
      have hp := ih ⟨a.val + d, hlt⟩ (Fin.mk_le_mk.mpr (by omega)) rfl
      have hb_eq : b = ⟨a.val + d + 1, by omega⟩ := Fin.ext (by omega)
      rw [hb_eq]; exact le_trans hp hs.le
  have hstrict : StrictMono f := fun a b hab =>
    lt_of_le_of_ne (hmono a b hab.le) fun h => ne_of_lt hab (f.injective h)
  have hge : ∀ a : Fin n, a.val ≤ (f a).val := fun a => by
    cases n with
    | zero => exact Fin.elim0 a
    | succ m =>
      induction a using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt_k : (f k.castSucc).val < (f k.succ).val := hstrict k.castSucc_lt_succ
        have ih_k : k.val ≤ (f k.castSucc).val := ih
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih_k hlt_k)
  have hsum : ∑ a : Fin n, (f a).val = ∑ a : Fin n, a.val := Equiv.sum_comp f (fun a : Fin n => a.val)
  exact Equiv.ext fun a => Fin.ext <| by
    by_contra hne
    have hgt : a.val < (f a).val := lt_of_le_of_ne (hge a) (Ne.symm hne)
    have := Finset.sum_lt_sum (s := Finset.univ) (fun b _ => hge b) ⟨a, Finset.mem_univ a, hgt⟩
    omega

lemma macdonaldB_vanish_spec {n m : ℕ} (w : Equiv.Perm (Fin n) × (Fin n → Bool))
    (hn : 1 ≤ n) (hm : 2 ≤ m) (hw : w ≠ (1, fun _ => false)) :
    (∏ α ∈ posRootsB n,
      (evalRoot (fun i : Fin n => (m : ℚ) ^ (n - i.val)) (signedAct w α) -
        ((m : ℚ) ^ 2)⁻¹ *
          (evalRoot (fun i : Fin n => (m : ℚ) ^ (n - i.val)) (signedAct w α))⁻¹)) = 0 := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ne : (m : ℚ) ≠ 0 := hm_pos.ne'
  have hz_ne : ∀ i : Fin n, (m : ℚ) ^ (n - i.val) ≠ 0 := fun i => pow_ne_zero _ hm_ne
  let r : Fin n → ℤ := fun i =>
    if w.2 i then -((n - (w.1 i).val : ℕ) : ℤ) else ((n - (w.1 i).val : ℕ) : ℤ)
  have hstd : ∀ i : Fin n,
      evalRoot (fun j : Fin n => (m : ℚ) ^ (n - j.val)) (signedAct w (stdE i)) = (m : ℚ) ^ (r i) := fun i => by
    rw [evalRoot_signedAct_stdE]; dsimp [r]
    cases h : w.2 i
    · simp only [h, Bool.false_eq_true, ↓reduceIte, zpow_natCast]
    · simp only [h, ↓reduceIte, ← zpow_natCast, ← zpow_neg]
  have hkill : ∀ e : ℤ, e = -1 → (m : ℚ) ^ e - ((m : ℚ) ^ 2)⁻¹ * ((m : ℚ) ^ e)⁻¹ = 0 := fun e he => by
    subst he; rw [zpow_neg_one]; field_simp [hm_ne]; ring
  by_contra hne0
  have he_ne : ∀ i : Fin n, r i ≠ -1 := fun i hi => hne0 <| by
    rw [posRootsB_prod]
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hstd i]; exact hkill _ hi)) _
  have hsub_ne : ∀ i j : Fin n, i < j → r i - r j ≠ -1 := fun i j hij h => hne0 <| by
    rw [posRootsB_prod, posRootsD_prod]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_left (Finset.prod_eq_zero (i := (i, j))
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩) ?_) _)
    rw [signedAct_sub, evalRoot_sub hz_ne, hstd i, hstd j, ← div_eq_mul_inv, ← zpow_sub₀ hm_ne]
    exact hkill _ h
  have hadd_ne : ∀ i j : Fin n, i < j → r i + r j ≠ -1 := fun i j hij h => hne0 <| by
    rw [posRootsB_prod, posRootsD_prod]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := (i, j))
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩) ?_))
    rw [signedAct_add, evalRoot_add hz_ne, hstd i, hstd j, ← zpow_add₀ hm_ne]
    exact hkill _ h
  have hadd_ne_sym : ∀ i j : Fin n, i ≠ j → r i + r j ≠ -1 := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hadd_ne i j h
    · rw [add_comm]; exact hadd_ne j i h
  have hr_val : ∀ d : ℕ, (hd : d < n) →
      r (w.1.symm ⟨n - 1 - d, by omega⟩) = (d + 1 : ℤ) := by
    intro d
    induction d with
    | zero =>
      intro hd
      let j := w.1.symm ⟨n - 1 - 0, by omega⟩
      have hcase : r j = 1 ∨ r j = -1 := by
        dsimp [r, j]; simp only [Equiv.apply_symm_apply]
        cases w.2 (w.1.symm ⟨n - 1 - 0, by omega⟩) <;> simp <;> omega
      rcases hcase with h | h; exact h; exact absurd h (he_ne j)
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      let i := w.1.symm ⟨n - 1 - d, by omega⟩
      let j := w.1.symm ⟨n - 1 - (d + 1), by omega⟩
      have hij : i ≠ j := fun h => by
        have := congrArg w.1 h; simp [i, j] at this; omega
      have hcase : r j = (d + 2 : ℤ) ∨ r j = -(d + 2 : ℤ) := by
        dsimp [r, j]; simp only [Equiv.apply_symm_apply]
        cases w.2 (w.1.symm ⟨n - 1 - (d + 1), by omega⟩) <;> simp <;> omega
      rcases hcase with h | h
      · exact_mod_cast h
      · exact absurd (show r i + r j = -1 by rw [hprev, h]; ring) (hadd_ne_sym i j hij)
  have hs_false : ∀ k : Fin n, w.2 (w.1.symm k) = false := fun k => by
    have hr := hr_val (n - 1 - k.val) (by have := k.isLt; omega)
    have hk_eq : (⟨n - 1 - (n - 1 - k.val), by have := k.isLt; omega⟩ : Fin n) = k :=
      Fin.ext (by dsimp only; have := k.isLt; omega)
    rw [hk_eq] at hr
    dsimp [r] at hr; simp only [Equiv.apply_symm_apply] at hr
    cases hb : w.2 (w.1.symm k)
    · rfl
    · rw [hb] at hr; simp at hr; omega
  have hstep : ∀ a : ℕ, ∀ ha : a + 1 < n, w.1.symm ⟨a, by omega⟩ < w.1.symm ⟨a + 1, ha⟩ := fun a ha => by
    let i := w.1.symm ⟨a, by omega⟩
    let j := w.1.symm ⟨a + 1, ha⟩
    have hri : r i = ((n - a : ℕ) : ℤ) := by
      have h1 := hr_val (n - 1 - a) (by omega)
      have he : (⟨n - 1 - (n - 1 - a), by omega⟩ : Fin n) = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [he] at h1
      change r i = ((n - 1 - a + 1 : ℕ) : ℤ) at h1
      exact h1.trans (by exact_mod_cast (by omega : n - 1 - a + 1 = n - a))
    have hrj : r j = ((n - (a + 1) : ℕ) : ℤ) := by
      have h1 := hr_val (n - 1 - (a + 1)) (by omega)
      have he : (⟨n - 1 - (n - 1 - (a + 1)), by omega⟩ : Fin n) = ⟨a + 1, ha⟩ := Fin.ext (by dsimp only; omega)
      rw [he] at h1
      change r j = ((n - 1 - (a + 1) + 1 : ℕ) : ℤ) at h1
      exact h1.trans (by exact_mod_cast (by omega : n - 1 - (a + 1) + 1 = n - (a + 1)))
    have hne : i ≠ j := fun h => by have := congrArg w.1 h; simp [i, j] at this
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exact absurd (show r j - r i = -1 by rw [hri, hrj]; omega) (hsub_ne j i h)
  have hps : w.1.symm = 1 := strictMono_fin_eq_id w.1.symm hstep
  have hp : w.1 = 1 := Equiv.ext fun x => by
    have := congrArg (fun e : Equiv.Perm (Fin n) => e (w.1 x)) hps
    simpa using this.symm
  have hs : w.2 = fun _ => false := funext fun i => by
    have := hs_false (w.1 i); simpa using this
  exact hw (Prod.ext hp hs)

/-- Factor of `D_{n+1}` LHS for `(i₀, b₀, p', s')` as a `Polynomial K` in `t = z 0`, cleared by `t^(2n)`. -/
noncomputable def macD_ins_poly {K : Type*} [Field K] {n : ℕ} (q : K) (z' : Fin n → K)
    (i₀ : Fin (n + 1)) (b₀ : Bool) (p' : Equiv.Perm (Fin n)) (s' : Fin n → Bool) : Polynomial K :=
  let y' : Fin n → K := fun k => if s' k then (z' (p' k))⁻¹ else z' (p' k)
  let fLt : Fin n → Polynomial K := fun k =>
    (Polynomial.C (y' k) - Polynomial.C (q * (y' k)⁻¹) * Polynomial.X ^ 2) *
    (Polynomial.C (y' k) * Polynomial.X ^ 2 - Polynomial.C (q * (y' k)⁻¹))
  let fGt : Fin n → Polynomial K := fun k =>
    if b₀ then
      (Polynomial.C ((y' k)⁻¹) - Polynomial.C (q * y' k) * Polynomial.X ^ 2) *
      (Polynomial.C (y' k) - Polynomial.C (q * (y' k)⁻¹) * Polynomial.X ^ 2)
    else
      (Polynomial.C ((y' k)⁻¹) * Polynomial.X ^ 2 - Polynomial.C (q * y' k)) *
      (Polynomial.C (y' k) * Polynomial.X ^ 2 - Polynomial.C (q * (y' k)⁻¹))
  let fRest : K :=
    (∏ ij ∈ pairsLt n, (y' ij.1 * (y' ij.2)⁻¹ - q * (y' ij.2 * (y' ij.1)⁻¹))) *
    (∏ ij ∈ pairsLt n, (y' ij.1 * y' ij.2 - q * (y' ij.1 * y' ij.2)⁻¹))
  Polynomial.C fRest *
    (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀), fLt k) *
    (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k), fGt k)

lemma macD_ins_poly_eval {K : Type*} [Field K] {n : ℕ} (q : K) (z' : Fin n → K) (hz' : ∀ k, z' k ≠ 0)
    (i₀ : Fin (n + 1)) (b₀ : Bool) (p' : Equiv.Perm (Fin n)) (s' : Fin n → Bool)
    {t : K} (ht : t ≠ 0) :
    (macD_ins_poly q z' i₀ b₀ p' s').eval t =
      t ^ (2 * n) * ∏ α ∈ posRootsD (n + 1),
        (evalRoot (Fin.cons t z') (signedAct (insPerm i₀ p', insBool i₀ b₀ s') α) -
          q * (evalRoot (Fin.cons t z') (signedAct (insPerm i₀ p', insBool i₀ b₀ s') α))⁻¹) := by
  have hz : ∀ i : Fin (n + 1), Fin.cons (α := fun _ => K) t z' i ≠ 0 := Fin.cases ht hz'
  rw [macD_lhs_eq q (Fin.cons t z') hz]
  let y : Fin (n + 1) → K := fun i =>
    if insBool i₀ b₀ s' i then (Fin.cons (α := fun _ => K) t z' (insPerm i₀ p' i))⁻¹ else Fin.cons (α := fun _ => K) t z' (insPerm i₀ p' i)
  let y' : Fin n → K := fun k => if s' k then (z' (p' k))⁻¹ else z' (p' k)
  have hy0 : y i₀ = if b₀ then t⁻¹ else t := by simp [y, insBool_self, insPerm_apply_self]
  have hyk : ∀ k : Fin n, y (i₀.succAbove k) = y' k := fun k => by
    simp [y, y', insBool_succAbove, insPerm_apply_succAbove]
  have hy'_ne : ∀ k : Fin n, y' k ≠ 0 := fun k => by dsimp only [y']; cases s' k <;> simp [hz']
  have hp2 := pairsLt_split_prod i₀ (fun ij => y ij.1 * (y ij.2)⁻¹ - q * (y ij.2 * (y ij.1)⁻¹))
  have hp3 := pairsLt_split_prod i₀ (fun ij => y ij.1 * y ij.2 - q * (y ij.1 * y ij.2)⁻¹)
  simp_rw [hyk] at hp2 hp3
  have hreidx_lt : ∀ f : Fin (n + 1) → K,
      (∏ a ∈ Finset.univ.filter (· < i₀), f a) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀), f (i₀.succAbove k) := fun f =>
    (Finset.prod_bij (fun k _ => i₀.succAbove k)
      (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h => Fin.succAbove_right_injective h)
      (fun a ha => by
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt (Finset.mem_filter.mp ha).2)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩)
      (fun _ _ => rfl)).symm
  have hreidx_gt : ∀ f : Fin (n + 1) → K,
      (∏ b ∈ Finset.univ.filter (i₀ < ·), f b) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k), f (i₀.succAbove k) := fun f =>
    (Finset.prod_bij (fun k _ => i₀.succAbove k)
      (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h => Fin.succAbove_right_injective h)
      (fun b hb => by
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt (Finset.mem_filter.mp hb).2)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩)
      (fun _ _ => rfl)).symm
  dsimp only
  rw [hp2, hp3, hreidx_lt, hreidx_gt, hreidx_lt, hreidx_gt]
  simp_rw [hyk]
  have hcard_tot : (Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀)).card +
      (Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k)).card = n := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun k => i₀.succAbove k < i₀)
    have hfeq : Finset.univ.filter (fun k : Fin n => ¬ i₀.succAbove k < i₀) =
        Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h) (Fin.succAbove_ne i₀ k).symm, fun h => not_lt_of_gt h⟩
    rw [hfeq, Finset.card_univ, Fintype.card_fin] at h1; exact h1
  have hpow_split : t ^ (2 * n) =
      (∏ _k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀), t ^ 2) *
      (∏ _k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k), t ^ 2) := by
    simp only [Finset.prod_const, ← pow_mul, ← pow_add]; congr 1; omega
  have hlt_eq : ∀ k : Fin n,
      t ^ 2 * ((y' k * (y i₀)⁻¹ - q * (y i₀ * (y' k)⁻¹)) * (y' k * y i₀ - q * (y' k * y i₀)⁻¹)) =
        (y' k - q * (y' k)⁻¹ * t ^ 2) * (y' k * t ^ 2 - q * (y' k)⁻¹) := fun k => by
    rw [hy0]; cases b₀ <;> simp <;> field_simp [ht, hy'_ne k] <;> ring
  have hgt_eq : ∀ k : Fin n,
      t ^ 2 * ((y i₀ * (y' k)⁻¹ - q * (y' k * (y i₀)⁻¹)) * (y i₀ * y' k - q * (y i₀ * y' k)⁻¹)) =
        (if b₀ then ((y' k)⁻¹ - q * y' k * t ^ 2) * (y' k - q * (y' k)⁻¹ * t ^ 2)
         else ((y' k)⁻¹ * t ^ 2 - q * y' k) * (y' k * t ^ 2 - q * (y' k)⁻¹)) := fun k => by
    rw [hy0]; cases b₀ <;> simp <;> field_simp [ht, hy'_ne k] <;> ring
  simp only [macD_ins_poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hl_ev : (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀),
      ((Polynomial.C (y' k) - Polynomial.C (q * (y' k)⁻¹) * Polynomial.X ^ 2).eval t *
        (Polynomial.C (y' k) * Polynomial.X ^ 2 - Polynomial.C (q * (y' k)⁻¹)).eval t)) =
      ∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀),
        ((y' k - q * (y' k)⁻¹ * t ^ 2) * (y' k * t ^ 2 - q * (y' k)⁻¹)) :=
    Finset.prod_congr rfl fun k _ => by simp
  have hg_ev : (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k),
      (if b₀ then
        (Polynomial.C ((y' k)⁻¹) - Polynomial.C (q * y' k) * Polynomial.X ^ 2) *
        (Polynomial.C (y' k) - Polynomial.C (q * (y' k)⁻¹) * Polynomial.X ^ 2)
      else
        (Polynomial.C ((y' k)⁻¹) * Polynomial.X ^ 2 - Polynomial.C (q * y' k)) *
        (Polynomial.C (y' k) * Polynomial.X ^ 2 - Polynomial.C (q * (y' k)⁻¹))).eval t) =
      ∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k),
        (if b₀ then ((y' k)⁻¹ - q * y' k * t ^ 2) * (y' k - q * (y' k)⁻¹ * t ^ 2)
         else ((y' k)⁻¹ * t ^ 2 - q * y' k) * (y' k * t ^ 2 - q * (y' k)⁻¹)) :=
    Finset.prod_congr rfl fun k _ => by cases b₀ <;> simp
  dsimp only [y'] at hl_ev hg_ev
  rw [hl_ev, hg_ev, hpow_split]
  have hpl : (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀),
        ((y' k - q * (y' k)⁻¹ * t ^ 2) * (y' k * t ^ 2 - q * (y' k)⁻¹))) =
      (∏ _k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀), t ^ 2) *
      (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀), (y' k * (y i₀)⁻¹ - q * (y i₀ * (y' k)⁻¹))) *
      (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀), (y' k * y i₀ - q * (y' k * y i₀)⁻¹)) := by
    rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => (hlt_eq k).symm
  have hpg : (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k),
        (if b₀ then ((y' k)⁻¹ - q * y' k * t ^ 2) * (y' k - q * (y' k)⁻¹ * t ^ 2)
         else ((y' k)⁻¹ * t ^ 2 - q * y' k) * (y' k * t ^ 2 - q * (y' k)⁻¹))) =
      (∏ _k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k), t ^ 2) *
      (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k), (y i₀ * (y' k)⁻¹ - q * (y' k * (y i₀)⁻¹))) *
      (∏ k ∈ Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k), (y i₀ * y' k - q * (y i₀ * y' k)⁻¹)) := by
    rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => (hgt_eq k).symm
  rw [hpl, hpg]; ring

lemma macD_ins_poly_deg_and_lead {K : Type*} [Field K] {n : ℕ} (q : K) (z' : Fin n → K) (hz' : ∀ k, z' k ≠ 0)
    (i₀ : Fin (n + 1)) (b₀ : Bool) (p' : Equiv.Perm (Fin n)) (s' : Fin n → Bool) :
    (macD_ins_poly q z' i₀ b₀ p' s').natDegree ≤ 4 * n ∧
    (macD_ins_poly q z' i₀ b₀ p' s').coeff (4 * n) =
      (-q) ^ i₀.val * (if b₀ then q ^ (2 * (n - i₀.val)) else 1) *
        ∏ α ∈ posRootsD n, (evalRoot z' (signedAct (p', s') α) - q * (evalRoot z' (signedAct (p', s') α))⁻¹) := by
  let y' : Fin n → K := fun k => if s' k then (z' (p' k))⁻¹ else z' (p' k)
  have hy'_ne : ∀ k : Fin n, y' k ≠ 0 := fun k => by dsimp only [y']; cases s' k <;> simp [hz']
  let sLt := Finset.univ.filter (fun k : Fin n => i₀.succAbove k < i₀)
  let sGt := Finset.univ.filter (fun k : Fin n => i₀ < i₀.succAbove k)
  have hcardLt : sLt.card = i₀.val := by
    rw [show sLt.card = (Finset.univ.filter (fun a : Fin (n + 1) => a < i₀)).card from
      Finset.card_bij (fun k _ => i₀.succAbove k)
        (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ _ _ h => Fin.succAbove_right_injective h)
        (fun a ha => by
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt (Finset.mem_filter.mp ha).2)
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩),
      card_filter_lt_fin]
  have hcardGt : sGt.card = n - i₀.val := by
    rw [show sGt.card = (Finset.univ.filter (fun b : Fin (n + 1) => i₀ < b)).card from
      Finset.card_bij (fun k _ => i₀.succAbove k)
        (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ _ _ h => Fin.succAbove_right_injective h)
        (fun b hb => by
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt (Finset.mem_filter.mp hb).2)
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩),
      card_filter_gt_fin]
  have hlin_deg' : ∀ a b : K, (Polynomial.C a - Polynomial.C b * Polynomial.X ^ 2).natDegree ≤ 2 := fun a b =>
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp)
      (le_trans Polynomial.natDegree_mul_le (by simp [Polynomial.natDegree_X_pow])))
  have hlin_deg'' : ∀ a b : K, (Polynomial.C a * Polynomial.X ^ 2 - Polynomial.C b).natDegree ≤ 2 := fun a b =>
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le
      (le_trans Polynomial.natDegree_mul_le (by simp [Polynomial.natDegree_X_pow])) (by simp))
  have hlin_c1 : ∀ a b : K, (Polynomial.C a - Polynomial.C b * Polynomial.X ^ 2).coeff 2 = -b := fun a b => by
    simp [Polynomial.coeff_X_pow]
  have hlin_c2 : ∀ a b : K, (Polynomial.C a * Polynomial.X ^ 2 - Polynomial.C b).coeff 2 = a := fun a b => by
    simp [Polynomial.coeff_X_pow]
  let fLt : Fin n → Polynomial K := fun k =>
    (Polynomial.C (y' k) - Polynomial.C (q * (y' k)⁻¹) * Polynomial.X ^ 2) *
    (Polynomial.C (y' k) * Polynomial.X ^ 2 - Polynomial.C (q * (y' k)⁻¹))
  let fGt : Fin n → Polynomial K := fun k =>
    if b₀ then
      (Polynomial.C ((y' k)⁻¹) - Polynomial.C (q * y' k) * Polynomial.X ^ 2) *
      (Polynomial.C (y' k) - Polynomial.C (q * (y' k)⁻¹) * Polynomial.X ^ 2)
    else
      (Polynomial.C ((y' k)⁻¹) * Polynomial.X ^ 2 - Polynomial.C (q * y' k)) *
      (Polynomial.C (y' k) * Polynomial.X ^ 2 - Polynomial.C (q * (y' k)⁻¹))
  have hdLt : ∀ k ∈ sLt, (fLt k).natDegree ≤ 4 := fun k _ =>
    le_trans Polynomial.natDegree_mul_le (add_le_add (hlin_deg' _ _) (hlin_deg'' _ _))
  have hmul_c4 : ∀ (p r : Polynomial K), p.natDegree ≤ 2 → r.natDegree ≤ 2 →
      (p * r).coeff 4 = p.coeff 2 * r.coeff 2 := fun p r hp hr => by
    have := poly_prod_coeff_top (Finset.univ : Finset (Fin 2)) (fun j => if j = 0 then p else r) (fun _ => 2)
      (fun j _ => by fin_cases j <;> assumption)
    simpa [Fin.prod_univ_two, Fin.sum_univ_two] using this
  have hcLt : ∀ k ∈ sLt, (fLt k).coeff 4 = -q := fun k _ => by
    change ((Polynomial.C (y' k) - Polynomial.C (q * (y' k)⁻¹) * Polynomial.X ^ 2) *
      (Polynomial.C (y' k) * Polynomial.X ^ 2 - Polynomial.C (q * (y' k)⁻¹))).coeff 4 = -q
    rw [hmul_c4 _ _ (hlin_deg' _ _) (hlin_deg'' _ _), hlin_c1, hlin_c2]; field_simp [hy'_ne k]
  have hdGt : ∀ k ∈ sGt, (fGt k).natDegree ≤ 4 := fun k _ => by
    dsimp [fGt]; cases b₀
    · exact le_trans Polynomial.natDegree_mul_le (add_le_add (hlin_deg'' _ _) (hlin_deg'' _ _))
    · exact le_trans Polynomial.natDegree_mul_le (add_le_add (hlin_deg' _ _) (hlin_deg' _ _))
  have hcGt : ∀ k ∈ sGt, (fGt k).coeff 4 = if b₀ then q ^ 2 else 1 := fun k _ => by
    dsimp [fGt]
    by_cases hb : b₀ = true
    · rw [if_pos hb, if_pos hb, hmul_c4 _ _ (hlin_deg' _ _) (hlin_deg' _ _), hlin_c1, hlin_c1]; field_simp [hy'_ne k]
    · rw [if_neg hb, if_neg hb, hmul_c4 _ _ (hlin_deg'' _ _) (hlin_deg'' _ _), hlin_c2, hlin_c2]; simp [hy'_ne k]
  have hdeg_pLt := poly_prod_natDegree_le sLt fLt (fun _ => 4) hdLt
  have hdeg_pGt := poly_prod_natDegree_le sGt fGt (fun _ => 4) hdGt
  simp only [Finset.sum_const, smul_eq_mul, hcardLt, hcardGt] at hdeg_pLt hdeg_pGt
  have hmul2 := poly_prod_coeff_top (Finset.univ : Finset (Fin 2))
    (fun j => if j = 0 then ∏ k ∈ sLt, fLt k else ∏ k ∈ sGt, fGt k)
    (fun j => if j = 0 then i₀.val * 4 else (n - i₀.val) * 4)
    (fun j _ => by fin_cases j; exact hdeg_pLt; exact hdeg_pGt)
  have hmul2' : ((∏ k ∈ sLt, fLt k) * (∏ k ∈ sGt, fGt k)).coeff (i₀.val * 4 + (n - i₀.val) * 4) =
      (∏ k ∈ sLt, fLt k).coeff (i₀.val * 4) * (∏ k ∈ sGt, fGt k).coeff ((n - i₀.val) * 4) := by
    simpa [Fin.prod_univ_two, Fin.sum_univ_two] using hmul2
  have hc_pLt := poly_prod_coeff_top sLt fLt (fun _ => 4) hdLt
  have hc_pGt := poly_prod_coeff_top sGt fGt (fun _ => 4) hdGt
  simp only [Finset.sum_const, smul_eq_mul, hcardLt, hcardGt] at hc_pLt hc_pGt
  have htot : i₀.val * 4 + (n - i₀.val) * 4 = 4 * n := by have := i₀.isLt; omega
  refine ⟨?_, ?_⟩
  · change (Polynomial.C _ * (∏ k ∈ sLt, fLt k) * (∏ k ∈ sGt, fGt k)).natDegree ≤ 4 * n
    refine le_trans Polynomial.natDegree_mul_le ?_
    refine le_trans (add_le_add Polynomial.natDegree_mul_le hdeg_pGt) ?_
    rw [Polynomial.natDegree_C, zero_add]; omega
  · change (Polynomial.C _ * (∏ k ∈ sLt, fLt k) * (∏ k ∈ sGt, fGt k)).coeff (4 * n) = _
    rw [mul_assoc, Polynomial.coeff_C_mul, ← htot, hmul2', hc_pLt, hc_pGt,
      Finset.prod_congr rfl hcLt, Finset.prod_congr rfl hcGt,
      Finset.prod_const, Finset.prod_const, hcardLt, hcardGt, macD_lhs_eq q z' hz' (p', s')]
    cases b₀ <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_one, ← pow_mul] <;> ring

lemma insSignedEquiv_weylD_iff {n : ℕ} (i₀ : Fin (n + 1)) (b₀ : Bool)
    (p' : Equiv.Perm (Fin n)) (s' : Fin n → Bool) :
    (insPerm i₀ p', insBool i₀ b₀ s') ∈ weylD (n + 1) ↔
      if b₀ then ¬ Even (Finset.univ.filter (fun i : Fin n => s' i = true)).card
      else Even (Finset.univ.filter (fun i : Fin n => s' i = true)).card := by
  simp only [weylD, Finset.mem_filter, Finset.mem_univ, true_and, negCount_insBool]
  cases b₀ <;> simp [Nat.even_iff] <;> omega

lemma macdonaldD_identity {K : Type*} [Field K] [CharZero K] (n : ℕ) (q : K) (z : Fin n → K)
    (hz : ∀ i : Fin n, z i ≠ 0) :
    (∑ w ∈ weylD n,
        (signD w : K) * ∏ α ∈ posRootsD n, (evalRoot z (signedAct w α) - q * (evalRoot z (signedAct w α))⁻¹)) =
      (∑ w ∈ weylD n, q ^ lengthD w) *
        ∏ α ∈ posRootsD n, (evalRoot z α - (evalRoot z α)⁻¹) := by
  classical
  induction n with
  | zero =>
    have hw : weylD 0 = {(1, fun _ => false)} := by
      ext ⟨p, s⟩; simp [weylD, Equiv.ext_iff, funext_iff]
    simp [hw, posRootsD, pairsLt, signD, lengthD]
  | succ n ih =>
    cases n with
    | zero =>
      have hw : weylD 1 = {(1, fun _ => false)} := by
        ext ⟨p, s⟩; simp only [weylD, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hev
          have hp : p = 1 := Equiv.ext fun i => Fin.ext (by omega)
          have hle : (Finset.univ.filter (fun i : Fin 1 => s i = true)).card ≤ 1 := by
            simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin 1 => s i = true))
          rw [Nat.even_iff] at hev
          have h0 : Finset.univ.filter (fun i : Fin 1 => s i = true) = ∅ := Finset.card_eq_zero.mp (by omega)
          refine Prod.ext hp (funext fun i => ?_)
          by_contra hs
          have hmem : i ∈ Finset.univ.filter (fun j : Fin 1 => s j = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases hb : s i <;> simp_all⟩
          rw [h0] at hmem; exact absurd hmem (Finset.notMem_empty _)
        · intro h; rw [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp [Finset.filter_false]
      have hp : pairsLt 1 = ∅ := by ext ⟨a, b⟩; simp [pairsLt]
      simp [hw, posRootsD, hp, signD, lengthD]
    | succ m =>
      let n1 := m + 1
      have hflip_inv : ∀ (u : Fin n1 → K), (∀ k, u k ≠ 0) → ∀ a : Fin n1,
          (∏ α ∈ posRootsD n1, (evalRoot (Function.update u a (u a)⁻¹) α - (evalRoot (Function.update u a (u a)⁻¹) α)⁻¹)) =
            ∏ α ∈ posRootsD n1, (evalRoot u α - (evalRoot u α)⁻¹) := fun u hu a => by
        let u' := Function.update u a (u a)⁻¹
        have hu' : ∀ k, u' k ≠ 0 := fun k => by
          by_cases hk : k = a
          · subst hk; simp [u', hu k]
          · simp [u', hk, hu k]
        rw [show (∏ α ∈ posRootsD n1, (evalRoot u' α - (evalRoot u' α)⁻¹)) =
            ∏ ij ∈ pairsLt n1, ((u' ij.1 * (u' ij.2)⁻¹ - u' ij.2 * (u' ij.1)⁻¹) *
              (u' ij.1 * u' ij.2 - (u' ij.1 * u' ij.2)⁻¹)) by
              have h := macD_lhs_eq (1 : K) u' hu' (1, fun _ => false)
              have hact : ∀ α : Fin n1 → ℤ, signedAct (1, fun _ => false) α = α := fun α => by funext k; simp [signedAct]; rfl
              rw [Finset.prod_mul_distrib]; simpa [hact] using h,
          show (∏ α ∈ posRootsD n1, (evalRoot u α - (evalRoot u α)⁻¹)) =
            ∏ ij ∈ pairsLt n1, ((u ij.1 * (u ij.2)⁻¹ - u ij.2 * (u ij.1)⁻¹) *
              (u ij.1 * u ij.2 - (u ij.1 * u ij.2)⁻¹)) by
              have h := macD_lhs_eq (1 : K) u hu (1, fun _ => false)
              have hact : ∀ α : Fin n1 → ℤ, signedAct (1, fun _ => false) α = α := fun α => by funext k; simp [signedAct]; rfl
              rw [Finset.prod_mul_distrib]; simpa [hact] using h]
        refine Finset.prod_congr rfl fun ij hij => ?_
        have hne : ij.1 ≠ ij.2 := ne_of_lt (Finset.mem_filter.mp hij).2
        by_cases h1 : ij.1 = a
        · have h2 : ij.2 ≠ a := h1 ▸ hne.symm
          simp [u', h1, h2]; field_simp [hu a, hu ij.2]; ring
        · by_cases h2 : ij.2 = a
          · simp [u', h1, h2]; field_simp [hu a, hu ij.1]
          · simp [u', h1, h2]
      have hodd_sum : ∀ (u : Fin n1 → K), (∀ k, u k ≠ 0) →
          (∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n1) × (Fin n1 → Bool) =>
              ¬ Even (Finset.univ.filter (fun i : Fin n1 => w.2 i = true)).card),
            (signD w : K) * ∏ α ∈ posRootsD n1, (evalRoot u (signedAct w α) - q * (evalRoot u (signedAct w α))⁻¹)) =
          (∑ w ∈ weylD n1, q ^ lengthD w) *
            ∏ α ∈ posRootsD n1, (evalRoot u α - (evalRoot u α)⁻¹) := fun u hu => by
        let a : Fin n1 := Fin.last m
        let u' : Fin n1 → K := Function.update u a (u a)⁻¹
        have hu' : ∀ k, u' k ≠ 0 := fun k => by by_cases hk : k = a; subst hk; simp [u', hu a]; simp [u', hk, hu k]
        let flip : Equiv.Perm (Fin n1) × (Fin n1 → Bool) → Equiv.Perm (Fin n1) × (Fin n1 → Bool) :=
          fun w => (w.1, fun i => Bool.xor (w.2 i) (decide (w.1 i = a)))
        have hcard_flip : ∀ s : Fin n1 → Bool, ∀ j : Fin n1,
            Even (Finset.univ.filter (fun i : Fin n1 => Bool.xor (s i) (decide (i = j)) = true)).card ↔
              ¬ Even (Finset.univ.filter (fun i : Fin n1 => s i = true)).card := fun s j => by
          let A := Finset.univ.filter (fun i : Fin n1 => s i = true)
          by_cases hj : s j = true
          · have heq : Finset.univ.filter (fun i : Fin n1 => Bool.xor (s i) (decide (i = j)) = true) = A.erase j := by
              ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              by_cases hi : i = j
              · subst hi; simp [hj]
              · simp [hi]
            have hmem : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
            have hc := Finset.card_erase_of_mem hmem
            have hp : 0 < A.card := Finset.card_pos.mpr ⟨j, hmem⟩
            rw [heq, hc]; dsimp only [A] at hp ⊢; rw [Nat.even_iff, Nat.even_iff]; omega
          · have heq : Finset.univ.filter (fun i : Fin n1 => Bool.xor (s i) (decide (i = j)) = true) = insert j A := by
              ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hi : i = j
              · subst hi; simp [hj]
              · simp [hi]
            have hnm : j ∉ A := by simp [A, hj]
            rw [heq, Finset.card_insert_of_notMem hnm]; dsimp only [A]; rw [Nat.even_iff, Nat.even_iff]; omega
        have hbij : (∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n1) × (Fin n1 → Bool) =>
              ¬ Even (Finset.univ.filter (fun i : Fin n1 => w.2 i = true)).card),
            (signD w : K) * ∏ α ∈ posRootsD n1, (evalRoot u (signedAct w α) - q * (evalRoot u (signedAct w α))⁻¹)) =
          ∑ w ∈ weylD n1,
            (signD w : K) * ∏ α ∈ posRootsD n1, (evalRoot u' (signedAct w α) - q * (evalRoot u' (signedAct w α))⁻¹) := by
          refine Finset.sum_bij (fun w _ => flip w)
            (fun w hw => by
              simp only [weylD, Finset.mem_filter, Finset.mem_univ, true_and, flip]
              have hcomp : (Finset.univ.filter (fun i : Fin n1 => Bool.xor (w.2 i) (decide (w.1 i = a)) = true)).card =
                  (Finset.univ.filter (fun k : Fin n1 => Bool.xor (w.2 (w.1.symm k)) (decide (k = a)) = true)).card :=
                Finset.card_bij (fun i _ => w.1 i)
                  (fun i hi => by simpa using hi)
                  (fun _ _ _ _ h => w.1.injective h)
                  (fun k hk => ⟨w.1.symm k, by simpa using hk, Equiv.apply_symm_apply w.1 k⟩)
              rw [hcomp, hcard_flip]
              have hcomp2 : (Finset.univ.filter (fun k : Fin n1 => w.2 (w.1.symm k) = true)).card =
                  (Finset.univ.filter (fun i : Fin n1 => w.2 i = true)).card :=
                Finset.card_bij (fun k _ => w.1.symm k)
                  (fun k hk => by simpa using hk)
                  (fun _ _ _ _ h => w.1.symm.injective h)
                  (fun i hi => ⟨w.1 i, by simpa using hi, Equiv.symm_apply_apply w.1 i⟩)
              rw [hcomp2]; exact (Finset.mem_filter.mp hw).2)
            (fun w1 _ w2 _ h => by
              have h1 := (Prod.mk.inj h).1
              have h2 := (Prod.mk.inj h).2
              refine Prod.ext h1 (funext fun i => ?_)
              have hi := congrFun h2 i
              rw [h1] at hi
              cases hb1 : w1.2 i <;> cases hb2 : w2.2 i <;> cases hd : decide (w2.1 i = a) <;> simp_all)
            (fun w hw => by
              refine ⟨flip w, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, flip]
                have hcomp : (Finset.univ.filter (fun i : Fin n1 => Bool.xor (w.2 i) (decide (w.1 i = a)) = true)).card =
                    (Finset.univ.filter (fun k : Fin n1 => Bool.xor (w.2 (w.1.symm k)) (decide (k = a)) = true)).card :=
                  Finset.card_bij (fun i _ => w.1 i)
                    (fun i hi => by simpa using hi)
                    (fun _ _ _ _ h => w.1.injective h)
                    (fun k hk => ⟨w.1.symm k, by simpa using hk, Equiv.apply_symm_apply w.1 k⟩)
                rw [hcomp, hcard_flip]
                have hcomp2 : (Finset.univ.filter (fun k : Fin n1 => w.2 (w.1.symm k) = true)).card =
                    (Finset.univ.filter (fun i : Fin n1 => w.2 i = true)).card :=
                  Finset.card_bij (fun k _ => w.1.symm k)
                    (fun k hk => by simpa using hk)
                    (fun _ _ _ _ h => w.1.symm.injective h)
                    (fun i hi => ⟨w.1 i, by simpa using hi, Equiv.symm_apply_apply w.1 i⟩)
                rw [hcomp2]; exact not_not.mpr (Finset.mem_filter.mp hw).2
              · refine Prod.ext rfl (funext fun i => by dsimp [flip]; cases w.2 i <;> cases decide (w.1 i = a) <;> rfl))
            (fun w _ => by
              change (signD w : K) * _ = (signD (flip w) : K) * _
              have hs : signD (flip w) = signD w := rfl
              rw [hs]; congr 1
              rw [macD_lhs_eq q u hu w, macD_lhs_eq q u' hu' (flip w)]
              have hy : ∀ i : Fin n1, (if w.2 i then (u (w.1 i))⁻¹ else u (w.1 i)) =
                  (if (flip w).2 i then (u' ((flip w).1 i))⁻¹ else u' ((flip w).1 i)) := fun i => by
                dsimp [flip, u']
                by_cases hi : w.1 i = a
                · simp only [hi, Function.update_self, decide_true, Bool.xor_true]
                  cases w.2 i <;> simp
                · simp [hi]
              simp_rw [hy])
        rw [hbij, ih u' hu', hflip_inv u hu a]
      have hneg_coord : ∀ (v : Fin (n1 + 1) → K), (∀ k, v k ≠ 0) → ∀ a : Fin (n1 + 1),
          (∑ w ∈ weylD (n1 + 1), (signD w : K) * ∏ α ∈ posRootsD (n1 + 1),
            (evalRoot (Function.update v a (-v a)) (signedAct w α) -
              q * (evalRoot (Function.update v a (-v a)) (signedAct w α))⁻¹)) =
          (∑ w ∈ weylD (n1 + 1), (signD w : K) * ∏ α ∈ posRootsD (n1 + 1),
            (evalRoot v (signedAct w α) - q * (evalRoot v (signedAct w α))⁻¹)) := fun v hv a => by
        refine Finset.sum_congr rfl fun w _ => congrArg _ ?_
        have hsign_fac : ∀ α ∈ posRootsD (n1 + 1),
            (evalRoot (Function.update v a (-v a)) (signedAct w α) -
              q * (evalRoot (Function.update v a (-v a)) (signedAct w α))⁻¹) =
            ((-1 : K) ^ (signedAct w α a)) * (evalRoot v (signedAct w α) - q * (evalRoot v (signedAct w α))⁻¹) := fun α _ => by
          have hf : evalRoot (Function.update v a (-v a)) (signedAct w α) =
              ((-1 : K) ^ (signedAct w α a)) * evalRoot v (signedAct w α) := by
            dsimp [evalRoot]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
              Function.update_self, show -v a = (-1 : K) * v a by ring, mul_zpow, mul_assoc]
            congr 1; congr 1
            exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
          rw [hf, mul_inv, show ((-1 : K) ^ (signedAct w α a))⁻¹ = (-1 : K) ^ (signedAct w α a) by
            rw [← zpow_neg]; rcases Int.even_or_odd (signedAct w α a) with he | ho
            · rw [he.neg_one_zpow, he.neg.neg_one_zpow]
            · rw [ho.neg_one_zpow, ho.neg.neg_one_zpow]]; ring
        rw [Finset.prod_congr rfl hsign_fac, Finset.prod_mul_distrib]
        suffices hp1 : ∏ α ∈ posRootsD (n1 + 1), (-1 : K) ^ (signedAct w α a) = 1 by rw [hp1, one_mul]
        let j0 := w.1.symm a
        rw [posRootsD_prod]
        have h23 : ∀ sgn : ℤ, (sgn = 1 ∨ sgn = -1) →
            ∏ ij ∈ pairsLt (n1 + 1), (-1 : K) ^ (signedAct w (fun k => stdE ij.1 k + sgn * stdE ij.2 k) a) =
              (-1 : K) ^ n1 := fun sgn hsgn => by
          have hterm : ∀ ij ∈ pairsLt (n1 + 1),
              (-1 : K) ^ (signedAct w (fun k => stdE ij.1 k + sgn * stdE ij.2 k) a) =
                if ij.1 = j0 ∨ ij.2 = j0 then -1 else 1 := fun ij hij => by
            have hne : ij.1 ≠ ij.2 := ne_of_lt (Finset.mem_filter.mp hij).2
            dsimp [signedAct, stdE, j0]
            by_cases ha1 : ij.1 = w.1.symm a
            · have ha2 : w.1.symm a ≠ ij.2 := ha1 ▸ hne
              rw [if_pos (Or.inl ha1), if_pos ha1.symm, if_neg ha2]; cases w.2 (w.1.symm a) <;> simp
            · by_cases ha2 : ij.2 = w.1.symm a
              · rw [if_pos (Or.inr ha2), if_neg (Ne.symm ha1), if_pos ha2.symm]
                rcases hsgn with rfl | rfl <;> (generalize w.2 (w.1.symm a) = b; cases b <;> simp)
              · conv_rhs => rw [if_neg (fun h => h.elim ha1 ha2)]
                rw [if_neg (Ne.symm ha1), if_neg (Ne.symm ha2)]
                generalize w.2 (w.1.symm a) = b; cases b <;> simp
          rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          congr 1
          rw [show (pairsLt (n1 + 1)).filter (fun ij => ij.1 = j0 ∨ ij.2 = j0) =
            ((Finset.univ.filter (· < j0)).image fun x => (x, j0)) ∪
            ((Finset.univ.filter (j0 < ·)).image fun x => (j0, x)) by
              ext ⟨x, y⟩; simp only [pairsLt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                true_and, Finset.mem_union, Finset.mem_image]
              constructor
              · rintro ⟨hlt, rfl | rfl⟩
                · exact Or.inr ⟨y, hlt, rfl⟩
                · exact Or.inl ⟨x, hlt, rfl⟩
              · rintro (⟨a, ha, heq⟩ | ⟨b, hb, heq⟩)
                · cases heq; exact ⟨ha, Or.inr rfl⟩
                · cases heq; exact ⟨hb, Or.inl rfl⟩,
            Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 => by
              rcases Finset.mem_image.mp h1 with ⟨x, hx, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨y, _, heq⟩
              exact lt_irrefl j0 ((Prod.mk.inj heq).1 ▸ (Finset.mem_filter.mp hx).2)),
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            card_filter_lt_fin, card_filter_gt_fin]
          have := j0.isLt; omega
        have h2 := h23 (-1) (Or.inr rfl); have h3 := h23 1 (Or.inl rfl)
        simp only [neg_one_mul, ← sub_eq_add_neg, one_mul] at h2 h3
        rw [h2, h3, ← mul_pow]; norm_num
      have hvanish_bad : ∀ u : Fin (n1 + 1) → K, (∀ i, u i ≠ 0) →
          ¬ (∀ i j : Fin (n1 + 1), i ≠ j → u i ^ 2 ≠ u j ^ 2 ∧ u i ^ 2 * u j ^ 2 ≠ 1) →
          (∑ w ∈ weylD (n1 + 1),
            (signD w : K) * ∏ α ∈ posRootsD (n1 + 1), (evalRoot u (signedAct w α) - q * (evalRoot u (signedAct w α))⁻¹)) = 0 ∧
          (∏ α ∈ posRootsD (n1 + 1), (evalRoot u α - (evalRoot u α)⁻¹)) = 0 := by
        intro u hu hbad; push Not at hbad
        obtain ⟨i, j, hij, hrel⟩ := hbad
        have hu_eq : u i = u j ∨ u i = -u j ∨ u i * u j = 1 ∨ u i * u j = -1 := by
          by_cases hs : u i ^ 2 = u j ^ 2
          · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
          · have hm : (u i * u j) ^ 2 = 1 := by linear_combination hrel hs
            rcases sq_eq_one_iff.mp hm with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
        let τ0 : Equiv.Perm (Fin (n1 + 1)) × (Fin (n1 + 1) → Bool) := (Equiv.swap i j, fun _ => false)
        have hτ0 : τ0 ∈ weylD (n1 + 1) := by simp [weylD, τ0]
        have hsτ0 : (signD τ0 : K) = -1 := by simp [signD, τ0, Equiv.Perm.sign_swap hij]
        let τ2 : Equiv.Perm (Fin (n1 + 1)) × (Fin (n1 + 1) → Bool) := (Equiv.swap i j, fun k => k = i || k = j)
        have hτ2 : τ2 ∈ weylD (n1 + 1) := by
          simp only [weylD, τ2, Finset.mem_filter, Finset.mem_univ, true_and]
          have hset : Finset.univ.filter (fun k : Fin (n1 + 1) => (decide (k = i) || decide (k = j)) = true) = {i, j} := by
            ext k; simp [Bool.or_eq_true, decide_eq_true_eq]
          rw [show (Finset.univ.filter (fun k : Fin (n1 + 1) => (decide (k = i) || decide (k = j)) = true)) = {i, j} from hset, Finset.card_pair hij]
          exact even_two
        have hsτ2 : (signD τ2 : K) = -1 := by dsimp [signD, τ2]; rw [Equiv.Perm.sign_swap hij]; norm_num
        rcases hu_eq with heq | heq | heq | heq
        · have huτ : ∀ k, (if τ0.2 k then (u (τ0.1 k))⁻¹ else u (τ0.1 k)) = u k := fun k => by
            dsimp [τ0]
            by_cases ha : k = i
            · subst ha; simp [heq.symm]
            · by_cases hb : k = j
              · subst hb; simp [heq]
              · simp [Equiv.swap_apply_of_ne_of_ne ha hb]
          have halt := macD_alt q u hu τ0 hτ0
          simp only [huτ, hsτ0] at halt
          refine ⟨(mul_eq_zero.mp (by linear_combination halt : (2 : K) * _ = 0)).resolve_left two_ne_zero, ?_⟩
          rw [posRootsD_prod]; refine mul_eq_zero_of_left ?_ _
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact Finset.prod_eq_zero (i := (i, j))
              (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hlt⟩)
              (by rw [evalRoot_sub hu, evalRoot_stdE, evalRoot_stdE, heq]; simp [hu j])
          · exact Finset.prod_eq_zero (i := (j, i))
              (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ i⟩, hgt⟩)
              (by rw [evalRoot_sub hu, evalRoot_stdE, evalRoot_stdE, heq]; simp [hu j])
        · let u' := Function.update u i (u j)
          have hu'_nz : ∀ k, u' k ≠ 0 := fun k => by
            by_cases hk : k = i
            · subst hk; simp [u', hu j]
            · simp [u', hk, hu k]
          have heq_upd : Function.update u' i (-u' i) = u := by
            funext k; by_cases hk : k = i
            · subst hk; simp [u', heq]
            · simp [u', hk]
          have huτ : ∀ k, (if τ0.2 k then (u' (τ0.1 k))⁻¹ else u' (τ0.1 k)) = u' k := fun k => by
            dsimp [τ0]
            by_cases ha : k = i
            · subst ha; simp [u', hij.symm]
            · by_cases hb : k = j
              · subst hb; simp [u', ha]
              · simp [u', ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]
          have halt := macD_alt q u' hu'_nz τ0 hτ0
          simp only [huτ, hsτ0] at halt
          have hL1 := (mul_eq_zero.mp (by linear_combination halt : (2 : K) * _ = 0)).resolve_left two_ne_zero
          have hneg := hneg_coord u' hu'_nz i; rw [heq_upd, hL1] at hneg
          refine ⟨hneg, ?_⟩
          rw [posRootsD_prod]; refine mul_eq_zero_of_left ?_ _
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact Finset.prod_eq_zero (i := (i, j))
              (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hlt⟩)
              (by rw [evalRoot_sub hu, evalRoot_stdE, evalRoot_stdE, heq]; field_simp [hu j]; norm_num)
          · exact Finset.prod_eq_zero (i := (j, i))
              (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ i⟩, hgt⟩)
              (by rw [evalRoot_sub hu, evalRoot_stdE, evalRoot_stdE, heq]; field_simp [hu j]; norm_num)
        · have huτ : ∀ k, (if τ2.2 k then (u (τ2.1 k))⁻¹ else u (τ2.1 k)) = u k := fun k => by
            dsimp [τ2]; by_cases ha : k = i
            · subst ha; simp; field_simp [hu k, hu j]; linear_combination heq.symm
            · by_cases hb : k = j
              · subst hb; simp; field_simp [hu k, hu i]; linear_combination heq.symm
              · simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]
          have halt := macD_alt q u hu τ2 hτ2
          simp only [huτ, hsτ2] at halt
          refine ⟨(mul_eq_zero.mp (by linear_combination halt : (2 : K) * _ = 0)).resolve_left two_ne_zero, ?_⟩
          rw [posRootsD_prod]; refine mul_eq_zero_of_right _ ?_
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact Finset.prod_eq_zero (i := (i, j))
              (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hlt⟩)
              (by rw [evalRoot_add hu, evalRoot_stdE, evalRoot_stdE, heq]; norm_num)
          · exact Finset.prod_eq_zero (i := (j, i))
              (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ i⟩, hgt⟩)
              (by rw [evalRoot_add hu, evalRoot_stdE, evalRoot_stdE, mul_comm, heq]; norm_num)
        · let u' := Function.update u i (-u i)
          have hu'_nz : ∀ k, u' k ≠ 0 := fun k => by
            by_cases hk : k = i
            · subst hk; simp [u', hu k]
            · simp [u', hk, hu k]
          have huτ : ∀ k, (if τ2.2 k then (u' (τ2.1 k))⁻¹ else u' (τ2.1 k)) = u' k := fun k => by
            dsimp [τ2]; by_cases ha : k = i
            · subst ha; simp only [Bool.true_or, decide_true, ↓reduceIte, Equiv.swap_apply_left, Function.update_of_ne hij.symm, Function.update_self, u']
              exact inv_eq_of_mul_eq_one_right (by linear_combination -heq)
            · by_cases hb : k = j
              · subst hb; simp only [Bool.or_true, decide_true, ↓reduceIte, Equiv.swap_apply_right, Function.update_self, Function.update_of_ne hij.symm, u']
                exact inv_eq_of_mul_eq_one_right (by linear_combination -heq)
              · simp [u', ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]
          have halt := macD_alt q u' hu'_nz τ2 hτ2
          simp only [huτ, hsτ2] at halt
          have hL1 := (mul_eq_zero.mp (by linear_combination halt : (2 : K) * _ = 0)).resolve_left two_ne_zero
          have hneg := hneg_coord u hu i; rw [show Function.update u i (-u i) = u' from rfl, hL1] at hneg
          refine ⟨hneg.symm, ?_⟩
          rw [posRootsD_prod]; refine mul_eq_zero_of_right _ ?_
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact Finset.prod_eq_zero (i := (i, j))
              (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hlt⟩)
              (by rw [evalRoot_add hu, evalRoot_stdE, evalRoot_stdE, heq]; norm_num)
          · exact Finset.prod_eq_zero (i := (j, i))
              (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ i⟩, hgt⟩)
              (by rw [evalRoot_add hu, evalRoot_stdE, evalRoot_stdE, mul_comm, heq]; norm_num)
      have hdenomD_perm : ∀ (σ : Equiv.Perm (Fin (n1 + 1))) (u : Fin (n1 + 1) → K), (∀ i, u i ≠ 0) →
          (∏ α ∈ posRootsD (n1 + 1), (evalRoot (u ∘ σ) α - (evalRoot (u ∘ σ) α)⁻¹)) =
            ((Equiv.Perm.sign σ : ℤ) : K) * ∏ α ∈ posRootsD (n1 + 1), (evalRoot u α - (evalRoot u α)⁻¹) := fun σ u hu => by
        have hfac : ∀ v : Fin (n1 + 1) → K, (∀ i, v i ≠ 0) →
            (∏ α ∈ posRootsD (n1 + 1), (evalRoot v α - (evalRoot v α)⁻¹)) =
              (∏ ij ∈ pairsLt (n1 + 1), (v ij.1 * (v ij.2)⁻¹ - v ij.2 * (v ij.1)⁻¹)) *
              (∏ ij ∈ pairsLt (n1 + 1), (v ij.1 * v ij.2 - (v ij.1 * v ij.2)⁻¹)) := fun v hv => by
          have h := macD_lhs_eq (1 : K) v hv (1, fun _ => false)
          have hact : ∀ α : Fin (n1 + 1) → ℤ, signedAct (1, fun _ => false) α = α := fun α => by funext k; simp [signedAct]; rfl
          simpa [hact] using h
        have hinv3 : (∏ ij ∈ pairsLt (n1 + 1), (u (σ ij.1) * u (σ ij.2) - (u (σ ij.1) * u (σ ij.2))⁻¹)) =
            ∏ ij ∈ pairsLt (n1 + 1), (u ij.1 * u ij.2 - (u ij.1 * u ij.2)⁻¹) :=
          Finset.prod_bij (fun ij _ => if σ ij.1 < σ ij.2 then (σ ij.1, σ ij.2) else (σ ij.2, σ ij.1))
            (fun ij hij => by
              have hne : σ ij.1 ≠ σ ij.2 := fun h => ne_of_lt (Finset.mem_filter.mp hij).2 (σ.injective h)
              split_ifs with h
              · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, lt_of_le_of_ne (not_lt.mp h) hne.symm⟩)
            (fun a ha b hb heq => by
              have ha' : a.1 < a.2 := (Finset.mem_filter.mp ha).2
              have hb' : b.1 < b.2 := (Finset.mem_filter.mp hb).2
              split_ifs at heq with h1 h2
              · exact Prod.ext (σ.injective (Prod.mk.inj heq).1) (σ.injective (Prod.mk.inj heq).2)
              · have := σ.injective (Prod.mk.inj heq).1; have := σ.injective (Prod.mk.inj heq).2; omega
              · have := σ.injective (Prod.mk.inj heq).1; have := σ.injective (Prod.mk.inj heq).2; omega
              · exact Prod.ext (σ.injective (Prod.mk.inj heq).2) (σ.injective (Prod.mk.inj heq).1))
            (fun y hy => by
              have hy' : y.1 < y.2 := (Finset.mem_filter.mp hy).2
              by_cases hlt : σ.symm y.1 < σ.symm y.2
              · exact ⟨(σ.symm y.1, σ.symm y.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩, by simp [hy']⟩
              · have hne : σ.symm y.1 ≠ σ.symm y.2 := fun h => ne_of_lt hy' (σ.symm.injective h)
                exact ⟨(σ.symm y.2, σ.symm y.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩, by simp [not_lt_of_gt hy']⟩)
            (fun ij _ => by split_ifs <;> ring)
        have hvd_eq : ∀ v : Fin (n1 + 1) → K, (∀ i, v i ≠ 0) →
            (∏ ij ∈ pairsLt (n1 + 1), (v ij.1 * (v ij.2)⁻¹ - v ij.2 * (v ij.1)⁻¹)) =
              (-1 : K) ^ (pairsLt (n1 + 1)).card *
                ((∏ i : Fin (n1 + 1), (v i)⁻¹) ^ n1 * (Matrix.vandermonde (fun i => v i ^ 2)).det) := fun v hv => by
          rw [Matrix.det_vandermonde]
          have hcard_lt : ∀ i : Fin (n1 + 1),
              (Finset.univ.filter (fun j : Fin (n1 + 1) => i < j)).card + (Finset.univ.filter (fun j : Fin (n1 + 1) => j < i)).card = n1 := fun i => by
            rw [card_filter_gt_fin, card_filter_lt_fin]; have := i.isLt; omega
          have hpow : (∏ i : Fin (n1 + 1), (v i)⁻¹) ^ n1 = ∏ ij ∈ pairsLt (n1 + 1), (v ij.1 * v ij.2)⁻¹ := by
            rw [show (∏ ij ∈ pairsLt (n1 + 1), (v ij.1 * v ij.2)⁻¹) =
                (∏ ij ∈ pairsLt (n1 + 1), (v ij.1)⁻¹) * (∏ ij ∈ pairsLt (n1 + 1), (v ij.2)⁻¹) by
              rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => mul_inv _ _]
            have hA : (∏ ij ∈ pairsLt (n1 + 1), (v ij.1)⁻¹) =
                ∏ i : Fin (n1 + 1), (v i)⁻¹ ^ (Finset.univ.filter (fun j : Fin (n1 + 1) => i < j)).card := by
              rw [show pairsLt (n1 + 1) = (Finset.univ : Finset (Fin (n1 + 1))).biUnion (fun i => (Finset.univ.filter (i < ·)).image fun j => (i, j)) by ext ⟨i, j⟩; simp [pairsLt]]
              rw [Finset.prod_biUnion (fun i1 _ i2 _ hne => Finset.disjoint_left.mpr fun x h1 h2 => by
                rcases Finset.mem_image.mp h1 with ⟨j1, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨j2, _, heq⟩; exact hne (Prod.mk.inj heq).1.symm)]
              exact Finset.prod_congr rfl fun i _ => by rw [Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]; dsimp only; exact Finset.prod_const _
            have hB : (∏ ij ∈ pairsLt (n1 + 1), (v ij.2)⁻¹) =
                ∏ i : Fin (n1 + 1), (v i)⁻¹ ^ (Finset.univ.filter (fun j : Fin (n1 + 1) => j < i)).card := by
              rw [show pairsLt (n1 + 1) = (Finset.univ : Finset (Fin (n1 + 1))).biUnion (fun j => (Finset.univ.filter (· < j)).image fun i => (i, j)) by ext ⟨i, j⟩; simp [pairsLt]]
              rw [Finset.prod_biUnion (fun j1 _ j2 _ hne => Finset.disjoint_left.mpr fun x h1 h2 => by
                rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨i2, _, heq⟩; exact hne (Prod.mk.inj heq).2.symm)]
              exact Finset.prod_congr rfl fun j _ => by rw [Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]; dsimp only; exact Finset.prod_const _
            rw [hA, hB, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
            exact Finset.prod_congr rfl fun i _ => by rw [← pow_add, hcard_lt i]
          have hvd : (∏ i : Fin (n1 + 1), ∏ j ∈ Finset.Ioi i, (v j ^ 2 - v i ^ 2)) =
              ∏ ij ∈ pairsLt (n1 + 1), (v ij.2 ^ 2 - v ij.1 ^ 2) := by
            rw [show pairsLt (n1 + 1) = (Finset.univ : Finset (Fin (n1 + 1))).biUnion (fun i => (Finset.Ioi i).image fun j => (i, j)) by ext ⟨i, j⟩; simp [pairsLt]]
            rw [Finset.prod_biUnion (fun i1 _ i2 _ hne => Finset.disjoint_left.mpr fun x h1 h2 => by
              rcases Finset.mem_image.mp h1 with ⟨j1, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨j2, _, heq⟩; exact hne (Prod.mk.inj heq).1.symm)]
            exact Finset.prod_congr rfl fun i _ => (Finset.prod_image (f := fun x : Fin _ × Fin _ => v x.2 ^ 2 - v x.1 ^ 2) (fun _ _ _ _ h => (Prod.mk.inj h).2)).symm
          rw [hpow, hvd, ← Finset.prod_mul_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun ij _ => by field_simp [hv ij.1, hv ij.2]; ring
        have hdet_perm : (Matrix.vandermonde (fun i => (u (σ i)) ^ 2)).det =
            ((Equiv.Perm.sign σ : ℤ) : K) * (Matrix.vandermonde (fun i => u i ^ 2)).det := by
          rw [show Matrix.vandermonde (fun i => (u (σ i)) ^ 2) = (Matrix.vandermonde (fun i => u i ^ 2)).submatrix σ id by ext i j; rfl, Matrix.det_permute]
        have hp_inv : (∏ i : Fin (n1 + 1), (u (σ i))⁻¹) = ∏ i : Fin (n1 + 1), (u i)⁻¹ :=
          Equiv.prod_comp σ (fun i => (u i)⁻¹)
        rw [hfac (u ∘ σ) (fun i => hu (σ i)), hfac u hu]; dsimp only [Function.comp_apply]; rw [hinv3]
        have hv1 := hvd_eq (u ∘ σ) (fun i => hu (σ i)); dsimp only [Function.comp_apply] at hv1
        rw [hv1, hvd_eq u hu, hp_inv, hdet_perm]
        ring
      let GoodSD : (Fin n1 → K) → Prop := fun u =>
        (∀ i : Fin n1, u i ≠ 0) ∧ (∀ i : Fin n1, u i ^ 2 ≠ 1 ∧ u i ^ 2 ≠ -1) ∧
        (∀ i j : Fin n1, i ≠ j → u i ^ 2 ≠ u j ^ 2 ∧ u i ^ 2 * u j ^ 2 ≠ 1)
      have hgoodSD : ∀ z' : Fin n1 → K, GoodSD z' → ∀ t0 : K, t0 ≠ 0 →
          (∑ w ∈ weylD (n1 + 1),
              (signD w : K) * ∏ α ∈ posRootsD (n1 + 1),
                (evalRoot (Fin.cons t0 z') (signedAct w α) - q * (evalRoot (Fin.cons t0 z') (signedAct w α))⁻¹)) =
            (∑ w ∈ weylD (n1 + 1), q ^ lengthD w) *
              ∏ α ∈ posRootsD (n1 + 1), (evalRoot (Fin.cons t0 z') α - (evalRoot (Fin.cons t0 z') α)⁻¹) := by
        intro z' hz'G t0 ht0
        have hz' : ∀ k, z' k ≠ 0 := hz'G.1
        let lhsP : Polynomial K :=
          ∑ w ∈ weylD (n1 + 1),
            let inv := (insSignedEquiv n1).symm w
            Polynomial.C (signD w : K) * macD_ins_poly q z' inv.1 inv.2.1 inv.2.2.1 inv.2.2.2
        let rhsP : Polynomial K :=
          Polynomial.C (∑ w ∈ weylD (n1 + 1), q ^ lengthD w) *
            macD_ins_poly 1 z' 0 false 1 (fun _ => false)
        have hev_l : ∀ t : K, t ≠ 0 → lhsP.eval t = t ^ (2 * n1) *
            ∑ w ∈ weylD (n1 + 1),
              (signD w : K) * ∏ α ∈ posRootsD (n1 + 1),
                (evalRoot (Fin.cons t z') (signedAct w α) - q * (evalRoot (Fin.cons t z') (signedAct w α))⁻¹) := fun t ht => by
          simp only [lhsP, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [macD_ins_poly_eval q z' hz' _ _ _ _ ht]
          have hr := (insSignedEquiv n1).right_inv w
          change (insPerm ((insSignedEquiv n1).symm w).1 ((insSignedEquiv n1).symm w).2.2.1,
            insBool ((insSignedEquiv n1).symm w).1 ((insSignedEquiv n1).symm w).2.1 ((insSignedEquiv n1).symm w).2.2.2) = w at hr
          rw [hr]; ring
        have hev_r : ∀ t : K, t ≠ 0 → rhsP.eval t = t ^ (2 * n1) *
            ((∑ w ∈ weylD (n1 + 1), q ^ lengthD w) *
              ∏ α ∈ posRootsD (n1 + 1), (evalRoot (Fin.cons t z') α - (evalRoot (Fin.cons t z') α)⁻¹)) := fun t ht => by
          simp only [rhsP, Polynomial.eval_mul, Polynomial.eval_C]
          rw [macD_ins_poly_eval 1 z' hz' 0 false 1 (fun _ => false) ht]
          have hid : (insPerm (0 : Fin (n1 + 1)) 1, insBool 0 false (fun _ : Fin n1 => false)) = (1, fun _ => false) := by
            refine Prod.ext (Equiv.ext fun i => Fin.cases (by simp [insPerm_apply_self]) (fun k => by
              simpa [Fin.succAbove_zero] using insPerm_apply_succAbove (0 : Fin (n1 + 1)) 1 k) i)
              (funext fun i => Fin.cases (by simp [insBool_self]) (fun k => by
                simpa [Fin.succAbove_zero] using insBool_succAbove (0 : Fin (n1 + 1)) false (fun _ => false) k) i)
          have hact_id : ∀ α : Fin (n1 + 1) → ℤ, signedAct (1, fun _ => false) α = α := fun α => by funext k; simp [signedAct]; rfl
          rw [hid]; simp_rw [hact_id, one_mul]; ring
        have hdeg_l : lhsP.natDegree ≤ 4 * n1 :=
          poly_sum_natDegree_le _ _ _ fun w _ =>
            le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, zero_add]; exact (macD_ins_poly_deg_and_lead q z' hz' _ _ _ _).1)
        have hdeg_r : rhsP.natDegree ≤ 4 * n1 :=
          le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, zero_add]; exact (macD_ins_poly_deg_and_lead 1 z' hz' 0 false 1 (fun _ => false)).1)
        have hlead_l : lhsP.coeff (4 * n1) =
            (1 + q ^ n1) * (∑ k ∈ Finset.range (n1 + 1), q ^ k) *
              ((∑ w ∈ weylD n1, q ^ lengthD w) * ∏ α ∈ posRootsD n1, (evalRoot z' α - (evalRoot z' α)⁻¹)) := by
          simp only [lhsP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
          let S_ins := (Finset.univ : Finset (Fin (n1 + 1) × Bool × Equiv.Perm (Fin n1) × (Fin n1 → Bool))).filter
            (fun t => if t.2.1 then ¬ Even (Finset.univ.filter (fun i : Fin n1 => t.2.2.2 i = true)).card
                      else Even (Finset.univ.filter (fun i : Fin n1 => t.2.2.2 i = true)).card)
          have hbij : (∑ w ∈ weylD (n1 + 1), (signD w : K) * (macD_ins_poly q z' ((insSignedEquiv n1).symm w).1
              ((insSignedEquiv n1).symm w).2.1 ((insSignedEquiv n1).symm w).2.2.1 ((insSignedEquiv n1).symm w).2.2.2).coeff (4 * n1)) =
            ∑ t ∈ S_ins, (signD (insPerm t.1 t.2.2.1, insBool t.1 t.2.1 t.2.2.2) : K) *
              (macD_ins_poly q z' t.1 t.2.1 t.2.2.1 t.2.2.2).coeff (4 * n1) :=
            Finset.sum_bij (fun w _ => (insSignedEquiv n1).symm w)
              (fun w hw => by
                simp only [S_ins, Finset.mem_filter, Finset.mem_univ, true_and]
                have hm := (insSignedEquiv_weylD_iff ((insSignedEquiv n1).symm w).1
                  ((insSignedEquiv n1).symm w).2.1 ((insSignedEquiv n1).symm w).2.2.1 ((insSignedEquiv n1).symm w).2.2.2)
                have hr : (insPerm ((insSignedEquiv n1).symm w).1 ((insSignedEquiv n1).symm w).2.2.1,
                    insBool ((insSignedEquiv n1).symm w).1 ((insSignedEquiv n1).symm w).2.1 ((insSignedEquiv n1).symm w).2.2.2) = w :=
                  (insSignedEquiv n1).right_inv w
                rw [hr] at hm
                exact hm.mp hw)
              (fun _ _ _ _ h => (insSignedEquiv n1).symm.injective h)
              (fun t ht => ⟨insSignedEquiv n1 t,
                (insSignedEquiv_weylD_iff t.1 t.2.1 t.2.2.1 t.2.2.2).mpr (Finset.mem_filter.mp ht).2,
                (insSignedEquiv n1).left_inv t⟩)
              (fun w _ => by
                have hr : (insPerm ((insSignedEquiv n1).symm w).1 ((insSignedEquiv n1).symm w).2.2.1,
                    insBool ((insSignedEquiv n1).symm w).1 ((insSignedEquiv n1).symm w).2.1 ((insSignedEquiv n1).symm w).2.2.2) = w :=
                  (insSignedEquiv n1).right_inv w
                exact congrArg (fun u => (signD u : K) * (macD_ins_poly q z' ((insSignedEquiv n1).symm w).1 ((insSignedEquiv n1).symm w).2.1 ((insSignedEquiv n1).symm w).2.2.1 ((insSignedEquiv n1).symm w).2.2.2).coeff (4 * n1)) hr.symm)
          rw [hbij]
          have hsum_split : (∑ t ∈ S_ins, (signD (insPerm t.1 t.2.2.1, insBool t.1 t.2.1 t.2.2.2) : K) *
              (macD_ins_poly q z' t.1 t.2.1 t.2.2.1 t.2.2.2).coeff (4 * n1)) =
            (∑ i₀ : Fin (n1 + 1), ∑ w' ∈ weylD n1,
              q ^ i₀.val * ((signD w' : K) * ∏ α ∈ posRootsD n1, (evalRoot z' (signedAct w' α) - q * (evalRoot z' (signedAct w' α))⁻¹))) +
            (∑ i₀ : Fin (n1 + 1), ∑ w' ∈ Finset.univ.filter (fun w' : Equiv.Perm (Fin n1) × (Fin n1 → Bool) =>
                ¬ Even (Finset.univ.filter (fun i : Fin n1 => w'.2 i = true)).card),
              q ^ (2 * n1 - i₀.val) * ((signD w' : K) * ∏ α ∈ posRootsD n1, (evalRoot z' (signedAct w' α) - q * (evalRoot z' (signedAct w' α))⁻¹))) := by
            have hpart : S_ins =
                ((Finset.univ : Finset (Fin (n1 + 1))) ×ˢ weylD n1).image (fun p => (p.1, false, p.2.1, p.2.2)) ∪
                ((Finset.univ : Finset (Fin (n1 + 1))) ×ˢ Finset.univ.filter (fun w' : Equiv.Perm (Fin n1) × (Fin n1 → Bool) =>
                  ¬ Even (Finset.univ.filter (fun i : Fin n1 => w'.2 i = true)).card)).image (fun p => (p.1, true, p.2.1, p.2.2)) := by
              ext ⟨i₀, b₀, p', s'⟩; cases b₀ <;> simp [S_ins, weylD]
            rw [hpart, Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
              rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; simp at heq)]
            rw [Finset.sum_image (fun a _ b _ h => by
                rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
                simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, _, rfl, rfl⟩; rfl),
              Finset.sum_image (fun a _ b _ h => by
                rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
                simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, _, rfl, rfl⟩; rfl),
              Finset.sum_product, Finset.sum_product]
            refine congrArg₂ (· + ·) ?_ ?_
            · refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun ⟨p', s'⟩ _ => ?_
              rw [(macD_ins_poly_deg_and_lead q z' hz' i₀ false p' s').2]
              dsimp [signD]; rw [sign_insPerm]; push_cast
              have hneg : ((-1 : K) ^ i₀.val) * (-q) ^ i₀.val = q ^ i₀.val := by rw [← mul_pow]; simp
              simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
              calc ((-1 : K) ^ i₀.val * ((Equiv.Perm.sign p' : ℤ) : K)) *
                    ((-q) ^ i₀.val * ∏ α ∈ posRootsD n1, (evalRoot z' (signedAct (p', s') α) - q * (evalRoot z' (signedAct (p', s') α))⁻¹))
                  = (((-1 : K) ^ i₀.val) * (-q) ^ i₀.val) *
                    (((Equiv.Perm.sign p' : ℤ) : K) * ∏ α ∈ posRootsD n1, (evalRoot z' (signedAct (p', s') α) - q * (evalRoot z' (signedAct (p', s') α))⁻¹)) := by ring
                _ = _ := by rw [hneg]
            · refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun ⟨p', s'⟩ _ => ?_
              rw [(macD_ins_poly_deg_and_lead q z' hz' i₀ true p' s').2]
              dsimp [signD]; rw [sign_insPerm]; push_cast
              have hneg : ((-1 : K) ^ i₀.val) * (-q) ^ i₀.val = q ^ i₀.val := by rw [← mul_pow]; simp
              have hexp : q ^ i₀.val * q ^ (2 * (n1 - i₀.val)) = q ^ (2 * n1 - i₀.val) := by
                rw [← pow_add]; congr 1; have := i₀.isLt; omega
              calc ((-1 : K) ^ i₀.val * ((Equiv.Perm.sign p' : ℤ) : K)) *
                    ((-q) ^ i₀.val * q ^ (2 * (n1 - i₀.val)) * ∏ α ∈ posRootsD n1, (evalRoot z' (signedAct (p', s') α) - q * (evalRoot z' (signedAct (p', s') α))⁻¹))
                  = (((-1 : K) ^ i₀.val) * (-q) ^ i₀.val * q ^ (2 * (n1 - i₀.val))) *
                    (((Equiv.Perm.sign p' : ℤ) : K) * ∏ α ∈ posRootsD n1, (evalRoot z' (signedAct (p', s') α) - q * (evalRoot z' (signedAct (p', s') α))⁻¹)) := by ring
                _ = _ := by rw [hneg, hexp]
          rw [hsum_split]
          simp_rw [← Finset.mul_sum]
          rw [ih z' hz', hodd_sum z' hz', ← Finset.sum_mul, ← Finset.sum_mul]
          have hrev : (∑ i₀ : Fin (n1 + 1), q ^ (2 * n1 - i₀.val)) = q ^ n1 * ∑ i₀ : Fin (n1 + 1), q ^ i₀.val := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun i₀ _ => ⟨n1 - i₀.val, by have := i₀.isLt; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := a.isLt; have := b.isLt; omega))
              (fun j _ => ⟨⟨n1 - j.val, by have := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; have := j.isLt; omega)⟩)
              (fun i₀ _ => by dsimp; rw [← pow_add]; congr 1; have := i₀.isLt; omega)
          rw [hrev, ← add_mul, Fin.sum_univ_eq_sum_range (fun k => q ^ k) (n1 + 1)]; ring
        have hlead_r : rhsP.coeff (4 * n1) =
            (∑ w ∈ weylD (n1 + 1), q ^ lengthD w) * ∏ α ∈ posRootsD n1, (evalRoot z' α - (evalRoot z' α)⁻¹) := by
          dsimp only [rhsP]; rw [Polynomial.coeff_C_mul, (macD_ins_poly_deg_and_lead 1 z' hz' 0 false 1 (fun _ => false)).2]
          have hact_id : ∀ α : Fin n1 → ℤ, signedAct (1, fun _ => false) α = α := fun α => by funext k; simp [signedAct]; rfl
          simp only [Fin.val_zero, pow_zero, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, hact_id]
        have hP_step : (∑ w ∈ weylD (n1 + 1), q ^ lengthD w) =
            (1 + q ^ n1) * (∑ k ∈ Finset.range (n1 + 1), q ^ k) * ∑ w' ∈ weylD n1, q ^ lengthD w' := by
          have hp := congrArg (Polynomial.eval₂ (Int.castRingHom K) q) (poincareD_succ (n := n1) (by omega))
          simpa [poincareD, qInt, Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_one,
            Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow] using hp
        have hlead : (lhsP - rhsP).coeff (4 * n1) = 0 := by
          rw [Polynomial.coeff_sub, hlead_l, hlead_r, hP_step]; ring
        let S : Finset K := (Finset.univ.image z') ∪ (Finset.univ.image (fun k => -z' k)) ∪
          (Finset.univ.image (fun k => (z' k)⁻¹)) ∪ (Finset.univ.image (fun k => -(z' k)⁻¹))
        have hinj : ∀ a b : Fin n1, a ≠ b → z' a ≠ z' b ∧ z' a ≠ -z' b ∧ z' a ≠ (z' b)⁻¹ ∧ z' a ≠ -(z' b)⁻¹ := fun a b hab => by
          have ⟨h1, h2⟩ := hz'G.2.2 a b hab
          exact ⟨fun h => h1 (by rw [h]), fun h => h1 (by rw [h]; ring),
            fun h => h2 (by rw [h]; field_simp [hz' b]), fun h => h2 (by rw [h]; field_simp [hz' b])⟩
        have h1 := hz'G.2.1
        have hcard : S.card = 4 * n1 := by
          have hd2 : Disjoint (Finset.univ.image z') (Finset.univ.image fun k => -z' k) := Finset.disjoint_right.mpr fun x hx h2 => by
            rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
            by_cases hkj : k = j
            · subst hkj; exact hz' k ((mul_eq_zero.mp (by linear_combination hj : (2 : K) * z' k = 0)).resolve_left two_ne_zero)
            · exact (hinj j k (Ne.symm hkj)).2.1 hj
          have hd3 : Disjoint (Finset.univ.image z' ∪ Finset.univ.image fun k => -z' k) (Finset.univ.image fun k => (z' k)⁻¹) := Finset.disjoint_right.mpr fun x hx h2 => by
            rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
            rcases Finset.mem_union.mp h2 with h | h
            · rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
              by_cases hkj : k = j
              · subst hkj; exact (h1 k).1 (by field_simp [hz' k] at hj; linear_combination hj)
              · exact (hinj j k (Ne.symm hkj)).2.2.1 hj
            · rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
              by_cases hkj : k = j
              · subst hkj; exact (h1 k).2 (by field_simp [hz' k] at hj; linear_combination -hj)
              · exact (hinj j k (Ne.symm hkj)).2.2.2 (by linear_combination -hj)
          have hd4 : Disjoint (Finset.univ.image z' ∪ Finset.univ.image (fun k => -z' k) ∪ Finset.univ.image (fun k => (z' k)⁻¹))
              (Finset.univ.image fun k => -(z' k)⁻¹) := Finset.disjoint_right.mpr fun x hx h2 => by
            rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
            rcases Finset.mem_union.mp h2 with h | h
            · rcases Finset.mem_union.mp h with h | h
              · rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
                by_cases hkj : k = j
                · subst hkj; exact (h1 k).2 (by field_simp [hz' k] at hj; linear_combination hj)
                · exact (hinj j k (Ne.symm hkj)).2.2.2 hj
              · rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
                by_cases hkj : k = j
                · subst hkj; exact (h1 k).1 (by field_simp [hz' k] at hj; linear_combination -hj)
                · exact (hinj j k (Ne.symm hkj)).2.2.1 (by linear_combination -hj)
            · rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
              by_cases hkj : k = j
              · subst hkj; exact inv_ne_zero (hz' k) ((mul_eq_zero.mp (by linear_combination hj : (2 : K) * (z' k)⁻¹ = 0)).resolve_left two_ne_zero)
              · have heq : z' j = -z' k := by have := congrArg Inv.inv hj; simp only [inv_neg, inv_inv] at this; linear_combination this
                exact (hinj j k (Ne.symm hkj)).2.1 heq
          have hc1 : (Finset.univ.image z').card = n1 := by
            rw [Finset.card_image_of_injective _ (fun a b h => by by_contra hne; exact (hinj a b hne).1 h)]; simp
          have hc2 : (Finset.univ.image fun k => -z' k).card = n1 := by
            rw [Finset.card_image_of_injective _ (fun a b h => by by_contra hne; exact (hinj a b hne).1 (by linear_combination -h))]; simp
          have hc3 : (Finset.univ.image fun k => (z' k)⁻¹).card = n1 := by
            rw [Finset.card_image_of_injective _ (fun a b h => by by_contra hne; exact (hinj a b hne).1 (inv_injective h))]; simp
          have hc4 : (Finset.univ.image fun k => -(z' k)⁻¹).card = n1 := by
            rw [Finset.card_image_of_injective _ (fun a b h => by by_contra hne; exact (hinj a b hne).1 (inv_injective (by linear_combination -h)))]; simp
          change (Finset.univ.image z' ∪ Finset.univ.image (fun k => -z' k) ∪
            Finset.univ.image (fun k => (z' k)⁻¹) ∪ Finset.univ.image (fun k => -(z' k)⁻¹)).card = 4 * n1
          rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
            hc1, hc2, hc3, hc4]; omega
        have hroots : ∀ a ∈ S, (lhsP - rhsP).eval a = 0 := fun a ha => by
          have ha_ne : a ≠ 0 := by
            simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ha
            rcases ha with ((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
            · exact hz' k
            · exact neg_ne_zero.mpr (hz' k)
            · exact inv_ne_zero (hz' k)
            · exact neg_ne_zero.mpr (inv_ne_zero (hz' k))
          have hbad : ¬ (∀ i j : Fin (n1 + 1), i ≠ j → (Fin.cons (α := fun _ => K) a z' i) ^ 2 ≠ (Fin.cons (α := fun _ => K) a z' j) ^ 2 ∧ (Fin.cons (α := fun _ => K) a z' i) ^ 2 * (Fin.cons (α := fun _ => K) a z' j) ^ 2 ≠ 1) := by
            intro hG
            simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ha
            rcases ha with ((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
            · exact (hG 0 k.succ (Fin.succ_ne_zero k).symm).1 (by simp)
            · exact (hG 0 k.succ (Fin.succ_ne_zero k).symm).1 (by simp)
            · exact (hG 0 k.succ (Fin.succ_ne_zero k).symm).2 (by simp [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (hz' k))])
            · exact (hG 0 k.succ (Fin.succ_ne_zero k).symm).2 (by simp [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (hz' k))])
          have ⟨hL, hR⟩ := hvanish_bad (Fin.cons a z') (Fin.cases ha_ne hz') hbad
          rw [Polynomial.eval_sub, hev_l a ha_ne, hev_r a ha_ne, hL, hR, mul_zero, mul_zero, mul_zero, sub_self]
        have hzero := poly_eq_of_natDegree_le_of_lead_of_roots
          (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_l hdeg_r)) hcard hlead hroots
        have hev := congrArg (Polynomial.eval t0) hzero
        rw [Polynomial.eval_sub, Polynomial.eval_zero, hev_l t0 ht0, hev_r t0 ht0] at hev
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by rwa [mul_sub])).resolve_left (pow_ne_zero _ ht0))
      let diffD : (Fin (n1 + 1) → K) → K := fun u =>
        (∑ w ∈ weylD (n1 + 1),
            (signD w : K) * ∏ α ∈ posRootsD (n1 + 1), (evalRoot u (signedAct w α) - q * (evalRoot u (signedAct w α))⁻¹)) -
          (∑ w ∈ weylD (n1 + 1), q ^ lengthD w) *
            ∏ α ∈ posRootsD (n1 + 1), (evalRoot u α - (evalRoot u α)⁻¹)
      let GoodTailD : ℕ → (Fin (n1 + 1) → K) → Prop := fun k u =>
        (∀ i : Fin (n1 + 1), u i ≠ 0) ∧
        (∀ i : Fin (n1 + 1), i.val < k → u i ^ 2 ≠ 1 ∧ u i ^ 2 ≠ -1) ∧
        (∀ i j : Fin (n1 + 1), i.val < k → j.val < k → i ≠ j → u i ^ 2 ≠ u j ^ 2 ∧ u i ^ 2 * u j ^ 2 ≠ 1)
      have hpoly_coordD : ∀ (u : Fin (n1 + 1) → K) (i : Fin (n1 + 1)), (∀ j, u j ≠ 0) →
          ∃ p : Polynomial K, ∀ t : K, t ≠ 0 → p.eval t = t ^ (2 * n1) * diffD (Function.update u i t) := by
        intro u i hu
        let σp : Equiv.Perm (Fin (n1 + 1)) := Equiv.swap 0 i
        let z' : Fin n1 → K := fun k => u (σp k.succ)
        have hz' : ∀ k, z' k ≠ 0 := fun k => hu (σp k.succ)
        let lhsP : Polynomial K :=
          ∑ w ∈ weylD (n1 + 1),
            let inv := (insSignedEquiv n1).symm w
            Polynomial.C (signD w : K) * macD_ins_poly q z' inv.1 inv.2.1 inv.2.2.1 inv.2.2.2
        let rhsP : Polynomial K :=
          Polynomial.C (∑ w ∈ weylD (n1 + 1), q ^ lengthD w) *
            macD_ins_poly 1 z' 0 false 1 (fun _ => false)
        refine ⟨Polynomial.C ((Equiv.Perm.sign σp : ℤ) : K) * (lhsP - rhsP), fun t ht => ?_⟩
        have hupd : ∀ j : Fin (n1 + 1), Function.update u i t j = Fin.cons (α := fun _ => K) t z' (σp j) := fun j => by
          by_cases hj : j = i
          · subst hj; simp [σp]
          · have hs0 : σp j ≠ 0 := fun h => hj (by have h' := congrArg σp h; simp only [σp, Equiv.swap_apply_self, Equiv.swap_apply_left] at h'; exact h')
            rw [Function.update_of_ne hj]
            have h1 : Fin.cons (α := fun _ => K) t z' (σp j) = z' ((σp j).pred hs0) := by
              conv_lhs => rw [← Fin.succ_pred (σp j) hs0]
              exact Fin.cons_succ (α := fun _ => K) t z' _
            rw [h1]; dsimp only [z']; rw [Fin.succ_pred]
            exact congrArg u (Equiv.swap_apply_self 0 i j).symm
        have hvt_nz : ∀ j : Fin (n1 + 1), Fin.cons (α := fun _ => K) t z' j ≠ 0 := Fin.cases ht hz'
        have hσ_mem : (σp, fun _ => false) ∈ weylD (n1 + 1) := by simp [weylD]
        have haltL := macD_alt q (Fin.cons t z') hvt_nz (σp, fun _ => false) hσ_mem
        have hsig_eq : (signD (σp, fun _ => false) : K) = ((Equiv.Perm.sign σp : ℤ) : K) := by simp [signD]
        have hf : (Fin.cons t z' ∘ σp) = Function.update u i t := funext fun k => (hupd k).symm
        have hL : (∑ w ∈ weylD (n1 + 1), (signD w : K) * ∏ α ∈ posRootsD (n1 + 1),
            (evalRoot (Function.update u i t) (signedAct w α) - q * (evalRoot (Function.update u i t) (signedAct w α))⁻¹)) =
            ((Equiv.Perm.sign σp : ℤ) : K) * ∑ w ∈ weylD (n1 + 1), (signD w : K) * ∏ α ∈ posRootsD (n1 + 1),
              (evalRoot (Fin.cons t z') (signedAct w α) - q * (evalRoot (Fin.cons t z') (signedAct w α))⁻¹) := by
          simp only [Bool.false_eq_true, ↓reduceIte, hsig_eq] at haltL
          have hf' : (fun k => Fin.cons (α := fun _ => K) t z' (σp k)) = Function.update u i t := hf
          simpa [hf'] using haltL
        have hR := hdenomD_perm σp (Fin.cons t z') hvt_nz
        rw [hf] at hR
        have hev_l : lhsP.eval t = t ^ (2 * n1) * ∑ w ∈ weylD (n1 + 1), (signD w : K) * ∏ α ∈ posRootsD (n1 + 1),
            (evalRoot (Fin.cons t z') (signedAct w α) - q * (evalRoot (Fin.cons t z') (signedAct w α))⁻¹) := by
          simp only [lhsP, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [macD_ins_poly_eval q z' hz' _ _ _ _ ht]
          have hr := (insSignedEquiv n1).right_inv w
          change (insPerm ((insSignedEquiv n1).symm w).1 ((insSignedEquiv n1).symm w).2.2.1,
            insBool ((insSignedEquiv n1).symm w).1 ((insSignedEquiv n1).symm w).2.1 ((insSignedEquiv n1).symm w).2.2.2) = w at hr
          rw [hr]; ring
        have hev_r : rhsP.eval t = t ^ (2 * n1) *
            ((∑ w ∈ weylD (n1 + 1), q ^ lengthD w) *
              ∏ α ∈ posRootsD (n1 + 1), (evalRoot (Fin.cons t z') α - (evalRoot (Fin.cons t z') α)⁻¹)) := by
          simp only [rhsP, Polynomial.eval_mul, Polynomial.eval_C]
          rw [macD_ins_poly_eval 1 z' hz' 0 false 1 (fun _ => false) ht]
          have hid : (insPerm (0 : Fin (n1 + 1)) 1, insBool 0 false (fun _ : Fin n1 => false)) = (1, fun _ => false) := by
            refine Prod.ext (Equiv.ext fun j => Fin.cases (by simp [insPerm_apply_self]) (fun k => by
              simpa [Fin.succAbove_zero] using insPerm_apply_succAbove (0 : Fin (n1 + 1)) 1 k) j)
              (funext fun j => Fin.cases (by simp [insBool_self]) (fun k => by
                simpa [Fin.succAbove_zero] using insBool_succAbove (0 : Fin (n1 + 1)) false (fun _ => false) k) j)
          have hact_id : ∀ α : Fin (n1 + 1) → ℤ, signedAct (1, fun _ => false) α = α := fun α => by funext k; simp [signedAct]; rfl
          rw [hid]; simp_rw [hact_id, one_mul]; ring
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, hev_l, hev_r]
        dsimp only [diffD]; rw [hL, hR]; ring
      have hliftD : ∀ r : ℕ, r ≤ n1 + 1 → ∀ u : Fin (n1 + 1) → K, GoodTailD (n1 + 1 - r) u → diffD u = 0 := by
        intro r
        induction r with
        | zero =>
          intro _ u hG
          simp only [Nat.sub_zero] at hG
          have hz'G : GoodSD (fun k => u k.succ) :=
            ⟨fun k => hG.1 k.succ,
              fun k => hG.2.1 k.succ k.succ.isLt,
              fun i j hij => hG.2.2 i.succ j.succ i.succ.isLt j.succ.isLt (fun h => hij (Fin.succ_injective n1 h))⟩
          have heq := hgoodSD (fun k => u k.succ) hz'G (u 0) (hG.1 0)
          have hcons : Fin.cons (α := fun _ => K) (u 0) (fun k => u k.succ) = u := Fin.cons_self_tail u
          rw [hcons] at heq
          exact sub_eq_zero.mpr heq
        | succ r ihr =>
          intro hr u hG
          let k : ℕ := n1 - r
          have hk_lt : k < n1 + 1 := by omega
          have htail_eq : n1 + 1 - (r + 1) = k := by omega
          have htail_prev : n1 + 1 - r = k + 1 := by omega
          rw [htail_eq] at hG
          obtain ⟨p, hp⟩ := hpoly_coordD u ⟨k, hk_lt⟩ hG.1
          let prev : Finset (Fin (n1 + 1)) := Finset.univ.filter (fun i : Fin (n1 + 1) => i.val < k)
          let B : Finset K := ({0, 1, -1} : Finset K) ∪ (Polynomial.X ^ 2 + 1 : Polynomial K).roots.toFinset ∪
            (prev.image u) ∪ (prev.image fun i => -u i) ∪ (prev.image fun i => (u i)⁻¹) ∪ (prev.image fun i => -(u i)⁻¹)
          have hzero : p = 0 := poly_eq_zero_of_eval_compl (B := B) fun t htB => by
            simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Multiset.mem_toFinset,
              Finset.mem_image, prev, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_and] at htB
            have ht0 : t ≠ 0 := htB.1.1.1.1.1.1
            have ht1 : t ≠ 1 := htB.1.1.1.1.1.2.1
            have htm1 : t ≠ -1 := htB.1.1.1.1.1.2.2
            have htsq1 : t ^ 2 ≠ 1 := fun h => by rcases sq_eq_one_iff.mp h with rfl | rfl; exact ht1 rfl; exact htm1 rfl
            have htsqm1 : t ^ 2 ≠ -1 := fun h => htB.1.1.1.1.2 (by
              rw [Polynomial.mem_roots (show (Polynomial.X ^ 2 + 1 : Polynomial K) ≠ 0 by
                intro hz0; have := congrArg (Polynomial.eval 0) hz0; simp at this)]
              simp [h])
            have hupdG : GoodTailD (n1 + 1 - r) (Function.update u ⟨k, hk_lt⟩ t) := by
              rw [htail_prev]
              refine ⟨fun i => by by_cases hi : i = ⟨k, hk_lt⟩; subst hi; simp [ht0]; simp [hi, hG.1 i],
                fun i hi => by
                  by_cases he : i = ⟨k, hk_lt⟩
                  · subst he; simp [htsq1, htsqm1]
                  · rw [Function.update_of_ne he]
                    exact hG.2.1 i (by have : i.val ≠ k := fun h => he (Fin.ext h); omega),
                fun i j hi hj hij => by
                  by_cases h1 : i = ⟨k, hk_lt⟩
                  · have h2 : j ≠ ⟨k, hk_lt⟩ := h1 ▸ hij.symm
                    have hjl : j.val < k := by have : j.val ≠ k := fun h => h2 (Fin.ext h); omega
                    subst h1; rw [Function.update_self, Function.update_of_ne h2]
                    refine ⟨fun heq => ?_, fun heq => ?_⟩
                    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
                      · exact htB.1.1.1.2 j hjl h.symm
                      · exact htB.1.1.2 j hjl (by linear_combination -h)
                    · have hmul : (t * u j) ^ 2 = 1 := by linear_combination heq
                      rcases sq_eq_one_iff.mp hmul with h | h
                      · exact htB.1.2 j hjl (by field_simp [hG.1 j] at h ⊢; linear_combination -h)
                      · exact htB.2 j hjl (by field_simp [hG.1 j] at h ⊢; linear_combination -h)
                  · by_cases h2 : j = ⟨k, hk_lt⟩
                    · have hil : i.val < k := by have : i.val ≠ k := fun h => h1 (Fin.ext h); omega
                      subst h2; rw [Function.update_self, Function.update_of_ne h1]
                      refine ⟨fun heq => ?_, fun heq => ?_⟩
                      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
                        · exact htB.1.1.1.2 i hil h
                        · exact htB.1.1.2 i hil (by linear_combination -h)
                      · have hmul : (u i * t) ^ 2 = 1 := by linear_combination heq
                        rcases sq_eq_one_iff.mp hmul with h | h
                        · exact htB.1.2 i hil (by field_simp [hG.1 i] at h ⊢; linear_combination -h)
                        · exact htB.2 i hil (by field_simp [hG.1 i] at h ⊢; linear_combination -h)
                    · rw [Function.update_of_ne h1, Function.update_of_ne h2]
                      exact hG.2.2 i j
                        (by have : i.val ≠ k := fun h => h1 (Fin.ext h); omega)
                        (by have : j.val ≠ k := fun h => h2 (Fin.ext h); omega) hij⟩
            rw [hp t ht0, ihr (by omega) _ hupdG, mul_zero]
          have hev := hp (u ⟨k, hk_lt⟩) (hG.1 ⟨k, hk_lt⟩)
          rw [hzero, Polynomial.eval_zero, Function.update_eq_self] at hev
          exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ (hG.1 ⟨k, hk_lt⟩))
      exact sub_eq_zero.mp (hliftD (n1 + 1) le_rfl z ⟨hz, fun _ hi => by omega, fun _ _ hi _ _ => by omega⟩)

lemma macdonaldD_vanish_spec {n m : ℕ} (w : Equiv.Perm (Fin n) × (Fin n → Bool))
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hwD : w ∈ weylD n) (hw : w ≠ (1, fun _ => false)) :
    (∏ α ∈ posRootsD n,
      (evalRoot (fun i : Fin n => (m : ℚ) ^ (n - 1 - i.val)) (signedAct w α) -
        ((m : ℚ) ^ 2)⁻¹ *
          (evalRoot (fun i : Fin n => (m : ℚ) ^ (n - 1 - i.val)) (signedAct w α))⁻¹)) = 0 := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ne : (m : ℚ) ≠ 0 := hm_pos.ne'
  have hz_ne : ∀ i : Fin n, (m : ℚ) ^ (n - 1 - i.val) ≠ 0 := fun i => pow_ne_zero _ hm_ne
  let r : Fin n → ℤ := fun i =>
    if w.2 i then -((n - 1 - (w.1 i).val : ℕ) : ℤ) else ((n - 1 - (w.1 i).val : ℕ) : ℤ)
  have hstd : ∀ i : Fin n,
      evalRoot (fun j : Fin n => (m : ℚ) ^ (n - 1 - j.val)) (signedAct w (stdE i)) = (m : ℚ) ^ (r i) := fun i => by
    rw [evalRoot_signedAct_stdE]; dsimp [r]
    cases h : w.2 i
    · simp only [h, Bool.false_eq_true, ↓reduceIte, zpow_natCast]
    · simp only [h, ↓reduceIte, ← zpow_natCast, ← zpow_neg]
  have hkill : ∀ e : ℤ, e = -1 → (m : ℚ) ^ e - ((m : ℚ) ^ 2)⁻¹ * ((m : ℚ) ^ e)⁻¹ = 0 := fun e he => by
    subst he; rw [zpow_neg_one]; field_simp [hm_ne]; ring
  by_contra hne0
  have hsub_ne : ∀ i j : Fin n, i < j → r i - r j ≠ -1 := fun i j hij h => hne0 <| by
    rw [posRootsD_prod]
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (i := (i, j))
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩) ?_) _
    rw [signedAct_sub, evalRoot_sub hz_ne, hstd i, hstd j, ← div_eq_mul_inv, ← zpow_sub₀ hm_ne]
    exact hkill _ h
  have hadd_ne : ∀ i j : Fin n, i < j → r i + r j ≠ -1 := fun i j hij h => hne0 <| by
    rw [posRootsD_prod]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := (i, j))
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩) ?_)
    rw [signedAct_add, evalRoot_add hz_ne, hstd i, hstd j, ← zpow_add₀ hm_ne]
    exact hkill _ h
  have hadd_ne_sym : ∀ i j : Fin n, i ≠ j → r i + r j ≠ -1 := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hadd_ne i j h
    · rw [add_comm]; exact hadd_ne j i h
  have hr_val : ∀ d : ℕ, (hd : d < n) → 1 ≤ d →
      r (w.1.symm ⟨n - 1 - d, by omega⟩) = (d : ℤ) := by
    intro d
    induction d with
    | zero => intro _ h; omega
    | succ d ih =>
      intro hd _
      cases d with
      | zero =>
        let i0 := w.1.symm ⟨n - 1, by omega⟩
        let i1 := w.1.symm ⟨n - 2, by omega⟩
        have hr0 : r i0 = 0 := by dsimp [r, i0]; simp only [Equiv.apply_symm_apply]; cases w.2 i0 <;> simp <;> omega
        have hne : i0 ≠ i1 := fun h => by have := congrArg w.1 h; simp [i0, i1] at this; omega
        have hcase : r i1 = 1 ∨ r i1 = -1 := by
          dsimp [r, i1]; simp only [Equiv.apply_symm_apply]; cases w.2 i1 <;> simp <;> omega
        rcases hcase with h | h
        · exact_mod_cast h
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact absurd (by rw [hr0, h]; ring) (hadd_ne i0 i1 hlt)
          · exact absurd (by rw [hr0, h]; ring) (hsub_ne i1 i0 hgt)
      | succ d' =>
        have hprev := ih (by omega) (by omega)
        let i := w.1.symm ⟨n - 1 - (d' + 1), by omega⟩
        let j := w.1.symm ⟨n - 1 - (d' + 2), by omega⟩
        have hne : i ≠ j := fun h => by have := congrArg w.1 h; simp [i, j] at this; omega
        have hcase : r j = (d' + 2 : ℤ) ∨ r j = -(d' + 2 : ℤ) := by
          dsimp [r, j]; simp only [Equiv.apply_symm_apply]; cases w.2 j <;> simp <;> omega
        rcases hcase with h | h
        · exact_mod_cast h
        · exact absurd (show r i + r j = -1 by rw [hprev, h]; push_cast; ring) (hadd_ne_sym i j hne)
  have hs_false_lt : ∀ k : Fin n, k.val < n - 1 → w.2 (w.1.symm k) = false := fun k hk => by
    have hr := hr_val (n - 1 - k.val) (by omega) (by omega)
    have hk_eq : (⟨n - 1 - (n - 1 - k.val), by omega⟩ : Fin n) = k := Fin.ext (by dsimp only; omega)
    rw [hk_eq] at hr; dsimp [r] at hr; simp only [Equiv.apply_symm_apply] at hr
    cases hb : w.2 (w.1.symm k)
    · rfl
    · rw [hb] at hr; simp at hr; omega
  have hstep : ∀ a : ℕ, ∀ ha : a + 1 < n, w.1.symm ⟨a, by omega⟩ < w.1.symm ⟨a + 1, ha⟩ := fun a ha => by
    let i := w.1.symm ⟨a, by omega⟩
    let j := w.1.symm ⟨a + 1, ha⟩
    have hri : r i = ((n - 1 - a : ℕ) : ℤ) := by
      have := hr_val (n - 1 - a) (by omega) (by omega)
      have he : (⟨n - 1 - (n - 1 - a), by omega⟩ : Fin n) = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [he] at this; change r i = _ at this; exact this
    have hrj : r j = ((n - 1 - (a + 1) : ℕ) : ℤ) := by
      by_cases hlast : a + 1 = n - 1
      · dsimp [r, j]; simp only [Equiv.apply_symm_apply]; cases w.2 j <;> simp <;> omega
      · have := hr_val (n - 1 - (a + 1)) (by omega) (by omega)
        have he : (⟨n - 1 - (n - 1 - (a + 1)), by omega⟩ : Fin n) = ⟨a + 1, ha⟩ := Fin.ext (by dsimp only; omega)
        rw [he] at this; change r j = _ at this; exact this
    have hne : i ≠ j := fun h => by have := congrArg w.1 h; simp [i, j] at this
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exact absurd (show r j - r i = -1 by rw [hri, hrj]; omega) (hsub_ne j i h)
  have hps : w.1.symm = 1 := strictMono_fin_eq_id w.1.symm hstep
  have hp : w.1 = 1 := Equiv.ext fun x => by
    have := congrArg (fun e : Equiv.Perm (Fin n) => e (w.1 x)) hps
    simpa using this.symm
  have hs_ne : ∀ k : Fin n, k.val < n - 1 → w.2 k = false := fun k hk => by
    have := hs_false_lt k hk; simpa [hps] using this
  have hcard_le : (Finset.univ.filter (fun i : Fin n => w.2 i = true)).card ≤ 1 := by
    have hsub : Finset.univ.filter (fun i : Fin n => w.2 i = true) ⊆ {⟨n - 1, by omega⟩} := fun i hi => by
      simp only [Finset.mem_singleton]
      have htr := (Finset.mem_filter.mp hi).2
      by_contra hne
      have hlt : i.val < n - 1 := by have : i.val ≠ n - 1 := fun h => hne (Fin.ext h); have := i.isLt; omega
      rw [hs_ne i hlt] at htr; cases htr
    simpa using Finset.card_le_card hsub
  have hev := (Finset.mem_filter.mp hwD).2; rw [Nat.even_iff] at hev
  have h0 : Finset.univ.filter (fun i : Fin n => w.2 i = true) = ∅ := Finset.card_eq_zero.mp (by omega)
  have hs : w.2 = fun _ => false := funext fun i => by
    by_contra h
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n => w.2 j = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases hb : w.2 i <;> simp_all⟩
    rw [h0] at hmem; exact absurd hmem (Finset.notMem_empty _)
  exact hw (Prod.ext hp hs)

/-! ### Section 8: `q`-Weyl dimension of `V_ρ` and assembly -/

lemma qdim_Vrho_A (n : ℕ) :
    (∏ ij ∈ pairsLt n, (1 + (X : Polynomial ℤ) ^ (ij.2.val - ij.1.val))) *
        (∏ ij ∈ pairsLt n, (1 - (X : Polynomial ℤ) ^ (ij.2.val - ij.1.val))) =
      ∏ ij ∈ pairsLt n, (1 - (X : Polynomial ℤ) ^ (2 * (ij.2.val - ij.1.val))) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [mul_comm 2, pow_mul]; ring

lemma nat_succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

lemma factorial_lt_two_pow (n : ℕ) (hn : 3 ≤ n) :
    Nat.factorial n < 2 ^ (n * (n - 1) / 2) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h3 : n + 1 = 3
    · rw [h3]; decide
    · have hih := ih (by omega)
      have hmul : (n + 1) * Nat.factorial n < 2 ^ n * 2 ^ (n * (n - 1) / 2) :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hih (by omega))
          (Nat.mul_le_mul_right _ (nat_succ_le_two_pow n))
      rw [Nat.factorial_succ]
      have hexp : n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
        have hdvd : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
        have hdvd2 : 2 ∣ (n + 1) * n := (Nat.even_mul_pred_self (n + 1)).two_dvd
        have hlin : 2 * n + n * (n - 1) = (n + 1) * n := by
          cases n with | zero => omega | succ k => simp; ring
        omega
      rw [← pow_add, hexp] at hmul
      exact hmul

end OMA.P_mo_467091_c2

theorem OMA.solution : type_of% @OMA.S_mo_467091_c2.main := by
  refine ⟨OMA.P_mo_467091_c2.parent_A2,
    fun n _ _ _ q x _ => OMA.P_mo_467091_c2.macdonaldA_identity n q x,
    fun n _ _ _ q w _ _ hw => OMA.P_mo_467091_c2.macdonaldA_vanish_spec q w hw,
    fun n hn => ⟨OMA.P_mo_467091_c2.chevalley_solomon_A n, OMA.P_mo_467091_c2.poincareA_eq_prod n hn⟩,
    fun n _ _ _ q z _ hz => OMA.P_mo_467091_c2.macdonaldB_identity n q z hz,
    fun n m w hn hm hw => OMA.P_mo_467091_c2.macdonaldB_vanish_spec w hn hm hw,
    fun n _ => ⟨OMA.P_mo_467091_c2.height_prod_B' n, OMA.P_mo_467091_c2.poincareB_eq_prod n⟩,
    fun n _ _ _ q z _ hz => OMA.P_mo_467091_c2.macdonaldD_identity n q z hz,
    fun n m w hn hm hwD hw => OMA.P_mo_467091_c2.macdonaldD_vanish_spec w hn hm hwD hw,
    fun n hn => ⟨OMA.P_mo_467091_c2.height_prod_D n hn, OMA.P_mo_467091_c2.poincareD_eq_prod n hn⟩,
    fun n _ => ⟨OMA.P_mo_467091_c2.qdim_Vrho_A n, OMA.P_mo_467091_c2.factorial_lt_two_pow n⟩⟩
