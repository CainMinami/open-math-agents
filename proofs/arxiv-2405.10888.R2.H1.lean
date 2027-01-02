import OMAReductions.R_arxiv_2405_10888_R2
import Mathlib

namespace OMA.Arxiv240510888H1

open Filter Finset BigOperators
open scoped Polynomial Pointwise Matrix

/- ============================================================================
   SECTION 1: Multivariate Hasse Derivatives on MvPolynomial (Fin m) R
   ============================================================================ -/

private noncomputable def toFinsupp {m : ℕ} (i : Fin m → ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm i

@[simp] private lemma toFinsupp_apply {m : ℕ} (i : Fin m → ℕ) (r : Fin m) :
    toFinsupp i r = i r := rfl

private lemma fin1_finsupp_ext {a b : Fin 1 →₀ ℕ} (h : a 0 = b 0) : a = b :=
  Finsupp.ext fun j => by rw [Subsingleton.elim j 0]; exact h

private lemma toFinsupp_zero {m : ℕ} : toFinsupp (0 : Fin m → ℕ) = 0 := by
  ext r; rfl

private lemma toFinsupp_add {m : ℕ} (a b : Fin m → ℕ) :
    toFinsupp (a + b) = toFinsupp a + toFinsupp b := by
  ext r; rfl

private lemma toFinsupp_update_add {m : ℕ} (a : Fin m → ℕ) (r : Fin m) :
    toFinsupp (Function.update a r (a r + 1)) = toFinsupp a + Finsupp.single r 1 := by
  ext s
  by_cases h : s = r
  · subst h; simp [toFinsupp]
  · simp [toFinsupp, h]

private noncomputable def mvHasse {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (F : MvPolynomial (Fin m) R) : MvPolynomial (Fin m) R := by
  classical
  exact ∑ d ∈ F.support,
    if ∀ r : Fin m, i r ≤ d r then
      MvPolynomial.monomial (d - toFinsupp i)
        ((∏ r : Fin m, ((d r).choose (i r) : R)) * MvPolynomial.coeff d F)
    else 0

private lemma coeff_mvHasse {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (F : MvPolynomial (Fin m) R) (e : Fin m →₀ ℕ) :
    MvPolynomial.coeff e (mvHasse i F) =
      (∏ r : Fin m, ((e r + i r).choose (i r) : R)) * MvPolynomial.coeff (e + toFinsupp i) F := by
  classical
  rw [mvHasse, MvPolynomial.coeff_sum]
  have hterm : ∀ d : Fin m →₀ ℕ,
      MvPolynomial.coeff e
        (if ∀ r : Fin m, i r ≤ d r then
          MvPolynomial.monomial (d - toFinsupp i)
            ((∏ r : Fin m, ((d r).choose (i r) : R)) * MvPolynomial.coeff d F)
        else 0) =
      if d = e + toFinsupp i then
        (∏ r : Fin m, ((e r + i r).choose (i r) : R)) * MvPolynomial.coeff (e + toFinsupp i) F
      else 0 := by
    intro d
    by_cases hge : ∀ r : Fin m, i r ≤ d r
    · rw [if_pos hge, MvPolynomial.coeff_monomial]
      by_cases heq : d = e + toFinsupp i
      · subst heq; simp [add_tsub_cancel_right]
      · rw [if_neg heq, if_neg]
        intro h; apply heq; ext r
        have hr := congrArg (fun f : Fin m →₀ ℕ => f r) h
        simp only [Finsupp.tsub_apply, toFinsupp_apply] at hr
        have := hge r; simp only [Finsupp.add_apply, toFinsupp_apply]; omega
    · rw [if_neg hge, MvPolynomial.coeff_zero]
      have hne : d ≠ e + toFinsupp i := fun h => hge (fun r => by rw [h]; simp)
      rw [if_neg hne]
  simp_rw [hterm]
  by_cases hmem : e + toFinsupp i ∈ F.support
  · rw [Finset.sum_eq_single (e + toFinsupp i)]
    · simp
    · intro d _ hne; simp [hne]
    · intro h; exact (h hmem).elim
  · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hne : d ≠ e + toFinsupp i := fun h => hmem (h ▸ hd)
    simp [hne]

private lemma mvHasse_zero_idx {m : ℕ} {R : Type*} [CommRing R] (F : MvPolynomial (Fin m) R) :
    mvHasse 0 F = F := by
  ext e
  rw [coeff_mvHasse, toFinsupp_zero, add_zero]
  simp

private lemma mvHasse_zero {m : ℕ} {R : Type*} [CommRing R] (i : Fin m → ℕ) :
    mvHasse i (0 : MvPolynomial (Fin m) R) = 0 := by
  ext e; simp [coeff_mvHasse]

private lemma mvHasse_add {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (F G : MvPolynomial (Fin m) R) :
    mvHasse i (F + G) = mvHasse i F + mvHasse i G := by
  ext e
  simp only [MvPolynomial.coeff_add, coeff_mvHasse, mul_add]

private lemma mvHasse_neg {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (F : MvPolynomial (Fin m) R) :
    mvHasse i (-F) = -mvHasse i F := by
  ext e
  simp only [MvPolynomial.coeff_neg, coeff_mvHasse, mul_neg]

private lemma mvHasse_sub {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (F G : MvPolynomial (Fin m) R) :
    mvHasse i (F - G) = mvHasse i F - mvHasse i G := by
  rw [sub_eq_add_neg, mvHasse_add, mvHasse_neg, ← sub_eq_add_neg]

private lemma mvHasse_smul {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (c : R) (F : MvPolynomial (Fin m) R) :
    mvHasse i (c • F) = c • mvHasse i F := by
  ext e
  simp only [MvPolynomial.coeff_smul, coeff_mvHasse, smul_eq_mul]
  ring

private lemma mvHasse_C_mul {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (c : R) (F : MvPolynomial (Fin m) R) :
    mvHasse i (MvPolynomial.C c * F) = MvPolynomial.C c * mvHasse i F := by
  rw [MvPolynomial.C_mul', MvPolynomial.C_mul', mvHasse_smul]

private lemma mvHasse_sum {m : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (i : Fin m → ℕ) (s : Finset ι) (f : ι → MvPolynomial (Fin m) R) :
    mvHasse i (∑ a ∈ s, f a) = ∑ a ∈ s, mvHasse i (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvHasse_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, mvHasse_add, ih, Finset.sum_insert ha]

private lemma mvHasse_map {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (i : Fin m → ℕ) (F : MvPolynomial (Fin m) R) :
    MvPolynomial.map φ (mvHasse i F) = mvHasse i (MvPolynomial.map φ F) := by
  ext e
  simp only [MvPolynomial.coeff_map, coeff_mvHasse, map_mul, map_prod, map_natCast]

private lemma mvHasse_comp {m : ℕ} {R : Type*} [CommRing R]
    (a b : Fin m → ℕ) (F : MvPolynomial (Fin m) R) :
    mvHasse a (mvHasse b F) =
      (∏ r : Fin m, ((a r + b r).choose (a r) : R)) • mvHasse (a + b) F := by
  ext e
  simp only [coeff_mvHasse, MvPolynomial.coeff_smul, smul_eq_mul, toFinsupp_add]
  have heq : e + toFinsupp a + toFinsupp b = e + (toFinsupp a + toFinsupp b) := add_assoc _ _ _
  rw [heq, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  have h1 : (e r + a r).choose (a r) * ((e + toFinsupp a) r + b r).choose (b r) =
      (a r + b r).choose (a r) * (e r + (a + b) r).choose ((a + b) r) := by
    simp only [Finsupp.add_apply, toFinsupp_apply, Pi.add_apply]
    have hcm := Nat.choose_mul (n := e r + a r + b r) (k := a r + b r) (s := b r) (Nat.le_add_left _ _)
    have hsub1 : e r + a r + b r - b r = e r + a r := by omega
    have hsub2 : a r + b r - b r = a r := by omega
    rw [hsub1, hsub2] at hcm
    have hsym : (a r + b r).choose (b r) = (a r + b r).choose (a r) := by
      have h0 := Nat.choose_symm (n := a r + b r) (k := b r) (Nat.le_add_left _ _)
      rw [hsub2] at h0
      exact h0.symm
    rw [hsym] at hcm
    have hadd : e r + (a r + b r) = e r + a r + b r := (add_assoc _ _ _).symm
    rw [hadd]
    linarith
  rw [← Nat.cast_mul, ← Nat.cast_mul, h1]

private lemma pderiv_mvHasse {m : ℕ} {R : Type*} [CommRing R]
    (r : Fin m) (a : Fin m → ℕ) (F : MvPolynomial (Fin m) R) :
    MvPolynomial.pderiv r (mvHasse a F) =
      ((a r + 1 : ℕ) : R) • mvHasse (Function.update a r (a r + 1)) F := by
  ext e
  rw [MvPolynomial.coeff_pderiv, coeff_mvHasse, MvPolynomial.coeff_smul, coeff_mvHasse,
    smul_eq_mul, toFinsupp_update_add]
  let e' : Fin m →₀ ℕ := e + Finsupp.single r 1
  have heq : e' + toFinsupp a = e + (toFinsupp a + Finsupp.single r 1) := by
    dsimp only [e']
    rw [add_assoc, add_comm (Finsupp.single r 1) (toFinsupp a)]
  change (∏ s : Fin m, ((e' s + a s).choose (a s) : R)) *
      MvPolynomial.coeff (e' + toFinsupp a) F * ((e r : R) + 1) = _
  rw [heq]
  have hprod : ((e r + 1 : ℕ) : R) * (∏ s : Fin m, ((e' s + a s).choose (a s) : R)) =
      ((a r + 1 : ℕ) : R) * (∏ s : Fin m, ((e s + Function.update a r (a r + 1) s).choose (Function.update a r (a r + 1) s) : R)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    have hrest : ∏ s ∈ Finset.univ.erase r, ((e' s + a s).choose (a s) : R) =
        ∏ s ∈ Finset.univ.erase r, ((e s + Function.update a r (a r + 1) s).choose (Function.update a r (a r + 1) s) : R) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
      dsimp only [e']
      rw [Finsupp.add_apply, Finsupp.single_apply, if_neg hsr.symm, add_zero, Function.update_of_ne hsr]
    rw [hrest, ← mul_assoc, ← mul_assoc]
    congr 1
    simp only [e', Finsupp.add_apply, Finsupp.single_eq_same, Function.update_self]
    have hnat : (e r + 1) * (e r + 1 + a r).choose (a r) = (a r + 1) * (e r + (a r + 1)).choose (a r + 1) := by
      have h4 := Nat.choose_succ_right_eq (e r + a r + 1) (a r)
      have hsub : e r + a r + 1 - a r = e r + 1 := by omega
      rw [hsub] at h4
      have heq1 : e r + 1 + a r = e r + a r + 1 := by omega
      have heq2 : e r + (a r + 1) = e r + a r + 1 := by omega
      rw [heq1, heq2]
      linarith
    rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
  have he1 : ((e r : R) + 1) = ((e r + 1 : ℕ) : R) := by push_cast; rfl
  rw [he1]
  calc (∏ s : Fin m, ((e' s + a s).choose (a s) : R)) *
        MvPolynomial.coeff (e + (toFinsupp a + Finsupp.single r 1)) F * ((e r + 1 : ℕ) : R)
      = (((e r + 1 : ℕ) : R) * ∏ s : Fin m, ((e' s + a s).choose (a s) : R)) *
          MvPolynomial.coeff (e + (toFinsupp a + Finsupp.single r 1)) F := by ring
    _ = (((a r + 1 : ℕ) : R) * ∏ s : Fin m,
          ((e s + Function.update a r (a r + 1) s).choose (Function.update a r (a r + 1) s) : R)) *
          MvPolynomial.coeff (e + (toFinsupp a + Finsupp.single r 1)) F := by rw [hprod]
    _ = _ := by ring

-- Degree bound predicate: every monomial e in F.support satisfies ∀ j, e j ≤ r j
private def DegLe {m : ℕ} {R : Type*} [CommRing R] (r : Fin m → ℕ) (F : MvPolynomial (Fin m) R) : Prop :=
  ∀ e ∈ F.support, ∀ j : Fin m, e j ≤ r j

private lemma degLe_zero {m : ℕ} {R : Type*} [CommRing R] (r : Fin m → ℕ) :
    DegLe r (0 : MvPolynomial (Fin m) R) := by
  intro e he; simp at he

private lemma degLe_add {m : ℕ} {R : Type*} [CommRing R] {r : Fin m → ℕ}
    {F G : MvPolynomial (Fin m) R} (hF : DegLe r F) (hG : DegLe r G) : DegLe r (F + G) := by
  intro e he j
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
  · exact hF e h j
  · exact hG e h j

private lemma degLe_neg {m : ℕ} {R : Type*} [CommRing R] {r : Fin m → ℕ}
    {F : MvPolynomial (Fin m) R} (hF : DegLe r F) : DegLe r (-F) := by
  intro e he j
  apply hF e
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_neg, neg_ne_zero] at he
  exact MvPolynomial.mem_support_iff.mpr he

private lemma degLe_smul {m : ℕ} {R : Type*} [CommRing R] {r : Fin m → ℕ}
    (c : R) {F : MvPolynomial (Fin m) R} (hF : DegLe r F) : DegLe r (c • F) := by
  intro e he j
  apply hF e
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at he
  exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul he)

private lemma degLe_mul {m : ℕ} {R : Type*} [CommRing R] {r₁ r₂ : Fin m → ℕ}
    {F G : MvPolynomial (Fin m) R} (hF : DegLe r₁ F) (hG : DegLe r₂ G) :
    DegLe (r₁ + r₂) (F * G) := by
  classical
  intro e he j
  have hmem := MvPolynomial.support_mul F G he
  rcases Finset.mem_add.mp hmem with ⟨e₁, he₁, e₂, he₂, rfl⟩
  exact Nat.add_le_add (hF e₁ he₁ j) (hG e₂ he₂ j)

private lemma degLe_mono {m : ℕ} {R : Type*} [CommRing R] {r₁ r₂ : Fin m → ℕ}
    (h : ∀ j, r₁ j ≤ r₂ j) {F : MvPolynomial (Fin m) R} (hF : DegLe r₁ F) : DegLe r₂ F :=
  fun e he j => (hF e he j).trans (h j)

private lemma degLe_mvHasse {m : ℕ} {R : Type*} [CommRing R] {r : Fin m → ℕ}
    (i : Fin m → ℕ) {F : MvPolynomial (Fin m) R} (hF : DegLe r F) :
    DegLe r (mvHasse i F) := by
  intro e he j
  rw [MvPolynomial.mem_support_iff, coeff_mvHasse] at he
  have hne : MvPolynomial.coeff (e + toFinsupp i) F ≠ 0 := right_ne_zero_of_mul he
  have hle := hF (e + toFinsupp i) (MvPolynomial.mem_support_iff.mpr hne) j
  simp only [Finsupp.add_apply, toFinsupp_apply] at hle
  omega

private lemma degLe_mvHasse_sub {m : ℕ} {R : Type*} [CommRing R] {r : Fin m → ℕ}
    (i : Fin m → ℕ) {F : MvPolynomial (Fin m) R} (hF : DegLe r F) :
    DegLe (fun j => r j - i j) (mvHasse i F) := by
  intro e he j
  rw [MvPolynomial.mem_support_iff, coeff_mvHasse] at he
  have hne : MvPolynomial.coeff (e + toFinsupp i) F ≠ 0 := right_ne_zero_of_mul he
  have hle := hF (e + toFinsupp i) (MvPolynomial.mem_support_iff.mpr hne) j
  simp only [Finsupp.add_apply, toFinsupp_apply] at hle
  dsimp only
  omega

private lemma mvHasse_eq_zero_of_deg_lt {m : ℕ} {R : Type*} [CommRing R] {r : Fin m → ℕ}
    (i : Fin m → ℕ) {F : MvPolynomial (Fin m) R} (hF : DegLe r F)
    (hgt : ∃ j : Fin m, r j < i j) : mvHasse i F = 0 := by
  ext e
  rw [coeff_mvHasse, MvPolynomial.coeff_zero]
  obtain ⟨j, hj⟩ := hgt
  have h0 : MvPolynomial.coeff (e + toFinsupp i) F = 0 := by
    by_contra hne
    have hle := hF (e + toFinsupp i) (MvPolynomial.mem_support_iff.mpr hne) j
    simp only [Finsupp.add_apply, toFinsupp_apply] at hle
    omega
  rw [h0, mul_zero]

-- Index box for a ≤ i
private def idxBox {m : ℕ} (i : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun r : Fin m => Finset.range (i r + 1)

private lemma mem_idxBox {m : ℕ} {i a : Fin m → ℕ} :
    a ∈ idxBox i ↔ ∀ r : Fin m, a r ≤ i r := by
  simp only [idxBox, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

-- Multivariate Leibniz rule for Hasse derivatives
private lemma mvHasse_mul {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin m → ℕ) (F G : MvPolynomial (Fin m) R) :
    mvHasse i (F * G) =
      ∑ a ∈ idxBox i, mvHasse a F * mvHasse (fun r => i r - a r) G := by
  classical
  ext e
  rw [coeff_mvHasse, MvPolynomial.coeff_mul, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_mul, coeff_mvHasse]
  -- Expand LHS: ∑ (u, v) with u + v = e + i, (∏ (e r + i r).choose (i r)) * coeff u F * coeff v G
  -- Use Vandermonde on each coordinate: (u r + v r).choose (i r) = ∑ a_r ≤ i_r, u_r.choose a_r * v_r.choose (i_r - a_r)
  have hvand : ∀ (u v : Fin m →₀ ℕ), u + v = e + toFinsupp i →
      (∏ r : Fin m, ((e r + i r).choose (i r) : R)) =
        ∑ a ∈ idxBox i, (∏ r : Fin m, ((u r).choose (a r) : R)) *
          (∏ r : Fin m, ((v r).choose (i r - a r) : R)) := by
    intro u v huv
    have hcoord : ∀ r : Fin m, ((e r + i r).choose (i r) : R) =
        ∑ c ∈ Finset.range (i r + 1), ((u r).choose c : R) * ((v r).choose (i r - c) : R) := by
      intro r
      have hsum_uv : e r + i r = u r + v r := by
        have := congrArg (fun f : Fin m →₀ ℕ => f r) huv.symm
        simpa [Finsupp.add_apply] using this
      rw [hsum_uv, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y => (u r).choose x * (v r).choose y)]
      push_cast
      rfl
    simp_rw [hcoord]
    rw [Finset.prod_univ_sum]
    simp only [idxBox, Finset.prod_mul_distrib]
  rw [Finset.mul_sum]
  have hlhs : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (e + toFinsupp i),
      (∏ r : Fin m, ((e r + i r).choose (i r) : R)) *
        (MvPolynomial.coeff x.1 F * MvPolynomial.coeff x.2 G) =
      ∑ a ∈ idxBox i, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (e + toFinsupp i),
        ((∏ r : Fin m, ((x.1 r).choose (a r) : R)) * MvPolynomial.coeff x.1 F) *
        ((∏ r : Fin m, ((x.2 r).choose (i r - a r) : R)) * MvPolynomial.coeff x.2 G) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hvand x.1 x.2 (Finset.HasAntidiagonal.mem_antidiagonal.mp hx), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hlhs]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_le : ∀ r, a r ≤ i r := mem_idxBox.mp ha
  -- Bijection between {x ∈ antidiagonal (e + i) | a ≤ x.1 ∧ i - a ≤ x.2} and antidiagonal e
  have hzero_out : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (e + toFinsupp i),
      (¬ (∀ r, a r ≤ x.1 r ∧ i r - a r ≤ x.2 r)) →
      ((∏ r : Fin m, ((x.1 r).choose (a r) : R)) * MvPolynomial.coeff x.1 F) *
      ((∏ r : Fin m, ((x.2 r).choose (i r - a r) : R)) * MvPolynomial.coeff x.2 G) = 0 := by
    intro x _ hnot
    have hex : ∃ r, x.1 r < a r ∨ x.2 r < i r - a r := by
      by_contra hall
      apply hnot
      intro r
      constructor
      · by_contra hlt; exact hall ⟨r, Or.inl (Nat.lt_of_not_ge hlt)⟩
      · by_contra hlt; exact hall ⟨r, Or.inr (Nat.lt_of_not_ge hlt)⟩
    obtain ⟨r, hlt | hlt⟩ := hex
    · have h0 : ∏ s : Fin m, ((x.1 s).choose (a s) : R) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (by simp [Nat.choose_eq_zero_of_lt hlt])
      rw [h0, zero_mul, zero_mul]
    · have h0 : ∏ s : Fin m, ((x.2 s).choose (i s - a s) : R) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (by simp [Nat.choose_eq_zero_of_lt hlt])
      rw [h0, zero_mul, mul_zero]
  rw [← Finset.sum_subset (Finset.filter_subset
    (fun x : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) => ∀ r, a r ≤ x.1 r ∧ i r - a r ≤ x.2 r)
    (Finset.HasAntidiagonal.antidiagonal (e + toFinsupp i)))
    (fun x hx hnot => hzero_out x hx (fun hgood => hnot (Finset.mem_filter.mpr ⟨hx, hgood⟩)))]
  symm
  refine Finset.sum_bij
    (fun y _ => (y.1 + toFinsupp a, y.2 + toFinsupp (fun r => i r - a r)))
    ?_ ?_ ?_ ?_
  · intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, fun r => ⟨?_, ?_⟩⟩
    · ext r
      have hye : y.1 r + y.2 r = e r := by
        have := congrArg (fun f : Fin m →₀ ℕ => f r) (Finset.HasAntidiagonal.mem_antidiagonal.mp hy)
        simpa [Finsupp.add_apply] using this
      have har := ha_le r
      simp only [Finsupp.add_apply, toFinsupp_apply]
      omega
    · simp only [Finsupp.add_apply, toFinsupp_apply]; omega
    · simp only [Finsupp.add_apply, toFinsupp_apply]; omega
  · intro y₁ _ y₂ _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (add_right_cancel h1) (add_right_cancel h2)
  · intro x hx
    obtain ⟨hx_ad, hgood⟩ := Finset.mem_filter.mp hx
    refine ⟨(x.1 - toFinsupp a, x.2 - toFinsupp (fun r => i r - a r)),
      Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, ?_⟩
    · ext r
      have hxe : x.1 r + x.2 r = e r + i r := by
        have := congrArg (fun f : Fin m →₀ ℕ => f r) (Finset.HasAntidiagonal.mem_antidiagonal.mp hx_ad)
        simpa [Finsupp.add_apply, toFinsupp_apply] using this
      have hg := hgood r
      have har := ha_le r
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, toFinsupp_apply]
      omega
    · apply Prod.ext <;> ext r <;>
        (have hg := hgood r; simp only [Finsupp.add_apply, Finsupp.tsub_apply, toFinsupp_apply]; omega)
  · intro y _; rfl

-- Multivariate Taylor expansion: F(x + y) = ∑_{i ≤ r} (mvHasse i F)(x) * ∏ j, y j ^ i j
private lemma mvHasse_taylor {m : ℕ} {R : Type*} [CommRing R] {r : Fin m → ℕ}
    {F : MvPolynomial (Fin m) R} (hF : DegLe r F) (x y : Fin m → R) :
    MvPolynomial.eval (fun j => x j + y j) F =
      ∑ i ∈ idxBox r, MvPolynomial.eval x (mvHasse i F) * ∏ j : Fin m, (y j) ^ (i j) := by
  classical
  rw [MvPolynomial.eval_eq']
  have hterm : ∀ d ∈ F.support,
      MvPolynomial.coeff d F * (∏ j : Fin m, (x j + y j) ^ (d j)) =
        ∑ i ∈ idxBox r, MvPolynomial.coeff d F *
          (∏ j : Fin m, ((d j).choose (i j) : R) * (x j) ^ (d j - i j) * (y j) ^ (i j)) := by
    intro d hd
    have hcoord : ∀ j : Fin m, (x j + y j) ^ (d j) =
        ∑ c ∈ Finset.range (r j + 1), ((d j).choose c : R) * (x j) ^ (d j - c) * (y j) ^ c := by
      intro j
      rw [add_comm (x j) (y j), add_pow]
      have hsub : Finset.range (d j + 1) ⊆ Finset.range (r j + 1) :=
        Finset.range_mono (Nat.succ_le_succ (hF d hd j))
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun c _ => by ring
      · intro c _ hnot
        have hlt : d j < c := by
          simp only [Finset.mem_range, Nat.lt_succ_iff] at hnot
          omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    simp_rw [hcoord]
    rw [Finset.prod_univ_sum, Finset.mul_sum]
    rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  -- Match nonzero terms in F.support (those with ∀ j, i j ≤ d j) with (mvHasse i F).support
  have hzero_out : ∀ d ∈ F.support, (¬ ∀ j, i j ≤ d j) →
      MvPolynomial.coeff d F *
        (∏ j : Fin m, ((d j).choose (i j) : R) * (x j) ^ (d j - i j) * (y j) ^ (i j)) = 0 := by
    intro d _ hnot
    have hex : ∃ j, d j < i j := by
      by_contra hall
      apply hnot; intro j
      by_contra hlt; exact hall ⟨j, Nat.lt_of_not_ge hlt⟩
    obtain ⟨j, hj⟩ := hex
    have h0 : ∏ s : Fin m, ((d s).choose (i s) : R) * (x s) ^ (d s - i s) * (y s) ^ (i s) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Nat.choose_eq_zero_of_lt hj])
    rw [h0, mul_zero]
  rw [← Finset.sum_subset (Finset.filter_subset (fun d : Fin m →₀ ℕ => ∀ j, i j ≤ d j) F.support)
    (fun d hd hnot => hzero_out d hd (fun hg => hnot (Finset.mem_filter.mpr ⟨hd, hg⟩)))]
  have hsupp_sub : (mvHasse i F).support ⊆
      (F.support.filter (fun d => ∀ j, i j ≤ d j)).image (fun d => d - toFinsupp i) := by
    intro e he
    rw [MvPolynomial.mem_support_iff, coeff_mvHasse] at he
    have hne : MvPolynomial.coeff (e + toFinsupp i) F ≠ 0 := right_ne_zero_of_mul he
    exact Finset.mem_image.mpr ⟨e + toFinsupp i,
      Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hne, fun j => by simp⟩,
      add_tsub_cancel_right e (toFinsupp i)⟩
  conv_rhs =>
    rw [Finset.sum_subset hsupp_sub fun e _ hnot => by
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul, zero_mul]]
  refine Finset.sum_bij (fun d _ => d - toFinsupp i) ?_ ?_ ?_ ?_
  · intro d hd; exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := (Finset.mem_filter.mp hd₁).2
    have h2 := (Finset.mem_filter.mp hd₂).2
    ext j
    have hj := congrArg (fun f : Fin m →₀ ℕ => f j) heq
    simp only [Finsupp.tsub_apply, toFinsupp_apply] at hj
    have := h1 j; have := h2 j; omega
  · intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    exact ⟨d, hd, rfl⟩
  · intro d hd
    have hge := (Finset.mem_filter.mp hd).2
    have hadd : d - toFinsupp i + toFinsupp i = d := by
      ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, toFinsupp_apply]
      have := hge j; omega
    rw [coeff_mvHasse, hadd]
    have hchoose : ∏ j : Fin m, (((d - toFinsupp i) j + i j).choose (i j) : R) =
        ∏ j : Fin m, ((d j).choose (i j) : R) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Finsupp.tsub_apply, toFinsupp_apply, Nat.sub_add_cancel (hge j)]
    rw [hchoose]
    simp only [Finsupp.tsub_apply, toFinsupp_apply, Finset.prod_mul_distrib]
    ring

/- ============================================================================
   SECTION 2: Polynomial L1 Norm and Separated-Variable Factorization
   ============================================================================ -/

private noncomputable def polyL1 {m : ℕ} (F : MvPolynomial (Fin m) ℤ) : ℕ :=
  ∑ e ∈ F.support, (MvPolynomial.coeff e F).natAbs

private lemma polyL1_zero {m : ℕ} : polyL1 (0 : MvPolynomial (Fin m) ℤ) = 0 := by
  simp [polyL1]

private lemma polyL1_pos_of_ne_zero {m : ℕ} {F : MvPolynomial (Fin m) ℤ} (hF : F ≠ 0) :
    1 ≤ polyL1 F := by
  have hne : F.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hF
    ext e
    rw [MvPolynomial.coeff_zero]
    exact MvPolynomial.notMem_support_iff.mp (by rw [h]; exact Finset.notMem_empty e)
  obtain ⟨e, he⟩ := hne
  have hpos : 1 ≤ (MvPolynomial.coeff e F).natAbs :=
    Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp he)
  dsimp only [polyL1]
  exact hpos.trans (Finset.single_le_sum (f := fun d => (MvPolynomial.coeff d F).natAbs) (fun _ _ => Nat.zero_le _) he)

private lemma coeff_natAbs_le_polyL1 {m : ℕ} (F : MvPolynomial (Fin m) ℤ) (e : Fin m →₀ ℕ) :
    (MvPolynomial.coeff e F).natAbs ≤ polyL1 F := by
  by_cases he : e ∈ F.support
  · dsimp only [polyL1]
    exact Finset.single_le_sum (f := fun d => (MvPolynomial.coeff d F).natAbs) (fun _ _ => Nat.zero_le _) he
  · rw [MvPolynomial.notMem_support_iff.mp he]; simp

private lemma polyL1_eq_sum_of_support_subset {m : ℕ} (F : MvPolynomial (Fin m) ℤ)
    (s : Finset (Fin m →₀ ℕ)) (hs : F.support ⊆ s) :
    polyL1 F = ∑ e ∈ s, (MvPolynomial.coeff e F).natAbs := by
  rw [polyL1]
  exact Finset.sum_subset hs fun e _ hnot => by simp [MvPolynomial.notMem_support_iff.mp hnot]

private lemma polyL1_add_le {m : ℕ} (F G : MvPolynomial (Fin m) ℤ) :
    polyL1 (F + G) ≤ polyL1 F + polyL1 G := by
  classical
  have hsub : (F + G).support ⊆ F.support ∪ G.support := MvPolynomial.support_add
  rw [polyL1_eq_sum_of_support_subset (F + G) (F.support ∪ G.support) hsub,
    polyL1_eq_sum_of_support_subset F (F.support ∪ G.support) Finset.subset_union_left,
    polyL1_eq_sum_of_support_subset G (F.support ∪ G.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => by
    rw [MvPolynomial.coeff_add]
    exact Int.natAbs_add_le _ _

private lemma polyL1_neg {m : ℕ} (F : MvPolynomial (Fin m) ℤ) : polyL1 (-F) = polyL1 F := by
  have hsupp : (-F).support = F.support := by
    ext e; simp [MvPolynomial.mem_support_iff]
  simp only [polyL1, hsupp, MvPolynomial.coeff_neg, Int.natAbs_neg]

private lemma polyL1_smul {m : ℕ} (c : ℤ) (F : MvPolynomial (Fin m) ℤ) :
    polyL1 (c • F) = c.natAbs * polyL1 F := by
  by_cases hc : c = 0
  · subst hc; simp [polyL1_zero]
  · have hsupp : (c • F).support = F.support := by
      ext e
      rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul,
        smul_eq_mul, mul_ne_zero_iff]
      exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
    simp only [polyL1, hsupp, MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul, Finset.mul_sum]

private lemma polyL1_sum_le {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) ℤ) :
    polyL1 (∑ a ∈ s, f a) ≤ ∑ a ∈ s, polyL1 (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyL1_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ x ∈ s, f x).natAbs ≤ ∑ x ∈ s, (f x).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma polyL1_mul_le {m : ℕ} (F G : MvPolynomial (Fin m) ℤ) :
    polyL1 (F * G) ≤ polyL1 F * polyL1 G := by
  classical
  have hsub : (F * G).support ⊆ F.support + G.support := MvPolynomial.support_mul F G
  rw [polyL1_eq_sum_of_support_subset (F * G) (F.support + G.support) hsub]
  calc ∑ e ∈ F.support + G.support, (MvPolynomial.coeff e (F * G)).natAbs
      ≤ ∑ e ∈ F.support + G.support,
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e,
            (MvPolynomial.coeff x.1 F).natAbs * (MvPolynomial.coeff x.2 G).natAbs := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [MvPolynomial.coeff_mul]
        calc (∑ x ∈ Finset.HasAntidiagonal.antidiagonal e, MvPolynomial.coeff x.1 F * MvPolynomial.coeff x.2 G).natAbs
            ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e, (MvPolynomial.coeff x.1 F * MvPolynomial.coeff x.2 G).natAbs :=
              natAbs_sum_le _ _
          _ = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e, (MvPolynomial.coeff x.1 F).natAbs * (MvPolynomial.coeff x.2 G).natAbs := by
              refine Finset.sum_congr rfl fun x _ => Int.natAbs_mul _ _
    _ = ∑ a ∈ F.support, ∑ b ∈ G.support, (MvPolynomial.coeff a F).natAbs * (MvPolynomial.coeff b G).natAbs := by
        rw [← Finset.sum_product']
        have hzero : ∀ e ∈ F.support + G.support,
            ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e, (MvPolynomial.coeff x.1 F).natAbs * (MvPolynomial.coeff x.2 G).natAbs =
              ∑ x ∈ (F.support ×ˢ G.support).filter (fun p => p.1 + p.2 = e),
                (MvPolynomial.coeff x.1 F).natAbs * (MvPolynomial.coeff x.2 G).natAbs := by
          intro e _
          have hsub1 : (F.support ×ˢ G.support).filter (fun p => p.1 + p.2 = e) ⊆ Finset.HasAntidiagonal.antidiagonal e := by
            intro p hp
            exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
          symm
          exact Finset.sum_subset hsub1 fun p hp hnot => by
            have had := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            by_cases h1 : p.1 ∈ F.support
            · have h2 : p.2 ∉ G.support := fun h2 => hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, had⟩)
              simp [MvPolynomial.notMem_support_iff.mp h2]
            · simp [MvPolynomial.notMem_support_iff.mp h1]
        rw [Finset.sum_congr rfl hzero]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) => p.1 + p.2)]
        intro p hp
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact Finset.add_mem_add h1 h2
    _ = polyL1 F * polyL1 G := by
        rw [polyL1, polyL1, Finset.sum_mul]
        simp_rw [Finset.mul_sum]

private lemma polyL1_prod_le {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) ℤ) :
    polyL1 (∏ a ∈ s, f a) ≤ ∏ a ∈ s, polyL1 (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : polyL1 (1 : MvPolynomial (Fin m) ℤ) = 1 := by
      have hsupp : (1 : MvPolynomial (Fin m) ℤ).support = {0} := by
        ext e; simp
      simp [polyL1, hsupp]
    simp [h1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (polyL1_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

private lemma polyL1_mvHasse_le {m : ℕ} {r : Fin m → ℕ} (i : Fin m → ℕ)
    {F : MvPolynomial (Fin m) ℤ} (hF : DegLe r F) :
    polyL1 (mvHasse i F) ≤ 2 ^ (∑ j : Fin m, r j) * polyL1 F := by
  classical
  have hsupp : (mvHasse i F).support ⊆ F.support.image (fun d => d - toFinsupp i) := by
    intro e he
    rw [MvPolynomial.mem_support_iff, coeff_mvHasse] at he
    have hne : MvPolynomial.coeff (e + toFinsupp i) F ≠ 0 := right_ne_zero_of_mul he
    exact Finset.mem_image.mpr ⟨e + toFinsupp i, MvPolynomial.mem_support_iff.mpr hne,
      add_tsub_cancel_right e (toFinsupp i)⟩
  calc polyL1 (mvHasse i F)
      = ∑ e ∈ (mvHasse i F).support,
          ((∏ j : Fin m, ((e j + i j).choose (i j) : ℤ)) * MvPolynomial.coeff (e + toFinsupp i) F).natAbs := by
        refine Finset.sum_congr rfl fun e _ => by rw [coeff_mvHasse]
    _ ≤ ∑ e ∈ (mvHasse i F).support,
          2 ^ (∑ j : Fin m, r j) * (MvPolynomial.coeff (e + toFinsupp i) F).natAbs := by
        refine Finset.sum_le_sum fun e he => ?_
        rw [Int.natAbs_mul]
        apply Nat.mul_le_mul_right
        have hne : MvPolynomial.coeff (e + toFinsupp i) F ≠ 0 := by
          rw [MvPolynomial.mem_support_iff, coeff_mvHasse] at he
          exact right_ne_zero_of_mul he
        have hdeg := hF (e + toFinsupp i) (MvPolynomial.mem_support_iff.mpr hne)
        have hprod_nat : (∏ j : Fin m, ((e j + i j).choose (i j) : ℤ)).natAbs =
            ∏ j : Fin m, (e j + i j).choose (i j) := by
          rw [← Nat.cast_prod, Int.natAbs_natCast]
        rw [hprod_nat, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun j _ => ?_
        have hle : e j + i j ≤ r j := by
          have := hdeg j; simpa [Finsupp.add_apply, toFinsupp_apply] using this
        exact (Nat.choose_le_two_pow (e j + i j) (i j)).trans (Nat.pow_le_pow_right (by omega) hle)
    _ = 2 ^ (∑ j : Fin m, r j) * ∑ e ∈ (mvHasse i F).support, (MvPolynomial.coeff (e + toFinsupp i) F).natAbs := by
        rw [← Finset.mul_sum]
    _ ≤ 2 ^ (∑ j : Fin m, r j) * polyL1 F := by
        apply Nat.mul_le_mul_left
        rw [polyL1]
        have hinj : Set.InjOn (fun e : Fin m →₀ ℕ => e + toFinsupp i) (mvHasse i F).support :=
          fun _ _ _ _ h => add_right_cancel h
        have himg_sub : (mvHasse i F).support.image (fun e => e + toFinsupp i) ⊆ F.support := by
          intro d hd
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
          rw [MvPolynomial.mem_support_iff, coeff_mvHasse] at he
          exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul he)
        calc ∑ e ∈ (mvHasse i F).support, (MvPolynomial.coeff (e + toFinsupp i) F).natAbs
            = ∑ d ∈ (mvHasse i F).support.image (fun e => e + toFinsupp i), (MvPolynomial.coeff d F).natAbs :=
              (Finset.sum_image (f := fun d => (MvPolynomial.coeff d F).natAbs) (fun a ha b hb h => hinj ha hb h)).symm
          _ ≤ ∑ d ∈ F.support, (MvPolynomial.coeff d F).natAbs :=
              Finset.sum_le_sum_of_subset himg_sub

private lemma eval_real_abs_le_polyL1 {m : ℕ} {r : Fin m → ℕ}
    {F : MvPolynomial (Fin m) ℤ} (hF : DegLe r F) (x : Fin m → ℝ) (B : ℝ)
    (hB1 : 1 ≤ B) (hx : ∀ j : Fin m, |x j| ≤ B) :
    |MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) F)| ≤
      (polyL1 F : ℝ) * B ^ (∑ j : Fin m, r j) := by
  classical
  rw [MvPolynomial.eval_eq']
  have hsub : (MvPolynomial.map (Int.castRingHom ℝ) F).support ⊆ F.support := by
    intro e he
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at he
    exact MvPolynomial.mem_support_iff.mpr fun h0 => he (by simp [h0])
  rw [Finset.sum_subset hsub (fun e _ hnot => by simp [MvPolynomial.notMem_support_iff.mp hnot])]
  calc |∑ e ∈ F.support, MvPolynomial.coeff e (MvPolynomial.map (Int.castRingHom ℝ) F) * ∏ j : Fin m, x j ^ e j|
      ≤ ∑ e ∈ F.support, |MvPolynomial.coeff e (MvPolynomial.map (Int.castRingHom ℝ) F) * ∏ j : Fin m, x j ^ e j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ F.support, ((MvPolynomial.coeff e F).natAbs : ℝ) * B ^ (∑ j : Fin m, r j) := by
        refine Finset.sum_le_sum fun e he => ?_
        rw [abs_mul, MvPolynomial.coeff_map, eq_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
          Int.cast_natCast, Finset.abs_prod]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => ?_
        rw [abs_pow]
        calc |x j| ^ e j ≤ B ^ e j := pow_le_pow_left₀ (abs_nonneg _) (hx j) (e j)
          _ ≤ B ^ r j := pow_le_pow_right₀ hB1 (hF e he j)
    _ = (polyL1 F : ℝ) * B ^ (∑ j : Fin m, r j) := by
        rw [← Finset.sum_mul, polyL1, Nat.cast_sum]

-- Embedding MvPolynomial (Fin m) R and MvPolynomial (Fin 1) R into MvPolynomial (Fin (m + 1)) R
private noncomputable def embedInit {m : ℕ} {R : Type*} [CommRing R] :
    MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin (m + 1)) R :=
  MvPolynomial.rename Fin.castSucc

private noncomputable def embedLast {m : ℕ} {R : Type*} [CommRing R] :
    MvPolynomial (Fin 1) R →ₐ[R] MvPolynomial (Fin (m + 1)) R :=
  MvPolynomial.rename (fun _ => Fin.last m)

private noncomputable def snocFinsupp {m : ℕ} (e₁ : Fin m →₀ ℕ) (e₂ : Fin 1 →₀ ℕ) :
    Fin (m + 1) →₀ ℕ :=
  toFinsupp (Fin.snoc (fun j => e₁ j) (e₂ 0))

private lemma snocFinsupp_castSucc {m : ℕ} (e₁ : Fin m →₀ ℕ) (e₂ : Fin 1 →₀ ℕ) (j : Fin m) :
    snocFinsupp e₁ e₂ j.castSucc = e₁ j := by
  simp [snocFinsupp, Fin.snoc_castSucc]

private lemma snocFinsupp_last {m : ℕ} (e₁ : Fin m →₀ ℕ) (e₂ : Fin 1 →₀ ℕ) :
    snocFinsupp e₁ e₂ (Fin.last m) = e₂ 0 := by
  simp [snocFinsupp, Fin.snoc_last]

private noncomputable def initFinsupp {m : ℕ} (e : Fin (m + 1) →₀ ℕ) : Fin m →₀ ℕ :=
  toFinsupp (fun j => e j.castSucc)

private noncomputable def lastFinsupp {m : ℕ} (e : Fin (m + 1) →₀ ℕ) : Fin 1 →₀ ℕ :=
  toFinsupp (fun _ => e (Fin.last m))

private lemma snoc_init_last {m : ℕ} (e : Fin (m + 1) →₀ ℕ) :
    snocFinsupp (initFinsupp e) (lastFinsupp e) = e := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [snocFinsupp_last, lastFinsupp]
  · simp [snocFinsupp_castSucc, initFinsupp]

private lemma coeff_embedInit_mul_embedLast {m : ℕ} {R : Type*} [CommRing R]
    (U : MvPolynomial (Fin m) R) (V : MvPolynomial (Fin 1) R) (e : Fin (m + 1) →₀ ℕ) :
    MvPolynomial.coeff e (embedInit U * embedLast V) =
      MvPolynomial.coeff (initFinsupp e) U * MvPolynomial.coeff (lastFinsupp e) V := by
  classical
  have hU : embedInit U = ∑ a ∈ U.support, MvPolynomial.monomial (snocFinsupp a 0) (MvPolynomial.coeff a U) := by
    conv_lhs => rw [U.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [embedInit, MvPolynomial.rename_monomial]
    refine congrArg (fun d => MvPolynomial.monomial d (MvPolynomial.coeff a U)) ?_
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [snocFinsupp_last, Finsupp.zero_apply, Finsupp.mapDomain_of_notMem_range]
      intro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
    · rw [snocFinsupp_castSucc, Finsupp.mapDomain_apply (Fin.castSucc_injective m)]
  have hV : embedLast (m := m) V =
      ∑ b ∈ V.support, MvPolynomial.monomial (snocFinsupp (m := m) 0 b) (MvPolynomial.coeff b V) := by
    conv_lhs => rw [V.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [embedLast, MvPolynomial.rename_monomial]
    refine congrArg (fun d => MvPolynomial.monomial d (MvPolynomial.coeff b V)) ?_
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [snocFinsupp_last]
      have : (Finsupp.mapDomain (fun _ : Fin 1 => Fin.last m) b) (Fin.last m) = b 0 := by
        rw [Finsupp.mapDomain_apply (fun x y _ => Subsingleton.elim x y)]
      exact this
    · rw [snocFinsupp_castSucc, Finsupp.zero_apply, Finsupp.mapDomain_of_notMem_range]
      intro ⟨_, hi⟩; exact Fin.castSucc_ne_last i hi.symm
  rw [hU, hV, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MvPolynomial.monomial_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hsum_eq : ∀ (a : Fin m →₀ ℕ) (b : Fin 1 →₀ ℕ),
      snocFinsupp a 0 + snocFinsupp 0 b = snocFinsupp a b := fun a b => by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [snocFinsupp_last]
    · simp [snocFinsupp_castSucc]
  simp_rw [hsum_eq]
  have hiff : ∀ a b, snocFinsupp a b = e ↔ a = initFinsupp e ∧ b = lastFinsupp e := fun a b => by
    constructor
    · intro h
      constructor
      · ext i; have := congrArg (fun f : Fin (m + 1) →₀ ℕ => f i.castSucc) h
        simpa [snocFinsupp_castSucc, initFinsupp] using this
      · exact fin1_finsupp_ext (by
          have := congrArg (fun f : Fin (m + 1) →₀ ℕ => f (Fin.last m)) h
          simpa [snocFinsupp_last, lastFinsupp] using this)
    · rintro ⟨rfl, rfl⟩; exact snoc_init_last e
  by_cases ha : initFinsupp e ∈ U.support
  · rw [Finset.sum_eq_single (initFinsupp e)]
    · by_cases hb : lastFinsupp e ∈ V.support
      · rw [Finset.sum_eq_single (lastFinsupp e)]
        · simp [snoc_init_last]
        · intro b _ hne; simp [hiff, hne]
        · intro h; exact (h hb).elim
      · rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero]
        refine Finset.sum_eq_zero fun b hb' => ?_
        have hne : b ≠ lastFinsupp e := fun h => hb (h ▸ hb')
        simp [hiff, hne]
    · intro a _ hne
      refine Finset.sum_eq_zero fun b _ => by simp [hiff, hne]
    · intro h; exact (h ha).elim
  · rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]
    refine Finset.sum_eq_zero fun a ha' => Finset.sum_eq_zero fun b _ => ?_
    have hne : a ≠ initFinsupp e := fun h => ha (h ▸ ha')
    simp [hiff, hne]

private lemma mvHasse_embedInit_mul_embedLast {m : ℕ} {R : Type*} [CommRing R]
    (a : Fin m → ℕ) (b : ℕ) (U : MvPolynomial (Fin m) R) (V : MvPolynomial (Fin 1) R) :
    mvHasse (Fin.snoc a b) (embedInit U * embedLast V) =
      embedInit (mvHasse a U) * embedLast (mvHasse (fun _ => b) V) := by
  ext e
  rw [coeff_mvHasse, coeff_embedInit_mul_embedLast, coeff_embedInit_mul_embedLast,
    coeff_mvHasse, coeff_mvHasse]
  have hinit : initFinsupp (e + toFinsupp (Fin.snoc a b)) = initFinsupp e + toFinsupp a := by
    ext j; simp [initFinsupp, Fin.snoc_castSucc]
  have hlast : lastFinsupp (e + toFinsupp (Fin.snoc a b)) = lastFinsupp e + toFinsupp (fun _ => b) :=
    fin1_finsupp_ext (by simp [lastFinsupp, Fin.snoc_last])
  rw [hinit, hlast, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, initFinsupp, lastFinsupp, toFinsupp_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  ring

private lemma eval_embedInit {m : ℕ} {R : Type*} [CommRing R]
    (x : Fin (m + 1) → R) (U : MvPolynomial (Fin m) R) :
    MvPolynomial.eval x (embedInit U) = MvPolynomial.eval (fun j => x j.castSucc) U := by
  rw [embedInit, MvPolynomial.eval_rename]; rfl

private lemma eval_embedLast {m : ℕ} {R : Type*} [CommRing R]
    (x : Fin (m + 1) → R) (V : MvPolynomial (Fin 1) R) :
    MvPolynomial.eval x (embedLast V) = MvPolynomial.eval (fun _ => x (Fin.last m)) V := by
  rw [embedLast, MvPolynomial.eval_rename]; rfl

private lemma polyL1_embedInit_mul_embedLast {m : ℕ}
    (U : MvPolynomial (Fin m) ℤ) (V : MvPolynomial (Fin 1) ℤ) :
    polyL1 (embedInit U * embedLast V) = polyL1 U * polyL1 V := by
  classical
  have hsupp : (embedInit U * embedLast V).support =
      (U.support ×ˢ V.support).image (fun p => snocFinsupp p.1 p.2) := by
    ext e
    simp only [MvPolynomial.mem_support_iff, coeff_embedInit_mul_embedLast, Finset.mem_image,
      Finset.mem_product, mul_ne_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(initFinsupp e, lastFinsupp e), ⟨h1, h2⟩, snoc_init_last e⟩
    · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, rfl⟩
      have hi : initFinsupp (snocFinsupp a b) = a := by ext j; simp [initFinsupp, snocFinsupp_castSucc]
      have hl : lastFinsupp (snocFinsupp a b) = b :=
        fin1_finsupp_ext (by simp [lastFinsupp, snocFinsupp_last])
      rw [hi, hl]; exact ⟨h1, h2⟩
  rw [polyL1, hsupp, Finset.sum_image]
  · rw [Finset.sum_product, polyL1, polyL1, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [coeff_embedInit_mul_embedLast, Int.natAbs_mul]
    have hi : initFinsupp (snocFinsupp a b) = a := by ext j; simp [initFinsupp, snocFinsupp_castSucc]
    have hl : lastFinsupp (snocFinsupp a b) = b :=
      fin1_finsupp_ext (by simp [lastFinsupp, snocFinsupp_last])
    rw [hi, hl]
  · intro p₁ _ p₂ _ h
    have hi : p₁.1 = p₂.1 := by
      ext j; have := congrArg (fun f : Fin (m + 1) →₀ ℕ => f j.castSucc) h
      simpa [snocFinsupp_castSucc] using this
    have hl : p₁.2 = p₂.2 := fin1_finsupp_ext (by
      have := congrArg (fun f : Fin (m + 1) →₀ ℕ => f (Fin.last m)) h
      simpa [snocFinsupp_last] using this)
    exact Prod.ext hi hl

-- Primitive integer factorization for separated variables:
-- If W ∈ ℤ[X₀..X_m] is nonzero and W_ℚ = embedInit P * embedLast Q,
-- then ∃ U ∈ ℤ[X₀..X_{m-1}], V ∈ ℤ[X_m] nonzero with W = embedInit U * embedLast V!
private lemma split_separated_int {m : ℕ} (W : MvPolynomial (Fin (m + 1)) ℤ) (hW : W ≠ 0)
    (P : MvPolynomial (Fin m) ℚ) (Q : MvPolynomial (Fin 1) ℚ)
    (hWQ : MvPolynomial.map (Int.castRingHom ℚ) W = embedInit P * embedLast Q) :
    ∃ (U : MvPolynomial (Fin m) ℤ) (V : MvPolynomial (Fin 1) ℤ),
      U ≠ 0 ∧ V ≠ 0 ∧ W = embedInit U * embedLast V := by
  classical
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at hWQ
    apply hW
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (hWQ.trans (map_zero _).symm)
  have hQ0 : Q ≠ 0 := by
    intro h0; rw [h0, map_zero, mul_zero] at hWQ
    apply hW
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (hWQ.trans (map_zero _).symm)
  -- Clear denominators of P
  let D : ℕ := ∏ a ∈ P.support, (MvPolynomial.coeff a P).den
  have hD_pos : 0 < D := Finset.prod_pos fun a _ => Rat.den_pos _
  let Pint : MvPolynomial (Fin m) ℤ :=
    ∑ a ∈ P.support, MvPolynomial.monomial a ((MvPolynomial.coeff a P).num * (D / (MvPolynomial.coeff a P).den : ℕ))
  have hPint_map : MvPolynomial.map (Int.castRingHom ℚ) Pint = (D : ℚ) • P := by
    ext a
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
    simp only [Pint, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases ha : a ∈ P.support
    · rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, eq_intCast, Int.cast_mul, Int.cast_natCast]
        have hdvd : (MvPolynomial.coeff a P).den ∣ D := Finset.dvd_prod_of_mem _ ha
        have hmul : ((D / (MvPolynomial.coeff a P).den : ℕ) : ℚ) * ((MvPolynomial.coeff a P).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hrat := Rat.mul_den_eq_num (MvPolynomial.coeff a P)
        have hden_ne : ((MvPolynomial.coeff a P).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos _).ne'
        calc ((MvPolynomial.coeff a P).num : ℚ) * ((D / (MvPolynomial.coeff a P).den : ℕ) : ℚ)
            = (MvPolynomial.coeff a P * ((MvPolynomial.coeff a P).den : ℚ)) *
                ((D / (MvPolynomial.coeff a P).den : ℕ) : ℚ) := by rw [← hrat]
          _ = MvPolynomial.coeff a P * (((D / (MvPolynomial.coeff a P).den : ℕ) : ℚ) *
                ((MvPolynomial.coeff a P).den : ℚ)) := by ring
          _ = (D : ℚ) * MvPolynomial.coeff a P := by rw [hmul, mul_comm]
      · intro b _ hba; simp [hba]
      · intro h; exact (h ha).elim
    · rw [MvPolynomial.notMem_support_iff.mp ha, mul_zero]
      have : (∑ x ∈ P.support, if x = a then (MvPolynomial.coeff x P).num * ↑(D / (MvPolynomial.coeff x P).den) else (0 : ℤ)) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [show x ≠ a from fun h => ha (h ▸ hx)]
      rw [this, map_zero]
  have hPint0 : Pint ≠ 0 := by
    intro h0; rw [h0, map_zero] at hPint_map
    have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have := smul_eq_zero.mp hPint_map.symm
    exact hP0 (this.resolve_left hDne)
  -- Divide Pint by g = gcd of its coefficients so U is primitive (gcd = 1)
  let g : ℕ := Pint.support.gcd fun a => (MvPolynomial.coeff a Pint).natAbs
  have hg_pos : 0 < g := by
    rw [Nat.pos_iff_ne_zero]
    intro hg0
    apply hPint0
    ext a
    rw [MvPolynomial.coeff_zero]
    by_cases ha : a ∈ Pint.support
    · have hdvd : g ∣ (MvPolynomial.coeff a Pint).natAbs := Finset.gcd_dvd ha
      rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
      exact hdvd
    · exact MvPolynomial.notMem_support_iff.mp ha
  let U : MvPolynomial (Fin m) ℤ :=
    ∑ a ∈ Pint.support, MvPolynomial.monomial a (MvPolynomial.coeff a Pint / (g : ℤ))
  have hU_mul : (g : ℤ) • U = Pint := by
    ext a
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    simp only [U, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases ha : a ∈ Pint.support
    · rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        have hdvd : (g : ℤ) ∣ MvPolynomial.coeff a Pint :=
          Int.natCast_dvd.mpr (Finset.gcd_dvd ha)
        exact Int.mul_ediv_cancel' hdvd
      · intro b _ hba; simp [hba]
      · intro h; exact (h ha).elim
    · rw [MvPolynomial.notMem_support_iff.mp ha]
      have : (∑ x ∈ Pint.support, if x = a then MvPolynomial.coeff x Pint / ↑g else (0 : ℤ)) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [show x ≠ a from fun h => ha (h ▸ hx)]
      rw [this, mul_zero]
  have hU0 : U ≠ 0 := by
    intro h0; rw [h0, smul_zero] at hU_mul; exact hPint0 hU_mul.symm
  have hU_gcd : U.support.gcd (fun a => (MvPolynomial.coeff a U).natAbs) = 1 := by
    have hmul_gcd : g * U.support.gcd (fun a => (MvPolynomial.coeff a U).natAbs) = g := by
      have hsupp : U.support = Pint.support := by
        ext a
        have := congrArg (MvPolynomial.coeff a) hU_mul
        rw [MvPolynomial.coeff_smul, smul_eq_mul] at this
        simp only [MvPolynomial.mem_support_iff, ← this, mul_ne_zero_iff]
        exact ⟨fun h => ⟨Nat.cast_ne_zero.mpr hg_pos.ne', h⟩, fun h => h.2⟩
      have hgm := Finset.gcd_mul_left (s := Pint.support) (f := fun a => (MvPolynomial.coeff a U).natAbs) (a := g)
      simp only [normalize_eq] at hgm
      rw [hsupp, ← hgm]
      have heq : ∀ a ∈ Pint.support, g * (MvPolynomial.coeff a U).natAbs = (MvPolynomial.coeff a Pint).natAbs := by
        intro a _
        have := congrArg (MvPolynomial.coeff a) hU_mul
        rw [MvPolynomial.coeff_smul, smul_eq_mul] at this
        rw [← this, Int.natAbs_mul, Int.natAbs_natCast]
      exact Finset.gcd_congr rfl heq
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul_gcd)
  -- Let Q' = ((g : ℚ) / (D : ℚ)) • Q, so W_ℚ = embedInit U_ℚ * embedLast Q'
  let Q' : MvPolynomial (Fin 1) ℚ := ((g : ℚ) / (D : ℚ)) • Q
  have hWQ' : MvPolynomial.map (Int.castRingHom ℚ) W =
      embedInit (MvPolynomial.map (Int.castRingHom ℚ) U) * embedLast Q' := by
    have hU_map : MvPolynomial.map (Int.castRingHom ℚ) U = ((D : ℚ) / (g : ℚ)) • P := by
      have hgne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have h2 : (g : ℚ) • MvPolynomial.map (Int.castRingHom ℚ) U = (D : ℚ) • P := by
        ext a
        have ha := congrArg (MvPolynomial.coeff a) hU_mul
        rw [MvPolynomial.coeff_smul, smul_eq_mul] at ha
        have hP := congrArg (MvPolynomial.coeff a) hPint_map
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul] at hP
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul,
          MvPolynomial.coeff_map, ← hP, ← ha]
        simp
      calc MvPolynomial.map (Int.castRingHom ℚ) U
          = (g : ℚ)⁻¹ • ((g : ℚ) • MvPolynomial.map (Int.castRingHom ℚ) U) := by
            rw [inv_smul_smul₀ hgne]
        _ = (g : ℚ)⁻¹ • ((D : ℚ) • P) := by rw [h2]
        _ = ((D : ℚ) / (g : ℚ)) • P := by rw [smul_smul, div_eq_inv_mul, mul_comm]
    rw [hU_map, hWQ]
    have hgne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have h1 : embedInit (((D : ℚ) / (g : ℚ)) • P) = ((D : ℚ) / (g : ℚ)) • embedInit P :=
      map_smul embedInit _ P
    have h2 : embedLast (m := m) Q' = ((g : ℚ) / (D : ℚ)) • embedLast (m := m) Q :=
      map_smul (embedLast (m := m)) _ Q
    rw [h1, h2, smul_mul_smul_comm]
    have hmul1 : (D : ℚ) / (g : ℚ) * ((g : ℚ) / (D : ℚ)) = 1 := by field_simp [hgne, hDne]
    rw [hmul1, one_smul]
  -- Every coefficient of Q' has den = 1 (hence is an integer!)
  have hQ'_den : ∀ b : Fin 1 →₀ ℕ, (MvPolynomial.coeff b Q').den = 1 := by
    intro b
    have hdvd : (MvPolynomial.coeff b Q').den ∣ U.support.gcd (fun a => (MvPolynomial.coeff a U).natAbs) := by
      rw [Finset.dvd_gcd_iff]
      intro a _
      have hc := congrArg (MvPolynomial.coeff (snocFinsupp a b)) hWQ'
      rw [MvPolynomial.coeff_map, coeff_embedInit_mul_embedLast] at hc
      have hi : initFinsupp (snocFinsupp a b) = a := by ext j; simp [initFinsupp, snocFinsupp_castSucc]
      have hl : lastFinsupp (snocFinsupp a b) = b :=
        fin1_finsupp_ext (by simp [lastFinsupp, snocFinsupp_last])
      rw [hi, hl, MvPolynomial.coeff_map] at hc
      simp only [eq_intCast] at hc
      -- hc : (W_ab : ℚ) = (U_a : ℚ) * Q'_b
      let q := MvPolynomial.coeff b Q'
      have hmul_den : ((MvPolynomial.coeff (snocFinsupp a b) W * (q.den : ℤ) : ℤ) : ℚ) =
          ((MvPolynomial.coeff a U * q.num : ℤ) : ℚ) := by
        push_cast
        rw [hc, mul_assoc]
        congr 1
        exact Rat.mul_den_eq_num q
      have hint : MvPolynomial.coeff (snocFinsupp a b) W * (q.den : ℤ) =
          MvPolynomial.coeff a U * q.num := Int.cast_injective hmul_den
      have hdvd_mul : q.den ∣ (MvPolynomial.coeff a U).natAbs * q.num.natAbs := by
        have h1 : (q.den : ℤ) ∣ MvPolynomial.coeff a U * q.num :=
          ⟨MvPolynomial.coeff (snocFinsupp a b) W, by linarith⟩
        have h2 := Int.natCast_dvd.mp h1
        rwa [Int.natAbs_mul] at h2
      exact (Nat.Coprime.symm q.reduced).dvd_of_dvd_mul_right hdvd_mul
    rw [hU_gcd] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd
  let V : MvPolynomial (Fin 1) ℤ :=
    ∑ b ∈ Q'.support, MvPolynomial.monomial b (MvPolynomial.coeff b Q').num
  have hV_map : MvPolynomial.map (Int.castRingHom ℚ) V = Q' := by
    ext b
    rw [MvPolynomial.coeff_map]
    simp only [V, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hb : b ∈ Q'.support
    · rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte, eq_intCast]
        have hden := hQ'_den b
        have hrat := Rat.mul_den_eq_num (MvPolynomial.coeff b Q')
        rw [hden, Nat.cast_one, mul_one] at hrat
        exact hrat.symm
      · intro c _ hcb; simp [hcb]
      · intro h; exact (h hb).elim
    · rw [MvPolynomial.notMem_support_iff.mp hb]
      have : (∑ x ∈ Q'.support, if x = b then (MvPolynomial.coeff x Q').num else (0 : ℤ)) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [show x ≠ b from fun h => hb (h ▸ hx)]
      rw [this, map_zero]
  have hW_eq : W = embedInit U * embedLast V := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hWQ', map_mul]
    congr 1
    · dsimp only [embedInit]; rw [← MvPolynomial.map_rename]
    · dsimp only [embedLast]; rw [← hV_map, ← MvPolynomial.map_rename]
  have hV0 : V ≠ 0 := by
    intro h0; rw [h0, map_zero, mul_zero] at hW_eq; exact hW hW_eq
  exact ⟨U, V, hU0, hV0, hW_eq⟩

/- ============================================================================
   SECTION 3: Generalized Wronskian Lemma
   ============================================================================ -/

-- Constant-ratio lemma: if f, g ∈ ℚ[X₀..X_{m-1}], g ≠ 0, and g * pderiv r f = f * pderiv r g ∀ r,
-- then ∃ c : ℚ, f = C c * g.
private lemma const_ratio_of_pderiv_eq :
    ∀ (m : ℕ) (f g : MvPolynomial (Fin m) ℚ), g ≠ 0 →
      (∀ r : Fin m, g * MvPolynomial.pderiv r f = f * MvPolynomial.pderiv r g) →
      ∃ c : ℚ, f = MvPolynomial.C c * g
  | 0, f, g, hg, _ => by
    have hf_c : f = MvPolynomial.C (MvPolynomial.eval Fin.elim0 f) := by
      ext e; have he : e = 0 := Subsingleton.elim _ _; subst he
      rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq',
        Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
      · simp
      · intro b _ hb; exact absurd (Subsingleton.elim b 0) hb
      · intro h0; simp [MvPolynomial.notMem_support_iff.mp h0]
    have hg_c : g = MvPolynomial.C (MvPolynomial.eval Fin.elim0 g) := by
      ext e; have he : e = 0 := Subsingleton.elim _ _; subst he
      rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq',
        Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
      · simp
      · intro b _ hb; exact absurd (Subsingleton.elim b 0) hb
      · intro h0; simp [MvPolynomial.notMem_support_iff.mp h0]
    have hg0 : MvPolynomial.eval Fin.elim0 g ≠ 0 := fun h0 => hg (by rw [hg_c, h0, map_zero])
    refine ⟨MvPolynomial.eval Fin.elim0 f / MvPolynomial.eval Fin.elim0 g, ?_⟩
    calc f = MvPolynomial.C (MvPolynomial.eval Fin.elim0 f) := hf_c
      _ = MvPolynomial.C ((MvPolynomial.eval Fin.elim0 f / MvPolynomial.eval Fin.elim0 g) *
            MvPolynomial.eval Fin.elim0 g) := by rw [div_mul_cancel₀ _ hg0]
      _ = MvPolynomial.C (MvPolynomial.eval Fin.elim0 f / MvPolynomial.eval Fin.elim0 g) *
            MvPolynomial.C (MvPolynomial.eval Fin.elim0 g) := map_mul _ _ _
      _ = _ := by rw [← hg_c]
  | m + 1, f, g, hg, hpd => by
    -- View f, g in R₀[X] where R₀ = MvPolynomial (Fin m) ℚ, then map to K₀[X] where K₀ = FractionRing R₀
    let eqv := MvPolynomial.finSuccEquiv ℚ m
    let fP : Polynomial (MvPolynomial (Fin m) ℚ) := eqv f
    let gP : Polynomial (MvPolynomial (Fin m) ℚ) := eqv g
    have hgP : gP ≠ 0 := fun h0 => hg (eqv.injective (h0.trans (map_zero _).symm))
    -- Derivative in X corresponds to pderiv 0
    have heqv_deriv : ∀ h : MvPolynomial (Fin (m + 1)) ℚ,
        eqv (MvPolynomial.pderiv 0 h) = Polynomial.derivative (eqv h) := by
      intro h
      apply Polynomial.ext; intro k
      rw [Polynomial.coeff_derivative]
      ext e
      simp only [eqv, MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_pderiv,
        Finsupp.cons_zero]
      have hcons : Finsupp.cons k e + Finsupp.single 0 1 = Finsupp.cons (k + 1) e := by
        ext j
        refine Fin.cases ?_ (fun i => ?_) j <;> simp [Finsupp.cons_zero, Finsupp.cons_succ]
      rw [hcons, ← map_natCast MvPolynomial.C, ← map_one MvPolynomial.C, ← map_add,
        mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul, MvPolynomial.finSuccEquiv_coeff_coeff,
        mul_comm]
    have hderiv_eq : gP * Polynomial.derivative fP = fP * Polynomial.derivative gP := by
      have h0 := congrArg eqv (hpd 0)
      simpa only [map_mul, heqv_deriv] using h0
    let K₀ := FractionRing (MvPolynomial (Fin m) ℚ)
    let ι : MvPolynomial (Fin m) ℚ →+* K₀ := algebraMap _ K₀
    let fK : Polynomial K₀ := fP.map ι
    let gK : Polynomial K₀ := gP.map ι
    have hgK : gK ≠ 0 := fun h0 =>
      hgP (Polynomial.map_injective ι (IsFractionRing.injective _ K₀) (h0.trans (Polynomial.map_zero ι).symm))
    have hderiv_K : gK * Polynomial.derivative fK = fK * Polynomial.derivative gK := by
      have h1 := congrArg (Polynomial.map ι) hderiv_eq
      simpa only [Polynomial.map_mul, ← Polynomial.derivative_map] using h1
    -- Reduce fK, gK by gcd in the Euclidean domain K₀[X]
    let d : Polynomial K₀ := EuclideanDomain.gcd fK gK
    have hd0 : d ≠ 0 := fun h0 => hgK (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right fK gK))
    obtain ⟨f₁, hf₁⟩ := EuclideanDomain.gcd_dvd_left fK gK
    obtain ⟨g₁, hg₁⟩ := EuclideanDomain.gcd_dvd_right fK gK
    have hg₁0 : g₁ ≠ 0 := fun h0 => hgK (by rw [hg₁, h0, mul_zero])
    have hcop : IsCoprime f₁ g₁ := by
      have hbez := EuclideanDomain.gcd_eq_gcd_ab fK gK
      refine ⟨EuclideanDomain.gcdA fK gK, EuclideanDomain.gcdB fK gK, ?_⟩
      apply mul_left_cancel₀ hd0
      calc d * (EuclideanDomain.gcdA fK gK * f₁ + EuclideanDomain.gcdB fK gK * g₁)
          = (d * f₁) * EuclideanDomain.gcdA fK gK + (d * g₁) * EuclideanDomain.gcdB fK gK := by ring
        _ = fK * EuclideanDomain.gcdA fK gK + gK * EuclideanDomain.gcdB fK gK := by rw [← hf₁, ← hg₁]
        _ = d := hbez.symm
        _ = d * 1 := (mul_one d).symm
    have hderiv_1 : g₁ * Polynomial.derivative f₁ = f₁ * Polynomial.derivative g₁ := by
      have hderiv_K' : (d * g₁) * Polynomial.derivative (d * f₁) =
          (d * f₁) * Polynomial.derivative (d * g₁) := by
        rwa [← hf₁, ← hg₁]
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at hderiv_K'
      have h2 : d * d * (g₁ * Polynomial.derivative f₁) = d * d * (f₁ * Polynomial.derivative g₁) := by
        linear_combination hderiv_K'
      exact mul_left_cancel₀ (mul_ne_zero hd0 hd0) h2
    have hgdvd : g₁ ∣ Polynomial.derivative g₁ := by
      have h1 : g₁ ∣ f₁ * Polynomial.derivative g₁ := ⟨Polynomial.derivative f₁, hderiv_1.symm⟩
      exact hcop.symm.dvd_of_dvd_mul_left h1
    have hdg₁0 : Polynomial.derivative g₁ = 0 := by
      by_contra hne
      have hle : g₁.natDegree ≤ (Polynomial.derivative g₁).natDegree :=
        Polynomial.natDegree_le_of_dvd hgdvd hne
      have hlt : (Polynomial.derivative g₁).natDegree < g₁.natDegree := by
        have hpos : 0 < g₁.natDegree := by
          by_contra h0
          have hd0' : g₁.natDegree = 0 := by omega
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0', Polynomial.derivative_C] at hne
          exact hne rfl
        exact (Polynomial.natDegree_derivative_le g₁).trans_lt (Nat.sub_lt hpos one_pos)
      omega
    have hcharK : CharZero K₀ :=
      charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) K₀)
    have hdeg_g₁ : g₁.natDegree = 0 := by
      by_contra hne
      have hpos : 0 < g₁.natDegree := Nat.pos_of_ne_zero hne
      have hc := congrArg (fun p => Polynomial.coeff p (g₁.natDegree - 1)) hdg₁0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
      have hsub : g₁.natDegree - 1 + 1 = g₁.natDegree := Nat.sub_add_cancel hpos
      have hcast_eq : ((g₁.natDegree - 1 : ℕ) : K₀) + 1 = ((g₁.natDegree : ℕ) : K₀) := by
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, hsub]
      rw [hsub, hcast_eq] at hc
      have hlc : g₁.coeff g₁.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg₁0
      have hcast : ((g₁.natDegree : ℕ) : K₀) ≠ 0 := Nat.cast_ne_zero.mpr hne
      exact mul_ne_zero hlc hcast hc
    have hg₁_C : g₁ = Polynomial.C (g₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_g₁
    have hcg₁_ne : g₁.coeff 0 ≠ 0 := fun h0 => hg₁0 (by rw [hg₁_C, h0, map_zero])
    have hdf₁0 : Polynomial.derivative f₁ = 0 := by
      rw [hdg₁0, mul_zero] at hderiv_1
      exact (mul_eq_zero.mp hderiv_1).resolve_left hg₁0
    have hdeg_f₁ : f₁.natDegree = 0 := by
      by_contra hne
      have hpos : 0 < f₁.natDegree := Nat.pos_of_ne_zero hne
      have hc := congrArg (fun p => Polynomial.coeff p (f₁.natDegree - 1)) hdf₁0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
      have hsub : f₁.natDegree - 1 + 1 = f₁.natDegree := Nat.sub_add_cancel hpos
      have hcast_eq : ((f₁.natDegree - 1 : ℕ) : K₀) + 1 = ((f₁.natDegree : ℕ) : K₀) := by
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, hsub]
      rw [hsub, hcast_eq] at hc
      have hlc : f₁.coeff f₁.natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => hne (by simp [h0]))
      have hcast : ((f₁.natDegree : ℕ) : K₀) ≠ 0 := Nat.cast_ne_zero.mpr hne
      exact mul_ne_zero hlc hcast hc
    have hf₁_C : f₁ = Polynomial.C (f₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_f₁
    -- So fK = C (f₁.coeff 0 / g₁.coeff 0) * gK in K₀[X]
    let rat : K₀ := f₁.coeff 0 / g₁.coeff 0
    have hrat_eq : fK = Polynomial.C rat * gK := by
      calc fK = d * f₁ := hf₁
        _ = d * Polynomial.C (f₁.coeff 0) := by conv_lhs => rw [hf₁_C]
        _ = d * Polynomial.C (rat * g₁.coeff 0) := by rw [div_mul_cancel₀ _ hcg₁_ne]
        _ = Polynomial.C rat * (d * Polynomial.C (g₁.coeff 0)) := by rw [map_mul]; ring
        _ = Polynomial.C rat * (d * g₁) := by rw [← hg₁_C]
        _ = Polynomial.C rat * gK := by rw [← hg₁]
    -- Write rat = ι p / ι q with p, q ∈ MvPolynomial (Fin m) ℚ, q ≠ 0
    obtain ⟨⟨p, ⟨q, hq_mem⟩⟩, hr_eq⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin m) ℚ)) rat
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq_mem
    have hqf_pg_P : Polynomial.C q * fP = Polynomial.C p * gP := by
      apply Polynomial.map_injective ι (IsFractionRing.injective _ K₀)
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C]
      change Polynomial.C (ι q) * fK = Polynomial.C (ι p) * gK
      rw [hrat_eq, ← mul_assoc, ← map_mul, mul_comm (ι q) rat]
      have hr' : rat * ι q = ι p := hr_eq
      rw [hr']
    -- Lift back to MvPolynomial (Fin (m + 1)) ℚ via rename Fin.succ
    let lift : MvPolynomial (Fin m) ℚ →ₐ[ℚ] MvPolynomial (Fin (m + 1)) ℚ := MvPolynomial.rename Fin.succ
    have heqv_lift : ∀ h : MvPolynomial (Fin m) ℚ, eqv (lift h) = Polynomial.C h := by
      intro h
      apply Polynomial.ext; intro k
      simp only [Polynomial.coeff_C]
      ext e
      simp only [eqv, MvPolynomial.finSuccEquiv_coeff_coeff]
      by_cases hk : k = 0
      · subst hk
        simp only [↓reduceIte]
        have hcons : Finsupp.cons 0 e = Finsupp.mapDomain Fin.succ e := by
          ext j
          refine Fin.cases ?_ (fun i => ?_) j
          · rw [Finsupp.cons_zero, Finsupp.mapDomain_of_notMem_range]
            intro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi
          · rw [Finsupp.cons_succ, Finsupp.mapDomain_apply (Fin.succ_injective m)]
        dsimp only [lift]
        rw [hcons, MvPolynomial.coeff_rename_mapDomain _ (Fin.succ_injective m)]
      · simp only [if_neg hk, MvPolynomial.coeff_zero]
        dsimp only [lift]
        have hnot : Finsupp.cons k e ∉ (MvPolynomial.rename Fin.succ h).support := by
          intro hmem
          have hsupp : (MvPolynomial.rename Fin.succ h).support =
              h.support.image (Finsupp.mapDomain Fin.succ) :=
            MvPolynomial.support_rename_of_injective (Fin.succ_injective m)
          rw [hsupp] at hmem
          obtain ⟨e', _, he'⟩ := Finset.mem_image.mp hmem
          have h0 := congrArg (fun f : Fin (m + 1) →₀ ℕ => f 0) he'
          rw [Finsupp.cons_zero, Finsupp.mapDomain_of_notMem_range] at h0
          · exact hk h0.symm
          · intro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi
        exact MvPolynomial.notMem_support_iff.mp hnot
    have hqf_pg : lift q * f = lift p * g := by
      apply eqv.injective
      rw [map_mul, map_mul, heqv_lift, heqv_lift]
      exact hqf_pg_P
    -- Check pderiv r on (p, q) in MvPolynomial (Fin m) ℚ
    have hpderiv_lift : ∀ (r : Fin m) (h : MvPolynomial (Fin m) ℚ),
        MvPolynomial.pderiv r.succ (lift h) = lift (MvPolynomial.pderiv r h) := by
      intro r h
      apply eqv.injective
      rw [heqv_lift]
      apply Polynomial.ext; intro k
      simp only [Polynomial.coeff_C]
      ext e
      simp only [eqv, MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_pderiv]
      have hcons_add : Finsupp.cons k e + Finsupp.single r.succ 1 =
          Finsupp.cons k (e + Finsupp.single r 1) := by
        ext j
        refine Fin.cases ?_ (fun i => ?_) j
        · rw [Finsupp.add_apply, Finsupp.cons_zero, Finsupp.cons_zero, Finsupp.single_apply,
            if_neg (Fin.succ_ne_zero r), add_zero]
        · simp only [Finsupp.add_apply, Finsupp.cons_succ]
          by_cases hir : i = r
          · subst hir; simp
          · simp [Ne.symm hir, (Fin.succ_injective m).ne (Ne.symm hir)]
      rw [hcons_add]
      have h1 := congrArg (fun P => MvPolynomial.coeff (e + Finsupp.single r 1) (Polynomial.coeff P k)) (heqv_lift h)
      simp only [eqv, MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_C] at h1
      rw [h1]
      by_cases hk : k = 0
      · subst hk; simp [MvPolynomial.coeff_pderiv]
      · simp [hk]
    have hpd_pq : ∀ r : Fin m, q * MvPolynomial.pderiv r p = p * MvPolynomial.pderiv r q := by
      intro r
      apply MvPolynomial.rename_injective Fin.succ (Fin.succ_injective m)
      change lift (q * MvPolynomial.pderiv r p) = lift (p * MvPolynomial.pderiv r q)
      rw [map_mul, map_mul, ← hpderiv_lift, ← hpderiv_lift]
      have hstep := congrArg (MvPolynomial.pderiv r.succ) hqf_pg
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul] at hstep
      have hgr := hpd r.succ
      have h1 : g * (MvPolynomial.pderiv r.succ (lift q) * f) = g * (MvPolynomial.pderiv r.succ (lift p) * g) := by
        have ha : g * (MvPolynomial.pderiv r.succ (lift q) * f + lift q * MvPolynomial.pderiv r.succ f) =
            g * (MvPolynomial.pderiv r.succ (lift p) * g + lift p * MvPolynomial.pderiv r.succ g) :=
          congrArg (g * ·) hstep
        have hb : g * (lift q * MvPolynomial.pderiv r.succ f) = g * (lift p * MvPolynomial.pderiv r.succ g) := by
          calc g * (lift q * MvPolynomial.pderiv r.succ f)
              = lift q * (g * MvPolynomial.pderiv r.succ f) := by ring
            _ = lift q * (f * MvPolynomial.pderiv r.succ g) := by rw [hgr]
            _ = (lift q * f) * MvPolynomial.pderiv r.succ g := by ring
            _ = (lift p * g) * MvPolynomial.pderiv r.succ g := by rw [hqf_pg]
            _ = g * (lift p * MvPolynomial.pderiv r.succ g) := by ring
        linear_combination ha - hb
      have h2 : MvPolynomial.pderiv r.succ (lift q) * f = MvPolynomial.pderiv r.succ (lift p) * g :=
        mul_left_cancel₀ hg h1
      have h3 : g * (lift q * MvPolynomial.pderiv r.succ (lift p)) =
          g * (lift p * MvPolynomial.pderiv r.succ (lift q)) := by
        calc g * (lift q * MvPolynomial.pderiv r.succ (lift p))
            = lift q * (MvPolynomial.pderiv r.succ (lift p) * g) := by ring
          _ = lift q * (MvPolynomial.pderiv r.succ (lift q) * f) := by rw [← h2]
          _ = MvPolynomial.pderiv r.succ (lift q) * (lift q * f) := by ring
          _ = MvPolynomial.pderiv r.succ (lift q) * (lift p * g) := by rw [hqf_pg]
          _ = g * (lift p * MvPolynomial.pderiv r.succ (lift q)) := by ring
      exact mul_left_cancel₀ hg h3
    obtain ⟨c, hc⟩ := const_ratio_of_pderiv_eq m p q hq0 hpd_pq
    refine ⟨c, ?_⟩
    have hqne : lift q ≠ 0 := fun h0 => by
      dsimp only [lift] at h0
      exact hq0 (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective m) (h0.trans (map_zero _).symm))
    apply mul_left_cancel₀ hqne
    rw [hqf_pg, hc, map_mul]
    dsimp only [lift]
    rw [MvPolynomial.rename_C]
    ring

-- Generalized Wronskian Lemma: for any t ≥ 1 linearly independent polynomials over ℚ,
-- there exist multi-indices α₀ = 0, α₁, ..., α_{t-1} with |α_i| ≤ i and det(mvHasse (α_i) (u_j)) ≠ 0.
private lemma exists_wronskian_ne_zero {m : ℕ} :
    ∀ (t : ℕ) (ht : 1 ≤ t) (u : Fin t → MvPolynomial (Fin m) ℚ),
      LinearIndependent ℚ u →
      ∃ α : Fin t → (Fin m → ℕ),
        α ⟨0, ht⟩ = 0 ∧
        (∀ i : Fin t, ∑ r : Fin m, α i r ≤ i.1) ∧
        (Matrix.of fun i j : Fin t => mvHasse (α i) (u j)).det ≠ 0
  | 0, ht, _, _ => absurd ht (by omega)
  | 1, _, u, hli => by
    refine ⟨fun _ => 0, rfl, fun i => by simp, ?_⟩
    rw [Matrix.det_fin_one]
    simp only [Matrix.of_apply, mvHasse_zero_idx]
    exact hli.ne_zero 0
  | t + 2, _, u, hli => by
    let t' := t + 1
    let u' : Fin t' → MvPolynomial (Fin m) ℚ := fun j => u j.castSucc
    have hli' : LinearIndependent ℚ u' := hli.comp Fin.castSucc (Fin.castSucc_injective t')
    obtain ⟨α', hα'0, hα'ord, hdetA⟩ := exists_wronskian_ne_zero t' (Nat.succ_pos t) u' hli'
    let R := MvPolynomial (Fin m) ℚ
    let A : Matrix (Fin t') (Fin t') R := Matrix.of fun i j => mvHasse (α' i) (u j.castSucc)
    let D : R := A.det
    have hD0 : D ≠ 0 := hdetA
    let b : Fin t' → R := fun i => mvHasse (α' i) (u (Fin.last t'))
    let w' : Fin t' → R := -(A.adjugate *ᵥ b)
    let w : Fin (t' + 1) → R := Fin.snoc w' D
    have hAw : ∀ i : Fin t', ∑ k : Fin (t' + 1), w k * mvHasse (α' i) (u k) = 0 := by
      intro i
      rw [Fin.sum_univ_castSucc]
      simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
      have hmul : ∑ j : Fin t', w' j * mvHasse (α' i) (u j.castSucc) = -(D * b i) := by
        have h1 : (A *ᵥ (A.adjugate *ᵥ b)) i = D * b i := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.smul_apply, smul_eq_mul]
        calc ∑ j : Fin t', w' j * mvHasse (α' i) (u j.castSucc)
            = -(∑ j : Fin t', mvHasse (α' i) (u j.castSucc) * (A.adjugate *ᵥ b) j) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ => by simp only [w', Pi.neg_apply]; ring
          _ = -(A *ᵥ (A.adjugate *ᵥ b)) i := rfl
          _ = -(D * b i) := by rw [h1]
      rw [hmul]
      change -(D * b i) + D * b i = 0
      ring
    -- For any β : Fin m → ℕ, define M(β) with rows α' and β; prove det M(β) = ∑ k, w k * mvHasse β (u k)
    let M : (Fin m → ℕ) → Matrix (Fin (t' + 1)) (Fin (t' + 1)) R := fun β =>
      Matrix.of fun i j => Fin.lastCases (mvHasse β (u j)) (fun i' => mvHasse (α' i') (u j)) i
    have hdetM : ∀ β : Fin m → ℕ,
        (M β).det = ∑ k : Fin (t' + 1), w k * mvHasse β (u k) := by
      intro β
      -- Multiply M β on the right by upper-triangular matrix B with diagonal (1,...,1,D) and last col w
      let B : Matrix (Fin (t' + 1)) (Fin (t' + 1)) R :=
        Matrix.of fun i j => Fin.lastCases (w i) (fun j' => if i = j'.castSucc then 1 else 0) j
      -- Express B as block matrix via finSuccAboveEquiv or compute det via Fin.lastCases / reindex
      let e : Fin (t' + 1) ≃ Fin t' ⊕ Fin 1 :=
        finSumFinEquiv.symm.trans (Equiv.refl _)
      have he_cast : ∀ i : Fin t', e i.castSucc = Sum.inl i := fun i => by
        simp [e]
      have he_last : e (Fin.last t') = Sum.inr 0 := by
        have : Fin.last t' = Fin.natAdd t' (0 : Fin 1) := by ext; simp
        rw [this]; simp [e, finSumFinEquiv_symm_apply_natAdd]
      let Bblk : Matrix (Fin t' ⊕ Fin 1) (Fin t' ⊕ Fin 1) R := Matrix.reindex e e B
      have hBblk : Bblk = Matrix.fromBlocks (1 : Matrix (Fin t') (Fin t') R)
          (Matrix.of fun i _ => w' i) 0 (Matrix.of fun _ _ => D) := by
        apply Matrix.ext; rintro (i | i) (j | j)
        · simp only [Bblk, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
            B, Matrix.of_apply, Matrix.one_apply]
          have hi : e.symm (Sum.inl i) = i.castSucc := e.symm_apply_eq.mpr (he_cast i).symm
          have hj : e.symm (Sum.inl j) = j.castSucc := e.symm_apply_eq.mpr (he_cast j).symm
          rw [hi, hj, Fin.lastCases_castSucc]
          by_cases hij : i = j <;> simp [hij]
        · have hj0 : j = 0 := Subsingleton.elim _ _; subst hj0
          simp only [Bblk, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
            B, Matrix.of_apply]
          have hi : e.symm (Sum.inl i) = i.castSucc := e.symm_apply_eq.mpr (he_cast i).symm
          have hj : e.symm (Sum.inr 0) = Fin.last t' := e.symm_apply_eq.mpr he_last.symm
          rw [hi, hj, Fin.lastCases_last]
          simp [w]
        · have hi0 : i = 0 := Subsingleton.elim _ _; subst hi0
          simp only [Bblk, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
            B, Matrix.of_apply, Matrix.zero_apply]
          have hi : e.symm (Sum.inr 0) = Fin.last t' := e.symm_apply_eq.mpr he_last.symm
          have hj : e.symm (Sum.inl j) = j.castSucc := e.symm_apply_eq.mpr (he_cast j).symm
          rw [hi, hj, Fin.lastCases_castSucc]
          simp [Fin.castSucc_ne_last j |>.symm]
        · have hi0 : i = 0 := Subsingleton.elim _ _; subst hi0
          have hj0 : j = 0 := Subsingleton.elim _ _; subst hj0
          simp only [Bblk, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
            B, Matrix.of_apply]
          have hi : e.symm (Sum.inr 0) = Fin.last t' := e.symm_apply_eq.mpr he_last.symm
          rw [hi, Fin.lastCases_last]
          simp [w]
      have hdetB : B.det = D := by
        rw [← Matrix.det_reindex_self e B]
        change Bblk.det = D
        rw [hBblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_fin_one]
        rfl
      let MBblk : Matrix (Fin t' ⊕ Fin 1) (Fin t' ⊕ Fin 1) R := Matrix.reindex e e (M β * B)
      have hMBblk : MBblk = Matrix.fromBlocks A 0
          (Matrix.of fun _ j => mvHasse β (u j.castSucc))
          (Matrix.of fun _ _ => ∑ k : Fin (t' + 1), w k * mvHasse β (u k)) := by
        apply Matrix.ext; rintro (i | i) (j | j)
        · simp only [MBblk, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
            Matrix.mul_apply, M, B, Matrix.of_apply, A]
          have hi : e.symm (Sum.inl i) = i.castSucc := e.symm_apply_eq.mpr (he_cast i).symm
          have hj : e.symm (Sum.inl j) = j.castSucc := e.symm_apply_eq.mpr (he_cast j).symm
          rw [hi, hj]
          simp only [Fin.lastCases_castSucc]
          rw [Finset.sum_eq_single j.castSucc]
          · simp
          · intro k _ hkj; simp [hkj]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hj0 : j = 0 := Subsingleton.elim _ _; subst hj0
          simp only [MBblk, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
            Matrix.mul_apply, M, B, Matrix.of_apply, Matrix.zero_apply]
          have hi : e.symm (Sum.inl i) = i.castSucc := e.symm_apply_eq.mpr (he_cast i).symm
          have hj : e.symm (Sum.inr 0) = Fin.last t' := e.symm_apply_eq.mpr he_last.symm
          rw [hi, hj]
          simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
          rw [← hAw i]
          refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        · have hi0 : i = 0 := Subsingleton.elim _ _; subst hi0
          simp only [MBblk, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
            Matrix.mul_apply, M, B, Matrix.of_apply]
          have hi : e.symm (Sum.inr 0) = Fin.last t' := e.symm_apply_eq.mpr he_last.symm
          have hj : e.symm (Sum.inl j) = j.castSucc := e.symm_apply_eq.mpr (he_cast j).symm
          rw [hi, hj]
          simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
          rw [Finset.sum_eq_single j.castSucc]
          · simp
          · intro k _ hkj; simp [hkj]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hi0 : i = 0 := Subsingleton.elim _ _; subst hi0
          have hj0 : j = 0 := Subsingleton.elim _ _; subst hj0
          simp only [MBblk, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
            Matrix.mul_apply, M, B, Matrix.of_apply]
          have hi : e.symm (Sum.inr 0) = Fin.last t' := e.symm_apply_eq.mpr he_last.symm
          rw [hi]
          simp only [Fin.lastCases_last]
          refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hdetMB : (M β * B).det = D * ∑ k : Fin (t' + 1), w k * mvHasse β (u k) := by
        rw [← Matrix.det_reindex_self e (M β * B)]
        change MBblk.det = _
        rw [hMBblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]
        rfl
      rw [Matrix.det_mul, hdetB, mul_comm] at hdetMB
      exact mul_left_cancel₀ hD0 hdetMB
    -- Now prove there exist i : Fin t' and r : Fin m with det (M (update (α' i) r (α' i r + 1))) ≠ 0
    have hex : ∃ (i : Fin t') (r : Fin m),
        (M (Function.update (α' i) r (α' i r + 1))).det ≠ 0 := by
      by_contra hall
      have hzero : ∀ (i : Fin t') (r : Fin m),
          ∑ k : Fin (t' + 1), w k * mvHasse (Function.update (α' i) r (α' i r + 1)) (u k) = 0 := by
        intro i r
        rw [← hdetM]
        by_contra hne
        exact hall ⟨i, r, hne⟩
      -- Differentiate hAw i with respect to r
      have hpd_w : ∀ (r : Fin m) (j : Fin t'),
          D * MvPolynomial.pderiv r (w' j) = w' j * MvPolynomial.pderiv r D := by
        intro r
        have hsys : A *ᵥ (fun j : Fin t' => D * MvPolynomial.pderiv r (w' j) - MvPolynomial.pderiv r D * w' j) = 0 := by
          funext i
          simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply]
          have h1 := congrArg (MvPolynomial.pderiv r) (hAw i)
          rw [map_sum, map_zero] at h1
          have hterm_pd : ∀ k : Fin (t' + 1),
              MvPolynomial.pderiv r (w k * mvHasse (α' i) (u k)) =
                MvPolynomial.pderiv r (w k) * mvHasse (α' i) (u k) +
                w k * (((α' i r + 1 : ℕ) : ℚ) • mvHasse (Function.update (α' i) r (α' i r + 1)) (u k)) :=
            fun k => by rw [MvPolynomial.pderiv_mul, pderiv_mvHasse]
          rw [Finset.sum_congr rfl fun k _ => hterm_pd k] at h1
          have hsecond : ∑ k : Fin (t' + 1),
              w k * (((α' i r + 1 : ℕ) : ℚ) • mvHasse (Function.update (α' i) r (α' i r + 1)) (u k)) = 0 := by
            have : ∑ k : Fin (t' + 1),
                w k * (((α' i r + 1 : ℕ) : ℚ) • mvHasse (Function.update (α' i) r (α' i r + 1)) (u k)) =
                ((α' i r + 1 : ℕ) : ℚ) • ∑ k : Fin (t' + 1),
                  w k * mvHasse (Function.update (α' i) r (α' i r + 1)) (u k) := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm]
            rw [this, hzero i r, smul_zero]
          rw [Finset.sum_add_distrib, hsecond, add_zero] at h1
          have hcomb : ∑ k : Fin (t' + 1),
              (D * MvPolynomial.pderiv r (w k) - MvPolynomial.pderiv r D * w k) * mvHasse (α' i) (u k) = 0 := by
            have : ∑ k : Fin (t' + 1),
                (D * MvPolynomial.pderiv r (w k) - MvPolynomial.pderiv r D * w k) * mvHasse (α' i) (u k) =
                D * (∑ k : Fin (t' + 1), MvPolynomial.pderiv r (w k) * mvHasse (α' i) (u k)) -
                MvPolynomial.pderiv r D * (∑ k : Fin (t' + 1), w k * mvHasse (α' i) (u k)) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => by ring
            rw [this, h1, hAw i, mul_zero, mul_zero, sub_self]
          rw [Fin.sum_univ_castSucc] at hcomb
          simp only [w, Fin.snoc_castSucc, Fin.snoc_last] at hcomb
          have hlast0 : (D * MvPolynomial.pderiv r D - MvPolynomial.pderiv r D * D) *
              mvHasse (α' i) (u (Fin.last t')) = 0 := by ring
          rw [hlast0, add_zero] at hcomb
          rw [← hcomb]
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        have hadj := congrArg (A.adjugate *ᵥ ·) hsys
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hadj
        intro j
        have hj := congrFun hadj j
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        have hdiff0 := (mul_eq_zero.mp hj).resolve_left hD0
        linear_combination hdiff0
      -- By const_ratio_of_pderiv_eq, each w' j = C (c j) * D
      have hc_ex : ∀ j : Fin t', ∃ c : ℚ, w' j = MvPolynomial.C c * D := fun j =>
        const_ratio_of_pderiv_eq m (w' j) D hD0 (fun r => hpd_w r j)
      choose c hc using hc_ex
      -- Evaluate hAw 0 (where α' 0 = 0): ∑ c j • u j + u (last t') = 0, contradicting hli!
      have h0 := hAw ⟨0, Nat.succ_pos t⟩
      rw [hα'0] at h0
      simp_rw [mvHasse_zero_idx] at h0
      rw [Fin.sum_univ_castSucc] at h0
      simp only [w, Fin.snoc_castSucc, Fin.snoc_last, hc] at h0
      have hfactor : D * (∑ j : Fin t', MvPolynomial.C (c j) * u j.castSucc + u (Fin.last t')) = 0 := by
        rw [mul_add, Finset.mul_sum]
        rw [← h0]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      have hlin0 : ∑ j : Fin t', c j • u j.castSucc + (1 : ℚ) • u (Fin.last t') = 0 := by
        have h1 := (mul_eq_zero.mp hfactor).resolve_left hD0
        simpa only [← MvPolynomial.C_mul', one_smul] using h1
      let gcoeff : Fin (t' + 1) → ℚ := Fin.snoc c 1
      have hsum0 : ∑ k : Fin (t' + 1), gcoeff k • u k = 0 := by
        rw [Fin.sum_univ_castSucc]
        simpa only [gcoeff, Fin.snoc_castSucc, Fin.snoc_last] using hlin0
      have hlast_eq0 := Fintype.linearIndependent_iff.mp hli gcoeff hsum0 (Fin.last t')
      simp [gcoeff] at hlast_eq0
    obtain ⟨i₀, r₀, hdet_ne⟩ := hex
    let β : Fin m → ℕ := Function.update (α' i₀) r₀ (α' i₀ r₀ + 1)
    let α : Fin (t' + 1) → (Fin m → ℕ) := Fin.snoc α' β
    refine ⟨α, ?_, ?_, ?_⟩
    · have h0eq : (⟨0, Nat.succ_pos _⟩ : Fin (t' + 1)) = (⟨0, Nat.succ_pos t⟩ : Fin t').castSucc := rfl
      rw [h0eq]
      dsimp only [α]
      rw [Fin.snoc_castSucc]
      exact hα'0
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · change ∑ r : Fin m, α (Fin.last t') r ≤ (Fin.last t').1
        dsimp only [α]
        rw [Fin.snoc_last, Fin.val_last]
        have hsum : ∑ r : Fin m, β r = (∑ r : Fin m, α' i₀ r) + 1 := by
          dsimp only [β]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
            ← Finset.add_sum_erase Finset.univ (fun r => α' i₀ r) (Finset.mem_univ r₀)]
          simp only [Function.update_self]
          have hrest : ∑ r ∈ Finset.univ.erase r₀, Function.update (α' i₀) r₀ (α' i₀ r₀ + 1) r =
              ∑ r ∈ Finset.univ.erase r₀, α' i₀ r :=
            Finset.sum_congr rfl fun r hr => Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _
          rw [hrest]; omega
        rw [hsum]
        have h1 := hα'ord i₀
        have h2 := i₀.2
        omega
      · simp only [α, Fin.snoc_castSucc, Fin.val_castSucc]
        exact hα'ord i'
    · have hMeq : (Matrix.of fun i j : Fin (t' + 1) => mvHasse (α i) (u j)) = M β := by
        ext i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp [M, α]
        · simp [M, α]
      rw [hMeq]
      exact hdet_ne

-- Decomposition of F ∈ ℤ[X₀..X_m] (nonzero, deg_m F ≤ r_m) into a nonzero generalized Wronskian
-- of order t ≤ r_m + 1 that splits as embedInit U * embedLast V in ℤ[X₀..X_m]!
private lemma exists_separable_wronskian {m : ℕ} {r : Fin (m + 1) → ℕ}
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF0 : F ≠ 0) (hFdeg : DegLe r F) :
    ∃ (t : ℕ) (_ : 1 ≤ t) (_ : t ≤ r (Fin.last m) + 1)
      (α : Fin t → (Fin m → ℕ)) (b : Fin t → ℕ)
      (U : MvPolynomial (Fin m) ℤ) (V : MvPolynomial (Fin 1) ℤ),
      (∀ i : Fin t, ∑ j : Fin m, α i j ≤ i.1) ∧
      (∀ j : Fin t, b j ≤ j.1) ∧
      U ≠ 0 ∧ V ≠ 0 ∧
      (Matrix.of fun i j : Fin t => mvHasse (Fin.snoc (α i) (b j)) F).det =
        embedInit U * embedLast V := by
  classical
  let rm := r (Fin.last m)
  -- Express F_ℚ = ∑_{s=0}^{rm} embedInit (φ s) * (X (last m))^s
  let φ : Fin (rm + 1) → MvPolynomial (Fin m) ℚ := fun s =>
    ∑ a ∈ F.support.image initFinsupp,
      MvPolynomial.monomial a
        ((MvPolynomial.coeff (snocFinsupp a (toFinsupp fun _ => s.1)) F : ℤ) : ℚ)
  have hF_decomp : MvPolynomial.map (Int.castRingHom ℚ) F =
      ∑ s : Fin (rm + 1), embedInit (φ s) * embedLast (MvPolynomial.monomial (toFinsupp fun _ => s.1) (1 : ℚ)) := by
    ext e
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    simp_rw [coeff_embedInit_mul_embedLast, MvPolynomial.coeff_monomial]
    by_cases he : e ∈ F.support
    · have hle : e (Fin.last m) ≤ rm := hFdeg e he (Fin.last m)
      let s₀ : Fin (rm + 1) := ⟨e (Fin.last m), Nat.lt_succ_of_le hle⟩
      rw [Finset.sum_eq_single s₀]
      · have hl : toFinsupp (fun _ : Fin 1 => s₀.1) = lastFinsupp e :=
          fin1_finsupp_ext (by simp [lastFinsupp, s₀])
        simp only [hl, ↓reduceIte, mul_one, φ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        have ha : initFinsupp e ∈ F.support.image initFinsupp := Finset.mem_image.mpr ⟨e, he, rfl⟩
        rw [Finset.sum_eq_single (initFinsupp e)]
        · simp only [↓reduceIte, snoc_init_last, eq_intCast]
        · intro a _ hne; simp [hne]
        · intro h; exact (h ha).elim
      · intro s _ hs
        have hne : toFinsupp (fun _ : Fin 1 => s.1) ≠ lastFinsupp e := fun h => by
          apply hs
          have h0 := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h
          exact Fin.ext (by simpa [lastFinsupp, s₀] using h0)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ s₀)).elim
    · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
      symm
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hl : toFinsupp (fun _ : Fin 1 => s.1) = lastFinsupp e
      · simp only [hl, ↓reduceIte, mul_one, φ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : a = initFinsupp e
        · subst ha; simp only [↓reduceIte, snoc_init_last, MvPolynomial.notMem_support_iff.mp he,
            Int.cast_zero]
        · simp [ha]
      · simp [hl]
  -- Pick a maximal linearly independent subset S ⊆ Fin (rm + 1) of φ
  let IndepSub (S : Finset (Fin (rm + 1))) : Prop :=
    LinearIndependent ℚ (fun x : S => φ x.1)
  have hne_fam : (Finset.univ.powerset.filter IndepSub).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      linearIndependent_empty_type⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image (Finset.univ.powerset.filter IndepSub)
    Finset.card hne_fam
  have hS_li : LinearIndependent ℚ (fun x : S => φ x.1) := (Finset.mem_filter.mp hS_mem).2
  let t := S.card
  have ht_le : t ≤ rm + 1 := by
    simpa [t, Fintype.card_fin] using Finset.card_le_univ S
  have hspan : ∀ s : Fin (rm + 1), φ s ∈ Submodule.span ℚ (Set.range fun x : S => φ x.1) := by
    intro s
    by_cases hs : s ∈ S
    · exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    · by_contra hnot
      -- Inserting s keeps linear independence, contradicting maximality of S
      have hli_ins : LinearIndependent ℚ (fun x : (insert s S : Finset (Fin (rm + 1))) => φ x.1) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hg' : g ⟨s, Finset.mem_insert_self s S⟩ • φ s +
            ∑ x : S, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • φ x.1 = 0 := by
          rw [← hg]
          have hcard := Finset.sum_insert (f := fun y : Fin (rm + 1) =>
            if hy : y ∈ insert s S then g ⟨y, hy⟩ • φ y else 0) hs
          have hlhs : ∑ x : (insert s S : Finset (Fin (rm + 1))), g x • φ x.1 =
              ∑ y ∈ insert s S, if hy : y ∈ insert s S then g ⟨y, hy⟩ • φ y else 0 := by
            rw [← Finset.sum_coe_sort (insert s S)]
            refine Finset.sum_congr rfl fun x _ => by simp
          have hrhs : ∑ x : S, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • φ x.1 =
              ∑ y ∈ S, if hy : y ∈ insert s S then g ⟨y, hy⟩ • φ y else 0 := by
            rw [← Finset.sum_coe_sort S]
            refine Finset.sum_congr rfl fun x _ => by simp [Finset.mem_insert_of_mem x.2]
          rw [hlhs, hrhs, hcard]
          simp
        have hgs0 : g ⟨s, Finset.mem_insert_self s S⟩ = 0 := by
          by_contra hne
          apply hnot
          have h1 : φ s = ∑ x : S, (-(g ⟨s, Finset.mem_insert_self s S⟩)⁻¹ *
              g ⟨x.1, Finset.mem_insert_of_mem x.2⟩) • φ x.1 := by
            have h2 : g ⟨s, Finset.mem_insert_self s S⟩ • φ s =
                -(∑ x : S, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • φ x.1) := eq_neg_of_add_eq_zero_left hg'
            calc φ s = (g ⟨s, Finset.mem_insert_self s S⟩)⁻¹ • (g ⟨s, Finset.mem_insert_self s S⟩ • φ s) := by
                  rw [inv_smul_smul₀ hne]
              _ = (g ⟨s, Finset.mem_insert_self s S⟩)⁻¹ • (-(∑ x : S, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • φ x.1)) := by
                  rw [h2]
              _ = _ := by
                  rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun x _ => by rw [smul_smul, neg_mul, neg_smul]
          rw [h1]
          exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
        rw [hgs0, zero_smul, zero_add] at hg'
        have hrest0 := Fintype.linearIndependent_iff.mp hS_li
          (fun x : S => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩) hg'
        intro ⟨y, hy⟩
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact hgs0
        · exact hrest0 ⟨y, hyS⟩
      have hcard_le := hS_max (insert s S) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hli_ins⟩)
      rw [Finset.card_insert_of_notMem hs] at hcard_le
      omega
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have hcard0 : S.card = 0 := by omega
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hcard0
    have hφ0 : ∀ s : Fin (rm + 1), φ s = 0 := fun s => by
      have hmem := hspan s
      have hrange : (Set.range fun x : S => φ x.1) = ∅ := by
        ext p; simp [hSempty]
      rw [hrange, Submodule.span_empty, Submodule.mem_bot] at hmem
      exact hmem
    simp_rw [hφ0, map_zero, zero_mul, Finset.sum_const_zero] at hF_decomp
    apply hF0
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      (hF_decomp.trans (map_zero _).symm)
  -- Index S by Fin t
  let eS : Fin t ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let u : Fin t → MvPolynomial (Fin m) ℚ := fun k => φ (eS k).1
  have hu_li : LinearIndependent ℚ u := hS_li.comp eS eS.injective
  -- Express each φ s = ∑ k : Fin t, c s k • u k
  have hcoeff_ex : ∀ s : Fin (rm + 1), ∃ c : Fin t → ℚ, φ s = ∑ k : Fin t, c k • u k := by
    intro s
    have hmem : φ s ∈ Submodule.span ℚ (Set.range u) := by
      have hreq : Set.range u = Set.range (fun x : S => φ x.1) := by
        ext p; constructor
        · rintro ⟨k, rfl⟩; exact ⟨eS k, rfl⟩
        · rintro ⟨x, rfl⟩; exact ⟨eS.symm x, by simp [u]⟩
      rw [hreq]; exact hspan s
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc.symm⟩
  choose c hc using hcoeff_ex
  -- For s = (eS k).1, uniqueness forces c (eS k).1 l = if l = k then 1 else 0
  have hc_basis : ∀ (k l : Fin t), c (eS k).1 l = if l = k then 1 else 0 := by
    intro k
    have h1 : ∑ l : Fin t, (c (eS k).1 l - if l = k then 1 else 0) • u l = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hc (eS k).1]
      have hsum : ∑ l : Fin t, (if l = k then (1 : ℚ) else 0) • u l = u k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk; simp [hlk]
        · intro h; exact (h (Finset.mem_univ k)).elim
      rw [hsum]
      exact sub_self _
    have h0 := Fintype.linearIndependent_iff.mp hu_li _ h1
    intro l
    exact sub_eq_zero.mp (h0 l)
  -- Define v_k ∈ ℚ[X_m] (as MvPolynomial (Fin 1) ℚ) and show linear independence
  let v : Fin t → MvPolynomial (Fin 1) ℚ := fun k =>
    ∑ s : Fin (rm + 1), MvPolynomial.monomial (toFinsupp fun _ => s.1) (c s k)
  have hv_li : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hcoeff := congrArg (MvPolynomial.coeff (toFinsupp fun _ => (eS k).1.1)) hg
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, v, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial] at hcoeff
    have hinner : ∀ l : Fin t,
        (∑ s : Fin (rm + 1), if toFinsupp (fun _ : Fin 1 => s.1) = toFinsupp (fun _ : Fin 1 => (eS k).1.1)
          then c s l else 0) = if l = k then 1 else 0 := by
      intro l
      rw [Finset.sum_eq_single (eS k).1]
      · simp [hc_basis]
      · intro s _ hs
        have hne : toFinsupp (fun _ : Fin 1 => s.1) ≠ toFinsupp (fun _ : Fin 1 => (eS k).1.1) := fun h => by
          apply hs
          have h0 := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h
          exact Fin.ext (by simpa using h0)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner] at hcoeff
    rw [Finset.sum_eq_single k] at hcoeff
    · simpa using hcoeff
    · intro l _ hlk; simp [hlk]
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hF_uv : MvPolynomial.map (Int.castRingHom ℚ) F =
      ∑ k : Fin t, embedInit (u k) * embedLast (v k) := by
    rw [hF_decomp]
    simp_rw [hc, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [v, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : embedInit (c s k • u k) = c s k • embedInit (u k) :=
      map_smul embedInit _ (u k)
    have h2 : MvPolynomial.monomial (toFinsupp fun _ : Fin 1 => s.1) (c s k) =
        c s k • MvPolynomial.monomial (toFinsupp fun _ : Fin 1 => s.1) (1 : ℚ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have h3 : embedLast (m := m) (c s k • MvPolynomial.monomial (toFinsupp fun _ : Fin 1 => s.1) (1 : ℚ)) =
        c s k • embedLast (m := m) (MvPolynomial.monomial (toFinsupp fun _ : Fin 1 => s.1) (1 : ℚ)) :=
      map_smul (embedLast (m := m)) _ _
    rw [h1, h2, h3, smul_mul_assoc, mul_smul_comm]
  -- Apply exists_wronskian_ne_zero to u (m variables) and v (1 variable)
  obtain ⟨α, _, hα_ord, hWU_ne⟩ := exists_wronskian_ne_zero t ht_pos u hu_li
  obtain ⟨β, _, hβ_ord, hWV_ne⟩ := exists_wronskian_ne_zero t ht_pos v hv_li
  let b : Fin t → ℕ := fun j => β j 0
  have hb_ord : ∀ j : Fin t, b j ≤ j.1 := fun j => by
    have := hβ_ord j
    simpa [b] using this
  let W : MvPolynomial (Fin (m + 1)) ℤ :=
    (Matrix.of fun i j : Fin t => mvHasse (Fin.snoc (α i) (b j)) F).det
  let WU : MvPolynomial (Fin m) ℚ := (Matrix.of fun i j : Fin t => mvHasse (α i) (u j)).det
  let WV : MvPolynomial (Fin 1) ℚ := (Matrix.of fun i j : Fin t => mvHasse (β i) (v j)).det
  have hW_map : MvPolynomial.map (Int.castRingHom ℚ) W = embedInit WU * embedLast WV := by
    rw [show MvPolynomial.map (Int.castRingHom ℚ) W =
        (Matrix.of fun i j : Fin t =>
          mvHasse (Fin.snoc (α i) (b j)) (MvPolynomial.map (Int.castRingHom ℚ) F)).det by
      dsimp only [W]
      rw [RingHom.map_det]
      congr 1; apply Matrix.ext; intro i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, mvHasse_map]]
    let MU : Matrix (Fin t) (Fin t) (MvPolynomial (Fin (m + 1)) ℚ) :=
      Matrix.of fun i k => embedInit (mvHasse (α i) (u k))
    let MV : Matrix (Fin t) (Fin t) (MvPolynomial (Fin (m + 1)) ℚ) :=
      Matrix.of fun k j => embedLast (mvHasse (β j) (v k))
    have hmat_eq : (Matrix.of fun i j : Fin t =>
        mvHasse (Fin.snoc (α i) (b j)) (MvPolynomial.map (Int.castRingHom ℚ) F)) = MU * MV := by
      apply Matrix.ext; intro i j
      simp only [Matrix.of_apply, Matrix.mul_apply, MU, MV]
      rw [hF_uv, mvHasse_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mvHasse_embedInit_mul_embedLast]
      have hβeq : (fun _ : Fin 1 => b j) = β j := by
        funext x; have := Subsingleton.elim x 0; subst this; rfl
      rw [hβeq]
    rw [hmat_eq, Matrix.det_mul]
    congr 1
    · dsimp only [MU, WU]
      change _ = embedInit.toRingHom _
      rw [RingHom.map_det]
      congr 1
    · dsimp only [MV, WV]
      change _ = embedLast.toRingHom _
      rw [RingHom.map_det, ← Matrix.det_transpose]
      congr 1
  have hW0 : W ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hW_map
    have hWU_emb : embedInit WU ≠ 0 := fun h => by
      dsimp only [embedInit] at h
      exact hWU_ne (MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective m)
        (h.trans (map_zero _).symm))
    have hWV_emb : embedLast WV ≠ 0 := fun h => by
      dsimp only [embedLast] at h
      exact hWV_ne (MvPolynomial.rename_injective (fun _ => Fin.last m)
        (fun x y _ => Subsingleton.elim x y) (h.trans (map_zero _).symm))
    exact mul_ne_zero hWU_emb hWV_emb hW_map.symm
  obtain ⟨U, V, hU0, hV0, hWUV⟩ := split_separated_int W hW0 WU WV hW_map
  exact ⟨t, ht_pos, ht_le, α, b, U, V, hα_ord, hb_ord, hU0, hV0, hWUV⟩

/- ============================================================================
   SECTION 4: VanishesBelow and Roth's Lemma
   ============================================================================ -/

private noncomputable def idxWeight {m : ℕ} (r : Fin m → ℕ) (i : Fin m → ℕ) : ℝ :=
  ∑ j : Fin m, (i j : ℝ) / (r j : ℝ)

private lemma idxWeight_nonneg {m : ℕ} (r i : Fin m → ℕ) : 0 ≤ idxWeight r i :=
  Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma idxWeight_add {m : ℕ} (r a b : Fin m → ℕ) :
    idxWeight r (a + b) = idxWeight r a + idxWeight r b := by
  simp only [idxWeight, Pi.add_apply, Nat.cast_add, add_div, Finset.sum_add_distrib]

private def VanishesBelow {m : ℕ} (F : MvPolynomial (Fin m) ℤ) (a : Fin m → ℚ)
    (r : Fin m → ℕ) (θ : ℝ) : Prop :=
  ∀ i : Fin m → ℕ, idxWeight r i < θ →
    MvPolynomial.eval a (MvPolynomial.map (Int.castRingHom ℚ) (mvHasse i F)) = 0

private lemma vanishesBelow_of_nonpos {m : ℕ} (F : MvPolynomial (Fin m) ℤ) (a : Fin m → ℚ)
    (r : Fin m → ℕ) {θ : ℝ} (hθ : θ ≤ 0) : VanishesBelow F a r θ := fun i hi =>
  absurd (lt_of_le_of_lt (idxWeight_nonneg r i) hi) (not_lt.mpr hθ)

private lemma vanishesBelow_mono {m : ℕ} {F : MvPolynomial (Fin m) ℤ} {a : Fin m → ℚ}
    {r : Fin m → ℕ} {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) (hF : VanishesBelow F a r θ₂) :
    VanishesBelow F a r θ₁ := fun i hi => hF i (lt_of_lt_of_le hi h)

private lemma vanishesBelow_zero {m : ℕ} (a : Fin m → ℚ) (r : Fin m → ℕ) (θ : ℝ) :
    VanishesBelow (0 : MvPolynomial (Fin m) ℤ) a r θ := fun i _ => by
  simp [mvHasse_zero]

private lemma vanishesBelow_add {m : ℕ} {F G : MvPolynomial (Fin m) ℤ} {a : Fin m → ℚ}
    {r : Fin m → ℕ} {θ : ℝ} (hF : VanishesBelow F a r θ) (hG : VanishesBelow G a r θ) :
    VanishesBelow (F + G) a r θ := fun i hi => by
  rw [mvHasse_add, map_add, map_add, hF i hi, hG i hi, add_zero]

private lemma vanishesBelow_smul {m : ℕ} (c : ℤ) {F : MvPolynomial (Fin m) ℤ} {a : Fin m → ℚ}
    {r : Fin m → ℕ} {θ : ℝ} (hF : VanishesBelow F a r θ) :
    VanishesBelow (c • F) a r θ := fun i hi => by
  rw [mvHasse_smul, map_zsmul, map_zsmul, hF i hi, smul_zero]

private lemma vanishesBelow_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) ℤ) (a : Fin m → ℚ) (r : Fin m → ℕ) (θ : ℝ)
    (h : ∀ x ∈ s, VanishesBelow (f x) a r θ) :
    VanishesBelow (∑ x ∈ s, f x) a r θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using vanishesBelow_zero a r θ
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact vanishesBelow_add (h x (Finset.mem_insert_self x s))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

private lemma vanishesBelow_mul {m : ℕ} {F G : MvPolynomial (Fin m) ℤ} {a : Fin m → ℚ}
    {r : Fin m → ℕ} {θ₁ θ₂ : ℝ} (hF : VanishesBelow F a r θ₁) (hG : VanishesBelow G a r θ₂) :
    VanishesBelow (F * G) a r (θ₁ + θ₂) := by
  intro i hi
  rw [mvHasse_mul, map_sum, map_sum]
  refine Finset.sum_eq_zero fun u hu => ?_
  have hu_le : ∀ j, u j ≤ i j := mem_idxBox.mp hu
  have hadd : u + (fun j => i j - u j) = i := by
    funext j; simp only [Pi.add_apply]; have := hu_le j; omega
  have hw : idxWeight r u + idxWeight r (fun j => i j - u j) = idxWeight r i := by
    rw [← idxWeight_add, hadd]
  rw [map_mul, map_mul]
  by_cases h1 : idxWeight r u < θ₁
  · rw [hF u h1, zero_mul]
  · have h2 : idxWeight r (fun j => i j - u j) < θ₂ := by linarith
    rw [hG (fun j => i j - u j) h2, mul_zero]

private lemma vanishesBelow_prod {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) ℤ) (a : Fin m → ℚ) (r : Fin m → ℕ) (θ : ι → ℝ)
    (h : ∀ x ∈ s, VanishesBelow (f x) a r (θ x)) :
    VanishesBelow (∏ x ∈ s, f x) a r (∑ x ∈ s, θ x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact vanishesBelow_of_nonpos _ _ _ le_rfl
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact vanishesBelow_mul (h x (Finset.mem_insert_self x s))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

private lemma vanishesBelow_mvHasse {m : ℕ} {F : MvPolynomial (Fin m) ℤ} {a : Fin m → ℚ}
    {r : Fin m → ℕ} {θ : ℝ} (k : Fin m → ℕ) (hF : VanishesBelow F a r θ) :
    VanishesBelow (mvHasse k F) a r (θ - idxWeight r k) := by
  intro i hi
  rw [mvHasse_comp, map_zsmul, map_zsmul]
  have hlt : idxWeight r (i + k) < θ := by
    rw [idxWeight_add]; linarith
  rw [hF (i + k) hlt, smul_zero]

private lemma vanishesBelow_scale_r {m : ℕ} {F : MvPolynomial (Fin m) ℤ} {a : Fin m → ℚ}
    {r : Fin m → ℕ} {t : ℕ} (ht : 0 < t) {θ : ℝ} :
    VanishesBelow F a (fun j => t * r j) θ ↔ VanishesBelow F a r ((t : ℝ) * θ) := by
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hw : ∀ i : Fin m → ℕ, idxWeight (fun j => t * r j) i = idxWeight r i / (t : ℝ) := by
    intro i
    simp only [idxWeight, Nat.cast_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  constructor <;> intro h i hi <;> apply h i
  · rw [hw, div_lt_iff₀ htR]; linarith
  · rw [hw, div_lt_iff₀ htR] at hi; linarith

private lemma not_vanishesBelow_embedInit_mul_embedLast {m : ℕ}
    (U : MvPolynomial (Fin m) ℤ) (V : MvPolynomial (Fin 1) ℤ)
    (a : Fin (m + 1) → ℚ) (r : Fin (m + 1) → ℕ) {θ₁ θ₂ : ℝ}
    (hU : ¬ VanishesBelow U (fun j => a j.castSucc) (fun j => r j.castSucc) θ₁)
    (hV : ¬ VanishesBelow V (fun _ => a (Fin.last m)) (fun _ => r (Fin.last m)) θ₂) :
    ¬ VanishesBelow (embedInit U * embedLast V) a r (θ₁ + θ₂) := by
  intro hW
  have hexU : ∃ k : Fin m → ℕ, idxWeight (fun j => r j.castSucc) k < θ₁ ∧
      MvPolynomial.eval (fun j => a j.castSucc) (MvPolynomial.map (Int.castRingHom ℚ) (mvHasse k U)) ≠ 0 := by
    by_contra hall
    apply hU; intro k hk; by_contra hne; exact hall ⟨k, hk, hne⟩
  have hexV : ∃ l : Fin 1 → ℕ, idxWeight (fun _ => r (Fin.last m)) l < θ₂ ∧
      MvPolynomial.eval (fun _ => a (Fin.last m)) (MvPolynomial.map (Int.castRingHom ℚ) (mvHasse l V)) ≠ 0 := by
    by_contra hall
    apply hV; intro l hl; by_contra hne; exact hall ⟨l, hl, hne⟩
  obtain ⟨k, hk_w, hk_ne⟩ := hexU
  obtain ⟨l, hl_w, hl_ne⟩ := hexV
  have hsnoc_w : idxWeight r (Fin.snoc k (l 0)) < θ₁ + θ₂ := by
    simp only [idxWeight, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    dsimp only [idxWeight] at hk_w
    have hl' : (l 0 : ℝ) / (r (Fin.last m) : ℝ) < θ₂ := by
      simpa [idxWeight] using hl_w
    linarith
  have h0 := hW (Fin.snoc k (l 0)) hsnoc_w
  rw [mvHasse_embedInit_mul_embedLast, map_mul, map_mul] at h0
  have h1 : MvPolynomial.map (Int.castRingHom ℚ) (embedInit (mvHasse k U)) =
      embedInit (MvPolynomial.map (Int.castRingHom ℚ) (mvHasse k U)) := by
    rw [embedInit, embedInit, MvPolynomial.map_rename]
  have h2 : MvPolynomial.map (Int.castRingHom ℚ) (embedLast (m := m) (mvHasse (fun _ => l 0) V)) =
      embedLast (m := m) (MvPolynomial.map (Int.castRingHom ℚ) (mvHasse (fun _ => l 0) V)) := by
    rw [embedLast, embedLast, MvPolynomial.map_rename]
  have hl_eq : (fun _ : Fin 1 => l 0) = l := by
    funext x; have := Subsingleton.elim x 0; subst this; rfl
  rw [h1, h2, hl_eq, eval_embedInit, eval_embedLast] at h0
  exact mul_ne_zero hk_ne hl_ne h0

-- Recursive Roth index bound: rothBound 0 σ = σ, rothBound (m+1) σ = σ + 2√(B + σ) + 2(B + σ)
private noncomputable def rothBound : ℕ → ℝ → ℝ
  | 0, σ => σ
  | m + 1, σ => σ + 2 * Real.sqrt (rothBound m σ + σ) + 2 * (rothBound m σ + σ)

private lemma rothBound_nonneg : ∀ (m : ℕ) {σ : ℝ}, 0 ≤ σ → 0 ≤ rothBound m σ
  | 0, _, hσ => hσ
  | m + 1, σ, hσ => by
    have ih := rothBound_nonneg m hσ
    dsimp [rothBound]
    have hsq : 0 ≤ Real.sqrt (rothBound m σ + σ) := Real.sqrt_nonneg _
    linarith

private lemma rothBound_mono : ∀ (m : ℕ) {σ₁ σ₂ : ℝ}, 0 ≤ σ₁ → σ₁ ≤ σ₂ →
    rothBound m σ₁ ≤ rothBound m σ₂
  | 0, _, _, _, h => h
  | m + 1, σ₁, σ₂, h0, h => by
    have ih := rothBound_mono m h0 h
    dsimp [rothBound]
    have hsq : Real.sqrt (rothBound m σ₁ + σ₁) ≤ Real.sqrt (rothBound m σ₂ + σ₂) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith

private lemma exists_rothBound_lt :
    ∀ (m : ℕ) {ε : ℝ}, 0 < ε → ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ rothBound m σ < ε
  | 0, ε, hε => ⟨min (1 / 2) (ε / 2), lt_min (by norm_num) (half_pos hε), min_le_left _ _,
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)⟩
  | m + 1, ε, hε => by
    let δ : ℝ := min (1 / 2) (min (ε / 16) ((ε / 8) ^ 2))
    have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    obtain ⟨σ₀, hσ₀_pos, hσ₀_le, hB_lt⟩ := exists_rothBound_lt m (half_pos hδ)
    let σ : ℝ := min σ₀ (δ / 2)
    have hσ_pos : 0 < σ := lt_min hσ₀_pos (half_pos hδ)
    have hσ_le : σ ≤ 1 / 2 := (min_le_left _ _).trans hσ₀_le
    have hB_le : rothBound m σ ≤ rothBound m σ₀ := rothBound_mono m hσ_pos.le (min_le_left _ _)
    have hsum_lt : rothBound m σ + σ < δ := by
      have h1 : σ ≤ δ / 2 := min_le_right _ _
      linarith
    have hsum_nn : 0 ≤ rothBound m σ + σ := add_nonneg (rothBound_nonneg m hσ_pos.le) hσ_pos.le
    have hδ_le1 : δ ≤ ε / 16 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le2 : δ ≤ (ε / 8) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hsq_le : Real.sqrt (rothBound m σ + σ) ≤ ε / 8 := by
      calc Real.sqrt (rothBound m σ + σ) ≤ Real.sqrt ((ε / 8) ^ 2) :=
            Real.sqrt_le_sqrt (hsum_lt.le.trans hδ_le2)
        _ = ε / 8 := Real.sqrt_sq (by positivity)
    refine ⟨σ, hσ_pos, hσ_le, ?_⟩
    dsimp [rothBound]
    have hσ_le_δ : σ ≤ ε / 16 := (min_le_right _ _).trans (by linarith)
    linarith

-- Conversion between MvPolynomial (Fin 1) R and Polynomial R
private noncomputable def mvToPoly {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin 1) R) : Polynomial R :=
  ∑ e ∈ F.support, Polynomial.monomial (e 0) (MvPolynomial.coeff e F)

private lemma coeff_mvToPoly {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin 1) R) (k : ℕ) :
    (mvToPoly F).coeff k = MvPolynomial.coeff (toFinsupp fun _ => k) F := by
  classical
  simp only [mvToPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hk : (toFinsupp fun _ : Fin 1 => k) ∈ F.support
  · rw [Finset.sum_eq_single (toFinsupp fun _ => k)]
    · simp
    · intro e _ he
      have hne : e 0 ≠ k := fun h => he (fin1_finsupp_ext (by simpa using h))
      simp [hne]
    · intro h; exact (h hk).elim
  · rw [MvPolynomial.notMem_support_iff.mp hk]
    refine Finset.sum_eq_zero fun e he => ?_
    have hne : e 0 ≠ k := fun h => hk (by
      have heq : e = toFinsupp (fun _ : Fin 1 => k) := fin1_finsupp_ext (by simpa using h)
      exact heq ▸ he)
    simp [hne]

private lemma mvToPoly_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (F : MvPolynomial (Fin 1) R) :
    (mvToPoly F).map φ = mvToPoly (MvPolynomial.map φ F) := by
  ext k
  rw [Polynomial.coeff_map, coeff_mvToPoly, coeff_mvToPoly, MvPolynomial.coeff_map]

private lemma mvToPoly_mvHasse {R : Type*} [CommRing R]
    (k : ℕ) (F : MvPolynomial (Fin 1) R) :
    mvToPoly (mvHasse (fun _ => k) F) = Polynomial.hasseDeriv k (mvToPoly F) := by
  ext n
  rw [coeff_mvToPoly, Polynomial.hasseDeriv_coeff, coeff_mvToPoly, coeff_mvHasse]
  have hadd : toFinsupp (fun _ : Fin 1 => n) + toFinsupp (fun _ : Fin 1 => k) =
      toFinsupp (fun _ : Fin 1 => n + k) :=
    fin1_finsupp_ext (by simp)
  rw [hadd]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, toFinsupp_apply]

private lemma eval_mvToPoly {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin 1) R) (a : R) :
    (mvToPoly F).eval a = MvPolynomial.eval (fun _ => a) F := by
  classical
  rw [mvToPoly, Polynomial.eval_finsetSum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Polynomial.eval_monomial, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]

private lemma coeff_comp_X_add_C {R : Type*} [CommRing R] (f : Polynomial R) (a : R) (i : ℕ) :
    (f.comp (Polynomial.X + Polynomial.C a)).coeff i = (Polynomial.hasseDeriv i f).eval a := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, map_add, Polynomial.eval_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.coeff_C_mul, add_pow]
    simp only [Polynomial.finsetSum_coeff]
    by_cases hin : i ≤ n
    · rw [Finset.sum_eq_single i]
      · rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul,
          Polynomial.coeff_mul_C, Polynomial.coeff_X_pow_self, one_mul]
        ring
      · intro k _ hki
        rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul,
          Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, if_neg hki.symm, zero_mul]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))).elim
    · have hlt : n < i := Nat.lt_of_not_ge hin
      simp only [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
      have hzero : ∑ k ∈ Finset.range (n + 1),
          (Polynomial.X ^ k * Polynomial.C a ^ (n - k) * ((n.choose k : ℕ) : Polynomial R)).coeff i = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hki : i ≠ k := by omega
        rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul,
          Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, if_neg hki, zero_mul]
      rw [hzero, mul_zero]

private lemma X_sub_C_pow_dvd_of_hasseDeriv_zero {f : Polynomial ℚ} {a : ℚ} {k : ℕ}
    (h : ∀ i < k, (Polynomial.hasseDeriv i f).eval a = 0) :
    (Polynomial.X - Polynomial.C a) ^ k ∣ f := by
  classical
  let g : Polynomial ℚ := f.comp (Polynomial.X + Polynomial.C a)
  have hg0 : ∀ i < k, g.coeff i = 0 := fun i hi => by
    rw [coeff_comp_X_add_C]; exact h i hi
  let hq : Polynomial ℚ := ∑ j ∈ g.support, Polynomial.monomial (j - k) (g.coeff j)
  have hgx : g = Polynomial.X ^ k * hq := by
    ext n
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hkn
    · simp only [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hn : n ∈ g.support
      · rw [Finset.sum_eq_single n]
        · simp
        · intro j hj hjn
          have hjk : k ≤ j := by
            by_contra hlt
            exact (Polynomial.mem_support_iff.mp hj) (hg0 j (Nat.lt_of_not_ge hlt))
          have hne : j - k ≠ n - k := by omega
          simp [hne]
        · intro hm; exact (hm hn).elim
      · rw [Polynomial.notMem_support_iff.mp hn]
        symm
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : k ≤ j := by
          by_contra hlt
          exact (Polynomial.mem_support_iff.mp hj) (hg0 j (Nat.lt_of_not_ge hlt))
        have hne : j - k ≠ n - k := fun heq => hn (by
          have : j = n := by omega
          exact this ▸ hj)
        simp [hne]
    · exact hg0 n (Nat.lt_of_not_ge hkn)
  refine ⟨hq.comp (Polynomial.X - Polynomial.C a), ?_⟩
  have hcomp : g.comp (Polynomial.X - Polynomial.C a) = f := by
    dsimp only [g]
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      sub_add_cancel, Polynomial.comp_X]
  rw [← hcomp, hgx, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]

-- Base case m = 1 of Roth's Lemma via Gauss's Lemma
private lemma roth_lemma_one {r : Fin 1 → ℕ} (hr : 1 ≤ r 0) {σ : ℝ} (hσ : 0 < σ)
    (F : MvPolynomial (Fin 1) ℤ) (hF0 : F ≠ 0) (_hFdeg : DegLe r F)
    (p : ℤ) (q : ℕ) (hq2 : 2 ≤ q) (hcop : Nat.Coprime p.natAbs q)
    (hsize : (polyL1 F : ℝ) ≤ (q : ℝ) ^ (σ * (r 0 : ℝ)))
    {θ : ℝ} (hvan : VanishesBelow F (fun _ => (p : ℚ) / (q : ℚ)) r θ) :
    θ ≤ σ := by
  by_cases hθ0 : θ ≤ 0
  · linarith
  have hθ_pos : 0 < θ := lt_of_not_ge hθ0
  have hr_pos : (0 : ℝ) < (r 0 : ℝ) := Nat.cast_pos.mpr (by omega)
  let k : ℕ := Nat.ceil (θ * (r 0 : ℝ))
  let f : Polynomial ℤ := mvToPoly F
  have hf0 : f ≠ 0 := by
    intro h0; apply hF0; ext e
    have he : e = toFinsupp (fun _ : Fin 1 => e 0) := fin1_finsupp_ext (by simp)
    rw [he, ← coeff_mvToPoly, MvPolynomial.coeff_zero]
    change f.coeff (e 0) = 0
    rw [h0, Polynomial.coeff_zero]
  let fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hhasse0 : ∀ i < k, (Polynomial.hasseDeriv i fQ).eval ((p : ℚ) / (q : ℚ)) = 0 := by
    intro i hi
    have hilt : (i : ℝ) < θ * (r 0 : ℝ) := Nat.lt_ceil.mp hi
    have hw : idxWeight r (fun _ => i) < θ := by
      simp only [idxWeight, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      exact (div_lt_iff₀ hr_pos).mpr hilt
    have h0 := hvan (fun _ => i) hw
    have hhasse_map : (Polynomial.hasseDeriv i f).map (Int.castRingHom ℚ) = Polynomial.hasseDeriv i fQ := by
      ext n; simp [fQ, Polynomial.hasseDeriv_coeff, Polynomial.coeff_map]
    rw [← eval_mvToPoly, ← mvToPoly_map, mvToPoly_mvHasse] at h0
    change ((Polynomial.hasseDeriv i f).map (Int.castRingHom ℚ)).eval ((p : ℚ) / (q : ℚ)) = 0 at h0
    rwa [hhasse_map] at h0
  have hdvdQ : (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ k ∣ fQ :=
    X_sub_C_pow_dvd_of_hasseDeriv_zero hhasse0
  -- qX - p is primitive in ℤ[X], hence (qX - p)^k is primitive and divides f in ℤ[X]
  let linZ : Polynomial ℤ := Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p
  have hlin_prim : linZ.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro d hd
    have h0 : d ∣ linZ.coeff 0 := (Polynomial.C_dvd_iff_dvd_coeff d linZ).mp hd 0
    have h1 : d ∣ linZ.coeff 1 := (Polynomial.C_dvd_iff_dvd_coeff d linZ).mp hd 1
    simp only [linZ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
      mul_zero, Polynomial.coeff_C_zero, zero_sub, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_succ, sub_zero] at h0 h1
    have h0' : d.natAbs ∣ p.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr (dvd_neg.mp h0)
      exact this
    have h1' : d.natAbs ∣ q := by
      have := Int.natAbs_dvd_natAbs.mpr h1
      simpa using this
    have hgcd := Nat.dvd_gcd h0' h1'
    rw [hcop.gcd_eq_one] at hgcd
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.eq_one_of_dvd_one hgcd)
  have hpow_prim : (linZ ^ k).IsPrimitive := by
    induction k with
    | zero => simp [Polynomial.isPrimitive_one]
    | succ n ih => rw [pow_succ]; exact ih.mul hlin_prim
  have hlin_map : linZ.map (Int.castRingHom ℚ) =
      Polynomial.C (q : ℚ) * (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) := by
    have hqne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [linZ]
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X]
    simp only [eq_intCast, Int.cast_natCast]
    rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hqne]
  have hdvdQ_lin : (linZ ^ k).map (algebraMap ℤ ℚ) ∣ f.map (algebraMap ℤ ℚ) := by
    have halg : algebraMap ℤ ℚ = Int.castRingHom ℚ := rfl
    rw [halg, Polynomial.map_pow, hlin_map, mul_pow]
    obtain ⟨gQ, hgQ⟩ := hdvdQ
    have hqne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨Polynomial.C ((q : ℚ) ^ k)⁻¹ * gQ, ?_⟩
    change fQ = _
    rw [hgQ, ← Polynomial.C_pow]
    calc (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ k * gQ
        = Polynomial.C ((q : ℚ) ^ k) * Polynomial.C ((q : ℚ) ^ k)⁻¹ *
            ((Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ k * gQ) := by
          rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero k hqne), map_one, one_mul]
      _ = _ := by ring
  have hdvdZ : linZ ^ k ∣ f := hpow_prim.dvd_of_fraction_map_dvd_fraction_map hdvdQ_lin
  obtain ⟨hZ, hhZ⟩ := hdvdZ
  have hhZ0 : hZ ≠ 0 := fun h0 => hf0 (by rw [hhZ, h0, mul_zero])
  have hlin_lc : linZ.leadingCoeff = (q : ℤ) := by
    have hdeg1 : linZ.natDegree = 1 := by
      have hne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : (Polynomial.C (q : ℤ) * Polynomial.X).natDegree = 1 :=
        Polynomial.natDegree_C_mul_X (q : ℤ) hne
      have hlt : (-Polynomial.C p).natDegree < (Polynomial.C (q : ℤ) * Polynomial.X).natDegree := by
        rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, h1]; omega
      rw [show linZ = Polynomial.C (q : ℤ) * Polynomial.X + (-Polynomial.C p) by simp [linZ, sub_eq_add_neg]]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h1]
    rw [Polynomial.leadingCoeff, hdeg1]
    simp only [linZ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      mul_one, Polynomial.coeff_C_succ, sub_zero]
  have hlc_eq : f.leadingCoeff = (q : ℤ) ^ k * hZ.leadingCoeff := by
    rw [hhZ, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, hlin_lc]
  have hq_pow_le : q ^ k ≤ polyL1 F := by
    have hlc_ne : hZ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hhZ0
    have h1 : 1 ≤ hZ.leadingCoeff.natAbs := Int.natAbs_pos.mpr hlc_ne
    have h2 : q ^ k ≤ f.leadingCoeff.natAbs := by
      rw [hlc_eq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ h1
    have h3 : f.leadingCoeff.natAbs ≤ polyL1 F := by
      rw [Polynomial.leadingCoeff, coeff_mvToPoly]
      exact coeff_natAbs_le_polyL1 F _
    exact h2.trans h3
  have hq_rpow : (q : ℝ) ^ (k : ℝ) ≤ (q : ℝ) ^ (σ * (r 0 : ℝ)) := by
    rw [Real.rpow_natCast, ← Nat.cast_pow]
    exact (Nat.cast_le.mpr hq_pow_le).trans hsize
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hk_le : (k : ℝ) ≤ σ * (r 0 : ℝ) := (Real.rpow_le_rpow_left_iff hq1).mp hq_rpow
  have hθ_le_k : θ * (r 0 : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  exact (mul_le_mul_iff_left₀ hr_pos).mp (hθ_le_k.trans hk_le)

-- Key discrete average lower bound for the inductive step of Roth's Lemma
private lemma avg_max_sub_lower_bound {t rm : ℕ} (ht1 : 1 ≤ t) (ht_le : t ≤ rm + 1)
    (hrm : 1 ≤ rm) {φ B : ℝ} (hφ : 0 ≤ φ) (hB : 0 ≤ B)
    (havg : (∑ v : Fin t, max (0 : ℝ) (φ - (v.1 : ℝ) / (rm : ℝ))) ≤ (t : ℝ) * B) :
    φ ≤ 2 * Real.sqrt B + 2 * B := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hrm_pos : (0 : ℝ) < (rm : ℝ) := Nat.cast_pos.mpr hrm
  by_cases hcase : ((t : ℝ) - 1) / (rm : ℝ) ≤ φ
  · -- Case 1: every term φ - v/rm ≥ 0
    have hsum : ∑ v : Fin t, (φ - (v.1 : ℝ) / (rm : ℝ)) ≤ (t : ℝ) * B := by
      calc ∑ v : Fin t, (φ - (v.1 : ℝ) / (rm : ℝ))
          ≤ ∑ v : Fin t, max (0 : ℝ) (φ - (v.1 : ℝ) / (rm : ℝ)) :=
            Finset.sum_le_sum fun v _ => le_max_right _ _
        _ ≤ (t : ℝ) * B := havg
    have hsum_v : (∑ v : Fin t, (v.1 : ℝ)) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
      have hnat : 2 * ∑ v : Fin t, v.1 = t * (t - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun x => x) t]
        have := Finset.sum_range_id_mul_two t
        linarith
      have hreal : (2 : ℝ) * ∑ v : Fin t, (v.1 : ℝ) = (t : ℝ) * ((t : ℝ) - 1) := by
        have hcast : (2 : ℝ) * ((∑ v : Fin t, v.1 : ℕ) : ℝ) = ((t * (t - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub ht1, Nat.cast_one] at hcast
        exact hcast
      linarith
    have heval : ∑ v : Fin t, (φ - (v.1 : ℝ) / (rm : ℝ)) =
        (t : ℝ) * (φ - ((t : ℝ) - 1) / (2 * (rm : ℝ))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, hsum_v]
      field_simp [hrm_pos.ne']
    rw [heval] at hsum
    have hle1 : φ - ((t : ℝ) - 1) / (2 * (rm : ℝ)) ≤ B := by
      nlinarith
    have hle2 : ((t : ℝ) - 1) / (2 * (rm : ℝ)) ≤ φ / 2 := by
      have : ((t : ℝ) - 1) / (2 * (rm : ℝ)) = (((t : ℝ) - 1) / (rm : ℝ)) / 2 := by ring
      rw [this]; linarith
    have hsq : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
    linarith
  · -- Case 2: φ < (t - 1) / rm; keep terms v = 0..s where s = floor(φ * rm) ≤ t - 2
    have hlt_top : φ < ((t : ℝ) - 1) / (rm : ℝ) := lt_of_not_ge hcase
    let s : ℕ := Nat.floor (φ * (rm : ℝ))
    have hs_le_real : (s : ℝ) ≤ φ * (rm : ℝ) := Nat.floor_le (mul_nonneg hφ hrm_pos.le)
    have hreal_lt_s1 : φ * (rm : ℝ) < (s : ℝ) + 1 := Nat.lt_floor_add_one _
    have hs1_le_t : s + 1 ≤ t := by
      have h1 : (s : ℝ) < (t : ℝ) - 1 := by
        have : φ * (rm : ℝ) < (t : ℝ) - 1 := (lt_div_iff₀ hrm_pos).mp hlt_top
        linarith
      have h2 : (s + 1 : ℕ) < t := by
        have : ((s + 1 : ℕ) : ℝ) < (t : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    have hsub_sum : ∑ v : Fin (s + 1), (φ - (v.1 : ℝ) / (rm : ℝ)) ≤
        ∑ v : Fin t, max (0 : ℝ) (φ - (v.1 : ℝ) / (rm : ℝ)) := by
      let emb : Fin (s + 1) ↪ Fin t :=
        ⟨fun v => ⟨v.1, lt_of_lt_of_le v.2 hs1_le_t⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      calc ∑ v : Fin (s + 1), (φ - (v.1 : ℝ) / (rm : ℝ))
          ≤ ∑ v : Fin (s + 1), max (0 : ℝ) (φ - (v.1 : ℝ) / (rm : ℝ)) :=
            Finset.sum_le_sum fun v _ => le_max_right _ _
        _ = ∑ v ∈ Finset.univ.map emb, max (0 : ℝ) (φ - (v.1 : ℝ) / (rm : ℝ)) := by
            rw [Finset.sum_map]; rfl
        _ ≤ ∑ v : Fin t, max (0 : ℝ) (φ - (v.1 : ℝ) / (rm : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => le_max_left _ _
    have hsum_s : (∑ v : Fin (s + 1), (v.1 : ℝ)) = ((s : ℝ) + 1) * (s : ℝ) / 2 := by
      have hnat : 2 * ∑ v : Fin (s + 1), v.1 = (s + 1) * s := by
        rw [Fin.sum_univ_eq_sum_range (fun x => x) (s + 1)]
        have h0 := Finset.sum_range_id_mul_two (s + 1)
        rw [Nat.add_sub_cancel] at h0
        linarith
      have hreal : (2 : ℝ) * ∑ v : Fin (s + 1), (v.1 : ℝ) = ((s : ℝ) + 1) * (s : ℝ) := by
        have hcast : (2 : ℝ) * ((∑ v : Fin (s + 1), v.1 : ℕ) : ℝ) = (((s + 1) * s : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
        exact hcast
      linarith
    have heval : ∑ v : Fin (s + 1), (φ - (v.1 : ℝ) / (rm : ℝ)) =
        ((s : ℝ) + 1) / (2 * (rm : ℝ)) * (2 * φ * (rm : ℝ) - (s : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, hsum_s, Nat.cast_add, Nat.cast_one]
      field_simp [hrm_pos.ne']
    have hlb : φ ^ 2 * (rm : ℝ) / 2 ≤ ∑ v : Fin (s + 1), (φ - (v.1 : ℝ) / (rm : ℝ)) := by
      rw [heval]
      have h1 : φ * (rm : ℝ) ≤ (s : ℝ) + 1 := hreal_lt_s1.le
      have h2 : φ * (rm : ℝ) ≤ 2 * φ * (rm : ℝ) - (s : ℝ) := by linarith
      have h3 : 0 ≤ φ * (rm : ℝ) := mul_nonneg hφ hrm_pos.le
      have h4 : (φ * (rm : ℝ)) * (φ * (rm : ℝ)) ≤ ((s : ℝ) + 1) * (2 * φ * (rm : ℝ) - (s : ℝ)) :=
        mul_le_mul h1 h2 h3 (by positivity)
      have h5 : ((s : ℝ) + 1) / (2 * (rm : ℝ)) * (2 * φ * (rm : ℝ) - (s : ℝ)) =
          (((s : ℝ) + 1) * (2 * φ * (rm : ℝ) - (s : ℝ))) / (2 * (rm : ℝ)) := by ring
      rw [h5]
      have h6 : φ ^ 2 * (rm : ℝ) / 2 = ((φ * (rm : ℝ)) * (φ * (rm : ℝ))) / (2 * (rm : ℝ)) := by
        field_simp [hrm_pos.ne']
      rw [h6]
      exact div_le_div_of_nonneg_right h4 (by positivity)
    have ht_le_2rm : (t : ℝ) ≤ 2 * (rm : ℝ) := by
      have : t ≤ 2 * rm := by omega
      exact_mod_cast this
    have hφsq : φ ^ 2 ≤ 4 * B := by
      have h1 : φ ^ 2 * (rm : ℝ) / 2 ≤ (t : ℝ) * B := hlb.trans (hsub_sum.trans havg)
      have h2 : (t : ℝ) * B ≤ 2 * (rm : ℝ) * B := mul_le_mul_of_nonneg_right ht_le_2rm hB
      nlinarith
    have hφ_le : φ ≤ 2 * Real.sqrt B := by
      have hsq : Real.sqrt (φ ^ 2) ≤ Real.sqrt (4 * B) := Real.sqrt_le_sqrt hφsq
      rw [Real.sqrt_sq hφ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsq
      exact hsq
    linarith

-- Main Inductive Roth's Lemma for m + 1 variables!
private lemma roth_lemma :
    ∀ (m : ℕ) (r : Fin (m + 1) → ℕ), (∀ j, 1 ≤ r j) →
      ∀ (σ : ℝ), 0 < σ → σ ≤ 1 / 2 →
      (∀ j : Fin m, (r j.succ : ℝ) ≤ σ * (r j.castSucc : ℝ)) →
      ∀ (F : MvPolynomial (Fin (m + 1)) ℤ), F ≠ 0 → DegLe r F →
      ∀ (p : Fin (m + 1) → ℤ) (q : Fin (m + 1) → ℕ),
      (∀ j, 2 ≤ q j) → (∀ j, Nat.Coprime (p j).natAbs (q j)) →
      (∀ j : Fin (m + 1),
        (((16 : ℕ) ^ (∑ i : Fin (m + 1), r i) * polyL1 F : ℕ) : ℝ) ^ (2 ^ m) ≤
          (q j : ℝ) ^ (σ * (r j : ℝ))) →
      ∀ (θ : ℝ),
      VanishesBelow F (fun j => (p j : ℚ) / (q j : ℚ)) r θ →
      θ ≤ rothBound m σ
  | 0, r, hr_pos, σ, hσ_pos, _, _, F, hF0, hFdeg, p, q, hq2, hcop, hsize, θ, hvan => by
    dsimp [rothBound]
    have hs0 := hsize 0
    simp only [pow_zero, pow_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hs0
    have hL1_le : (polyL1 F : ℝ) ≤ (q 0 : ℝ) ^ (σ * (r 0 : ℝ)) := by
      have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ (∑ i : Fin 1, r i) := one_le_pow₀ (by norm_num)
      have hle : (polyL1 F : ℝ) ≤ (16 : ℝ) ^ (∑ i : Fin 1, r i) * (polyL1 F : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) h16
      exact hle.trans hs0
    have ha_eq : (fun j : Fin 1 => (p j : ℚ) / (q j : ℚ)) = fun _ => (p 0 : ℚ) / (q 0 : ℚ) := by
      funext j; have := Subsingleton.elim j 0; subst this; rfl
    rw [ha_eq] at hvan
    exact roth_lemma_one (hr_pos 0) hσ_pos F hF0 hFdeg (p 0) (q 0) (hq2 0) (hcop 0) hL1_le hvan
  | m + 1, r, hr_pos, σ, hσ_pos, hσ_le, hr_ratio, F, hF0, hFdeg, p, q, hq2, hcop, hsize, θ, hvan => by
    classical
    obtain ⟨t, ht1, ht_le, α, b, U, V, hα_ord, hb_ord, hU0, hV0, hWUV⟩ :=
      exists_separable_wronskian F hF0 hFdeg
    let W : MvPolynomial (Fin (m + 2)) ℤ :=
      (Matrix.of fun i j : Fin t => mvHasse (Fin.snoc (α i) (b j)) F).det
    have hW_eq : W = embedInit U * embedLast V := hWUV
    -- 1. Degree bounds for W, U, V
    have hWdeg : DegLe (fun k => t * r k) W := by
      rw [show W = ∑ π : Equiv.Perm (Fin t), (Equiv.Perm.sign π : ℤ) •
          ∏ j : Fin t, mvHasse (Fin.snoc (α (π j)) (b j)) F by
        dsimp only [W]; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun π _ => by simp [Units.smul_def]]
      have hterm : ∀ π : Equiv.Perm (Fin t),
          DegLe (fun k => t * r k)
            ((Equiv.Perm.sign π : ℤ) • ∏ j : Fin t, mvHasse (Fin.snoc (α (π j)) (b j)) F) := by
        intro π
        apply degLe_smul
        have hprod : ∀ s : Finset (Fin t),
            DegLe (fun k => s.card * r k) (∏ j ∈ s, mvHasse (Fin.snoc (α (π j)) (b j)) F) := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.prod_empty, Finset.card_empty]
            intro e he j
            have he0 : e = 0 := by
              rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at he
              by_contra hne; simp [Ne.symm hne] at he
            simp [he0]
          | insert j s hj ih =>
            rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
            have h1 := degLe_mul (degLe_mvHasse (Fin.snoc (α (π j)) (b j)) hFdeg) ih
            refine degLe_mono (fun k => ?_) h1
            simp only [Pi.add_apply]; ring_nf; omega
        simpa [Finset.card_univ, Fintype.card_fin] using hprod Finset.univ
      have hsum : ∀ s : Finset (Equiv.Perm (Fin t)),
          DegLe (fun k => t * r k) (∑ π ∈ s, (Equiv.Perm.sign π : ℤ) •
            ∏ j : Fin t, mvHasse (Fin.snoc (α (π j)) (b j)) F) := by
        intro s
        induction s using Finset.induction_on with
        | empty => rw [Finset.sum_empty]; exact degLe_zero _
        | insert π s hπ ih => rw [Finset.sum_insert hπ]; exact degLe_add (hterm π) ih
      exact hsum Finset.univ
    have hUdeg : DegLe (fun k : Fin (m + 1) => t * r k.castSucc) U := by
      have hVne : V.support.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hV0; ext e; exact MvPolynomial.notMem_support_iff.mp (by rw [h]; exact Finset.notMem_empty e)
      obtain ⟨b₀, hb₀⟩ := hVne
      intro a ha k
      have hmem : snocFinsupp a b₀ ∈ W.support := by
        rw [hW_eq, MvPolynomial.mem_support_iff, coeff_embedInit_mul_embedLast]
        have hi : initFinsupp (snocFinsupp a b₀) = a := by ext j; simp [initFinsupp, snocFinsupp_castSucc]
        have hl : lastFinsupp (snocFinsupp a b₀) = b₀ :=
          fin1_finsupp_ext (by simp [lastFinsupp, snocFinsupp_last])
        rw [hi, hl]
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp ha) (MvPolynomial.mem_support_iff.mp hb₀)
      have := hWdeg (snocFinsupp a b₀) hmem k.castSucc
      simpa [snocFinsupp_castSucc] using this
    have hVdeg : DegLe (fun _ : Fin 1 => t * r (Fin.last (m + 1))) V := by
      have hUne : U.support.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hU0; ext e; exact MvPolynomial.notMem_support_iff.mp (by rw [h]; exact Finset.notMem_empty e)
      obtain ⟨a₀, ha₀⟩ := hUne
      intro b' hb' k
      have hk0 : k = 0 := Subsingleton.elim _ _; subst hk0
      have hmem : snocFinsupp a₀ b' ∈ W.support := by
        rw [hW_eq, MvPolynomial.mem_support_iff, coeff_embedInit_mul_embedLast]
        have hi : initFinsupp (snocFinsupp a₀ b') = a₀ := by ext j; simp [initFinsupp, snocFinsupp_castSucc]
        have hl : lastFinsupp (snocFinsupp a₀ b') = b' :=
          fin1_finsupp_ext (by simp [lastFinsupp, snocFinsupp_last])
        rw [hi, hl]
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp ha₀) (MvPolynomial.mem_support_iff.mp hb')
      have := hWdeg (snocFinsupp a₀ b') hmem (Fin.last (m + 1))
      simpa [snocFinsupp_last] using this
    -- 2. Height bounds: polyL1 U, polyL1 V ≤ polyL1 W ≤ t! * (2^(∑ r) * polyL1 F)^t
    have hW_L1 : polyL1 W ≤ t.factorial * (2 ^ (∑ j : Fin (m + 2), r j) * polyL1 F) ^ t := by
      rw [show W = ∑ π : Equiv.Perm (Fin t), (Equiv.Perm.sign π : ℤ) •
          ∏ j : Fin t, mvHasse (Fin.snoc (α (π j)) (b j)) F by
        dsimp only [W]; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun π _ => by simp [Units.smul_def]]
      calc polyL1 (∑ π : Equiv.Perm (Fin t), (Equiv.Perm.sign π : ℤ) •
              ∏ j : Fin t, mvHasse (Fin.snoc (α (π j)) (b j)) F)
          ≤ ∑ π : Equiv.Perm (Fin t), polyL1 ((Equiv.Perm.sign π : ℤ) •
              ∏ j : Fin t, mvHasse (Fin.snoc (α (π j)) (b j)) F) := polyL1_sum_le _ _
        _ ≤ ∑ _π : Equiv.Perm (Fin t), (2 ^ (∑ j : Fin (m + 2), r j) * polyL1 F) ^ t := by
            refine Finset.sum_le_sum fun π _ => ?_
            rw [polyL1_smul]
            have hsign : (Equiv.Perm.sign π : ℤ).natAbs = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
            rw [hsign, one_mul]
            calc polyL1 (∏ j : Fin t, mvHasse (Fin.snoc (α (π j)) (b j)) F)
                ≤ ∏ j : Fin t, polyL1 (mvHasse (Fin.snoc (α (π j)) (b j)) F) := polyL1_prod_le _ _
              _ ≤ ∏ _j : Fin t, (2 ^ (∑ i : Fin (m + 2), r i) * polyL1 F) :=
                  Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun j _ =>
                    polyL1_mvHasse_le _ hFdeg
              _ = (2 ^ (∑ i : Fin (m + 2), r i) * polyL1 F) ^ t := by
                  simp [Finset.prod_const, Fintype.card_fin]
        _ = t.factorial * (2 ^ (∑ i : Fin (m + 2), r i) * polyL1 F) ^ t := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
    have hUV_mul : polyL1 U * polyL1 V = polyL1 W := by
      rw [hW_eq, polyL1_embedInit_mul_embedLast]
    have hU_L1 : polyL1 U ≤ polyL1 W := by
      rw [← hUV_mul]; exact Nat.le_mul_of_pos_right _ (polyL1_pos_of_ne_zero hV0)
    have hV_L1 : polyL1 V ≤ polyL1 W := by
      rw [← hUV_mul]; exact Nat.le_mul_of_pos_left _ (polyL1_pos_of_ne_zero hU0)
    have hfact_le : t.factorial ≤ (2 ^ r (Fin.last (m + 1))) ^ t := by
      have h1 : t.factorial ≤ t ^ t := Nat.factorial_le_pow t
      have h2 : t ≤ 2 ^ r (Fin.last (m + 1)) := by
        have h2pow : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 ^ n := by
          intro n hn; induction n with
          | zero => omega
          | succ k ih =>
            by_cases hk : k = 0
            · subst hk; norm_num
            · have := ih (by omega); rw [pow_succ]; omega
        exact ht_le.trans (h2pow _ (hr_pos (Fin.last (m + 1))))
      exact h1.trans (Nat.pow_le_pow_left h2 t)
    have hS : ℕ := ∑ i : Fin (m + 2), r i
    have hB_scale : 16 ^ (t * ∑ i : Fin (m + 2), r i) * polyL1 W ≤
        (16 ^ (∑ i : Fin (m + 2), r i) * polyL1 F) ^ (2 * t) := by
      have hrm_le_S : r (Fin.last (m + 1)) ≤ ∑ i : Fin (m + 2), r i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have hF1 : 1 ≤ polyL1 F := polyL1_pos_of_ne_zero hF0
      calc 16 ^ (t * ∑ i : Fin (m + 2), r i) * polyL1 W
          ≤ 16 ^ (t * ∑ i : Fin (m + 2), r i) *
              ((2 ^ r (Fin.last (m + 1))) ^ t * (2 ^ (∑ i : Fin (m + 2), r i) * polyL1 F) ^ t) := by
            apply Nat.mul_le_mul_left
            exact hW_L1.trans (Nat.mul_le_mul_right _ hfact_le)
        _ ≤ (16 ^ (∑ i : Fin (m + 2), r i)) ^ t *
              ((2 ^ (∑ i : Fin (m + 2), r i)) ^ t * (2 ^ (∑ i : Fin (m + 2), r i) * polyL1 F) ^ t) := by
            rw [mul_comm t _, pow_mul]
            apply Nat.mul_le_mul_left
            apply Nat.mul_le_mul_right
            exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) hrm_le_S) t
        _ = (16 ^ (∑ i : Fin (m + 2), r i) * 2 ^ (∑ i : Fin (m + 2), r i) *
              2 ^ (∑ i : Fin (m + 2), r i) * polyL1 F) ^ t := by
            rw [← mul_pow, ← mul_pow]; congr 1; ring
        _ ≤ ((16 ^ (∑ i : Fin (m + 2), r i) * polyL1 F) ^ 2) ^ t := by
            apply Nat.pow_le_pow_left
            have h16_4 : 16 ^ (∑ i : Fin (m + 2), r i) * 2 ^ (∑ i : Fin (m + 2), r i) *
                2 ^ (∑ i : Fin (m + 2), r i) ≤ (16 ^ (∑ i : Fin (m + 2), r i)) ^ 2 := by
              have hbase : 16 * 2 * 2 ≤ 16 * 16 := by norm_num
              calc 16 ^ (∑ i : Fin (m + 2), r i) * 2 ^ (∑ i : Fin (m + 2), r i) *
                    2 ^ (∑ i : Fin (m + 2), r i)
                  = (16 * 2 * 2) ^ (∑ i : Fin (m + 2), r i) := by rw [← mul_pow, ← mul_pow]
                _ ≤ (16 * 16) ^ (∑ i : Fin (m + 2), r i) := Nat.pow_le_pow_left hbase _
                _ = (16 ^ (∑ i : Fin (m + 2), r i)) ^ 2 := by rw [mul_pow, sq]
            calc 16 ^ (∑ i : Fin (m + 2), r i) * 2 ^ (∑ i : Fin (m + 2), r i) *
                  2 ^ (∑ i : Fin (m + 2), r i) * polyL1 F
                ≤ (16 ^ (∑ i : Fin (m + 2), r i)) ^ 2 * (polyL1 F ^ 2) :=
                  Nat.mul_le_mul h16_4 (by nlinarith)
              _ = (16 ^ (∑ i : Fin (m + 2), r i) * polyL1 F) ^ 2 := by rw [mul_pow]
        _ = (16 ^ (∑ i : Fin (m + 2), r i) * polyL1 F) ^ (2 * t) := by rw [← pow_mul]
    -- 3. Check IH hypotheses for U (on m+1 variables, degrees t * r j.castSucc) and base case for V
    have hU_size : ∀ j : Fin (m + 1),
        (((16 : ℕ) ^ (∑ i : Fin (m + 1), t * r i.castSucc) * polyL1 U : ℕ) : ℝ) ^ (2 ^ m) ≤
          (q j.castSucc : ℝ) ^ (σ * ((t * r j.castSucc : ℕ) : ℝ)) := by
      intro j
      have hsum_le : ∑ i : Fin (m + 1), t * r i.castSucc ≤ t * ∑ i : Fin (m + 2), r i := by
        rw [← Finset.mul_sum]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        exact Nat.mul_le_mul_left t (Nat.le_add_right _ _)
      have hnat : 16 ^ (∑ i : Fin (m + 1), t * r i.castSucc) * polyL1 U ≤
          (16 ^ (∑ i : Fin (m + 2), r i) * polyL1 F) ^ (2 * t) :=
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hsum_le) hU_L1).trans hB_scale
      have hreal : (((16 : ℕ) ^ (∑ i : Fin (m + 1), t * r i.castSucc) * polyL1 U : ℕ) : ℝ) ^ (2 ^ m) ≤
          ((((16 : ℕ) ^ (∑ i : Fin (m + 2), r i) * polyL1 F : ℕ) : ℝ) ^ (2 ^ (m + 1))) ^ t := by
        calc (((16 : ℕ) ^ (∑ i : Fin (m + 1), t * r i.castSucc) * polyL1 U : ℕ) : ℝ) ^ (2 ^ m)
            ≤ (((((16 : ℕ) ^ (∑ i : Fin (m + 2), r i) * polyL1 F : ℕ) ^ (2 * t) : ℕ) : ℝ)) ^ (2 ^ m) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnat) _
          _ = ((((16 : ℕ) ^ (∑ i : Fin (m + 2), r i) * polyL1 F : ℕ) : ℝ) ^ (2 ^ (m + 1))) ^ t := by
              rw [Nat.cast_pow, ← pow_mul, ← pow_mul]
              congr 1; rw [pow_succ]; ring
      have hq_pow : ((((16 : ℕ) ^ (∑ i : Fin (m + 2), r i) * polyL1 F : ℕ) : ℝ) ^ (2 ^ (m + 1))) ^ t ≤
          (q j.castSucc : ℝ) ^ (σ * ((t * r j.castSucc : ℕ) : ℝ)) := by
        calc ((((16 : ℕ) ^ (∑ i : Fin (m + 2), r i) * polyL1 F : ℕ) : ℝ) ^ (2 ^ (m + 1))) ^ t
            ≤ ((q j.castSucc : ℝ) ^ (σ * (r j.castSucc : ℝ))) ^ t :=
              pow_le_pow_left₀ (by positivity) (hsize j.castSucc) t
          _ = (q j.castSucc : ℝ) ^ (σ * ((t * r j.castSucc : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul]
              congr 1; ring
      exact hreal.trans hq_pow
    have hV_size : (polyL1 V : ℝ) ≤ (q (Fin.last (m + 1)) : ℝ) ^ (σ * ((t * r (Fin.last (m + 1)) : ℕ) : ℝ)) := by
      have hnat : polyL1 V ≤ (16 ^ (∑ i : Fin (m + 2), r i) * polyL1 F) ^ (2 * t) :=
        (Nat.le_mul_of_pos_left _ (by positivity)).trans ((Nat.mul_le_mul_left _ hV_L1).trans hB_scale)
      have h2m : 2 ≤ 2 ^ (m + 1) := by
        have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
        rw [pow_succ]; omega
      have hreal : (polyL1 V : ℝ) ≤
          ((((16 : ℕ) ^ (∑ i : Fin (m + 2), r i) * polyL1 F : ℕ) : ℝ) ^ (2 ^ (m + 1))) ^ t := by
        have hbase1 : (1 : ℝ) ≤ ((16 ^ (∑ i : Fin (m + 2), r i) * polyL1 F : ℕ) : ℝ) := by
          have : 1 ≤ 16 ^ (∑ i : Fin (m + 2), r i) * polyL1 F :=
            Nat.mul_pos (by positivity) (polyL1_pos_of_ne_zero hF0)
          exact_mod_cast this
        calc (polyL1 V : ℝ)
            ≤ ((((16 : ℕ) ^ (∑ i : Fin (m + 2), r i) * polyL1 F : ℕ) : ℝ) ^ 2) ^ t := by
              rw [← pow_mul]; exact_mod_cast hnat
          _ ≤ ((((16 : ℕ) ^ (∑ i : Fin (m + 2), r i) * polyL1 F : ℕ) : ℝ) ^ (2 ^ (m + 1))) ^ t :=
              pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hbase1 h2m) t
      have hq_pow : ((((16 : ℕ) ^ (∑ i : Fin (m + 2), r i) * polyL1 F : ℕ) : ℝ) ^ (2 ^ (m + 1))) ^ t ≤
          (q (Fin.last (m + 1)) : ℝ) ^ (σ * ((t * r (Fin.last (m + 1)) : ℕ) : ℝ)) := by
        calc ((((16 : ℕ) ^ (∑ i : Fin (m + 2), r i) * polyL1 F : ℕ) : ℝ) ^ (2 ^ (m + 1))) ^ t
            ≤ ((q (Fin.last (m + 1)) : ℝ) ^ (σ * (r (Fin.last (m + 1)) : ℝ))) ^ t :=
              pow_le_pow_left₀ (by positivity) (hsize (Fin.last (m + 1))) t
          _ = (q (Fin.last (m + 1)) : ℝ) ^ (σ * ((t * r (Fin.last (m + 1)) : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul]
              congr 1; ring
      exact hreal.trans hq_pow
    -- 4. Vanishing bound for W: VanishesBelow W a r (∑ j : Fin t, max 0 (θ - σ - j / r_{m+1}))
    have hr_mono : ∀ j₁ j₂ : Fin (m + 2), j₁ ≤ j₂ → (r j₂ : ℝ) ≤ (r j₁ : ℝ) := by
      intro j₁ j₂ hle
      have hstep : ∀ k : ℕ, ∀ hk : k + 1 < m + 2, (r ⟨k + 1, hk⟩ : ℝ) ≤ (r ⟨k, by omega⟩ : ℝ) := by
        intro k hk
        have hrat := hr_ratio ⟨k, by omega⟩
        have h1 : (r ⟨k + 1, hk⟩ : ℝ) ≤ σ * (r ⟨k, by omega⟩ : ℝ) := hrat
        have h2 : σ * (r ⟨k, by omega⟩ : ℝ) ≤ (r ⟨k, by omega⟩ : ℝ) :=
          mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
        exact h1.trans h2
      have hind : ∀ d : ℕ, ∀ hd : j₁.1 + d < m + 2, (r ⟨j₁.1 + d, hd⟩ : ℝ) ≤ (r j₁ : ℝ) := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih =>
          intro hd
          exact (hstep (j₁.1 + d) hd).trans (ih (by omega))
      have heq : j₂ = ⟨j₁.1 + (j₂.1 - j₁.1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]
      exact hind (j₂.1 - j₁.1) (by omega)
    have hα_weight : ∀ i : Fin t, idxWeight (fun k : Fin (m + 1) => r k.castSucc) (α i) ≤ σ := by
      intro i
      have hlast_pos : (0 : ℝ) < (r (Fin.last m).castSucc : ℝ) :=
        Nat.cast_pos.mpr (hr_pos _)
      calc idxWeight (fun k : Fin (m + 1) => r k.castSucc) (α i)
          = ∑ k : Fin (m + 1), (α i k : ℝ) / (r k.castSucc : ℝ) := rfl
        _ ≤ ∑ k : Fin (m + 1), (α i k : ℝ) / (r (Fin.last m).castSucc : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlast_pos
            exact hr_mono k.castSucc (Fin.last m).castSucc (by
              show k.1 ≤ m; omega)
        _ = ((∑ k : Fin (m + 1), α i k : ℕ) : ℝ) / (r (Fin.last m).castSucc : ℝ) := by
            rw [← Finset.sum_div, Nat.cast_sum]
        _ ≤ (r (Fin.last (m + 1)) : ℝ) / (r (Fin.last m).castSucc : ℝ) := by
            apply div_le_div_of_nonneg_right _ hlast_pos.le
            have h1 : ∑ k : Fin (m + 1), α i k ≤ r (Fin.last (m + 1)) := by
              have := hα_ord i; have := i.2; omega
            exact_mod_cast h1
        _ ≤ σ := by
            rw [div_le_iff₀ hlast_pos]
            have hrat := hr_ratio (Fin.last m)
            have hsucc : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
            rwa [hsucc] at hrat
    let a : Fin (m + 2) → ℚ := fun j => (p j : ℚ) / (q j : ℚ)
    have hW_van : VanishesBelow W a r
        (∑ j : Fin t, max (0 : ℝ) (θ - σ - (j.1 : ℝ) / (r (Fin.last (m + 1)) : ℝ))) := by
      rw [show W = ∑ π : Equiv.Perm (Fin t), (Equiv.Perm.sign π : ℤ) •
          ∏ j : Fin t, mvHasse (Fin.snoc (α (π j)) (b j)) F by
        dsimp only [W]; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun π _ => by simp [Units.smul_def]]
      refine vanishesBelow_sum Finset.univ _ a r _ fun π _ => ?_
      apply vanishesBelow_smul
      refine vanishesBelow_prod Finset.univ _ a r _ fun j _ => ?_
      have h1 := vanishesBelow_mvHasse (Fin.snoc (α (π j)) (b j)) hvan
      have hw_le : idxWeight r (Fin.snoc (α (π j)) (b j)) ≤
          σ + (j.1 : ℝ) / (r (Fin.last (m + 1)) : ℝ) := by
        rw [idxWeight, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have h1' := hα_weight (π j)
        dsimp only [idxWeight] at h1'
        have h2' : (b j : ℝ) / (r (Fin.last (m + 1)) : ℝ) ≤ (j.1 : ℝ) / (r (Fin.last (m + 1)) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hb_ord j) (Nat.cast_nonneg _)
        linarith
      by_cases hneg : θ - σ - (j.1 : ℝ) / (r (Fin.last (m + 1)) : ℝ) ≤ 0
      · rw [max_eq_left hneg]
        exact vanishesBelow_of_nonpos _ _ _ le_rfl
      · rw [max_eq_right (le_of_not_ge hneg)]
        exact vanishesBelow_mono (by linarith) h1
    -- 5. Combine with IH on U and base case on V
    have havg : ∑ j : Fin t, max (0 : ℝ) (θ - σ - (j.1 : ℝ) / (r (Fin.last (m + 1)) : ℝ)) ≤
        (t : ℝ) * (rothBound m σ + σ) := by
      have hfor_all : ∀ δ : ℝ, 0 < δ →
          ∑ j : Fin t, max (0 : ℝ) (θ - σ - (j.1 : ℝ) / (r (Fin.last (m + 1)) : ℝ)) ≤
            (t : ℝ) * (rothBound m σ + σ) + (2 * (t : ℝ)) * δ := by
        intro δ hδ
        have hnotU : ¬ VanishesBelow U (fun j => a j.castSucc) (fun j => t * r j.castSucc)
            (rothBound m σ + δ) := by
          intro hUvan
          have hle := roth_lemma m (fun j => t * r j.castSucc)
            (fun j => Nat.mul_pos ht1 (hr_pos j.castSucc))
            σ hσ_pos hσ_le
            (fun j => by
              have h1 := hr_ratio j.castSucc
              simp only [Nat.cast_mul]
              have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
              have hsc : j.succ.castSucc = j.castSucc.succ := by ext; simp
              rw [hsc]
              nlinarith)
            U hU0 hUdeg (fun j => p j.castSucc) (fun j => q j.castSucc)
            (fun j => hq2 j.castSucc) (fun j => hcop j.castSucc) hU_size
            (rothBound m σ + δ) hUvan
          linarith
        have hnotV : ¬ VanishesBelow V (fun _ => a (Fin.last (m + 1)))
            (fun _ => t * r (Fin.last (m + 1))) (σ + δ) := by
          intro hVvan
          have hle := roth_lemma_one (Nat.mul_pos ht1 (hr_pos (Fin.last (m + 1)))) hσ_pos
            V hV0 hVdeg (p (Fin.last (m + 1))) (q (Fin.last (m + 1)))
            (hq2 (Fin.last (m + 1))) (hcop (Fin.last (m + 1))) hV_size hVvan
          linarith
        have hnotU' : ¬ VanishesBelow U (fun j => a j.castSucc) (fun j => r j.castSucc)
            ((t : ℝ) * (rothBound m σ + δ)) := by
          rwa [← vanishesBelow_scale_r ht1]
        have hnotV' : ¬ VanishesBelow V (fun _ => a (Fin.last (m + 1))) (fun _ => r (Fin.last (m + 1)))
            ((t : ℝ) * (σ + δ)) := by
          rwa [← vanishesBelow_scale_r ht1]
        have hnotW := not_vanishesBelow_embedInit_mul_embedLast U V a r hnotU' hnotV'
        rw [← hW_eq] at hnotW
        by_contra hgt
        apply hnotW
        have hle' : (t : ℝ) * (rothBound m σ + δ) + (t : ℝ) * (σ + δ) ≤
            ∑ j : Fin t, max (0 : ℝ) (θ - σ - (j.1 : ℝ) / (r (Fin.last (m + 1)) : ℝ)) := by
          linarith
        exact vanishesBelow_mono hle' hW_van
      by_contra hgt
      let diff := (∑ j : Fin t, max (0 : ℝ) (θ - σ - (j.1 : ℝ) / (r (Fin.last (m + 1)) : ℝ))) -
        (t : ℝ) * (rothBound m σ + σ)
      have hdiff : 0 < diff := by linarith
      have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
      have hbad := hfor_all (diff / (4 * (t : ℝ))) (by positivity)
      have hsimp : 2 * (t : ℝ) * (diff / (4 * (t : ℝ))) = diff / 2 := by field_simp [htR.ne']; ring
      rw [hsimp] at hbad
      linarith
    by_cases hθσ : θ ≤ σ
    · dsimp [rothBound]
      have h1 : 0 ≤ rothBound m σ := rothBound_nonneg m hσ_pos.le
      have h2 : 0 ≤ Real.sqrt (rothBound m σ + σ) := Real.sqrt_nonneg _
      linarith
    · have hφ_pos : 0 ≤ θ - σ := by linarith
      have hB_nn : 0 ≤ rothBound m σ + σ := add_nonneg (rothBound_nonneg m hσ_pos.le) hσ_pos.le
      have hbound := avg_max_sub_lower_bound ht1 ht_le (hr_pos (Fin.last (m + 1))) hφ_pos hB_nn havg
      dsimp [rothBound]
      linarith

/- ============================================================================
   SECTION 5: Siegel's Lemma, Chebyshev Count, and Auxiliary Polynomial
   ============================================================================ -/

private lemma siegel_lemma {N M : ℕ} (hN : 0 < N) (hMN : 2 * M ≤ N)
    (A : Matrix (Fin M) (Fin N) ℤ) (B : ℕ) (hB : ∀ i j, (A i j).natAbs ≤ B) :
    ∃ x : Fin N → ℤ, x ≠ 0 ∧ A *ᵥ x = 0 ∧ ∀ j, (x j).natAbs ≤ 2 * N * B + 1 := by
  let H : ℕ := 2 * N * B + 1
  let K : ℕ := N * B * H
  let dom := Fin N → Fin (H + 1)
  let cod := Fin M → Fin (2 * K + 1)
  have hbound : ∀ (y : dom) (i : Fin M), |(∑ j : Fin N, A i j * (y j : ℤ))| ≤ (K : ℤ) := by
    intro y i
    calc |∑ j : Fin N, A i j * (y j : ℤ)|
        ≤ ∑ j : Fin N, |A i j * (y j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, ((B * H : ℕ) : ℤ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul]
          have h1 : ((A i j).natAbs : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB i j
          have h2 : ((y j).1 : ℤ) ≤ (H : ℤ) := by exact_mod_cast (Nat.lt_succ_iff.mp (y j).2)
          exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (K : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp only [K, Nat.cast_mul]; ring
  let T : dom → cod := fun y i =>
    ⟨((∑ j : Fin N, A i j * (y j : ℤ)) + (K : ℤ)).toNat, by
      have hb := abs_le.mp (hbound y i)
      omega⟩
  have hcard : Fintype.card cod < Fintype.card dom := by
    simp only [cod, dom, Fintype.card_fun, Fintype.card_fin]
    by_cases hM0 : M = 0
    · subst hM0
      rw [pow_zero]
      have hH : 2 ≤ H + 1 := by omega
      calc 1 < 2 := by omega
        _ = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) hN
        _ ≤ (H + 1) ^ N := Nat.pow_le_pow_left hH N
    · have hMpos : 1 ≤ M := Nat.pos_of_ne_zero hM0
      have hbase : 2 * K + 1 < (H + 1) ^ 2 := by
        dsimp only [K, H]
        nlinarith
      calc (2 * K + 1) ^ M < ((H + 1) ^ 2) ^ M := Nat.pow_lt_pow_left hbase hM0
        _ = (H + 1) ^ (2 * M) := by rw [← pow_mul]
        _ ≤ (H + 1) ^ N := Nat.pow_le_pow_right (by omega) hMN
  obtain ⟨y, z, hyz, hTyz⟩ := Fintype.exists_ne_map_eq_of_card_lt T hcard
  let x : Fin N → ℤ := fun j => ((y j).1 : ℤ) - ((z j).1 : ℤ)
  refine ⟨x, ?_, ?_, ?_⟩
  · intro h0
    apply hyz
    funext j
    have hj := congrFun h0 j
    simp only [x, Pi.zero_apply] at hj
    exact Fin.ext (by omega)
  · funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, x]
    have hTi := congrArg Fin.val (congrFun hTyz i)
    dsimp only [T] at hTi
    have hby := abs_le.mp (hbound y i)
    have hbz := abs_le.mp (hbound z i)
    have hsum_eq : ∑ j : Fin N, A i j * ((y j).1 : ℤ) = ∑ j : Fin N, A i j * ((z j).1 : ℤ) := by
      omega
    have hsub : ∑ j : Fin N, A i j * (((y j).1 : ℤ) - ((z j).1 : ℤ)) =
        (∑ j : Fin N, A i j * ((y j).1 : ℤ)) - ∑ j : Fin N, A i j * ((z j).1 : ℤ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub, hsum_eq, sub_self]
  · intro j
    have hyj := Nat.lt_succ_iff.mp (y j).2
    have hzj := Nat.lt_succ_iff.mp (z j).2
    dsimp only [x]
    omega

-- Power basis expansion of α^k for an algebraic integer α (root of monic Q ∈ ℤ[X] of degree d ≥ 1)
private lemma power_basis_expansion {d : ℕ} (hd : 1 ≤ d) (Q : Polynomial ℤ)
    (hQmonic : Q.Monic) (hQdeg : Q.natDegree = d)
    (α : ℝ) (hQα : Polynomial.aeval α Q = 0) :
    let CQ : ℕ := 1 + ∑ j : Fin d, (Q.coeff j.1).natAbs
    ∃ c : ℕ → Fin d → ℤ,
      (∀ k : ℕ, α ^ k = ∑ s : Fin d, (c k s : ℝ) * α ^ s.1) ∧
      (∀ (k : ℕ) (s : Fin d), (c k s).natAbs ≤ CQ ^ k) := by
  intro CQ
  have hCQ1 : 1 ≤ CQ := Nat.le_add_right 1 _
  have hαd : α ^ d = -(∑ s : Fin d, (Q.coeff s.1 : ℝ) * α ^ s.1) := by
    have h0 : Polynomial.aeval α Q = ∑ j ∈ Finset.range (d + 1), (Q.coeff j : ℝ) * α ^ j := by
      rw [Polynomial.aeval_eq_sum_range' (n := d + 1) (by omega)]
      refine Finset.sum_congr rfl fun j _ => by simp [Algebra.smul_def]
    rw [hQα] at h0
    rw [Finset.sum_range_succ] at h0
    have hlc : Q.coeff d = 1 := by rw [← hQdeg]; exact hQmonic.leadingCoeff
    rw [hlc, Int.cast_one, one_mul, ← Fin.sum_univ_eq_sum_range (fun j => (Q.coeff j : ℝ) * α ^ j) d] at h0
    linarith
  -- Define c recursively on k
  let step : (Fin d → ℤ) → (Fin d → ℤ) := fun v s =>
    (if hs : 0 < s.1 then v ⟨s.1 - 1, by omega⟩ else 0) - v ⟨d - 1, by omega⟩ * Q.coeff s.1
  let c : ℕ → Fin d → ℤ := fun k => Nat.rec (fun s => if s.1 = 0 then 1 else 0) (fun _ prev => step prev) k
  refine ⟨c, ?_, ?_⟩
  · intro k
    induction k with
    | zero =>
      simp only [c, pow_zero]
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro s _ hs
        have hs0 : s.1 ≠ 0 := fun h => hs (Fin.ext h)
        simp [hs0]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ k ih =>
      rw [pow_succ, ih, Finset.sum_mul, show c (k + 1) = step (c k) from rfl]
      have hsplit : ∑ s : Fin d, (Int.cast (R := ℝ) (c k s)) * α ^ s.1 * α =
          (∑ s : Fin d, if hs : 0 < s.1 then (Int.cast (R := ℝ) (c k ⟨s.1 - 1, by omega⟩)) * α ^ s.1 else 0) +
          (Int.cast (R := ℝ) (c k ⟨d - 1, by omega⟩)) * α ^ d := by
        rw [← Finset.add_sum_erase Finset.univ (fun s : Fin d => (Int.cast (R := ℝ) (c k s)) * α ^ s.1 * α)
          (Finset.mem_univ ⟨d - 1, by omega⟩)]
        rw [add_comm]
        congr 1
        · conv_rhs =>
            rw [← Finset.sum_subset (Finset.filter_subset (fun s : Fin d => 0 < s.1) Finset.univ)
              (fun s _ hs => by
                have hnot : ¬ 0 < s.1 := fun h => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
                rw [dif_neg hnot])]
          refine Finset.sum_bij (fun s hs => ⟨s.1 + 1, by
              have hne : s ≠ ⟨d - 1, by omega⟩ := (Finset.mem_erase.mp hs).1
              have hne' : s.1 ≠ d - 1 := fun h => hne (Fin.ext h)
              have := s.2; omega⟩)
            ?_ ?_ ?_ ?_
          · intro s _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos s.1⟩
          · intro s₁ _ s₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro s hs
            have hs0 : 0 < s.1 := (Finset.mem_filter.mp hs).2
            refine ⟨⟨s.1 - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
              have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩,
              Fin.ext (by dsimp; omega)⟩
          · intro s _
            dsimp only
            rw [dif_pos (Nat.succ_pos s.1)]
            have hidx : (⟨s.1 + 1 - 1, by omega⟩ : Fin d) = s := Fin.ext (Nat.add_sub_cancel s.1 1)
            rw [hidx, pow_succ]
            ring
        · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
      rw [hsplit, hαd, mul_neg, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [step, Int.cast_sub, Int.cast_mul, sub_mul]
      congr 1
      · split_ifs <;> simp
      · ring
  · intro k
    induction k with
    | zero =>
      intro s
      change (if s.1 = 0 then (1 : ℤ) else 0).natAbs ≤ CQ ^ 0
      rw [pow_zero]
      split_ifs <;> simp
    | succ k ih =>
      intro s
      change (step (c k) s).natAbs ≤ CQ ^ (k + 1)
      dsimp only [step]
      calc ((if hs : 0 < s.1 then c k ⟨s.1 - 1, by omega⟩ else 0) -
              c k ⟨d - 1, by omega⟩ * Q.coeff s.1).natAbs
          ≤ (if hs : 0 < s.1 then c k ⟨s.1 - 1, by omega⟩ else 0).natAbs +
              (c k ⟨d - 1, by omega⟩ * Q.coeff s.1).natAbs := Int.natAbs_sub_le _ _
        _ ≤ CQ ^ k + CQ ^ k * (Q.coeff s.1).natAbs := by
            apply Nat.add_le_add
            · split_ifs
              · exact ih _
              · exact Nat.zero_le _
            · rw [Int.natAbs_mul]
              exact Nat.mul_le_mul_right _ (ih _)
        _ = CQ ^ k * (1 + (Q.coeff s.1).natAbs) := by ring
        _ ≤ CQ ^ k * CQ := by
            apply Nat.mul_le_mul_left
            have hle : (Q.coeff s.1).natAbs ≤ ∑ j : Fin d, (Q.coeff j.1).natAbs :=
              Finset.single_le_sum (f := fun j : Fin d => (Q.coeff j.1).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
            omega
        _ = CQ ^ (k + 1) := by rw [pow_succ]

-- Chebyshev tail bound for uniform independent grid idxBox r:
-- #{i ∈ idxBox r | idxWeight r i < m * (1/2 - τ)} * (4 * m * τ^2) ≤ (idxBox r).card
private lemma chebyshev_index_count {m : ℕ} (hm : 1 ≤ m) (r : Fin m → ℕ)
    (hr : ∀ j, 1 ≤ r j) {τ : ℝ} (hτ : 0 < τ) :
    (((idxBox r).filter (fun i => idxWeight r i < (m : ℝ) * (1 / 2 - τ))).card : ℝ) *
        (4 * (m : ℝ) * τ ^ 2) ≤ ((idxBox r).card : ℝ) := by
  classical
  -- Step 1: For each coordinate j, ∑_{k=0}^{r j} (k / r j - 1/2) = 0
  have hmean0 : ∀ j : Fin m,
      ∑ k ∈ Finset.range (r j + 1), ((k : ℝ) / (r j : ℝ) - 1 / 2) = 0 := by
    intro j
    have hrj : (0 : ℝ) < (r j : ℝ) := Nat.cast_pos.mpr (hr j)
    have hsumk : ∑ k ∈ Finset.range (r j + 1), (k : ℝ) = ((r j : ℝ) + 1) * (r j : ℝ) / 2 := by
      have hnat : 2 * ∑ k ∈ Finset.range (r j + 1), k = (r j + 1) * r j := by
        have h0 := Finset.sum_range_id_mul_two (r j + 1)
        rw [Nat.add_sub_cancel] at h0
        linarith
      have hreal : (2 : ℝ) * ((∑ k ∈ Finset.range (r j + 1), k : ℕ) : ℝ) =
          (((r j + 1) * r j : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hreal
      linarith
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsumk, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hrj.ne']
    ring
  -- Step 2: For each coordinate j, ∑_{k=0}^{r j} (k / r j - 1/2)^2 ≤ (r j + 1) / 4
  have hvar : ∀ j : Fin m,
      ∑ k ∈ Finset.range (r j + 1), ((k : ℝ) / (r j : ℝ) - 1 / 2) ^ 2 ≤
        ((r j + 1 : ℕ) : ℝ) / 4 := by
    intro j
    have hrj : (0 : ℝ) < (r j : ℝ) := Nat.cast_pos.mpr (hr j)
    calc ∑ k ∈ Finset.range (r j + 1), ((k : ℝ) / (r j : ℝ) - 1 / 2) ^ 2
        ≤ ∑ _k ∈ Finset.range (r j + 1), (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hle : (k : ℝ) ≤ (r j : ℝ) := by
            exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          have hdiv1 : (k : ℝ) / (r j : ℝ) ≤ 1 := (div_le_one hrj).mpr hle
          have hdiv0 : 0 ≤ (k : ℝ) / (r j : ℝ) := div_nonneg (Nat.cast_nonneg _) hrj.le
          nlinarith
      _ = ((r j + 1 : ℕ) : ℝ) / 4 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  -- Step 3: Card of idxBox r = ∏ j, (r j + 1)
  have hcard_box : (idxBox r).card = ∏ j : Fin m, (r j + 1) := by
    simp only [idxBox, Fintype.card_piFinset, Finset.card_range]
  -- Step 4: Sum over idxBox r of a function depending on 1 coordinate j
  have hsum_single : ∀ (j : Fin m) (g : ℕ → ℝ),
      ∑ i ∈ idxBox r, g (i j) =
        ((∏ l ∈ Finset.univ.erase j, (r l + 1) : ℕ) : ℝ) * ∑ k ∈ Finset.range (r j + 1), g k := by
    intro j g
    have hsplit : ∑ i ∈ idxBox r, g (i j) =
        ∑ k ∈ Finset.range (r j + 1), ∑ i ∈ (idxBox r).filter (fun i => i j = k), g k := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin m → ℕ => i j)
        (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_idxBox.mp hi j)))]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => by
        rw [(Finset.mem_filter.mp hi).2]
    rw [hsplit]
    have hfib_card : ∀ k ∈ Finset.range (r j + 1),
        ((idxBox r).filter (fun i => i j = k)).card = ∏ l ∈ Finset.univ.erase j, (r l + 1) := by
      intro k hk
      let S := Fintype.piFinset fun l : {x : Fin m // x ≠ j} => Finset.range (r l.1 + 1)
      have hcardS : S.card = ∏ l ∈ Finset.univ.erase j, (r l + 1) := by
        rw [Fintype.card_piFinset]
        simp_rw [Finset.card_range]
        refine Finset.prod_bij (fun (l : {x : Fin m // x ≠ j}) _ => l.1) ?_ ?_ ?_ ?_
        · intro l _; exact Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩
        · intro l₁ _ l₂ _ h; exact Subtype.ext h
        · intro l hl; exact ⟨⟨l, (Finset.mem_erase.mp hl).1⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [← hcardS]
      refine Finset.card_bij (fun i _ l => i l.1) ?_ ?_ ?_
      · intro i hi
        have him := mem_idxBox.mp (Finset.mem_filter.mp hi).1
        exact Fintype.mem_piFinset.mpr fun l => Finset.mem_range.mpr (Nat.lt_succ_of_le (him l.1))
      · intro i₁ hi₁ i₂ hi₂ h
        have hk1 := (Finset.mem_filter.mp hi₁).2
        have hk2 := (Finset.mem_filter.mp hi₂).2
        funext l
        by_cases hlj : l = j
        · subst hlj; exact hk1.trans hk2.symm
        · exact congrFun h ⟨l, hlj⟩
      · intro f hf
        let i : Fin m → ℕ := fun l => if h : l = j then k else f ⟨l, h⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨mem_idxBox.mpr fun l => ?_, by simp [i]⟩, ?_⟩
        · dsimp only [i]
          split_ifs with h
          · subst h; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf ⟨l, h⟩))
        · funext l; simp [i, l.2]
    calc ∑ k ∈ Finset.range (r j + 1), ∑ _i ∈ (idxBox r).filter (fun i => i j = k), g k
        = ∑ k ∈ Finset.range (r j + 1), (((idxBox r).filter (fun i => i j = k)).card : ℝ) * g k := by
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ k ∈ Finset.range (r j + 1), ((∏ l ∈ Finset.univ.erase j, (r l + 1) : ℕ) : ℝ) * g k := by
          refine Finset.sum_congr rfl fun k hk => by rw [hfib_card k hk]
      _ = _ := (Finset.mul_sum _ _ _).symm
  -- Step 5: Cross terms for j₁ ≠ j₂ vanish!
  have hcross0 : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      ∑ i ∈ idxBox r, ((i j₁ : ℝ) / (r j₁ : ℝ) - 1 / 2) * ((i j₂ : ℝ) / (r j₂ : ℝ) - 1 / 2) = 0 := by
    intro j₁ j₂ hne
    -- Group by all coordinates except j₁; the inner sum over j₁ is hmean0 j₁ = 0!
    let S := Fintype.piFinset fun l : {x : Fin m // x ≠ j₁} => Finset.range (r l.1 + 1)
    let proj : (Fin m → ℕ) → ({x : Fin m // x ≠ j₁} → ℕ) := fun i l => i l.1
    rw [← Finset.sum_fiberwise_of_maps_to (s := idxBox r) (t := S) (g := proj)
      (fun i hi => Fintype.mem_piFinset.mpr fun l =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_idxBox.mp hi l.1)))]
    refine Finset.sum_eq_zero fun f hf => ?_
    have hfib : ∑ i ∈ (idxBox r).filter (fun i => proj i = f),
        ((i j₁ : ℝ) / (r j₁ : ℝ) - 1 / 2) * ((i j₂ : ℝ) / (r j₂ : ℝ) - 1 / 2) =
        (∑ k ∈ Finset.range (r j₁ + 1), ((k : ℝ) / (r j₁ : ℝ) - 1 / 2)) *
          ((f ⟨j₂, hne.symm⟩ : ℝ) / (r j₂ : ℝ) - 1 / 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun i _ => i j₁) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_idxBox.mp (Finset.mem_filter.mp hi).1 j₁))
      · intro i₁ hi₁ i₂ hi₂ h
        have hf1 := (Finset.mem_filter.mp hi₁).2
        have hf2 := (Finset.mem_filter.mp hi₂).2
        funext l
        by_cases hl : l = j₁
        · subst hl; exact h
        · exact (congrFun hf1 ⟨l, hl⟩).trans (congrFun hf2 ⟨l, hl⟩).symm
      · intro k hk
        let i : Fin m → ℕ := fun l => if h : l = j₁ then k else f ⟨l, h⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨mem_idxBox.mpr fun l => ?_, ?_⟩, by simp [i]⟩
        · dsimp only [i]
          split_ifs with h
          · subst h; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf ⟨l, h⟩))
        · funext l; simp [proj, i, l.2]
      · intro i hi
        have hf1 := (Finset.mem_filter.mp hi).2
        have hj2 : i j₂ = f ⟨j₂, hne.symm⟩ := congrFun hf1 ⟨j₂, hne.symm⟩
        rw [hj2]
    rw [hfib, hmean0 j₁, zero_mul]
  -- Step 6: Compute total second moment ∑_{i ∈ idxBox r} (idxWeight r i - m/2)^2 ≤ (m/4) * card(idxBox r)
  have hmoment : ∑ i ∈ idxBox r, (idxWeight r i - (m : ℝ) / 2) ^ 2 ≤
      ((m : ℝ) / 4) * ((idxBox r).card : ℝ) := by
    have hexpand : ∀ i : Fin m → ℕ,
        (idxWeight r i - (m : ℝ) / 2) ^ 2 =
          ∑ j₁ : Fin m, ∑ j₂ : Fin m,
            ((i j₁ : ℝ) / (r j₁ : ℝ) - 1 / 2) * ((i j₂ : ℝ) / (r j₂ : ℝ) - 1 / 2) := by
      intro i
      have hdiff : idxWeight r i - (m : ℝ) / 2 = ∑ j : Fin m, ((i j : ℝ) / (r j : ℝ) - 1 / 2) := by
        simp only [idxWeight, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
      rw [hdiff, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.mul_sum _ _ _
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hdiag : ∀ j₁ : Fin m,
        ∑ i ∈ idxBox r, ∑ j₂ : Fin m,
            ((i j₁ : ℝ) / (r j₁ : ℝ) - 1 / 2) * ((i j₂ : ℝ) / (r j₂ : ℝ) - 1 / 2) =
          ∑ i ∈ idxBox r, ((i j₁ : ℝ) / (r j₁ : ℝ) - 1 / 2) ^ 2 := by
      intro j₁
      rw [Finset.sum_comm, Finset.sum_eq_single j₁]
      · refine Finset.sum_congr rfl fun i _ => (sq _).symm
      · intro j₂ _ hj; exact hcross0 j₁ j₂ hj.symm
      · intro h; exact (h (Finset.mem_univ j₁)).elim
    simp_rw [hdiag]
    calc ∑ j : Fin m, ∑ i ∈ idxBox r, ((i j : ℝ) / (r j : ℝ) - 1 / 2) ^ 2
        = ∑ j : Fin m, ((∏ l ∈ Finset.univ.erase j, (r l + 1) : ℕ) : ℝ) *
            ∑ k ∈ Finset.range (r j + 1), ((k : ℝ) / (r j : ℝ) - 1 / 2) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => hsum_single j (fun k => ((k : ℝ) / (r j : ℝ) - 1 / 2) ^ 2)
      _ ≤ ∑ j : Fin m, ((∏ l ∈ Finset.univ.erase j, (r l + 1) : ℕ) : ℝ) *
            (((r j + 1 : ℕ) : ℝ) / 4) := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hvar j) (Nat.cast_nonneg _)
      _ = ∑ _j : Fin m, ((idxBox r).card : ℝ) / 4 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hcard_box, ← Finset.mul_prod_erase Finset.univ (fun l => r l + 1) (Finset.mem_univ j),
            Nat.cast_mul]
          ring
      _ = ((m : ℝ) / 4) * ((idxBox r).card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Step 7: Markov / Chebyshev inequality on the filtered tail set
  let bad := (idxBox r).filter (fun i => idxWeight r i < (m : ℝ) * (1 / 2 - τ))
  have hmarkov : (bad.card : ℝ) * ((m : ℝ) * τ) ^ 2 ≤
      ∑ i ∈ idxBox r, (idxWeight r i - (m : ℝ) / 2) ^ 2 := by
    calc (bad.card : ℝ) * ((m : ℝ) * τ) ^ 2
        = ∑ _i ∈ bad, ((m : ℝ) * τ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ bad, (idxWeight r i - (m : ℝ) / 2) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hlt := (Finset.mem_filter.mp hi).2
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have h1 : (m : ℝ) * τ ≤ (m : ℝ) / 2 - idxWeight r i := by linarith
          nlinarith [mul_nonneg hm_nn hτ.le]
      _ ≤ ∑ i ∈ idxBox r, (idxWeight r i - (m : ℝ) / 2) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hcomb : (bad.card : ℝ) * ((m : ℝ) * τ) ^ 2 ≤ ((m : ℝ) / 4) * ((idxBox r).card : ℝ) :=
    hmarkov.trans hmoment
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  nlinarith

-- Auxiliary polynomial construction via Siegel's Lemma
private lemma exists_aux_poly {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (Q : Polynomial ℤ) (hQmonic : Q.Monic) (hQdeg : Q.natDegree = d)
    (α : ℝ) (hQα : Polynomial.aeval α Q = 0)
    (r : Fin m → ℕ) (hr : ∀ j, 1 ≤ r j)
    {τ : ℝ} (hτ : 0 < τ) (hm_large : (d : ℝ) ≤ 2 * (m : ℝ) * τ ^ 2) :
    let CQ : ℕ := 1 + ∑ j : Fin d, (Q.coeff j.1).natAbs
    ∃ F : MvPolynomial (Fin m) ℤ,
      F ≠ 0 ∧
      DegLe r F ∧
      polyL1 F ≤ (24 * CQ) ^ (∑ j : Fin m, r j) ∧
      ∀ i : Fin m → ℕ, idxWeight r i < (m : ℝ) * (1 / 2 - τ) →
        MvPolynomial.eval (fun _ => α) (MvPolynomial.map (Int.castRingHom ℝ) (mvHasse i F)) = 0 := by
  classical
  intro CQ
  obtain ⟨c, hc_val, hc_bd⟩ := power_basis_expansion hd Q hQmonic hQdeg α hQα
  let box := idxBox r
  let bad := box.filter (fun i => idxWeight r i < (m : ℝ) * (1 / 2 - τ))
  let N := box.card
  let M := bad.card * d
  have hN_pos : 0 < N := by
    have hcard : N = ∏ j : Fin m, (r j + 1) := by
      simp only [N, box, idxBox, Fintype.card_piFinset, Finset.card_range]
    rw [hcard]
    exact Finset.prod_pos fun j _ => Nat.succ_pos _
  have hMN : 2 * M ≤ N := by
    have hcheb := chebyshev_index_count hm r hr hτ
    have hreal : (2 * M : ℝ) ≤ (N : ℝ) := by
      have hM : (M : ℝ) = (bad.card : ℝ) * (d : ℝ) := by simp [M]
      have h1 : (bad.card : ℝ) * (2 * (d : ℝ)) ≤ (bad.card : ℝ) * (4 * (m : ℝ) * τ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith
    exact_mod_cast hreal
  -- Index unknowns (box) and equations (bad × Fin d)
  let eU : Fin N ≃ box := (Fintype.equivFinOfCardEq (Fintype.card_coe box)).symm
  let eE : Fin M ≃ bad × Fin d :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Fintype.equivFinOfCardEq (Fintype.card_coe bad)).symm (Equiv.refl (Fin d)))
  let S : ℕ := ∑ j : Fin m, r j
  have hS_pos : 1 ≤ S := by
    have h0 : r ⟨0, hm⟩ ≤ S := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    exact (hr ⟨0, hm⟩).trans h0
  let A : Matrix (Fin M) (Fin N) ℤ := Matrix.of fun eqIdx varIdx =>
    let i := (eE eqIdx).1.1
    let s := (eE eqIdx).2
    let k := (eU varIdx).1
    (∏ j : Fin m, ((k j).choose (i j) : ℤ)) * c (∑ j : Fin m, (k j - i j)) s
  let B : ℕ := (2 * CQ) ^ S
  have hB : ∀ eqIdx varIdx, (A eqIdx varIdx).natAbs ≤ B := by
    intro eqIdx varIdx
    let i := (eE eqIdx).1.1
    let s := (eE eqIdx).2
    let k := (eU varIdx).1
    have hk_le : ∀ j, k j ≤ r j := mem_idxBox.mp (eU varIdx).2
    change ((∏ j : Fin m, ((k j).choose (i j) : ℤ)) * c (∑ j : Fin m, (k j - i j)) s).natAbs ≤ (2 * CQ) ^ S
    rw [Int.natAbs_mul, mul_pow]
    apply Nat.mul_le_mul
    · have hprod : (∏ j : Fin m, ((k j).choose (i j) : ℤ)).natAbs = ∏ j : Fin m, (k j).choose (i j) := by
        rw [← Nat.cast_prod, Int.natAbs_natCast]
      rw [hprod, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun j _ =>
        (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) (hk_le j))
    · have hsum_le : ∑ j : Fin m, (k j - i j) ≤ S :=
        Finset.sum_le_sum fun j _ => (Nat.sub_le _ _).trans (hk_le j)
      have hCQ1 : 1 ≤ CQ := Nat.le_add_right 1 _
      exact (hc_bd _ s).trans (Nat.pow_le_pow_right hCQ1 hsum_le)
  obtain ⟨x, hx0, hAx, hx_bd⟩ := siegel_lemma hN_pos hMN A B hB
  -- Build polynomial F from x
  let F : MvPolynomial (Fin m) ℤ :=
    ∑ varIdx : Fin N, MvPolynomial.monomial (toFinsupp (eU varIdx).1) (x varIdx)
  have hcoeff_F : ∀ e : Fin m →₀ ℕ, MvPolynomial.coeff e F =
      if h : (fun j => e j) ∈ box then x (eU.symm ⟨fun j => e j, h⟩) else 0 := by
    intro e
    simp only [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases h : (fun j => e j) ∈ box
    · rw [dif_pos h, Finset.sum_eq_single (eU.symm ⟨fun j => e j, h⟩)]
      · have heq : toFinsupp (eU (eU.symm ⟨fun j => e j, h⟩)).1 = e := by
          rw [Equiv.apply_symm_apply]; ext j; rfl
        rw [if_pos heq]
      · intro v _ hv
        have hne : toFinsupp (eU v).1 ≠ e := fun heq => by
          apply hv
          apply eU.injective
          rw [Equiv.apply_symm_apply]
          apply Subtype.ext
          funext j
          exact (congrArg (fun f : Fin m →₀ ℕ => f j) heq)
        simp [hne]
      · intro hm'; exact (hm' (Finset.mem_univ _)).elim
    · rw [dif_neg h]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hne : toFinsupp (eU v).1 ≠ e := fun heq => h (by
        have hfun : (fun j => e j) = (eU v).1 := by
          funext j; exact (congrArg (fun f : Fin m →₀ ℕ => f j) heq).symm
        rw [hfun]; exact (eU v).2)
      simp [hne]
  have hF0 : F ≠ 0 := by
    intro h0
    apply hx0
    funext v
    have hc := congrArg (MvPolynomial.coeff (toFinsupp (eU v).1)) h0
    rw [MvPolynomial.coeff_zero, hcoeff_F] at hc
    have hmem : (fun j => (toFinsupp (eU v).1) j) ∈ box := (eU v).2
    rw [dif_pos hmem] at hc
    have heqv : eU.symm ⟨fun j => (toFinsupp (eU v).1) j, hmem⟩ = v := by
      apply eU.injective; rw [Equiv.apply_symm_apply]; rfl
    rw [heqv] at hc
    exact hc
  have hFdeg : DegLe r F := by
    intro e he j
    rw [MvPolynomial.mem_support_iff, hcoeff_F] at he
    by_cases h : (fun l => e l) ∈ box
    · exact mem_idxBox.mp h j
    · rw [dif_neg h] at he; exact (he rfl).elim
  have hN_le : N ≤ 2 ^ S := by
    have hcard : N = ∏ j : Fin m, (r j + 1) := by
      simp only [N, box, idxBox, Fintype.card_piFinset, Finset.card_range]
    rw [hcard, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun j _ => ?_
    have h2pow : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 ^ n := by
      intro n hn; induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; norm_num
        · have := ih (by omega); rw [pow_succ]; omega
    exact h2pow (r j) (hr j)
  have hFL1 : polyL1 F ≤ (24 * CQ) ^ S := by
    have hbound1 : 2 * N * B + 1 ≤ (12 * CQ) ^ S := by
      have hCQ1 : 1 ≤ CQ := Nat.le_add_right 1 _
      have h4S : 4 ^ S * CQ ^ S = (4 * CQ) ^ S := (mul_pow 4 CQ S).symm
      have h2NB : 2 * N * B ≤ 2 * (4 * CQ) ^ S := by
        calc 2 * N * B ≤ 2 * 2 ^ S * (2 * CQ) ^ S :=
              Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 hN_le)
          _ = 2 * (2 ^ S * (2 * CQ) ^ S) := by ring
          _ = 2 * (4 * CQ) ^ S := by rw [← mul_pow]; congr 2; ring
      have hpow1 : 1 ≤ (4 * CQ) ^ S := Nat.one_le_pow S (4 * CQ) (by omega)
      have h3le : 3 * (4 * CQ) ^ S ≤ (12 * CQ) ^ S := by
        have h3S : 3 ≤ 3 ^ S := by
          calc 3 = 3 ^ 1 := (pow_one 3).symm
            _ ≤ 3 ^ S := Nat.pow_le_pow_right (by omega) hS_pos
        calc 3 * (4 * CQ) ^ S ≤ 3 ^ S * (4 * CQ) ^ S := Nat.mul_le_mul_right _ h3S
          _ = (3 * (4 * CQ)) ^ S := (mul_pow _ _ _).symm
          _ = (12 * CQ) ^ S := by congr 1; ring
      omega
    calc polyL1 F
        ≤ ∑ v : Fin N, polyL1 (MvPolynomial.monomial (toFinsupp (eU v).1) (x v)) :=
          polyL1_sum_le _ _
      _ ≤ ∑ _v : Fin N, (12 * CQ) ^ S := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hv : x v = 0
          · simp [hv, polyL1_zero]
          · have hsupp : (MvPolynomial.monomial (toFinsupp (eU v).1) (x v)).support =
                {toFinsupp (eU v).1} := by rw [MvPolynomial.support_monomial, if_neg hv]
            rw [polyL1, hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]
            exact (hx_bd v).trans hbound1
      _ = N * (12 * CQ) ^ S := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ 2 ^ S * (12 * CQ) ^ S := Nat.mul_le_mul_right _ hN_le
      _ = (24 * CQ) ^ S := by rw [← mul_pow]; congr 1; ring
  refine ⟨F, hF0, hFdeg, hFL1, ?_⟩
  intro i hi_w
  by_cases hi_box : i ∈ box
  · have hi_bad : i ∈ bad := Finset.mem_filter.mpr ⟨hi_box, hi_w⟩
    -- Compute eval α (mvHasse i F) in terms of the power basis sum (which equals 0 by hAx!)
    have heval : MvPolynomial.eval (fun _ => α) (MvPolynomial.map (Int.castRingHom ℝ) (mvHasse i F)) =
        ∑ v : Fin N, (x v : ℝ) * (∏ j : Fin m, (((eU v).1 j).choose (i j) : ℝ)) *
          α ^ (∑ j : Fin m, ((eU v).1 j - i j)) := by
      dsimp only [F]
      rw [mvHasse_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      let k := (eU v).1
      by_cases hik : ∀ j, i j ≤ k j
      · have hmon : mvHasse i (MvPolynomial.monomial (toFinsupp k) (x v)) =
            MvPolynomial.monomial (toFinsupp (fun j => k j - i j))
              ((∏ j : Fin m, ((k j).choose (i j) : ℤ)) * x v) := by
          ext e
          rw [coeff_mvHasse, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          have hiff : toFinsupp k = e + toFinsupp i ↔ toFinsupp (fun j => k j - i j) = e := by
            constructor
            · intro h; ext j
              have := congrArg (fun f : Fin m →₀ ℕ => f j) h
              simp only [Finsupp.add_apply, toFinsupp_apply] at this ⊢
              have := hik j; omega
            · intro h; ext j
              have := congrArg (fun f : Fin m →₀ ℕ => f j) h
              simp only [Finsupp.add_apply, toFinsupp_apply] at this ⊢
              have := hik j; omega
          by_cases he : toFinsupp (fun j => k j - i j) = e
          · rw [if_pos he, if_pos (hiff.mpr he)]
            congr 1
            refine Finset.prod_congr rfl fun j _ => ?_
            have hj := congrArg (fun f : Fin m →₀ ℕ => f j) he
            simp only [toFinsupp_apply] at hj
            have := hik j
            rw [show e j + i j = k j by omega]
          · rw [if_neg he, if_neg (fun h => he (hiff.mp h)), mul_zero]
        have hprod_eval : (toFinsupp (fun j : Fin m => k j - i j)).prod (fun _ e => α ^ e) =
            α ^ (∑ j : Fin m, (k j - i j)) := by
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero α), Finset.prod_pow_eq_pow_sum]
          rfl
        rw [hmon, MvPolynomial.map_monomial, MvPolynomial.eval_monomial, hprod_eval]
        simp only [eq_intCast, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
        ring
      · have hex : ∃ j, k j < i j := by
          by_contra hall; apply hik; intro j
          by_contra hlt; exact hall ⟨j, Nat.lt_of_not_ge hlt⟩
        obtain ⟨j₀, hj₀⟩ := hex
        have hzero_l : mvHasse i (MvPolynomial.monomial (toFinsupp k) (x v)) = 0 := by
          ext e
          rw [coeff_mvHasse, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero]
          have hne : toFinsupp k ≠ e + toFinsupp i := fun h => by
            have := congrArg (fun f : Fin m →₀ ℕ => f j₀) h
            simp only [Finsupp.add_apply, toFinsupp_apply] at this
            omega
          rw [if_neg hne, mul_zero]
        have hzero_r : ∏ j : Fin m, ((k j).choose (i j) : ℝ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [Nat.choose_eq_zero_of_lt hj₀])
        rw [hzero_l, map_zero, map_zero, hzero_r, mul_zero, zero_mul]
    rw [heval]
    have hstep : ∀ v : Fin N,
        (x v : ℝ) * (∏ j : Fin m, (((eU v).1 j).choose (i j) : ℝ)) *
          α ^ (∑ j : Fin m, ((eU v).1 j - i j)) =
        ∑ s : Fin d, (x v : ℝ) * (∏ j : Fin m, (((eU v).1 j).choose (i j) : ℝ)) *
          ((c (∑ j : Fin m, ((eU v).1 j - i j)) s : ℝ) * α ^ s.1) := fun v => by
      rw [hc_val (∑ j : Fin m, ((eU v).1 j - i j)), Finset.mul_sum]
    rw [Finset.sum_congr rfl fun v _ => hstep v]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hcoeff0 : ∑ v : Fin N, A (eE.symm (⟨i, hi_bad⟩, s)) v * x v = 0 := by
      have := congrFun hAx (eE.symm (⟨i, hi_bad⟩, s))
      simpa [Matrix.mulVec, dotProduct] using this
    have hreal0 : (∑ v : Fin N, ((A (eE.symm (⟨i, hi_bad⟩, s)) v * x v : ℤ) : ℝ)) = 0 := by
      exact_mod_cast hcoeff0
    have hmatch : ∑ v : Fin N, (x v : ℝ) * (∏ j : Fin m, (((eU v).1 j).choose (i j) : ℝ)) *
        ((c (∑ j : Fin m, ((eU v).1 j - i j)) s : ℝ) * α ^ s.1) =
        (∑ v : Fin N, ((A (eE.symm (⟨i, hi_bad⟩, s)) v * x v : ℤ) : ℝ)) * α ^ s.1 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [A, Matrix.of_apply, Equiv.apply_symm_apply, Int.cast_mul, Int.cast_prod,
        Int.cast_natCast]
      ring
    rw [hmatch, hreal0, zero_mul]
  · have hgt : ∃ j : Fin m, r j < i j := by
      by_contra hall
      apply hi_box
      exact mem_idxBox.mpr fun j => by
        by_contra hlt; exact hall ⟨j, Nat.lt_of_not_ge hlt⟩
    rw [mvHasse_eq_zero_of_deg_lt i hFdeg hgt, map_zero, map_zero]

/- ============================================================================
   SECTION 6: Reduction to Algebraic Integers & Proof of Roth's Theorem
   ============================================================================ -/

private lemma exists_monic_int_poly_of_isAlgebraic {α : ℝ} (hirr : Irrational α)
    (halg : IsAlgebraic ℚ α) :
    ∃ (a : ℕ) (_ : 1 ≤ a) (d : ℕ) (_ : 2 ≤ d) (Q : Polynomial ℤ),
      Q.Monic ∧ Q.natDegree = d ∧ Polynomial.aeval ((a : ℝ) * α) Q = 0 := by
  classical
  obtain ⟨P₀, hP₀_ne, hP₀_root⟩ := halg
  -- Clear denominators of P₀ ∈ ℚ[X]
  let D : ℕ := ∏ k ∈ P₀.support, (P₀.coeff k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ => Rat.den_pos _
  let P₁ : Polynomial ℤ :=
    ∑ k ∈ P₀.support, Polynomial.monomial k ((P₀.coeff k).num * (D / (P₀.coeff k).den : ℕ))
  have hP₁_map : P₁.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * P₀ := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [P₁, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hk : k ∈ P₀.support
    · rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, eq_intCast, Int.cast_mul, Int.cast_natCast]
        have hdvd : (P₀.coeff k).den ∣ D := Finset.dvd_prod_of_mem _ hk
        have hmul : ((D / (P₀.coeff k).den : ℕ) : ℚ) * ((P₀.coeff k).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hrat := Rat.mul_den_eq_num (P₀.coeff k)
        calc ((P₀.coeff k).num : ℚ) * ((D / (P₀.coeff k).den : ℕ) : ℚ)
            = (P₀.coeff k * ((P₀.coeff k).den : ℚ)) * ((D / (P₀.coeff k).den : ℕ) : ℚ) := by rw [← hrat]
          _ = P₀.coeff k * (((D / (P₀.coeff k).den : ℕ) : ℚ) * ((P₀.coeff k).den : ℚ)) := by ring
          _ = (D : ℚ) * P₀.coeff k := by rw [hmul, mul_comm]
      · intro j _ hjk; simp [hjk]
      · intro h; exact (h hk).elim
    · rw [Polynomial.notMem_support_iff.mp hk, mul_zero]
      have : (∑ x ∈ P₀.support, if x = k then (P₀.coeff x).num * ↑(D / (P₀.coeff x).den) else (0 : ℤ)) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [show x ≠ k from fun h => hk (h ▸ hx)]
      rw [this, map_zero]
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hP₁_map
    have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hCne : Polynomial.C (D : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr hDne
    exact hP₀_ne ((mul_eq_zero.mp hP₁_map.symm).resolve_left hCne)
  -- Flip sign so leadingCoeff > 0
  let P : Polynomial ℤ := if 0 < P₁.leadingCoeff then P₁ else -P₁
  have hP_ne : P ≠ 0 := by
    dsimp only [P]; split_ifs
    · exact hP₁_ne
    · exact neg_ne_zero.mpr hP₁_ne
  have hP_lc_pos : 0 < P.leadingCoeff := by
    dsimp only [P]
    split_ifs with hpos
    · exact hpos
    · rw [Polynomial.leadingCoeff_neg]
      have hne := Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne
      omega
  have hP_root : Polynomial.aeval α P = 0 := by
    have hP₁_root : Polynomial.aeval α P₁ = 0 := by
      have h1 : Polynomial.aeval α P₁ = Polynomial.aeval α (P₁.map (Int.castRingHom ℚ)) := by
        change Polynomial.aeval α P₁ = Polynomial.aeval α (P₁.map (algebraMap ℤ ℚ))
        rw [Polynomial.aeval_map_algebraMap]
      rw [h1, hP₁_map, map_mul, hP₀_root, mul_zero]
    dsimp only [P]
    split_ifs
    · exact hP₁_root
    · rw [map_neg, hP₁_root, neg_zero]
  let d := P.natDegree
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hcases : d = 0 ∨ d = 1 := by omega
    rcases hcases with hd0 | hd1
    · have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
      rw [hC, Polynomial.aeval_C] at hP_root
      have hc0 : P.coeff 0 = 0 := Int.cast_injective (α := ℝ) (by simpa using hP_root)
      exact hP_ne (by rw [hC, hc0, map_zero])
    · have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : P.natDegree ≤ 1)
      rw [hlin, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X] at hP_root
      have hlc_ne : (P.coeff 1 : ℝ) ≠ 0 := by
        have h1 : P.coeff 1 = P.leadingCoeff := by rw [← hd1]; rfl
        rw [h1]; exact_mod_cast hP_lc_pos.ne'
      have hrat : (((-(P.coeff 0 : ℚ)) / (P.coeff 1 : ℚ) : ℚ) : ℝ) = α := by
        simp only [eq_intCast] at hP_root
        have h1 : (P.coeff 1 : ℝ) * α = -(P.coeff 0 : ℝ) := by linarith
        push_cast
        rw [div_eq_iff hlc_ne]
        linarith
      exact hirr ⟨(-(P.coeff 0 : ℚ)) / (P.coeff 1 : ℚ), hrat⟩
  let a : ℕ := P.leadingCoeff.toNat
  have ha_eq : (a : ℤ) = P.leadingCoeff := Int.toNat_of_nonneg hP_lc_pos.le
  have ha1 : 1 ≤ a := by omega
  let Q : Polynomial ℤ :=
    Polynomial.X ^ d + ∑ k : Fin d, Polynomial.monomial k.1 (P.coeff k.1 * (a : ℤ) ^ (d - 1 - k.1))
  have hQ_coeff : ∀ k : ℕ, Q.coeff k =
      if k = d then 1 else if k < d then P.coeff k * (a : ℤ) ^ (d - 1 - k) else 0 := by
    intro k
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial]
    by_cases hkd : k = d
    · subst hkd
      rw [if_pos rfl, if_pos rfl]
      have h0 : ∑ j : Fin d, (if j.1 = d then P.coeff j.1 * (a : ℤ) ^ (d - 1 - j.1) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [show j.1 ≠ d by omega]
      rw [h0, add_zero]
    · rw [if_neg hkd, if_neg hkd, zero_add]
      by_cases hlt : k < d
      · rw [if_pos hlt, Finset.sum_eq_single ⟨k, hlt⟩]
        · simp
        · intro j _ hj; simp [show j.1 ≠ k from fun h => hj (Fin.ext h)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [if_neg hlt]
        exact Finset.sum_eq_zero fun j _ => by simp [show j.1 ≠ k by omega]
  have hQdeg : Q.natDegree = d := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hQ_coeff, if_neg (by omega), if_neg (by omega)]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hQ_coeff, if_pos rfl]; exact one_ne_zero
  have hQmonic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQdeg, hQ_coeff, if_pos rfl]
  have hQroot : Polynomial.aeval ((a : ℝ) * α) Q = 0 := by
    have h1 : Polynomial.aeval ((a : ℝ) * α) Q = (a : ℝ) ^ (d - 1) * Polynomial.aeval α P := by
      have hPsum : Polynomial.aeval α P =
          (a : ℝ) * α ^ d + ∑ k : Fin d, (P.coeff k.1 : ℝ) * α ^ k.1 := by
        rw [Polynomial.aeval_eq_sum_range' (n := d + 1) (by omega), Finset.sum_range_succ,
          ← Fin.sum_univ_eq_sum_range (fun k => P.coeff k • α ^ k) d, add_comm]
        simp only [Algebra.smul_def, eq_intCast]
        congr 1
        have hlc : P.coeff d = (a : ℤ) := ha_eq.symm
        rw [hlc, Int.cast_natCast]
      rw [hPsum, mul_add, Finset.mul_sum]
      simp only [Q, map_add, map_pow, Polynomial.aeval_X, map_sum, Polynomial.aeval_monomial,
        eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      congr 1
      · rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow]
        have hexp : d - 1 - k.1 + k.1 = d - 1 := Nat.sub_add_cancel (by omega)
        calc (P.coeff k.1 : ℝ) * (a : ℝ) ^ (d - 1 - k.1) * ((a : ℝ) ^ k.1 * α ^ k.1)
            = (a : ℝ) ^ (d - 1 - k.1 + k.1) * ((P.coeff k.1 : ℝ) * α ^ k.1) := by rw [pow_add]; ring
          _ = (a : ℝ) ^ (d - 1) * ((P.coeff k.1 : ℝ) * α ^ k.1) := by rw [hexp]
    rw [h1, hP_root, mul_zero]
  exact ⟨a, ha1, d, hd2, Q, hQmonic, hQdeg, hQroot⟩

-- If infinitely many q have an approximation |α - p/q| < q^{-(2+ε)} for irrational α,
-- then for any bound B there exists a coprime pair (p, q) with q ≥ B and |α - p/q| < q^{-(2+ε)}.
private lemma exists_coprime_approx_ge {α ε : ℝ} (hirr : Irrational α) (hε : 0 < ε)
    (hinf : ¬ (∀ᶠ q : ℕ in atTop, ∀ p : ℤ, 1 / (q : ℝ) ^ (2 + ε) ≤ |α - (p : ℝ) / (q : ℝ)|))
    (B : ℕ) :
    ∃ (p : ℤ) (q : ℕ), B ≤ q ∧ 2 ≤ q ∧ Nat.Coprime p.natAbs q ∧
      |α - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ (2 + ε) := by
  classical
  -- Minimum distance from α to all rationals p'/q' with 1 ≤ q' ≤ max B 2 and |p'/q' - α| ≤ 1
  let B' := max B 2
  let M : ℕ := Nat.ceil (|α| + 2) * B' + 1
  let finSet : Finset (ℤ × ℕ) :=
    (Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ (Finset.Icc 1 B')
  have hdist_pos : ∀ pq ∈ finSet, 0 < |α - (pq.1 : ℝ) / (pq.2 : ℝ)| := by
    intro pq _
    apply abs_pos.mpr
    intro h0
    have heq : (((pq.1 : ℚ) / (pq.2 : ℚ) : ℚ) : ℝ) = α := by
      push_cast; linarith
    exact hirr ⟨(pq.1 : ℚ) / (pq.2 : ℚ), heq⟩
  let μ : ℝ := if hne : finSet.Nonempty then
      finSet.inf' hne (fun pq => |α - (pq.1 : ℝ) / (pq.2 : ℝ)|)
    else 1
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]; exact hdist_pos
    · exact zero_lt_one
  let Q₀ : ℕ := max B' (Nat.ceil (1 / μ) + 2)
  have hex : ∃ q : ℕ, Q₀ ≤ q ∧ ∃ p : ℤ, |α - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ (2 + ε) := by
    by_contra hall
    apply hinf
    rw [Filter.eventually_atTop]
    refine ⟨Q₀, fun q hq p => ?_⟩
    by_contra hlt
    exact hall ⟨q, hq, p, lt_of_not_ge hlt⟩
  obtain ⟨q, hqQ₀, p, hpq⟩ := hex
  have hq_pos : 0 < q := by omega
  let g := Nat.gcd p.natAbs q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hq_pos
  let p' : ℤ := p / (g : ℤ)
  let q' : ℕ := q / g
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.gcd_dvd_right _ _)) hg_pos
  have hq'_le : q' ≤ q := Nat.div_le_self q g
  have hcop : Nat.Coprime p'.natAbs q' := by
    have hp_abs : p'.natAbs = p.natAbs / g := by
      have hdvd : (g : ℤ) ∣ p := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hmul : (g : ℤ) * p' = p := Int.mul_ediv_cancel' hdvd
      have h1 : g * p'.natAbs = p.natAbs := by
        have := congrArg Int.natAbs hmul
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
      exact Nat.eq_div_of_mul_eq_right hg_pos.ne' h1
    rw [hp_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hfrac_eq : (p' : ℝ) / (q' : ℝ) = (p : ℝ) / (q : ℝ) := by
    have hdvd_p : (g : ℤ) ∣ p := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hdvd_q : g ∣ q := Nat.gcd_dvd_right _ _
    have hp_mul : (g : ℝ) * (p' : ℝ) = (p : ℝ) := by
      exact_mod_cast Int.mul_ediv_cancel' hdvd_p
    have hq_mul : (g : ℝ) * (q' : ℝ) = (q : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd_q
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hq'R : (q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq'_pos.ne'
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    rw [← hp_mul, ← hq_mul, mul_div_mul_left _ _ hgR]
  have happrox' : |α - (p' : ℝ) / (q' : ℝ)| < 1 / (q' : ℝ) ^ (2 + ε) := by
    rw [hfrac_eq]
    have hpow_le : (q' : ℝ) ^ (2 + ε) ≤ (q : ℝ) ^ (2 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hq'_le) (by linarith)
    have hpow_pos : (0 : ℝ) < (q' : ℝ) ^ (2 + ε) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq'_pos) _
    exact lt_of_lt_of_le hpq (one_div_le_one_div_of_le hpow_pos hpow_le)
  -- Show B' < q', hence B ≤ q' and 2 ≤ q'
  have hq'_gt : B' < q' := by
    by_contra hle
    have hq'leB : q' ≤ B' := Nat.le_of_not_gt hle
    have hlt1 : |α - (p' : ℝ) / (q' : ℝ)| < 1 := by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
      have hpow1 : (1 : ℝ) ≤ (q : ℝ) ^ (2 + ε) := Real.one_le_rpow (by linarith) (by linarith)
      rw [hfrac_eq]
      exact lt_of_lt_of_le hpq (div_le_one_of_le₀ hpow1 (by positivity))
    have hp'_bd : |(p' : ℝ)| ≤ (M : ℝ) := by
      have h1 : |(p' : ℝ) / (q' : ℝ)| ≤ |α| + 1 := by
        have := abs_sub_abs_le_abs_sub ((p' : ℝ) / (q' : ℝ)) α
        rw [abs_sub_comm] at this
        linarith
      have hq'R : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'_pos
      rw [abs_div, abs_of_pos hq'R, div_le_iff₀ hq'R] at h1
      have h2 : (q' : ℝ) ≤ (B' : ℝ) := by exact_mod_cast hq'leB
      have h3 : |α| + 1 ≤ (Nat.ceil (|α| + 2) : ℝ) := by
        have := Nat.le_ceil (|α| + 2); linarith
      have h4 : (|α| + 1) * (q' : ℝ) ≤ (Nat.ceil (|α| + 2) : ℝ) * (B' : ℝ) :=
        mul_le_mul h3 h2 hq'R.le (by positivity)
      have hM_eq : (M : ℝ) = (Nat.ceil (|α| + 2) : ℝ) * (B' : ℝ) + 1 := by
        simp [M]
      linarith
    have hmem : (p', q') ∈ finSet := by
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ⟨hq'_pos, hq'leB⟩⟩
      have habs := abs_le.mp hp'_bd
      constructor
      · exact_mod_cast habs.1
      · exact_mod_cast habs.2
    have hge_μ : μ ≤ |α - (p' : ℝ) / (q' : ℝ)| := by
      have hne : finSet.Nonempty := ⟨(p', q'), hmem⟩
      dsimp only [μ]
      rw [dif_pos hne]
      exact Finset.inf'_le _ hmem
    have hlt_μ : |α - (p' : ℝ) / (q' : ℝ)| < μ := by
      rw [hfrac_eq]
      have hq_ge : 1 / μ < (q : ℝ) := by
        have h1 : (Nat.ceil (1 / μ) : ℝ) + 2 ≤ (q : ℝ) := by
          have : Nat.ceil (1 / μ) + 2 ≤ q := by omega
          exact_mod_cast this
        have h2 := Nat.le_ceil (1 / μ)
        linarith
      have hq_le_pow : (q : ℝ) ≤ (q : ℝ) ^ (2 + ε) := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
        calc (q : ℝ) = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (q : ℝ) ^ (2 + ε) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      have h1 : 1 / (q : ℝ) ^ (2 + ε) ≤ 1 / (q : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr hq_pos) hq_le_pow
      have h2 : 1 / (q : ℝ) < μ := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hq_pos)]
        have := (div_lt_iff₀ hμ_pos).mp hq_ge
        linarith
      exact lt_of_lt_of_le hpq (h1.trans h2.le)
    linarith
  exact ⟨p', q', by omega, by omega, hcop, happrox'⟩

-- Roth's Theorem for an algebraic integer α (root of monic Q ∈ ℤ[X] of degree d ≥ 2)
private lemma roth_algebraic_integer {α : ℝ} (hirr : Irrational α)
    {d : ℕ} (hd : 2 ≤ d) (Q : Polynomial ℤ) (hQmonic : Q.Monic) (hQdeg : Q.natDegree = d)
    (hQα : Polynomial.aeval α Q = 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, 1 / (q : ℝ) ^ (2 + ε) ≤ |α - (p : ℝ) / (q : ℝ)| := by
  by_contra hinf
  let CQ : ℕ := 1 + ∑ j : Fin d, (Q.coeff j.1).natAbs
  have hCQ1 : 1 ≤ CQ := Nat.le_add_right 1 _
  let B₁ : ℕ := 24 * CQ
  -- Parameters τ, δ₀, m, σ
  let τ : ℝ := ε / 16
  let δ₀ : ℝ := ε / 16
  have hτ : 0 < τ := by positivity
  have hδ₀ : 0 < δ₀ := by positivity
  let m' : ℕ := Nat.ceil ((d : ℝ) / (2 * τ ^ 2)) + 1
  let m : ℕ := m' + 1
  have hm1 : 1 ≤ m := by omega
  have hm_large : (d : ℝ) ≤ 2 * (m : ℝ) * τ ^ 2 := by
    have h1 : (d : ℝ) / (2 * τ ^ 2) ≤ (m' : ℝ) := by
      have := Nat.le_ceil ((d : ℝ) / (2 * τ ^ 2))
      have : (Nat.ceil ((d : ℝ) / (2 * τ ^ 2)) : ℝ) ≤ (m' : ℝ) := by
        dsimp only [m']; push_cast; linarith
      linarith
    have h2 : (d : ℝ) ≤ 2 * (m' : ℝ) * τ ^ 2 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * τ ^ 2)).mp h1
      linarith
    have h3 : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.le_succ m')
    nlinarith [sq_nonneg τ]
  -- Pick σ ∈ (0, 1/2] with rothBound m' σ < τ
  obtain ⟨σ, hσ_pos, hσ_le, hB_lt_τ⟩ := exists_rothBound_lt m' hτ
  -- Choose huge lower bound Q₁ for q₀ so both Roth height condition and Taylor contradiction hold!
  let M_base : ℝ := max 2 (max (((16 * B₁ : ℕ) : ℝ) ^ (m * 2 ^ m')) (8 * (1 + |α|) * (B₁ : ℝ)))
  have hM_base_pos : 0 < M_base := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let expMin : ℝ := min σ (ε / 16)
  have hexpMin_pos : 0 < expMin := lt_min hσ_pos (by positivity)
  let Q₁ : ℕ := Nat.ceil (Real.exp (Real.log M_base / expMin)) + 2
  -- Build a rapidly growing sequence of m = m' + 1 coprime approximations (p j, q j)
  have hseq : ∃ (p : Fin m → ℤ) (q : Fin m → ℕ),
      Q₁ ≤ q 0 ∧
      (∀ j, 2 ≤ q j) ∧
      (∀ j, Nat.Coprime (p j).natAbs (q j)) ∧
      (∀ j, |α - (p j : ℝ) / (q j : ℝ)| < 1 / (q j : ℝ) ^ (2 + ε)) ∧
      (∀ j : Fin m', (2 / σ) * Real.log (q j.castSucc : ℝ) ≤ Real.log (q j.succ : ℝ)) := by
    -- Build recursively for k = 1..m
    have hrec : ∀ k : ℕ, ∃ (p : Fin (k + 1) → ℤ) (q : Fin (k + 1) → ℕ),
        Q₁ ≤ q 0 ∧
        (∀ j, 2 ≤ q j) ∧
        (∀ j, Nat.Coprime (p j).natAbs (q j)) ∧
        (∀ j, |α - (p j : ℝ) / (q j : ℝ)| < 1 / (q j : ℝ) ^ (2 + ε)) ∧
        (∀ j : Fin k, (2 / σ) * Real.log (q j.castSucc : ℝ) ≤ Real.log (q j.succ : ℝ)) := by
      intro k
      induction k with
      | zero =>
        obtain ⟨p0, q0, hq0Q, hq02, hcop0, happ0⟩ := exists_coprime_approx_ge hirr hε hinf Q₁
        exact ⟨fun _ => p0, fun _ => q0, hq0Q, fun _ => hq02, fun _ => hcop0, fun _ => happ0,
          fun j => j.elim0⟩
      | succ k ih =>
        obtain ⟨p', q', hq0, hq2', hcop', happ', hgrow'⟩ := ih
        let nextB : ℕ := Nat.ceil (Real.exp ((2 / σ) * Real.log (q' (Fin.last k) : ℝ))) + 2
        obtain ⟨pn, qn, hqnB, hqn2, hcopn, happn⟩ := exists_coprime_approx_ge hirr hε hinf nextB
        refine ⟨Fin.snoc p' pn, Fin.snoc q' qn, ?_, ?_, ?_, ?_, ?_⟩
        · have h0eq : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
          rw [h0eq, Fin.snoc_castSucc]; exact hq0
        · intro j; refine Fin.lastCases (by simpa using hqn2) (fun j' => by simpa using hq2' j') j
        · intro j; refine Fin.lastCases (by simpa using hcopn) (fun j' => by simpa using hcop' j') j
        · intro j; refine Fin.lastCases (by simpa using happn) (fun j' => by simpa using happ' j') j
        · intro j
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · have hsc : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
            rw [hsc, Fin.snoc_castSucc, Fin.snoc_last]
            have hqn_ge : Real.exp ((2 / σ) * Real.log (q' (Fin.last k) : ℝ)) ≤ (qn : ℝ) := by
              have h1 : (Nat.ceil (Real.exp ((2 / σ) * Real.log (q' (Fin.last k) : ℝ))) : ℝ) ≤ (qn : ℝ) := by
                have : Nat.ceil (Real.exp ((2 / σ) * Real.log (q' (Fin.last k) : ℝ))) ≤ qn := by omega
                exact_mod_cast this
              exact (Nat.le_ceil _).trans h1
            have hlog := Real.log_le_log (Real.exp_pos _) hqn_ge
            rwa [Real.log_exp] at hlog
          · have hsc : j'.castSucc.succ = j'.succ.castSucc := by ext; simp
            rw [hsc, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hgrow' j'
    exact hrec m'
  obtain ⟨p, q, hq0_Q1, hq2, hcop, happ, hgrow⟩ := hseq
  have hq0_posR : (0 : ℝ) < (q 0 : ℝ) := Nat.cast_pos.mpr (by have := hq2 0; omega)
  have hlog_pos : ∀ j : Fin m, 0 < Real.log (q j : ℝ) := fun j =>
    Real.log_pos (by exact_mod_cast (by have := hq2 j; omega : 1 < q j))
  have hlog_mono : ∀ j₁ j₂ : Fin m, j₁ ≤ j₂ → Real.log (q j₁ : ℝ) ≤ Real.log (q j₂ : ℝ) := by
    intro j₁ j₂ hle
    have hstep : ∀ k : ℕ, ∀ hk : k + 1 < m,
        Real.log (q ⟨k, by omega⟩ : ℝ) ≤ Real.log (q ⟨k + 1, hk⟩ : ℝ) := by
      intro k hk
      have hg := hgrow ⟨k, by omega⟩
      have h2σ : (1 : ℝ) ≤ 2 / σ := by
        rw [le_div_iff₀ hσ_pos]; linarith
      have hlp := (hlog_pos ⟨k, by omega⟩).le
      calc Real.log (q ⟨k, by omega⟩ : ℝ) = 1 * Real.log (q ⟨k, by omega⟩ : ℝ) := (one_mul _).symm
        _ ≤ (2 / σ) * Real.log (q ⟨k, by omega⟩ : ℝ) := mul_le_mul_of_nonneg_right h2σ hlp
        _ ≤ Real.log (q ⟨k + 1, hk⟩ : ℝ) := hg
    have hind : ∀ s : ℕ, ∀ hs : j₁.1 + s < m,
        Real.log (q j₁ : ℝ) ≤ Real.log (q ⟨j₁.1 + s, hs⟩ : ℝ) := by
      intro s
      induction s with
      | zero => intro _; exact le_rfl
      | succ s ih => intro hs; exact (ih (by omega)).trans (hstep (j₁.1 + s) hs)
    have heq : j₂ = ⟨j₁.1 + (j₂.1 - j₁.1), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]; exact hind (j₂.1 - j₁.1) (by omega)
  -- Choose huge r₀ and define r j = ceil(r₀ * log q₀ / log q j)
  let r₀ : ℕ :=
    Nat.ceil (Real.log (q (Fin.last m') : ℝ) / (δ₀ * Real.log (q 0 : ℝ))) +
    Nat.ceil ((2 / σ) * (Real.log (q (Fin.last m') : ℝ) / Real.log (q 0 : ℝ))) + 2
  let r : Fin m → ℕ := fun j =>
    Nat.ceil ((r₀ : ℝ) * Real.log (q 0 : ℝ) / Real.log (q j : ℝ))
  have hr_eq0 : r 0 = r₀ := by
    dsimp only [r]
    rw [mul_div_cancel_right₀ _ (hlog_pos 0).ne', Nat.ceil_natCast]
  have hr_ge_2σ : ∀ j : Fin m, 2 / σ ≤ (r j : ℝ) := by
    intro j
    have hlog_le : Real.log (q j : ℝ) ≤ Real.log (q (Fin.last m') : ℝ) :=
      hlog_mono j (Fin.last m') (Fin.le_last j)
    have h1 : (2 / σ) * (Real.log (q (Fin.last m') : ℝ) / Real.log (q 0 : ℝ)) ≤ (r₀ : ℝ) := by
      have hceil := Nat.le_ceil ((2 / σ) * (Real.log (q (Fin.last m') : ℝ) / Real.log (q 0 : ℝ)))
      have hcast : (Nat.ceil ((2 / σ) * (Real.log (q (Fin.last m') : ℝ) / Real.log (q 0 : ℝ))) : ℝ) ≤ (r₀ : ℝ) := by
        dsimp only [r₀]; push_cast; linarith
      linarith
    have h2 : 2 / σ ≤ (r₀ : ℝ) * Real.log (q 0 : ℝ) / Real.log (q (Fin.last m') : ℝ) := by
      rw [le_div_iff₀ (hlog_pos (Fin.last m'))]
      have h3 := mul_le_mul_of_nonneg_right h1 (hlog_pos 0).le
      have h4 : (2 / σ) * (Real.log (q (Fin.last m') : ℝ) / Real.log (q 0 : ℝ)) * Real.log (q 0 : ℝ) =
          (2 / σ) * Real.log (q (Fin.last m') : ℝ) := by
        field_simp [(hlog_pos 0).ne']
      linarith
    have h3 : (r₀ : ℝ) * Real.log (q 0 : ℝ) / Real.log (q (Fin.last m') : ℝ) ≤
        (r₀ : ℝ) * Real.log (q 0 : ℝ) / Real.log (q j : ℝ) :=
      div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hlog_pos 0).le) (hlog_pos j) hlog_le
    exact (h2.trans h3).trans (Nat.le_ceil _)
  have hr_pos : ∀ j : Fin m, 1 ≤ r j := fun j => by
    have h1 := hr_ge_2σ j
    have h2 : (1 : ℝ) ≤ 2 / σ := by rw [le_div_iff₀ hσ_pos]; linarith
    have h3 : (1 : ℝ) ≤ (r j : ℝ) := h2.trans h1
    exact_mod_cast h3
  have hr_ratio : ∀ j : Fin m', (r j.succ : ℝ) ≤ σ * (r j.castSucc : ℝ) := by
    intro j
    have hlt1 : (r j.succ : ℝ) < (r₀ : ℝ) * Real.log (q 0 : ℝ) / Real.log (q j.succ : ℝ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hlog_pos 0).le) (hlog_pos _).le)
    have hdiv_le : (r₀ : ℝ) * Real.log (q 0 : ℝ) / Real.log (q j.succ : ℝ) ≤
        (σ / 2) * ((r₀ : ℝ) * Real.log (q 0 : ℝ) / Real.log (q j.castSucc : ℝ)) := by
      have hg := hgrow j
      have h1 : (r₀ : ℝ) * Real.log (q 0 : ℝ) / Real.log (q j.succ : ℝ) ≤
          (r₀ : ℝ) * Real.log (q 0 : ℝ) / ((2 / σ) * Real.log (q j.castSucc : ℝ)) :=
        div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hlog_pos 0).le)
          (mul_pos (div_pos two_pos hσ_pos) (hlog_pos j.castSucc)) hg
      have h2 : (r₀ : ℝ) * Real.log (q 0 : ℝ) / ((2 / σ) * Real.log (q j.castSucc : ℝ)) =
          (σ / 2) * ((r₀ : ℝ) * Real.log (q 0 : ℝ) / Real.log (q j.castSucc : ℝ)) := by
        field_simp [hσ_pos.ne', (hlog_pos j.castSucc).ne']
      linarith
    have hle_rj : (r₀ : ℝ) * Real.log (q 0 : ℝ) / Real.log (q j.castSucc : ℝ) ≤ (r j.castSucc : ℝ) :=
      Nat.le_ceil _
    have h1_le : 1 ≤ (σ / 2) * (r j.castSucc : ℝ) := by
      have h2 := hr_ge_2σ j.castSucc
      have h3 := mul_le_mul_of_nonneg_left h2 (half_pos hσ_pos).le
      have h4 : (σ / 2) * (2 / σ) = 1 := by field_simp [hσ_pos.ne']
      linarith
    have hmul : (σ / 2) * ((r₀ : ℝ) * Real.log (q 0 : ℝ) / Real.log (q j.castSucc : ℝ)) ≤
        (σ / 2) * (r j.castSucc : ℝ) :=
      mul_le_mul_of_nonneg_left hle_rj (half_pos hσ_pos).le
    linarith
  have hr_le_r0 : ∀ j : Fin m, r j ≤ r₀ := by
    intro j
    have hlog0 : Real.log (q 0 : ℝ) ≤ Real.log (q j : ℝ) := hlog_mono 0 j (Fin.zero_le j)
    have hdiv : (r₀ : ℝ) * Real.log (q 0 : ℝ) / Real.log (q j : ℝ) ≤ (r₀ : ℝ) := by
      rw [div_le_iff₀ (hlog_pos j)]
      exact mul_le_mul_of_nonneg_left hlog0 (Nat.cast_nonneg _)
    exact Nat.ceil_le.mpr hdiv
  have hsum_r_le : ∑ j : Fin m, r j ≤ m * r₀ := by
    calc ∑ j : Fin m, r j ≤ ∑ _j : Fin m, r₀ := Finset.sum_le_sum fun j _ => hr_le_r0 j
      _ = m * r₀ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Key log comparison: r₀ log q₀ ≤ r j log q j ≤ (1 + δ₀) r₀ log q₀
  have hq_lb : ∀ j : Fin m, (q 0 : ℝ) ^ r₀ ≤ (q j : ℝ) ^ (r j) := by
    intro j
    have h1 : (r₀ : ℝ) * Real.log (q 0 : ℝ) ≤ (r j : ℝ) * Real.log (q j : ℝ) :=
      (div_le_iff₀ (hlog_pos j)).mp (Nat.le_ceil _)
    have hexp := Real.exp_le_exp.mpr h1
    rw [mul_comm (r₀ : ℝ), mul_comm (r j : ℝ),
      ← Real.rpow_def_of_pos (Nat.cast_pos.mpr (by have := hq2 0; omega : 0 < q 0)),
      ← Real.rpow_def_of_pos (Nat.cast_pos.mpr (by have := hq2 j; omega : 0 < q j)),
      Real.rpow_natCast, Real.rpow_natCast] at hexp
    exact hexp
  have hq_ub : ∀ j : Fin m, (q j : ℝ) ^ (r j) ≤ (q 0 : ℝ) ^ ((1 + δ₀) * (r₀ : ℝ)) := by
    intro j
    have hlt1 : (r j : ℝ) < (r₀ : ℝ) * Real.log (q 0 : ℝ) / Real.log (q j : ℝ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hlog_pos 0).le) (hlog_pos j).le)
    have hmul : (r j : ℝ) * Real.log (q j : ℝ) < (r₀ : ℝ) * Real.log (q 0 : ℝ) + Real.log (q j : ℝ) := by
      have h := mul_lt_mul_of_pos_right hlt1 (hlog_pos j)
      rw [add_mul, one_mul, div_mul_cancel₀ _ (hlog_pos j).ne'] at h
      exact h
    have hlog_last : Real.log (q j : ℝ) ≤ δ₀ * (r₀ : ℝ) * Real.log (q 0 : ℝ) := by
      have h1 : Real.log (q (Fin.last m') : ℝ) / (δ₀ * Real.log (q 0 : ℝ)) ≤ (r₀ : ℝ) := by
        have hc := Nat.le_ceil (Real.log (q (Fin.last m') : ℝ) / (δ₀ * Real.log (q 0 : ℝ)))
        have hcast : (Nat.ceil (Real.log (q (Fin.last m') : ℝ) / (δ₀ * Real.log (q 0 : ℝ))) : ℝ) ≤ (r₀ : ℝ) := by
          dsimp only [r₀]; push_cast; linarith
        linarith
      have h2 := (div_le_iff₀ (mul_pos hδ₀ (hlog_pos 0))).mp h1
      have h3 : Real.log (q j : ℝ) ≤ Real.log (q (Fin.last m') : ℝ) :=
        hlog_mono j (Fin.last m') (Fin.le_last j)
      linarith
    have hlog_ub : (r j : ℝ) * Real.log (q j : ℝ) ≤ ((1 + δ₀) * (r₀ : ℝ)) * Real.log (q 0 : ℝ) := by
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_ub
    rw [mul_comm (r j : ℝ), mul_comm ((1 + δ₀) * (r₀ : ℝ)),
      ← Real.rpow_def_of_pos (Nat.cast_pos.mpr (by have := hq2 j; omega : 0 < q j)),
      ← Real.rpow_def_of_pos (Nat.cast_pos.mpr (by have := hq2 0; omega : 0 < q 0)),
      Real.rpow_natCast] at hexp
    exact hexp
  -- Construct auxiliary polynomial F via Siegel's Lemma!
  obtain ⟨F, hF0, hFdeg, hFL1, hFvan⟩ :=
    exists_aux_poly (by omega : 1 ≤ d) hm1 Q hQmonic hQdeg α hQα r hr_pos hτ hm_large
  -- Verify height condition for Roth's Lemma
  have hq0_Mbase : M_base < (q 0 : ℝ) ^ expMin := by
    have h1 : Real.exp (Real.log M_base / expMin) < (q 0 : ℝ) := by
      have hc := Nat.le_ceil (Real.exp (Real.log M_base / expMin))
      have hq' : (Nat.ceil (Real.exp (Real.log M_base / expMin)) : ℝ) + 2 ≤ (q 0 : ℝ) := by
        have : Nat.ceil (Real.exp (Real.log M_base / expMin)) + 2 ≤ q 0 := by omega
        exact_mod_cast this
      linarith
    have h2 := Real.rpow_lt_rpow (Real.exp_pos _).le h1 hexpMin_pos
    rw [← Real.exp_mul, div_mul_cancel₀ _ hexpMin_pos.ne', Real.exp_log hM_base_pos] at h2
    exact h2
  have hroth_size : ∀ j : Fin m,
      (((16 : ℕ) ^ (∑ i : Fin m, r i) * polyL1 F : ℕ) : ℝ) ^ (2 ^ m') ≤
        (q j : ℝ) ^ (σ * (r j : ℝ)) := by
    intro j
    have h1 : 16 ^ (∑ i : Fin m, r i) * polyL1 F ≤ (16 * B₁) ^ (m * r₀) := by
      calc 16 ^ (∑ i : Fin m, r i) * polyL1 F
          ≤ 16 ^ (∑ i : Fin m, r i) * B₁ ^ (∑ i : Fin m, r i) := Nat.mul_le_mul_left _ hFL1
        _ = (16 * B₁) ^ (∑ i : Fin m, r i) := (mul_pow _ _ _).symm
        _ ≤ (16 * B₁) ^ (m * r₀) := Nat.pow_le_pow_right (by dsimp [B₁]; omega) hsum_r_le
    have h2 : (((16 : ℕ) ^ (∑ i : Fin m, r i) * polyL1 F : ℕ) : ℝ) ^ (2 ^ m') ≤
        ((((16 * B₁ : ℕ) : ℝ) ^ (m * 2 ^ m'))) ^ r₀ := by
      calc (((16 : ℕ) ^ (∑ i : Fin m, r i) * polyL1 F : ℕ) : ℝ) ^ (2 ^ m')
          ≤ ((((16 * B₁ : ℕ) : ℝ) ^ (m * r₀))) ^ (2 ^ m') :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h1) _
        _ = ((((16 * B₁ : ℕ) : ℝ) ^ (m * 2 ^ m'))) ^ r₀ := by
            rw [← pow_mul, ← pow_mul]; congr 1; ring
    have h3 : (((16 * B₁ : ℕ) : ℝ) ^ (m * 2 ^ m')) ≤ (q 0 : ℝ) ^ σ := by
      have hm_le : (((16 * B₁ : ℕ) : ℝ) ^ (m * 2 ^ m')) ≤ M_base :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hq1 : (1 : ℝ) ≤ (q 0 : ℝ) := by exact_mod_cast (by omega : 1 ≤ q 0)
      have hexp_le : (q 0 : ℝ) ^ expMin ≤ (q 0 : ℝ) ^ σ :=
        Real.rpow_le_rpow_of_exponent_le hq1 (min_le_left _ _)
      exact hm_le.trans (hq0_Mbase.le.trans hexp_le)
    calc (((16 : ℕ) ^ (∑ i : Fin m, r i) * polyL1 F : ℕ) : ℝ) ^ (2 ^ m')
        ≤ ((((16 * B₁ : ℕ) : ℝ) ^ (m * 2 ^ m'))) ^ r₀ := h2
      _ ≤ ((q 0 : ℝ) ^ σ) ^ r₀ := pow_le_pow_left₀ (by positivity) h3 r₀
      _ = ((q 0 : ℝ) ^ r₀) ^ σ := by
          rw [← Real.rpow_natCast ((q 0 : ℝ) ^ σ), ← Real.rpow_mul (Nat.cast_nonneg _),
            ← Real.rpow_natCast (q 0 : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 1; ring
      _ ≤ ((q j : ℝ) ^ (r j)) ^ σ := Real.rpow_le_rpow (by positivity) (hq_lb j) hσ_pos.le
      _ = (q j : ℝ) ^ (σ * (r j : ℝ)) := by
          rw [← Real.rpow_natCast (q j : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 1; ring
  -- Apply Roth's Lemma: F cannot vanish to index τ at (p/q) since rothBound m' σ < τ!
  have hnot_van : ¬ VanishesBelow F (fun j => (p j : ℚ) / (q j : ℚ)) r τ := by
    intro hvan
    have hle := roth_lemma m' r hr_pos σ hσ_pos hσ_le hr_ratio F hF0 hFdeg p q hq2 hcop
      hroth_size τ hvan
    linarith
  have hex_i0 : ∃ i₀ : Fin m → ℕ, idxWeight r i₀ < τ ∧
      MvPolynomial.eval (fun j => (p j : ℚ) / (q j : ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) (mvHasse i₀ F)) ≠ 0 := by
    by_contra hall
    apply hnot_van
    intro i hi; by_contra hne; exact hall ⟨i, hi, hne⟩
  obtain ⟨i₀, hi₀_w, hi₀_ne⟩ := hex_i0
  let G : MvPolynomial (Fin m) ℤ := mvHasse i₀ F
  have hGdeg : DegLe r G := degLe_mvHasse i₀ hFdeg
  -- Lower bound on |G(p/q)| from integrality of (∏ q j ^ r j) * G(p/q)
  let pqR : Fin m → ℝ := fun j => (p j : ℝ) / (q j : ℝ)
  have hG_lb : 1 / ((q 0 : ℝ) ^ ((m : ℝ) * (1 + δ₀) * (r₀ : ℝ))) ≤
      |MvPolynomial.eval pqR (MvPolynomial.map (Int.castRingHom ℝ) G)| := by
    let denom : ℕ := ∏ j : Fin m, (q j) ^ (r j)
    have hdenom_pos : (0 : ℝ) < (denom : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos fun j _ => pow_pos (by have := hq2 j; omega : 0 < q j) _)
    -- Show (denom : ℚ) * G(p/q) is an integer (hence nonzero integer => abs ≥ 1)
    let intVal : ℤ := ∑ e ∈ G.support,
      MvPolynomial.coeff e G * ∏ j : Fin m, (p j) ^ (e j) * ((q j : ℤ)) ^ (r j - e j)
    have hint_eq : (intVal : ℚ) =
        (denom : ℚ) * MvPolynomial.eval (fun j => (p j : ℚ) / (q j : ℚ))
          (MvPolynomial.map (Int.castRingHom ℚ) G) := by
      rw [MvPolynomial.eval_eq']
      have hsub : (MvPolynomial.map (Int.castRingHom ℚ) G).support ⊆ G.support := by
        intro e he
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at he
        exact MvPolynomial.mem_support_iff.mpr fun h0 => he (by simp [h0])
      rw [Finset.sum_subset hsub (fun e _ hnot => by simp [MvPolynomial.notMem_support_iff.mp hnot])]
      rw [Finset.mul_sum]
      simp only [intVal, Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast,
        MvPolynomial.coeff_map, eq_intCast]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [mul_left_comm]
      congr 1
      simp only [denom, Nat.cast_prod, Nat.cast_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hqne : (q j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 j; omega)
      have hle : e j ≤ r j := hGdeg e he j
      rw [div_pow]
      have hsplit : (q j : ℚ) ^ (r j) = (q j : ℚ) ^ (r j - e j) * (q j : ℚ) ^ (e j) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hsplit]
      field_simp [hqne]
    have hint_ne : intVal ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero] at hint_eq
      have hdne : (denom : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ => pow_pos (by have := hq2 j; omega : 0 < q j) _).ne'
      exact hi₀_ne ((mul_eq_zero.mp hint_eq.symm).resolve_left hdne)
    have hge1 : (1 : ℝ) ≤ |(intVal : ℝ)| := by
      have h1 : 1 ≤ intVal.natAbs := Int.natAbs_pos.mpr hint_ne
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast h1
    have hreal_eq : (intVal : ℝ) =
        (denom : ℝ) * MvPolynomial.eval pqR (MvPolynomial.map (Int.castRingHom ℝ) G) := by
      have hcast := congrArg (Rat.castHom ℝ) hint_eq
      simp only [map_mul, map_intCast, map_natCast] at hcast
      rw [hcast]
      congr 1
      rw [← MvPolynomial.eval₂_eq_eval_map, ← MvPolynomial.eval₂_eq_eval_map,
        MvPolynomial.hom_eval₂]
      have hcomp : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by ext; simp
      rw [hcomp]
      congr 1
      funext j
      simp [pqR]
    have hdenom_ub : (denom : ℝ) ≤ (q 0 : ℝ) ^ ((m : ℝ) * (1 + δ₀) * (r₀ : ℝ)) := by
      calc (denom : ℝ) = ∏ j : Fin m, (q j : ℝ) ^ (r j) := by simp [denom]
        _ ≤ ∏ _j : Fin m, (q 0 : ℝ) ^ ((1 + δ₀) * (r₀ : ℝ)) :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => hq_ub j
        _ = ((q 0 : ℝ) ^ ((1 + δ₀) * (r₀ : ℝ))) ^ m := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = (q 0 : ℝ) ^ ((m : ℝ) * (1 + δ₀) * (r₀ : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
            congr 1; ring
    rw [hreal_eq, abs_mul, abs_of_pos hdenom_pos] at hge1
    have hdiv : 1 / (denom : ℝ) ≤ |MvPolynomial.eval pqR (MvPolynomial.map (Int.castRingHom ℝ) G)| := by
      rw [div_le_iff₀ hdenom_pos]; linarith
    exact (one_div_le_one_div_of_le hdenom_pos hdenom_ub).trans hdiv
  -- Upper bound on |G(p/q)| via Taylor expansion at (α, ..., α)
  have hG_ub : |MvPolynomial.eval pqR (MvPolynomial.map (Int.castRingHom ℝ) G)| ≤
      (8 * (1 + |α|) * (B₁ : ℝ)) ^ (m * r₀) *
        (q 0 : ℝ) ^ (-(2 + ε) * (m : ℝ) * (1 / 2 - 2 * τ) * (r₀ : ℝ)) := by
    have hGRdeg : DegLe r (MvPolynomial.map (Int.castRingHom ℝ) G) := by
      intro e he j
      have : e ∈ G.support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at he
        exact MvPolynomial.mem_support_iff.mpr fun h0 => he (by simp [h0])
      exact hGdeg e this j
    have hpq_eq : pqR = fun j => α + (pqR j - α) := by funext j; ring
    rw [hpq_eq, mvHasse_taylor hGRdeg (fun _ => α) (fun j => pqR j - α)]
    have hterm_bd : ∀ h ∈ idxBox r,
        |MvPolynomial.eval (fun _ => α) (mvHasse h (MvPolynomial.map (Int.castRingHom ℝ) G)) *
            ∏ j : Fin m, (pqR j - α) ^ (h j)| ≤
          (4 * (1 + |α|) * (B₁ : ℝ)) ^ (∑ j : Fin m, r j) *
            (q 0 : ℝ) ^ (-(2 + ε) * (m : ℝ) * (1 / 2 - 2 * τ) * (r₀ : ℝ)) := by
      intro h _
      rw [← mvHasse_map]
      by_cases hsmall : idxWeight r h < (m : ℝ) * (1 / 2 - 2 * τ)
      · have hzero : MvPolynomial.eval (fun _ => α)
            (MvPolynomial.map (Int.castRingHom ℝ) (mvHasse h G)) = 0 := by
          dsimp only [G]
          rw [mvHasse_comp, map_zsmul, map_zsmul]
          have hw_lt : idxWeight r (h + i₀) < (m : ℝ) * (1 / 2 - τ) := by
            rw [idxWeight_add]
            have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            nlinarith
          rw [hFvan (h + i₀) hw_lt, smul_zero]
        rw [hzero, zero_mul, abs_zero]
        positivity
      · have hbig : (m : ℝ) * (1 / 2 - 2 * τ) ≤ idxWeight r h := le_of_not_gt hsmall
        rw [abs_mul]
        apply mul_le_mul
        · have hL1_hG : polyL1 (mvHasse h G) ≤ (4 * B₁) ^ (∑ j : Fin m, r j) := by
            calc polyL1 (mvHasse h G)
                ≤ 2 ^ (∑ j : Fin m, r j) * polyL1 G := polyL1_mvHasse_le h hGdeg
              _ ≤ 2 ^ (∑ j : Fin m, r j) * (2 ^ (∑ j : Fin m, r j) * polyL1 F) :=
                  Nat.mul_le_mul_left _ (polyL1_mvHasse_le i₀ hFdeg)
              _ ≤ 2 ^ (∑ j : Fin m, r j) * (2 ^ (∑ j : Fin m, r j) * B₁ ^ (∑ j : Fin m, r j)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hFL1)
              _ = (4 * B₁) ^ (∑ j : Fin m, r j) := by
                  rw [← mul_assoc, ← mul_pow, ← mul_pow]
                  have h4 : 2 * 2 * B₁ = 4 * B₁ := by ring
                  rw [h4]
          have h1 := eval_real_abs_le_polyL1 (degLe_mvHasse h hGdeg) (fun _ => α) (1 + |α|)
            (by linarith [abs_nonneg α]) (fun _ => by linarith)
          calc |MvPolynomial.eval (fun _ => α) (MvPolynomial.map (Int.castRingHom ℝ) (mvHasse h G))|
              ≤ (polyL1 (mvHasse h G) : ℝ) * (1 + |α|) ^ (∑ j : Fin m, r j) := h1
            _ ≤ (((4 * B₁ : ℕ) : ℝ) ^ (∑ j : Fin m, r j)) * (1 + |α|) ^ (∑ j : Fin m, r j) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hL1_hG) (by positivity)
            _ = (4 * (1 + |α|) * (B₁ : ℝ)) ^ (∑ j : Fin m, r j) := by
                rw [← mul_pow]; push_cast; congr 1; ring
        · rw [Finset.abs_prod]
          have hfactor : ∀ j : Fin m,
              |(pqR j - α) ^ (h j)| ≤
                ((q 0 : ℝ) ^ r₀) ^ (-(2 + ε) * ((h j : ℝ) / (r j : ℝ))) := by
            intro j
            rw [abs_pow, abs_sub_comm]
            have happ_j : |α - pqR j| ≤ (q j : ℝ) ^ (-(2 + ε)) := by
              have h1 := (happ j).le
              rwa [one_div, ← Real.rpow_neg (Nat.cast_nonneg _)] at h1
            have hrj_pos : (0 : ℝ) < (r j : ℝ) := Nat.cast_pos.mpr (hr_pos j)
            calc |α - pqR j| ^ (h j)
                ≤ ((q j : ℝ) ^ (-(2 + ε))) ^ (h j) :=
                  pow_le_pow_left₀ (abs_nonneg _) happ_j _
              _ = ((q j : ℝ) ^ (r j)) ^ (-(2 + ε) * ((h j : ℝ) / (r j : ℝ))) := by
                  rw [← Real.rpow_natCast ((q j : ℝ) ^ (-(2 + ε))),
                    ← Real.rpow_mul (Nat.cast_nonneg _),
                    ← Real.rpow_natCast (q j : ℝ),
                    ← Real.rpow_mul (Nat.cast_nonneg _)]
                  congr 1; field_simp [hrj_pos.ne']
              _ ≤ ((q 0 : ℝ) ^ r₀) ^ (-(2 + ε) * ((h j : ℝ) / (r j : ℝ))) := by
                  have hexp_np : -(2 + ε) * ((h j : ℝ) / (r j : ℝ)) ≤ 0 :=
                    mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg (Nat.cast_nonneg _) hrj_pos.le)
                  exact Real.rpow_le_rpow_of_nonpos (pow_pos hq0_posR r₀) (hq_lb j) hexp_np
          calc ∏ j : Fin m, |(pqR j - α) ^ (h j)|
              ≤ ∏ j : Fin m, ((q 0 : ℝ) ^ r₀) ^ (-(2 + ε) * ((h j : ℝ) / (r j : ℝ))) :=
                Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => hfactor j
            _ = ((q 0 : ℝ) ^ r₀) ^ (∑ j : Fin m, -(2 + ε) * ((h j : ℝ) / (r j : ℝ))) := by
                rw [Real.rpow_sum_of_pos (pow_pos hq0_posR r₀)]
            _ = ((q 0 : ℝ) ^ r₀) ^ (-(2 + ε) * idxWeight r h) := by
                rw [← Finset.mul_sum]; rfl
            _ ≤ ((q 0 : ℝ) ^ r₀) ^ (-(2 + ε) * ((m : ℝ) * (1 / 2 - 2 * τ))) := by
                have hbase1 : (1 : ℝ) ≤ (q 0 : ℝ) ^ r₀ :=
                  one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q 0))
                have hexp_le : -(2 + ε) * idxWeight r h ≤ -(2 + ε) * ((m : ℝ) * (1 / 2 - 2 * τ)) := by
                  nlinarith
                exact Real.rpow_le_rpow_of_exponent_le hbase1 hexp_le
            _ = (q 0 : ℝ) ^ (-(2 + ε) * (m : ℝ) * (1 / 2 - 2 * τ) * (r₀ : ℝ)) := by
                rw [← Real.rpow_natCast (q 0 : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _)]
                congr 1; ring
        · exact abs_nonneg _
        · positivity
    have hcard_le : (idxBox r).card ≤ 2 ^ (∑ j : Fin m, r j) := by
      rw [show (idxBox r).card = ∏ j : Fin m, (r j + 1) by
        simp only [idxBox, Fintype.card_piFinset, Finset.card_range], ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun j _ => ?_
      have h2pow : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 ^ n := by
        intro n hn; induction n with
        | zero => omega
        | succ k ih =>
          by_cases hk : k = 0
          · subst hk; norm_num
          · have := ih (by omega); rw [pow_succ]; omega
      exact h2pow (r j) (hr_pos j)
    calc |∑ h ∈ idxBox r, MvPolynomial.eval (fun _ => α) (mvHasse h (MvPolynomial.map (Int.castRingHom ℝ) G)) *
            ∏ j : Fin m, (pqR j - α) ^ (h j)|
        ≤ ∑ h ∈ idxBox r, |MvPolynomial.eval (fun _ => α) (mvHasse h (MvPolynomial.map (Int.castRingHom ℝ) G)) *
            ∏ j : Fin m, (pqR j - α) ^ (h j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h ∈ idxBox r, (4 * (1 + |α|) * (B₁ : ℝ)) ^ (∑ j : Fin m, r j) *
            (q 0 : ℝ) ^ (-(2 + ε) * (m : ℝ) * (1 / 2 - 2 * τ) * (r₀ : ℝ)) :=
          Finset.sum_le_sum hterm_bd
      _ = ((idxBox r).card : ℝ) * (4 * (1 + |α|) * (B₁ : ℝ)) ^ (∑ j : Fin m, r j) *
            (q 0 : ℝ) ^ (-(2 + ε) * (m : ℝ) * (1 / 2 - 2 * τ) * (r₀ : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      _ ≤ (2 : ℝ) ^ (∑ j : Fin m, r j) * (4 * (1 + |α|) * (B₁ : ℝ)) ^ (∑ j : Fin m, r j) *
            (q 0 : ℝ) ^ (-(2 + ε) * (m : ℝ) * (1 / 2 - 2 * τ) * (r₀ : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      _ = (8 * (1 + |α|) * (B₁ : ℝ)) ^ (∑ j : Fin m, r j) *
            (q 0 : ℝ) ^ (-(2 + ε) * (m : ℝ) * (1 / 2 - 2 * τ) * (r₀ : ℝ)) := by
          rw [← mul_pow]; congr 2; ring
      _ ≤ (8 * (1 + |α|) * (B₁ : ℝ)) ^ (m * r₀) *
            (q 0 : ℝ) ^ (-(2 + ε) * (m : ℝ) * (1 / 2 - 2 * τ) * (r₀ : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hbase1 : (1 : ℝ) ≤ 8 * (1 + |α|) * (B₁ : ℝ) := by
            have hB1_ge : (1 : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast (by dsimp [B₁]; omega : 1 ≤ B₁)
            nlinarith [abs_nonneg α]
          exact pow_le_pow_right₀ hbase1 hsum_r_le
  -- Final contradiction between hG_lb and hG_ub!
  have hcomb := hG_lb.trans hG_ub
  have hq0_pos : (0 : ℝ) < (q 0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq0_gt1 : (1 : ℝ) < (q 0 : ℝ) := by exact_mod_cast (by omega : 1 < q 0)
  have hmul_pos : (0 : ℝ) < (q 0 : ℝ) ^ ((2 + ε) * (m : ℝ) * (1 / 2 - 2 * τ) * (r₀ : ℝ)) :=
    Real.rpow_pos_of_pos hq0_pos _
  have h1 : (q 0 : ℝ) ^ (((2 + ε) * (1 / 2 - 2 * τ) - (1 + δ₀)) * ((m * r₀ : ℕ) : ℝ)) ≤
      (8 * (1 + |α|) * (B₁ : ℝ)) ^ (m * r₀) := by
    have hstep := mul_le_mul_of_nonneg_right hcomb hmul_pos.le
    have hlhs : 1 / (q 0 : ℝ) ^ ((m : ℝ) * (1 + δ₀) * (r₀ : ℝ)) *
        (q 0 : ℝ) ^ ((2 + ε) * (m : ℝ) * (1 / 2 - 2 * τ) * (r₀ : ℝ)) =
        (q 0 : ℝ) ^ (((2 + ε) * (1 / 2 - 2 * τ) - (1 + δ₀)) * ((m * r₀ : ℕ) : ℝ)) := by
      rw [one_div, ← Real.rpow_neg hq0_pos.le, ← Real.rpow_add hq0_pos, Nat.cast_mul]
      congr 1; ring
    have hrhs : (8 * (1 + |α|) * (B₁ : ℝ)) ^ (m * r₀) *
        (q 0 : ℝ) ^ (-(2 + ε) * (m : ℝ) * (1 / 2 - 2 * τ) * (r₀ : ℝ)) *
        (q 0 : ℝ) ^ ((2 + ε) * (m : ℝ) * (1 / 2 - 2 * τ) * (r₀ : ℝ)) =
        (8 * (1 + |α|) * (B₁ : ℝ)) ^ (m * r₀) := by
      rw [mul_assoc, ← Real.rpow_add hq0_pos]
      have hzero : -(2 + ε) * (m : ℝ) * (1 / 2 - 2 * τ) * (r₀ : ℝ) +
          (2 + ε) * (m : ℝ) * (1 / 2 - 2 * τ) * (r₀ : ℝ) = 0 := by ring
      rw [hzero, Real.rpow_zero, mul_one]
    linarith
  have hexp_ge : ε / 16 ≤ (2 + ε) * (1 / 2 - 2 * τ) - (1 + δ₀) := by
    dsimp only [τ, δ₀]
    nlinarith
  have hmr0_pos : 0 < m * r₀ := Nat.mul_pos hm1 (by dsimp [r₀]; omega)
  have hgt_base : 8 * (1 + |α|) * (B₁ : ℝ) < (q 0 : ℝ) ^ (ε / 16) := by
    have hleM : 8 * (1 + |α|) * (B₁ : ℝ) ≤ M_base := (le_max_right _ _).trans (le_max_right _ _)
    have hexp_le : (q 0 : ℝ) ^ expMin ≤ (q 0 : ℝ) ^ (ε / 16) :=
      Real.rpow_le_rpow_of_exponent_le hq0_gt1.le (min_le_right _ _)
    exact lt_of_le_of_lt hleM (lt_of_lt_of_le hq0_Mbase hexp_le)
  have hgt_pow : (8 * (1 + |α|) * (B₁ : ℝ)) ^ (m * r₀) <
      (q 0 : ℝ) ^ (((2 + ε) * (1 / 2 - 2 * τ) - (1 + δ₀)) * ((m * r₀ : ℕ) : ℝ)) := by
    calc (8 * (1 + |α|) * (B₁ : ℝ)) ^ (m * r₀)
        < ((q 0 : ℝ) ^ (ε / 16)) ^ (m * r₀) :=
          pow_lt_pow_left₀ hgt_base (by positivity) hmr0_pos.ne'
      _ = (q 0 : ℝ) ^ ((ε / 16) * ((m * r₀ : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq0_pos.le]
      _ ≤ (q 0 : ℝ) ^ (((2 + ε) * (1 / 2 - 2 * τ) - (1 + δ₀)) * ((m * r₀ : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq0_gt1.le
            (mul_le_mul_of_nonneg_right hexp_ge (Nat.cast_nonneg _))
  linarith

-- Full Roth's Theorem for arbitrary algebraic irrationals α ∈ ℝ
private lemma roth_theorem : OMA.R_arxiv_2405_10888_R2.H1 := by
  intro α hirr halg ε hε
  let ε' : ℝ := min (ε / 2) 1
  have hε' : 0 < ε' := lt_min (half_pos hε) zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  obtain ⟨a, ha1, d, hd2, Q, hQmonic, hQdeg, hQroot⟩ :=
    exists_monic_int_poly_of_isAlgebraic hirr halg
  have hirr_a : Irrational ((a : ℝ) * α) := by
    rintro ⟨r, hr⟩
    apply hirr
    refine ⟨r / (a : ℚ), ?_⟩
    have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    rw [div_eq_iff haR, mul_comm]
    exact hr
  have hβ := roth_algebraic_integer hirr_a hd2 Q hQmonic hQdeg hQroot hε' hε'1
  rw [Filter.eventually_atTop] at hβ ⊢
  obtain ⟨N₀, hN₀⟩ := hβ
  let N₁ : ℕ := max (max N₀ 2) (Nat.ceil (Real.exp (Real.log (a : ℝ) / ε')) + 1)
  refine ⟨N₁, fun q hq p => ?_⟩
  have hqN0 : N₀ ≤ q := (le_max_left _ _).trans ((le_max_left _ _).trans hq)
  have hq2 : 2 ≤ q := (le_max_right _ _).trans ((le_max_left _ _).trans hq)
  have hbound_β := hN₀ q hqN0 ((a : ℤ) * p)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hscale : |(a : ℝ) * α - (((a : ℤ) * p : ℤ) : ℝ) / (q : ℝ)| =
      (a : ℝ) * |α - (p : ℝ) / (q : ℝ)| := by
    rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos ha_pos]
  rw [hscale] at hbound_β
  have ha_le_q : (a : ℝ) ≤ (q : ℝ) ^ ε' := by
    have h1 : Real.exp (Real.log (a : ℝ) / ε') ≤ (q : ℝ) := by
      have hc := Nat.le_ceil (Real.exp (Real.log (a : ℝ) / ε'))
      have hq' : (Nat.ceil (Real.exp (Real.log (a : ℝ) / ε')) : ℝ) ≤ (q : ℝ) := by
        have : Nat.ceil (Real.exp (Real.log (a : ℝ) / ε')) ≤ q := by omega
        exact_mod_cast this
      exact hc.trans hq'
    have h2 := Real.rpow_le_rpow (Real.exp_pos _).le h1 hε'.le
    rw [← Real.exp_mul, div_mul_cancel₀ _ hε'.ne', Real.exp_log ha_pos] at h2
    exact h2
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have h2ε'_le : 2 + ε' + ε' ≤ 2 + ε := by
    have : ε' ≤ ε / 2 := min_le_left _ _
    linarith
  have hpow_le : (a : ℝ) * (q : ℝ) ^ (2 + ε') ≤ (q : ℝ) ^ (2 + ε) := by
    calc (a : ℝ) * (q : ℝ) ^ (2 + ε')
        ≤ (q : ℝ) ^ ε' * (q : ℝ) ^ (2 + ε') := mul_le_mul_of_nonneg_right ha_le_q (by positivity)
      _ = (q : ℝ) ^ (ε' + (2 + ε')) := (Real.rpow_add hq_pos _ _).symm
      _ ≤ (q : ℝ) ^ (2 + ε) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hdiv : 1 / (q : ℝ) ^ (2 + ε) ≤ 1 / ((a : ℝ) * (q : ℝ) ^ (2 + ε')) :=
    one_div_le_one_div_of_le (mul_pos ha_pos (Real.rpow_pos_of_pos hq_pos _)) hpow_le
  have hstep : 1 / ((a : ℝ) * (q : ℝ) ^ (2 + ε')) ≤ |α - (p : ℝ) / (q : ℝ)| := by
    rw [div_le_iff₀ (mul_pos ha_pos (Real.rpow_pos_of_pos hq_pos _))]
    have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos hq_pos _)).mp hbound_β
    linarith
  exact hdiv.trans hstep

end OMA.Arxiv240510888H1

theorem OMA.solution : OMA.R_arxiv_2405_10888_R2.H1 :=
  OMA.Arxiv240510888H1.roth_theorem

