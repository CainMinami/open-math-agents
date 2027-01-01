import OMAStatements.S_mo_433893_c2
import Mathlib

namespace P433893
open OMA.S_mo_433893_c2

variable {K : Cells}

lemma supp_fin {n : ℤ} (c : K.E (n + 1) → ℤ) (τ : K.E n) :
    (Function.support fun σ => c σ * K.inc n σ τ).Finite :=
  (K.locallyFinite n τ).subset fun _ h => right_ne_zero_of_mul h

lemma bd_add {n : ℤ} (c d : K.E (n + 1) → ℤ) : bd K (c + d) = bd K c + bd K d := by
  funext τ
  simp only [bd, Pi.add_apply, add_mul]
  exact finsum_add_distrib (supp_fin c τ) (supp_fin d τ)

lemma bd_neg {n : ℤ} (c : K.E (n + 1) → ℤ) : bd K (-c) = -bd K c := by
  funext τ
  simp only [bd, Pi.neg_apply, neg_mul]
  exact finsum_neg_distrib _

lemma bd_sub {n : ℤ} (c d : K.E (n + 1) → ℤ) : bd K (c - d) = bd K c - bd K d := by
  rw [sub_eq_add_neg, bd_add, bd_neg, ← sub_eq_add_neg]

lemma bd_bd {n : ℤ} (c : K.E (n + 1 + 1) → ℤ) : bd K (bd K c) = 0 := by
  classical
  funext ρ
  set T := (K.locallyFinite n ρ).toFinset with hT
  set R := T.biUnion fun τ => (K.locallyFinite (n + 1) τ).toFinset with hR
  have h1 : ∀ τ ∈ T, bd K c τ = ∑ σ ∈ R, c σ * K.inc (n + 1) σ τ := by
    intro τ hτ
    apply finsum_eq_sum_of_support_subset
    intro σ hσ
    rw [hR, Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨τ, hτ, by simpa using right_ne_zero_of_mul hσ⟩
  have h2 : ∀ f : K.E (n + 1) → ℤ,
      (∑ᶠ τ, f τ * K.inc n τ ρ) = ∑ τ ∈ T, f τ * K.inc n τ ρ := by
    intro f
    apply finsum_eq_sum_of_support_subset
    intro τ hτ
    simpa [hT] using right_ne_zero_of_mul hτ
  change (∑ᶠ τ, bd K c τ * K.inc n τ ρ) = 0
  rw [h2, Finset.sum_congr rfl fun τ hτ => by rw [h1 τ hτ, Finset.sum_mul], Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro σ _
  have h3 := K.inc_inc n σ ρ
  rw [h2] at h3
  simp only [mul_assoc, ← Finset.mul_sum, h3, mul_zero]

variable {Z : ∀ n, Set (K.E n)}

lemma bd_on (hZ : ∀ n σ τ, σ ∈ Z (n + 1) → K.inc n σ τ ≠ 0 → τ ∈ Z n) {n : ℤ}
    {w : K.E (n + 1) → ℤ} (hw : ∀ σ, σ ∉ Z (n + 1) → w σ = 0) (τ) (hτ : τ ∉ Z n) :
    bd K w τ = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro σ
  by_cases h : σ ∈ Z (n + 1)
  · have : K.inc n σ τ = 0 := by by_contra h'; exact hτ (hZ n σ τ h h')
    rw [this, mul_zero]
  · rw [hw σ h, zero_mul]

lemma ind_self {n : ℤ} {c : K.E n → ℤ} (h : ∀ σ, σ ∉ Z n → c σ = 0) : (Z n).indicator c = c :=
  Set.indicator_eq_self.2 fun σ hσ => by by_contra h'; exact hσ (h σ h')

lemma ind_eq_zero {n : ℤ} {c : K.E n → ℤ} :
    ((Z n)ᶜ).indicator c = 0 ↔ ∀ σ, σ ∉ Z n → c σ = 0 := by
  constructor
  · intro h σ hσ
    have := congrFun h σ
    rwa [Set.indicator_of_mem (by simpa using hσ)] at this
  · intro h
    funext σ
    by_cases hσ : σ ∈ Z n
    · simp [hσ]
    · simp [hσ, h σ hσ]

lemma split {n : ℤ} (c : K.E n → ℤ) : c - ((Z n)ᶜ).indicator c = (Z n).indicator c := by
  rw [Set.indicator_compl]; simp

lemma ind_off {n : ℤ} (c : K.E n → ℤ) (σ) (h : σ ∉ Z n) : (Z n).indicator c σ = 0 := by simp [h]

lemma ind_offc {n : ℤ} (c : K.E n → ℤ) (σ) (h : σ ∉ (Z n)ᶜ) : ((Z n)ᶜ).indicator c σ = 0 :=
  Set.indicator_of_notMem h _

end P433893

open P433893 OMA.S_mo_433893_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_433893_c2.main := by
  intro K Z hZ n X U
  have bnd : ∀ {m : ℤ} {w : K.E (m + 1) → ℤ}, (∀ σ, σ ∉ Z (m + 1) → w σ = 0) →
      Boundary K Z (bd K w) := fun {m w} hw => ⟨w, hw, (ind_self (bd_on hZ hw)).symm⟩
  have cyc : ∀ {m : ℤ} {c : K.E (m + 1 + 1) → ℤ}, (∀ σ, σ ∉ Z _ → bd K c σ = 0) →
      Cycle K Z (bd K c) := fun {m c} h => ⟨h, by rw [bd_bd]; simp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro c ⟨hc, hc2⟩
    have hc3 := ind_eq_zero.1 hc2
    refine ⟨cyc hc3, ?_, ?_⟩
    · rintro ⟨w, hw, hcw⟩
      have e : bd K c = bd K (-((Z _).indicator (bd K w))) := by
        rw [bd_neg, ← split, bd_sub, bd_bd]
        change _ = -(0 - bd K ((U _).indicator (bd K w)))
        rw [← hcw]; simp
      rw [e]
      exact bnd fun σ hσ => by simp [hσ]
    · intro c' hcc
      have e : bd K c' - bd K c = bd K ((Z _).indicator c') := by
        rw [← bd_sub, ← hcc]; congr 1; exact split c'
      have hb : ∀ σ, σ ∉ Z (n + 1 + 1) → (Z _).indicator c' σ = 0 := ind_off c'
      refine ⟨cyc fun σ hσ => ?_, by rw [e]; exact bnd hb⟩
      have h1 := congrFun e σ
      rw [bd_on hZ hb σ hσ, Pi.sub_apply, hc3 σ hσ, sub_zero] at h1
      exact h1
  · rintro c ⟨hc, hc2⟩
    constructor
    · rintro ⟨w, hw, hcw⟩
      rw [ind_self (bd_on hZ hw)] at hcw
      refine ⟨c - w, ⟨fun σ h => absurd trivial h, by rw [bd_sub, hcw]; simp⟩, ?_⟩
      funext σ
      by_cases h : σ ∈ Z (n + 1 + 1)
      · rw [ind_offc _ _ (by simpa using h)]; exact hc σ (by simpa [U] using h)
      · rw [Set.indicator_of_mem (by simpa [U] using h)]; simp [hw σ h]
    · rintro ⟨a, ⟨-, ha⟩, rfl⟩
      have ha' : bd K a = 0 := by simpa [X] using ha
      have e : bd K ((U _).indicator a) = bd K (-((Z _).indicator a)) := by
        rw [bd_neg, ← split, bd_sub, ha']; simp [U]
      rw [e]
      exact bnd fun σ hσ => by simp [hσ]
  · rintro z ⟨hz, hz2⟩
    constructor
    · rintro ⟨w, -, hw⟩
      have hw' : z = bd K w := by simpa [X] using hw
      have hb : ∀ σ, σ ∉ Z (n + 1 + 1) → (Z _).indicator w σ = 0 := ind_off w
      have e : z - bd K ((U _).indicator w) = bd K ((Z _).indicator w) := by
        rw [hw', ← bd_sub]; congr 1; exact split w
      refine ⟨(U _).indicator w, ⟨ind_offc w, ind_eq_zero.2 fun σ hσ => ?_⟩, by rw [e]; exact bnd hb⟩
      have h1 := congrFun e σ
      rw [bd_on hZ hb σ hσ, Pi.sub_apply, hz σ hσ, zero_sub, neg_eq_zero] at h1
      exact h1
    · rintro ⟨c, -, w, hw, hcw⟩
      rw [ind_self (bd_on hZ hw)] at hcw
      refine ⟨w + c, fun σ h => absurd trivial h, ?_⟩
      rw [bd_add, ← hcw]; simp [X]
  · rintro a ⟨-, ha⟩
    have ha' : bd K a = 0 := by simpa [X] using ha
    constructor
    · rintro ⟨w, hw, haw⟩
      refine ⟨a - bd K w, ⟨fun σ hσ => ?_, by rw [bd_sub, ha', bd_bd]; simp⟩, w,
        fun σ h => absurd trivial h, by simp [X]⟩
      have h1 := congrFun haw σ
      have hm : σ ∈ U (n + 1) := hσ
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm] at h1
      simp [h1]
    · rintro ⟨z, ⟨hz, -⟩, w, -, hw⟩
      have hw' : a - z = bd K w := by simpa [X] using hw
      refine ⟨(U _).indicator w, ind_offc w, ?_⟩
      have hb : ∀ σ, σ ∉ Z (n + 1 + 1) → (Z _).indicator w σ = 0 := ind_off w
      have e : bd K w - bd K ((U _).indicator w) = bd K ((Z _).indicator w) := by
        rw [← bd_sub]; congr 1; exact split w
      funext σ
      by_cases h : σ ∈ Z (n + 1)
      · rw [ind_offc _ _ (by simpa using h), ind_offc _ _ (by simpa using h)]
      · have hm : σ ∈ U (n + 1) := h
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        have h1 := congrFun e σ
        rw [bd_on hZ hb σ h, Pi.sub_apply, ← hw', Pi.sub_apply, hz σ h] at h1
        linarith
