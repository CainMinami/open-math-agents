import OMAReductions.R_mo_405458_R1
import Mathlib

/-!
# Real periods are closed under addition (`mo-405458.R1.H1`)

Question: https://mathoverflow.net/questions/405458

A real number is called a period here if it is `0` or plus or minus the finite volume of a set in some `ℝ^n`, `n ≥ 1`, that is
semialgebraic over the real algebraic numbers. We prove that sums of periods are periods.

The result is known: see M. Kontsevich and D. Zagier, *Periods* (2001), and, for the representation by volumes of compact
semialgebraic sets, J. Viu-Sos, *A semi-canonical reduction for periods of Kontsevich-Zagier*, arXiv:1509.01097, which uses
resolution of singularities. No novelty is claimed for the statement. The argument below was written for this file and uses
neither resolution of singularities nor cell decomposition. This file does not settle the question: the other hypothesis of
the reduction, about automorphisms of the ring of periods, is untouched.

Proof. Write `PP` for the set of finite volumes of definable sets. A disjoint union handles equal signs, so the point is
that `a - b` is in `PP` if `a ≥ b` are.
1. `len_DF`: the length of the slices `{t ∈ (0,1) | A(x,t)}` of a definable set is a definable function of `x`.
2. `unif`: for a definable `G(x,T) ≥ 0` there is one `N` such that `G(x,T)^N * T` is bounded for large `T`
   whenever `G(x,T)` tends to `0`.
3. `main_E`: if `f ≥ 0` is definable and integrable on `ℝ^n` and `h ≥ 1` is definable, then `f * h^(1/k)` is integrable for large `k`.
   Induction on `n`: with `μ(z) = |{t | f(x,t) > z}|` and `S(x) = sup z μ(z)`, steps 1 and 2 bound the integral over the last
   variable by a constant times `S * H^(1/K)` with `H` definable.
4. `main_C`: for such `f` some natural number minus `∫ f` is in `PP`. Write the integral over the last variable as `∫ μ(z) dz` and
   substitute `z = S t` and `z = S / t^k`. The new integrand on `(0,1)` is at most some `G'(x)`, integrable by step 3, and the
   difference `∫ G' - ∫ f` is the volume under a graph. Then use induction on `n`.
5. `cut`: if `d + c` is in `PP` with `c` a natural number, then `d` is: remove grid cubes of total volume `c`.
6. By 4, `b + p = c` for some `p` in `PP`, so `a + p = (a - b) + c`, and step 5 gives `a - b`.

Reused, with a link at the place: the projection theorem for semialgebraic sets (Tarski-Seidenberg).
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wpc-smale-6-central-configurations.R2.H1.lean (via LTS Wiki)
-- This first section (semialgebraic sets over a coefficient ring and their projections) is copied from Part 1 of that file,
-- which in turn credits proofs/mo-249414.lean for the projection engine.
namespace OMA.Per

open Filter Topology Set Polynomial

/- ### Part 1: Semialgebraic sets over a coefficient ring and Tarski-Seidenberg projection -/

def SAK {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ) (S : Set (V → ℝ)) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (p : κ → MvPolynomial V K) (W : Set (κ → SignType)),
    S = {y | (fun j => SignType.sign (MvPolynomial.eval₂ f y (p j))) ∈ W}

lemma SAK.of_signs {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {κ : Type} [Fintype κ] (p : κ → MvPolynomial V K) (W : Set (κ → SignType)) :
    SAK f {y | (fun j => SignType.sign (MvPolynomial.eval₂ f y (p j))) ∈ W} :=
  ⟨κ, inferInstance, p, W, rfl⟩

lemma SAK.compl {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {S : Set (V → ℝ)} (h : SAK f S) : SAK f Sᶜ := by
  obtain ⟨κ, _, p, W, rfl⟩ := h
  exact ⟨κ, inferInstance, p, Wᶜ, by ext y; simp⟩

lemma SAK.inter {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {S T : Set (V → ℝ)} (hS : SAK f S) (hT : SAK f T) : SAK f (S ∩ T) := by
  obtain ⟨κ, _, p, W, rfl⟩ := hS
  obtain ⟨κ', _, p', W', rfl⟩ := hT
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim p p',
    {v | (fun j => v (Sum.inl j)) ∈ W ∧ (fun j => v (Sum.inr j)) ∈ W'}, ?_⟩
  ext y; simp

lemma SAK.union {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {S T : Set (V → ℝ)} (hS : SAK f S) (hT : SAK f T) : SAK f (S ∪ T) := by
  obtain ⟨κ, _, p, W, rfl⟩ := hS
  obtain ⟨κ', _, p', W', rfl⟩ := hT
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim p p',
    {v | (fun j => v (Sum.inl j)) ∈ W ∨ (fun j => v (Sum.inr j)) ∈ W'}, ?_⟩
  ext y; simp

lemma SAK.empty {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ} :
    SAK f (∅ : Set (V → ℝ)) :=
  ⟨Empty, inferInstance, Empty.elim, ∅, by ext; simp⟩

lemma SAK.iUnion {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {ι : Type} [Finite ι] {S : ι → Set (V → ℝ)} (h : ∀ i, SAK f (S i)) :
    SAK f (⋃ i, S i) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, SAK f (⋃ i ∈ s, S i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using SAK.empty
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      exact (h a).union ih
  simpa using key Finset.univ

lemma SAK.iInter {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {ι : Type} [Finite ι] {S : ι → Set (V → ℝ)} (h : ∀ i, SAK f (S i)) :
    SAK f (⋂ i, S i) := by
  have : (⋂ i, S i) = (⋃ i, (S i)ᶜ)ᶜ := by simp
  rw [this]
  exact (SAK.iUnion fun i => (h i).compl).compl

lemma SAK.of_fibers {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {β : Type} [Finite β] (g : (V → ℝ) → β) (hg : ∀ b, SAK f {y | g y = b})
    (S : Set (V → ℝ)) (hS : ∀ y₁ y₂, g y₁ = g y₂ → y₁ ∈ S → y₂ ∈ S) : SAK f S := by
  classical
  have key : S = ⋃ b : β, (if ∃ y ∈ S, g y = b then {y | g y = b} else ∅) := by
    ext y
    simp only [mem_iUnion]
    constructor
    · intro hy
      exact ⟨g y, by rw [if_pos ⟨y, hy, rfl⟩]; rfl⟩
    · rintro ⟨b, hb⟩
      split_ifs at hb with h
      · obtain ⟨y', hy', rfl⟩ := h
        exact hS y' y hb.symm hy'
      · simp at hb
  rw [key]
  exact SAK.iUnion fun b => by split_ifs; exacts [hg b, SAK.empty]

lemma ev_nhds_sign {Q : ℝ[X]} {c : ℝ} (h : Q.eval c ≠ 0) :
    ∀ᶠ t in 𝓝 c, SignType.sign (Q.eval t) = SignType.sign (Q.eval c) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [(Q.continuous.tendsto c).eventually_lt_const h] with t ht
    rw [sign_neg ht, sign_neg h]
  · filter_upwards [(Q.continuous.tendsto c).eventually_const_lt h] with t ht
    rw [sign_pos ht, sign_pos h]

lemma rs_deriv {Q : ℝ[X]} {c : ℝ} {s : SignType} (h0 : Q.eval c = 0)
    (h : ∀ᶠ t in 𝓝[>] c, SignType.sign (Q.derivative.eval t) = s) :
    ∀ᶠ t in 𝓝[>] c, SignType.sign (Q.eval t) = s := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT hu] with t ht
  obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope (fun x => Q.eval x) ht.1
    Q.continuous.continuousOn Q.differentiable.differentiableOn
  rw [Polynomial.deriv, h0, sub_zero] at hd
  have hξs : SignType.sign (Q.derivative.eval ξ) = s := hsub ⟨hξ.1, hξ.2.trans ht.2⟩
  have htc : 0 < t - c := sub_pos.mpr ht.1
  have : Q.eval t = Q.derivative.eval ξ * (t - c) := by rw [hd, div_mul_cancel₀ _ htc.ne']
  rw [this, sign_mul, hξs, sign_pos htc, mul_one]

lemma ls_deriv {Q : ℝ[X]} {c : ℝ} {s : SignType} (h0 : Q.eval c = 0)
    (h : ∀ᶠ t in 𝓝[<] c, SignType.sign (Q.derivative.eval t) = s) :
    ∀ᶠ t in 𝓝[<] c, SignType.sign (Q.eval t) = -s := by
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsLT hl] with t ht
  obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope (fun x => Q.eval x) ht.2
    Q.continuous.continuousOn Q.differentiable.differentiableOn
  rw [Polynomial.deriv, h0, zero_sub] at hd
  have hξs : SignType.sign (Q.derivative.eval ξ) = s := hsub ⟨ht.1.trans hξ.1, hξ.2⟩
  have htc : 0 < c - t := sub_pos.mpr ht.2
  have : Q.eval t = -(Q.derivative.eval ξ * (c - t)) := by
    rw [hd, neg_div, neg_mul, div_mul_cancel₀ _ htc.ne', neg_neg]
  rw [this, Left.sign_neg, sign_mul, hξs, sign_pos htc, mul_one]

lemma rs_transfer {ι : Type} (G₁ G₂ : ι → ℝ[X]) (d : ι → ι)
    (hd₁ : ∀ i, G₁ (d i) = derivative (G₁ i)) (hd₂ : ∀ i, G₂ (d i) = derivative (G₂ i))
    (hz : ∀ i, G₁ i = 0 → G₂ i = 0) {c₁ c₂ : ℝ}
    (hc : ∀ i, SignType.sign ((G₁ i).eval c₁) = SignType.sign ((G₂ i).eval c₂)) (i : ι) :
    ∃ s, (∀ᶠ t in 𝓝[>] c₁, SignType.sign ((G₁ i).eval t) = s) ∧
      (∀ᶠ t in 𝓝[>] c₂, SignType.sign ((G₂ i).eval t) = s) := by
  induction' hN : (G₁ i).natDegree using Nat.strong_induction_on with N ih generalizing i
  by_cases h1 : (G₁ i).eval c₁ = 0
  · by_cases hG : G₁ i = 0
    · refine ⟨0, Eventually.of_forall fun t => by simp [hG],
        Eventually.of_forall fun t => by simp [hz i hG]⟩
    · have hN0 : N ≠ 0 := by
        rintro rfl
        apply hG
        rw [eq_C_of_natDegree_eq_zero hN] at h1 ⊢
        simp only [eval_C] at h1
        simp [h1]
      have hlt : (G₁ (d i)).natDegree < N := by
        rw [hd₁, ← hN]; exact natDegree_derivative_lt (by rw [hN]; exact hN0)
      obtain ⟨s, hs₁, hs₂⟩ := ih _ hlt (d i) rfl
      have h2 : (G₂ i).eval c₂ = 0 := by
        have := hc i
        rw [h1, sign_zero] at this
        exact sign_eq_zero_iff.mp this.symm
      exact ⟨s, rs_deriv h1 (by rw [← hd₁]; exact hs₁), rs_deriv h2 (by rw [← hd₂]; exact hs₂)⟩
  · have h2 : (G₂ i).eval c₂ ≠ 0 := fun h => h1 (sign_eq_zero_iff.mp (by rw [hc i, h, sign_zero]))
    refine ⟨_, (ev_nhds_sign h1).filter_mono nhdsWithin_le_nhds, ?_⟩
    rw [hc i]
    exact (ev_nhds_sign h2).filter_mono nhdsWithin_le_nhds

lemma ls_transfer {ι : Type} (G₁ G₂ : ι → ℝ[X]) (d : ι → ι)
    (hd₁ : ∀ i, G₁ (d i) = derivative (G₁ i)) (hd₂ : ∀ i, G₂ (d i) = derivative (G₂ i))
    (hz : ∀ i, G₁ i = 0 → G₂ i = 0) {c₁ c₂ : ℝ}
    (hc : ∀ i, SignType.sign ((G₁ i).eval c₁) = SignType.sign ((G₂ i).eval c₂)) (i : ι) :
    ∃ s, (∀ᶠ t in 𝓝[<] c₁, SignType.sign ((G₁ i).eval t) = s) ∧
      (∀ᶠ t in 𝓝[<] c₂, SignType.sign ((G₂ i).eval t) = s) := by
  induction' hN : (G₁ i).natDegree using Nat.strong_induction_on with N ih generalizing i
  by_cases h1 : (G₁ i).eval c₁ = 0
  · by_cases hG : G₁ i = 0
    · refine ⟨0, Eventually.of_forall fun t => by simp [hG],
        Eventually.of_forall fun t => by simp [hz i hG]⟩
    · have hN0 : N ≠ 0 := by
        rintro rfl
        apply hG
        rw [eq_C_of_natDegree_eq_zero hN] at h1 ⊢
        simp only [eval_C] at h1
        simp [h1]
      have hlt : (G₁ (d i)).natDegree < N := by
        rw [hd₁, ← hN]; exact natDegree_derivative_lt (by rw [hN]; exact hN0)
      obtain ⟨s, hs₁, hs₂⟩ := ih _ hlt (d i) rfl
      have h2 : (G₂ i).eval c₂ = 0 := by
        have := hc i
        rw [h1, sign_zero] at this
        exact sign_eq_zero_iff.mp this.symm
      exact ⟨-s, ls_deriv h1 (by rw [← hd₁]; exact hs₁), ls_deriv h2 (by rw [← hd₂]; exact hs₂)⟩
  · have h2 : (G₂ i).eval c₂ ≠ 0 := fun h => h1 (sign_eq_zero_iff.mp (by rw [hc i, h, sign_zero]))
    refine ⟨_, (ev_nhds_sign h1).filter_mono nhdsWithin_le_nhds, ?_⟩
    rw [hc i]
    exact (ev_nhds_sign h2).filter_mono nhdsWithin_le_nhds

lemma deriv_zero_of_Icc {Q : ℝ[X]} {a b : ℝ} (hab : a < b) (h : ∀ x ∈ Icc a b, Q.eval x = 0) :
    Q = 0 := by
  apply eq_zero_of_infinite_isRoot
  exact (Set.Icc_infinite hab).mono fun x hx => h x hx

lemma strictMonoOn_of_sign {Q : ℝ[X]} {a b : ℝ}
    (h : ∀ x ∈ Icc a b, SignType.sign (Q.derivative.eval x) = 1) :
    StrictMonoOn (fun x => Q.eval x) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) Q.continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [Polynomial.deriv]
  exact sign_eq_one_iff.mp (h x (Ioo_subset_Icc_self hx))

lemma strictAntiOn_of_sign {Q : ℝ[X]} {a b : ℝ}
    (h : ∀ x ∈ Icc a b, SignType.sign (Q.derivative.eval x) = -1) :
    StrictAntiOn (fun x => Q.eval x) (Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc a b) Q.continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [Polynomial.deriv]
  exact sign_eq_neg_one_iff.mp (h x (Ioo_subset_Icc_self hx))

lemma signType_cases (e : SignType) : e = 0 ∨ e = 1 ∨ e = -1 := by
  cases e <;> simp

lemma cell_convex {ι : Type} (G : ι → ℝ[X]) (d : ι → ι) (hd : ∀ i, G (d i) = derivative (G i))
    {a b : ℝ} (hab : ∀ i, SignType.sign ((G i).eval a) = SignType.sign ((G i).eval b)) (i : ι) :
    ∀ t ∈ Icc a b, SignType.sign ((G i).eval t) = SignType.sign ((G i).eval a) := by
  induction' hN : (G i).natDegree using Nat.strong_induction_on with N ih generalizing i
  intro t ht
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [eq_C_of_natDegree_eq_zero hN]; simp
  have hlt : (G (d i)).natDegree < N := by
    rw [hd, ← hN]; exact natDegree_derivative_lt (by rw [hN]; exact hN0)
  have hD : ∀ x ∈ Icc a b, SignType.sign ((derivative (G i)).eval x) =
      SignType.sign ((derivative (G i)).eval a) := by
    rw [← hd]; exact ih _ hlt (d i) rfl
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with hab' | hab'
  · have : t = a := le_antisymm (hab' ▸ ht.2) ht.1
    rw [this]
  have ha : a ∈ Icc a b := ⟨le_rfl, hab'.le⟩
  have hb : b ∈ Icc a b := ⟨hab'.le, le_rfl⟩
  have hs := hab i
  rcases signType_cases (SignType.sign ((derivative (G i)).eval a)) with he | he | he
  · exfalso
    have h0 : derivative (G i) = 0 := deriv_zero_of_Icc hab' fun x hx => by
      have := hD x hx; rw [he, sign_eq_zero_iff] at this; exact this
    rw [derivative_eq_zero] at h0
    exact hN0 (hN ▸ h0)
  · have hmono := strictMonoOn_of_sign (Q := G i) fun x hx => (hD x hx).trans he
    have h1 : (G i).eval a ≤ (G i).eval t := hmono.monotoneOn ha ht ht.1
    have h2 : (G i).eval t ≤ (G i).eval b := hmono.monotoneOn ht hb ht.2
    have h3 : (G i).eval a < (G i).eval b := hmono ha hb hab'
    rcases lt_trichotomy ((G i).eval a) 0 with h | h | h
    · rw [sign_neg h] at hs ⊢
      exact sign_neg (h2.trans_lt (sign_eq_neg_one_iff.mp hs.symm))
    · rw [h, sign_zero] at hs
      have := sign_eq_zero_iff.mp hs.symm
      linarith
    · rw [sign_pos h]; exact sign_pos (h.trans_le h1)
  · have hanti := strictAntiOn_of_sign (Q := G i) fun x hx => (hD x hx).trans he
    have h1 : (G i).eval t ≤ (G i).eval a := hanti.antitoneOn ha ht ht.1
    have h2 : (G i).eval b ≤ (G i).eval t := hanti.antitoneOn ht hb ht.2
    have h3 : (G i).eval b < (G i).eval a := hanti ha hb hab'
    rcases lt_trichotomy ((G i).eval a) 0 with h | h | h
    · rw [sign_neg h]; exact sign_neg (h1.trans_lt h)
    · rw [h, sign_zero] at hs
      have := sign_eq_zero_iff.mp hs.symm
      linarith
    · rw [sign_pos h] at hs ⊢
      exact sign_pos ((sign_eq_one_iff.mp hs.symm).trans_le h2)

def Cell {ι : Type} (G : ι → ℝ[X]) (τ : ι → SignType) : Set ℝ :=
  {t | ∀ i, SignType.sign ((G i).eval t) = τ i}

lemma cell_conn {ι : Type} (G : ι → ℝ[X]) (d : ι → ι) (hd : ∀ i, G (d i) = derivative (G i))
    (τ : ι → SignType) :
    ∀ s ∈ Cell G τ, ∀ u ∈ Cell G τ, ∀ t, s ≤ t → t ≤ u → t ∈ Cell G τ := by
  intro s hs u hu t hst htu i
  rw [cell_convex G d hd (fun j => by rw [hs j, hu j]) i t ⟨hst, htu⟩]
  exact hs i

lemma ev_atTop (Q : ℝ[X]) :
    ∀ᶠ t in atTop, SignType.sign (Q.eval t) = SignType.sign Q.leadingCoeff := by
  rcases eq_or_ne Q.natDegree 0 with h | h
  · rw [eq_C_of_natDegree_eq_zero h]; simp
  have hQ : Q ≠ 0 := by rintro rfl; simp at h
  have hdeg : 0 < Q.degree := by
    rw [degree_eq_natDegree hQ]; exact_mod_cast Nat.pos_of_ne_zero h
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hQ) with hl | hl
  · filter_upwards [(Q.tendsto_atBot_of_leadingCoeff_nonpos hdeg hl.le).eventually_lt_atBot 0]
      with t ht
    rw [sign_neg ht, sign_neg hl]
  · filter_upwards [(Q.tendsto_atTop_of_leadingCoeff_nonneg hdeg hl.le).eventually_gt_atTop 0]
      with t ht
    rw [sign_pos ht, sign_pos hl]

lemma ev_atBot (Q : ℝ[X]) :
    ∀ᶠ t in atBot, SignType.sign (Q.eval t) = SignType.sign (Q.comp (-X)).leadingCoeff := by
  filter_upwards [tendsto_neg_atBot_atTop.eventually (ev_atTop (Q.comp (-X)))] with t ht
  simpa using ht

lemma lc_comp_negX (Q : ℝ[X]) :
    (Q.comp (-X)).leadingCoeff = Q.leadingCoeff * (-1) ^ Q.natDegree := by
  rw [leadingCoeff_comp (by simp)]
  simp

lemma atTop_transfer {Q₁ Q₂ : ℝ[X]}
    (h : SignType.sign Q₁.leadingCoeff = SignType.sign Q₂.leadingCoeff) :
    ∃ s, (∀ᶠ t in atTop, SignType.sign (Q₁.eval t) = s) ∧
      (∀ᶠ t in atTop, SignType.sign (Q₂.eval t) = s) :=
  ⟨_, ev_atTop Q₁, h ▸ ev_atTop Q₂⟩

lemma atBot_transfer {Q₁ Q₂ : ℝ[X]} (hd : Q₁.natDegree = Q₂.natDegree)
    (h : SignType.sign Q₁.leadingCoeff = SignType.sign Q₂.leadingCoeff) :
    ∃ s, (∀ᶠ t in atBot, SignType.sign (Q₁.eval t) = s) ∧
      (∀ᶠ t in atBot, SignType.sign (Q₂.eval t) = s) := by
  refine ⟨_, ev_atBot Q₁, ?_⟩
  rw [lc_comp_negX, sign_mul, h, hd, ← sign_mul, ← lc_comp_negX]
  exact ev_atBot Q₂

def LeftEnd (J : Set ℝ) (P : ℝ[X]) (a : SignType) : Prop :=
  ∃ s₀ ∈ J, ∀ s ∈ J, s ≤ s₀ → SignType.sign (P.eval s) = a

def RightEnd (J : Set ℝ) (P : ℝ[X]) (b : SignType) : Prop :=
  ∃ u₀ ∈ J, ∀ u ∈ J, u₀ ≤ u → SignType.sign (P.eval u) = b

lemma mono_analysis {J : Set ℝ} (hJ : ∀ s ∈ J, ∀ u ∈ J, ∀ t, s ≤ t → t ≤ u → t ∈ J)
    {P : ℝ[X]} {e : SignType} (hP' : ∀ t ∈ J, SignType.sign (P.derivative.eval t) = e)
    {a b : SignType} (ha : LeftEnd J P a) (hb : RightEnd J P b) {t : ℝ} (ht : t ∈ J) :
    SignType.sign (P.eval t) = a ∨ SignType.sign (P.eval t) = b ∨
      (SignType.sign (P.eval t) = 0 ∧ a = -1 ∧ b = 1) ∨
      (SignType.sign (P.eval t) = 0 ∧ a = 1 ∧ b = -1) := by
  obtain ⟨s₀, hs₀, hs⟩ := ha
  obtain ⟨u₀, hu₀, hu⟩ := hb
  by_cases h1 : t ≤ s₀
  · exact Or.inl (hs t ht h1)
  by_cases h2 : u₀ ≤ t
  · exact Or.inr (Or.inl (hu t ht h2))
  push Not at h1 h2
  have hsu : s₀ < u₀ := h1.trans h2
  have hIcc : ∀ x ∈ Icc s₀ u₀, SignType.sign (P.derivative.eval x) = e :=
    fun x hx => hP' x (hJ s₀ hs₀ u₀ hu₀ x hx.1 hx.2)
  have hsa := hs s₀ hs₀ le_rfl
  have hub := hu u₀ hu₀ le_rfl
  have hsm : s₀ ∈ Icc s₀ u₀ := ⟨le_rfl, hsu.le⟩
  have hum : u₀ ∈ Icc s₀ u₀ := ⟨hsu.le, le_rfl⟩
  have htm : t ∈ Icc s₀ u₀ := ⟨h1.le, h2.le⟩
  rcases signType_cases e with he | he | he
  · have h0 : derivative P = 0 := deriv_zero_of_Icc hsu fun x hx => by
      have := hIcc x hx; rw [he, sign_eq_zero_iff] at this; exact this
    rw [eq_C_of_derivative_eq_zero h0] at hsa ⊢
    left
    simpa using hsa
  · have hmono := strictMonoOn_of_sign (Q := P) fun x hx => (hIcc x hx).trans he
    have hst : P.eval s₀ < P.eval t := hmono hsm htm h1
    have htu : P.eval t < P.eval u₀ := hmono htm hum h2
    rcases lt_trichotomy (P.eval t) 0 with h | h | h
    · left; rw [← hsa, sign_neg h, sign_neg (hst.trans h)]
    · right; right; left
      refine ⟨by rw [h, sign_zero], ?_, ?_⟩
      · rw [← hsa, sign_neg (h ▸ hst)]
      · rw [← hub, sign_pos (h ▸ htu)]
    · right; left; rw [← hub, sign_pos h, sign_pos (h.trans htu)]
  · have hanti := strictAntiOn_of_sign (Q := P) fun x hx => (hIcc x hx).trans he
    have hst : P.eval t < P.eval s₀ := hanti hsm htm h1
    have htu : P.eval u₀ < P.eval t := hanti htm hum h2
    rcases lt_trichotomy (P.eval t) 0 with h | h | h
    · right; left; rw [← hub, sign_neg h, sign_neg (htu.trans h)]
    · right; right; right
      refine ⟨by rw [h, sign_zero], ?_, ?_⟩
      · rw [← hsa, sign_pos (h ▸ hst)]
      · rw [← hub, sign_neg (h ▸ htu)]
    · left; rw [← hsa, sign_pos h, sign_pos (h.trans hst)]

lemma realize {J : Set ℝ} (hJ : ∀ s ∈ J, ∀ u ∈ J, ∀ t, s ≤ t → t ≤ u → t ∈ J)
    {P : ℝ[X]} {a b σ : SignType} (ha : LeftEnd J P a) (hb : RightEnd J P b)
    (h : σ = a ∨ σ = b ∨ (σ = 0 ∧ a = -1 ∧ b = 1) ∨ (σ = 0 ∧ a = 1 ∧ b = -1)) :
    ∃ t ∈ J, SignType.sign (P.eval t) = σ := by
  obtain ⟨s₀, hs₀, hs⟩ := ha
  obtain ⟨u₀, hu₀, hu⟩ := hb
  have hsa := hs s₀ hs₀ le_rfl
  have hub := hu u₀ hu₀ le_rfl
  rcases h with rfl | rfl | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨s₀, hs₀, hsa⟩
  · exact ⟨u₀, hu₀, hub⟩
  · have hle : s₀ ≤ u₀ := by
      by_contra hc
      push Not at hc
      have := hs u₀ hu₀ hc.le
      rw [hub] at this
      exact absurd this (by decide)
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hle P.continuous.continuousOn
      (show (0 : ℝ) ∈ Icc (P.eval s₀) (P.eval u₀) from
        ⟨(sign_eq_neg_one_iff.mp hsa).le, (sign_eq_one_iff.mp hub).le⟩)
    exact ⟨t, hJ s₀ hs₀ u₀ hu₀ t ht.1 ht.2, by simp only at ht0; rw [ht0, sign_zero]⟩
  · have hle : s₀ ≤ u₀ := by
      by_contra hc
      push Not at hc
      have := hs u₀ hu₀ hc.le
      rw [hub] at this
      exact absurd this (by decide)
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hle P.continuous.continuousOn
      (show (0 : ℝ) ∈ Icc (P.eval u₀) (P.eval s₀) from
        ⟨(sign_eq_neg_one_iff.mp hub).le, (sign_eq_one_iff.mp hsa).le⟩)
    exact ⟨t, hJ s₀ hs₀ u₀ hu₀ t ht.1 ht.2, by simp only at ht0; rw [ht0, sign_zero]⟩

structure Good {ι κ : Type} (G₁ G₂ : ι → ℝ[X]) (P₁ P₂ : ℝ[X]) (H₁ H₂ : ι ⊕ κ → ℝ[X])
    (d : ι → ι) (j₀ : ι) (r : ι → ι ⊕ κ) : Prop where
  hG₁ : ∀ i, H₁ (Sum.inl i) = G₁ i
  hG₂ : ∀ i, H₂ (Sum.inl i) = G₂ i
  hd₁ : ∀ i, G₁ (d i) = derivative (G₁ i)
  hd₂ : ∀ i, G₂ (d i) = derivative (G₂ i)
  hP₁ : G₁ j₀ = derivative P₁
  hP₂ : G₂ j₀ = derivative P₂
  hz : ∀ i, G₁ i = 0 ↔ G₂ i = 0
  hdeg : ∀ i, (G₁ i).natDegree = (G₂ i).natDegree
  hlc : ∀ i, SignType.sign (G₁ i).leadingCoeff = SignType.sign (G₂ i).leadingCoeff
  hPdeg : P₁.natDegree = P₂.natDegree
  hPlc : SignType.sign P₁.leadingCoeff = SignType.sign P₂.leadingCoeff
  hr₁ : ∀ q t, G₁ q ≠ 0 → (G₁ q).eval t = 0 →
    SignType.sign (P₁.eval t) = SignType.sign ((H₁ (r q)).eval t)
  hr₂ : ∀ q t, G₂ q ≠ 0 → (G₂ q).eval t = 0 →
    SignType.sign (P₂.eval t) = SignType.sign ((H₂ (r q)).eval t)
  hreal : ∀ t₁, ∃ t₂, ∀ h, SignType.sign ((H₁ h).eval t₁) = SignType.sign ((H₂ h).eval t₂)

lemma Good.signs_at {ι κ : Type} {G₁ G₂ : ι → ℝ[X]} {P₁ P₂ : ℝ[X]} {H₁ H₂ : ι ⊕ κ → ℝ[X]}
    {d : ι → ι} {j₀ : ι} {r : ι → ι ⊕ κ}
    (hg : Good G₁ G₂ P₁ P₂ H₁ H₂ d j₀ r) (c₁ : ℝ) :
    ∃ c₂, (∀ i, SignType.sign ((G₁ i).eval c₁) = SignType.sign ((G₂ i).eval c₂)) ∧
      ((∃ q, G₁ q ≠ 0 ∧ (G₁ q).eval c₁ = 0) →
        SignType.sign (P₁.eval c₁) = SignType.sign (P₂.eval c₂)) := by
  obtain ⟨c₂, hc⟩ := hg.hreal c₁
  have hG : ∀ i, SignType.sign ((G₁ i).eval c₁) = SignType.sign ((G₂ i).eval c₂) := fun i => by
    rw [← hg.hG₁, ← hg.hG₂]; exact hc (Sum.inl i)
  refine ⟨c₂, hG, fun ⟨q, hq, hq0⟩ => ?_⟩
  have hq2 : (G₂ q).eval c₂ = 0 := sign_eq_zero_iff.mp (by rw [← hG q, hq0, sign_zero])
  rw [hg.hr₁ q c₁ hq hq0, hg.hr₂ q c₂ ((hg.hz q).not.mp hq) hq2, hc]

lemma Good.left_end {ι κ : Type} [Finite ι] {G₁ G₂ : ι → ℝ[X]} {P₁ P₂ : ℝ[X]}
    {H₁ H₂ : ι ⊕ κ → ℝ[X]} {d : ι → ι} {j₀ : ι} {r : ι → ι ⊕ κ}
    (hg : Good G₁ G₂ P₁ P₂ H₁ H₂ d j₀ r) {t₁ : ℝ}
    (hB : ∀ q, G₁ q ≠ 0 → (G₁ q).eval t₁ ≠ 0) :
    ∃ a, LeftEnd (Cell G₁ (fun i => SignType.sign ((G₁ i).eval t₁))) P₁ a ∧
      LeftEnd (Cell G₂ (fun i => SignType.sign ((G₁ i).eval t₁))) P₂ a := by
  set τ := fun i => SignType.sign ((G₁ i).eval t₁)
  have conv₁ := cell_conn G₁ d hg.hd₁ τ
  have conv₂ := cell_conn G₂ d hg.hd₂ τ
  have ht₁ : t₁ ∈ Cell G₁ τ := fun i => rfl
  by_cases hbdd : BddBelow (Cell G₁ τ)
  · set α := sInf (Cell G₁ τ)
    have hne : (Cell G₁ τ).Nonempty := ⟨t₁, ht₁⟩
    have hαle : ∀ s ∈ Cell G₁ τ, α ≤ s := fun s hs => csInf_le hbdd hs
    have hIoc : ∀ t, α < t → t ≤ t₁ → t ∈ Cell G₁ τ := by
      intro t hαt' htt
      obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne hαt'
      exact conv₁ s hs t₁ ht₁ t hst.le htt
    have hαJ : α ∉ Cell G₁ τ := by
      intro hα
      have hev : ∀ᶠ t in 𝓝 α, t ∈ Cell G₁ τ := by
        refine eventually_all.mpr fun i => ?_
        by_cases hG : G₁ i = 0
        · exact Eventually.of_forall fun t => by simp [τ, hG]
        · have hne0 : (G₁ i).eval α ≠ 0 := by
            intro h0
            have := hα i
            rw [h0, sign_zero] at this
            exact hB i hG (sign_eq_zero_iff.mp this.symm)
          have := ev_nhds_sign hne0
          rw [hα i] at this
          exact this
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
      have hm : α - ε / 2 ∈ Cell G₁ τ := hball (by
        rw [Real.dist_eq, show α - ε / 2 - α = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
        linarith)
      have := hαle _ hm
      linarith
    have hαlt : α < t₁ := lt_of_le_of_ne (hαle _ ht₁) (fun h => hαJ (h ▸ ht₁))
    have hright : ∀ᶠ t in 𝓝[>] α, t ∈ Cell G₁ τ := by
      filter_upwards [Ioo_mem_nhdsGT hαlt] with t ht using hIoc t ht.1 ht.2.le
    obtain ⟨q, hq, hq0⟩ : ∃ q, G₁ q ≠ 0 ∧ (G₁ q).eval α = 0 := by
      by_contra hcon
      push Not at hcon
      apply hαJ
      intro i
      by_cases hG : G₁ i = 0
      · simp [τ, hG]
      · have h1 := (ev_nhds_sign (hcon i hG)).filter_mono (nhdsWithin_le_nhds (s := Ioi α))
        obtain ⟨t, h2, h3⟩ := (h1.and hright).exists
        rw [← h2, h3 i]
    obtain ⟨α₂, hGα, hPα⟩ := hg.signs_at α
    have hPα := hPα ⟨q, hq, hq0⟩
    have hrs := rs_transfer G₁ G₂ d hg.hd₁ hg.hd₂ (fun i => (hg.hz i).mp) hGα
    have hright₂ : ∀ᶠ t in 𝓝[>] α₂, t ∈ Cell G₂ τ := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨s, hs₁, hs₂⟩ := hrs i
      have : s = τ i := by
        obtain ⟨t, h1, h2⟩ := (hs₁.and hright).exists
        rw [← h1, h2 i]
      rw [← this]
      exact hs₂
    have hα₂J : α₂ ∉ Cell G₂ τ := fun h => hαJ (fun i => by rw [hGα i]; exact h i)
    obtain ⟨a, ha₁, ha₂⟩ : ∃ a, (∀ᶠ t in 𝓝[>] α, SignType.sign (P₁.eval t) = a) ∧
        (∀ᶠ t in 𝓝[>] α₂, SignType.sign (P₂.eval t) = a) := by
      by_cases h0 : P₁.eval α = 0
      · have h0' : P₂.eval α₂ = 0 := sign_eq_zero_iff.mp (by rw [← hPα, h0, sign_zero])
        obtain ⟨s, hs₁, hs₂⟩ := hrs j₀
        exact ⟨s, rs_deriv h0 (by rw [← hg.hP₁]; exact hs₁),
          rs_deriv h0' (by rw [← hg.hP₂]; exact hs₂)⟩
      · have h0' : P₂.eval α₂ ≠ 0 := fun h => h0 (sign_eq_zero_iff.mp (by rw [hPα, h, sign_zero]))
        refine ⟨_, (ev_nhds_sign h0).filter_mono nhdsWithin_le_nhds, ?_⟩
        rw [hPα]
        exact (ev_nhds_sign h0').filter_mono nhdsWithin_le_nhds
    refine ⟨a, ?_, ?_⟩
    · obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ha₁.and hright)
      have hu' : α < u := hu
      have hm : α < min u t₁ := lt_min hu' hαlt
      refine ⟨(α + min u t₁) / 2, (hsub ⟨by linarith, by linarith [min_le_left u t₁]⟩).2,
        fun s hs hss => ?_⟩
      have hαs : α < s := lt_of_le_of_ne (hαle s hs) (fun h => hαJ (h ▸ hs))
      exact (hsub ⟨hαs, by linarith [min_le_left u t₁]⟩).1
    · obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ha₂.and hright₂)
      have hu' : α₂ < u := hu
      have hs₀ : (α₂ + u) / 2 ∈ Cell G₂ τ := (hsub ⟨by linarith, by linarith⟩).2
      refine ⟨(α₂ + u) / 2, hs₀, fun s hs hss => ?_⟩
      have hαs : α₂ < s := by
        by_contra hcon
        push Not at hcon
        exact hα₂J (conv₂ s hs _ hs₀ α₂ hcon (by linarith))
      exact (hsub ⟨hαs, by linarith⟩).1
  · have hall : ∀ t ≤ t₁, t ∈ Cell G₁ τ := by
      intro t ht
      rw [not_bddBelow_iff] at hbdd
      obtain ⟨s, hs, hst⟩ := hbdd t
      exact conv₁ s hs t₁ ht₁ t hst.le ht
    have hbot₁ : ∀ᶠ t in atBot, t ∈ Cell G₁ τ := eventually_atBot.mpr ⟨t₁, hall⟩
    have hbot₂ : ∀ᶠ t in atBot, t ∈ Cell G₂ τ := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨s, hs₁, hs₂⟩ := atBot_transfer (hg.hdeg i) (hg.hlc i)
      have : s = τ i := by
        obtain ⟨t, h1, h2⟩ := (hs₁.and hbot₁).exists
        rw [← h1, h2 i]
      rw [← this]
      exact hs₂
    obtain ⟨a, ha₁, ha₂⟩ := atBot_transfer hg.hPdeg hg.hPlc
    refine ⟨a, ?_, ?_⟩
    · obtain ⟨T, hT⟩ := eventually_atBot.mp (ha₁.and hbot₁)
      exact ⟨min T t₁, hall _ (min_le_right _ _),
        fun s hs hss => (hT s (hss.trans (min_le_left _ _))).1⟩
    · obtain ⟨T, hT⟩ := eventually_atBot.mp (ha₂.and hbot₂)
      exact ⟨T, (hT T le_rfl).2, fun s hs hss => (hT s hss).1⟩

lemma Good.right_end {ι κ : Type} [Finite ι] {G₁ G₂ : ι → ℝ[X]} {P₁ P₂ : ℝ[X]}
    {H₁ H₂ : ι ⊕ κ → ℝ[X]} {d : ι → ι} {j₀ : ι} {r : ι → ι ⊕ κ}
    (hg : Good G₁ G₂ P₁ P₂ H₁ H₂ d j₀ r) {t₁ : ℝ}
    (hB : ∀ q, G₁ q ≠ 0 → (G₁ q).eval t₁ ≠ 0) :
    ∃ b, RightEnd (Cell G₁ (fun i => SignType.sign ((G₁ i).eval t₁))) P₁ b ∧
      RightEnd (Cell G₂ (fun i => SignType.sign ((G₁ i).eval t₁))) P₂ b := by
  set τ := fun i => SignType.sign ((G₁ i).eval t₁)
  have conv₁ := cell_conn G₁ d hg.hd₁ τ
  have conv₂ := cell_conn G₂ d hg.hd₂ τ
  have ht₁ : t₁ ∈ Cell G₁ τ := fun i => rfl
  by_cases hbdd : BddAbove (Cell G₁ τ)
  · set β := sSup (Cell G₁ τ)
    have hne : (Cell G₁ τ).Nonempty := ⟨t₁, ht₁⟩
    have hβle : ∀ s ∈ Cell G₁ τ, s ≤ β := fun s hs => le_csSup hbdd hs
    have hIco : ∀ t, t < β → t₁ ≤ t → t ∈ Cell G₁ τ := by
      intro t htβ htt
      obtain ⟨s, hs, hst⟩ := exists_lt_of_lt_csSup hne htβ
      exact conv₁ t₁ ht₁ s hs t htt hst.le
    have hβJ : β ∉ Cell G₁ τ := by
      intro hβ
      have hev : ∀ᶠ t in 𝓝 β, t ∈ Cell G₁ τ := by
        refine eventually_all.mpr fun i => ?_
        by_cases hG : G₁ i = 0
        · exact Eventually.of_forall fun t => by simp [τ, hG]
        · have hne0 : (G₁ i).eval β ≠ 0 := by
            intro h0
            have := hβ i
            rw [h0, sign_zero] at this
            exact hB i hG (sign_eq_zero_iff.mp this.symm)
          have := ev_nhds_sign hne0
          rw [hβ i] at this
          exact this
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
      have hm : β + ε / 2 ∈ Cell G₁ τ := hball (by
        rw [Real.dist_eq, show β + ε / 2 - β = ε / 2 by ring, abs_of_pos (by linarith)]
        linarith)
      have := hβle _ hm
      linarith
    have hβlt : t₁ < β := lt_of_le_of_ne (hβle _ ht₁) (fun h => hβJ (h ▸ ht₁))
    have hleft : ∀ᶠ t in 𝓝[<] β, t ∈ Cell G₁ τ := by
      filter_upwards [Ioo_mem_nhdsLT hβlt] with t ht using hIco t ht.2 ht.1.le
    obtain ⟨q, hq, hq0⟩ : ∃ q, G₁ q ≠ 0 ∧ (G₁ q).eval β = 0 := by
      by_contra hcon
      push Not at hcon
      apply hβJ
      intro i
      by_cases hG : G₁ i = 0
      · simp [τ, hG]
      · have h1 := (ev_nhds_sign (hcon i hG)).filter_mono (nhdsWithin_le_nhds (s := Iio β))
        obtain ⟨t, h2, h3⟩ := (h1.and hleft).exists
        rw [← h2, h3 i]
    obtain ⟨β₂, hGβ, hPβ⟩ := hg.signs_at β
    have hPβ := hPβ ⟨q, hq, hq0⟩
    have hls := ls_transfer G₁ G₂ d hg.hd₁ hg.hd₂ (fun i => (hg.hz i).mp) hGβ
    have hleft₂ : ∀ᶠ t in 𝓝[<] β₂, t ∈ Cell G₂ τ := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨s, hs₁, hs₂⟩ := hls i
      have : s = τ i := by
        obtain ⟨t, h1, h2⟩ := (hs₁.and hleft).exists
        rw [← h1, h2 i]
      rw [← this]
      exact hs₂
    have hβ₂J : β₂ ∉ Cell G₂ τ := fun h => hβJ (fun i => by rw [hGβ i]; exact h i)
    obtain ⟨b, hb₁, hb₂⟩ : ∃ b, (∀ᶠ t in 𝓝[<] β, SignType.sign (P₁.eval t) = b) ∧
        (∀ᶠ t in 𝓝[<] β₂, SignType.sign (P₂.eval t) = b) := by
      by_cases h0 : P₁.eval β = 0
      · have h0' : P₂.eval β₂ = 0 := sign_eq_zero_iff.mp (by rw [← hPβ, h0, sign_zero])
        obtain ⟨s, hs₁, hs₂⟩ := hls j₀
        exact ⟨-s, ls_deriv h0 (by rw [← hg.hP₁]; exact hs₁),
          ls_deriv h0' (by rw [← hg.hP₂]; exact hs₂)⟩
      · have h0' : P₂.eval β₂ ≠ 0 := fun h => h0 (sign_eq_zero_iff.mp (by rw [hPβ, h, sign_zero]))
        refine ⟨_, (ev_nhds_sign h0).filter_mono nhdsWithin_le_nhds, ?_⟩
        rw [hPβ]
        exact (ev_nhds_sign h0').filter_mono nhdsWithin_le_nhds
    refine ⟨b, ?_, ?_⟩
    · obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hb₁.and hleft)
      have hl' : l < β := hl
      have hm : max l t₁ < β := max_lt hl' hβlt
      refine ⟨(β + max l t₁) / 2, (hsub ⟨by linarith [le_max_left l t₁], by linarith⟩).2,
        fun s hs hss => ?_⟩
      have hsβ : s < β := lt_of_le_of_ne (hβle s hs) (fun h => hβJ (h ▸ hs))
      exact (hsub ⟨by linarith [le_max_left l t₁], hsβ⟩).1
    · obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hb₂.and hleft₂)
      have hl' : l < β₂ := hl
      have hs₀ : (β₂ + l) / 2 ∈ Cell G₂ τ := (hsub ⟨by linarith, by linarith⟩).2
      refine ⟨(β₂ + l) / 2, hs₀, fun s hs hss => ?_⟩
      have hsβ : s < β₂ := by
        by_contra hcon
        push Not at hcon
        exact hβ₂J (conv₂ _ hs₀ s hs β₂ (by linarith) hcon)
      exact (hsub ⟨by linarith, hsβ⟩).1
  · have hall : ∀ t ≥ t₁, t ∈ Cell G₁ τ := by
      intro t ht
      rw [not_bddAbove_iff] at hbdd
      obtain ⟨s, hs, hst⟩ := hbdd t
      exact conv₁ t₁ ht₁ s hs t ht hst.le
    have htop₁ : ∀ᶠ t in atTop, t ∈ Cell G₁ τ := eventually_atTop.mpr ⟨t₁, hall⟩
    have htop₂ : ∀ᶠ t in atTop, t ∈ Cell G₂ τ := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨s, hs₁, hs₂⟩ := atTop_transfer (hg.hlc i)
      have : s = τ i := by
        obtain ⟨t, h1, h2⟩ := (hs₁.and htop₁).exists
        rw [← h1, h2 i]
      rw [← this]
      exact hs₂
    obtain ⟨b, hb₁, hb₂⟩ := atTop_transfer hg.hPlc
    refine ⟨b, ?_, ?_⟩
    · obtain ⟨T, hT⟩ := eventually_atTop.mp (hb₁.and htop₁)
      exact ⟨max T t₁, hall _ (le_max_right _ _),
        fun s hs hss => (hT s ((le_max_left _ _).trans hss)).1⟩
    · obtain ⟨T, hT⟩ := eventually_atTop.mp (hb₂.and htop₂)
      exact ⟨T, (hT T le_rfl).2, fun s hs hss => (hT s hss).1⟩

lemma Good.transfer {ι κ : Type} [Finite ι] {G₁ G₂ : ι → ℝ[X]} {P₁ P₂ : ℝ[X]}
    {H₁ H₂ : ι ⊕ κ → ℝ[X]} {d : ι → ι} {j₀ : ι} {r : ι → ι ⊕ κ}
    (hg : Good G₁ G₂ P₁ P₂ H₁ H₂ d j₀ r) (t₁ : ℝ) :
    ∃ t₂, (∀ i, SignType.sign ((G₂ i).eval t₂) = SignType.sign ((G₁ i).eval t₁)) ∧
      SignType.sign (P₂.eval t₂) = SignType.sign (P₁.eval t₁) := by
  by_cases hA : ∃ q, G₁ q ≠ 0 ∧ (G₁ q).eval t₁ = 0
  · obtain ⟨t₂, hG, hP⟩ := hg.signs_at t₁
    exact ⟨t₂, fun i => (hG i).symm, (hP hA).symm⟩
  · push Not at hA
    set τ := fun i => SignType.sign ((G₁ i).eval t₁)
    obtain ⟨a, ha₁, ha₂⟩ := hg.left_end hA
    obtain ⟨b, hb₁, hb₂⟩ := hg.right_end hA
    have hP' : ∀ t ∈ Cell G₁ τ, SignType.sign (P₁.derivative.eval t) = τ j₀ :=
      fun t ht => by rw [← hg.hP₁]; exact ht j₀
    have key := mono_analysis (cell_conn G₁ d hg.hd₁ τ) hP' ha₁ hb₁
      (show t₁ ∈ Cell G₁ τ from fun i => rfl)
    obtain ⟨t₂, ht₂, hs⟩ := realize (cell_conn G₂ d hg.hd₂ τ) ha₂ hb₂ key
    exact ⟨t₂, ht₂, hs⟩

lemma coeff_data {Q₁ Q₂ : ℝ[X]}
    (h : ∀ j, SignType.sign (Q₁.coeff j) = SignType.sign (Q₂.coeff j)) :
    (Q₁ = 0 ↔ Q₂ = 0) ∧ Q₁.natDegree = Q₂.natDegree ∧
      SignType.sign Q₁.leadingCoeff = SignType.sign Q₂.leadingCoeff := by
  have hz : ∀ j, Q₁.coeff j = 0 ↔ Q₂.coeff j = 0 := fun j => by
    rw [← sign_eq_zero_iff, h j, sign_eq_zero_iff]
  have hdeg : Q₁.natDegree = Q₂.natDegree := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hz]
      exact coeff_eq_zero_of_natDegree_lt hN
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [← hz]
      exact coeff_eq_zero_of_natDegree_lt hN
  refine ⟨⟨fun h0 => ?_, fun h0 => ?_⟩, hdeg, ?_⟩
  · ext j; rw [coeff_zero, ← hz, h0, coeff_zero]
  · ext j; rw [coeff_zero, hz, h0, coeff_zero]
  · rw [leadingCoeff, leadingCoeff, hdeg, h]

noncomputable def truncP {R : Type} [Semiring R] (Q : R[X]) (k : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (k + 1), monomial j (Q.coeff j)

lemma coeff_truncP {R : Type} [Semiring R] (Q : R[X]) (k j : ℕ) :
    (truncP Q k).coeff j = if j ≤ k then Q.coeff j else 0 := by
  simp only [truncP, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp

noncomputable def remP {R : Type} [CommRing R] (P Q : R[X]) (k : ℕ) : R[X] :=
  C (Q.coeff k ^ 2) * P - C (Q.coeff k * P.leadingCoeff) * (X ^ (P.natDegree - k) * truncP Q k)

lemma natDegree_remP {R : Type} [CommRing R] (P Q : R[X]) (k : ℕ) (hk : k ≤ P.natDegree)
    (hP : P.natDegree ≠ 0) : (remP P Q k).natDegree < P.natDegree := by
  have : (remP P Q k).natDegree ≤ P.natDegree - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    simp only [remP, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_truncP]
    by_cases hNd : N = P.natDegree
    · rw [if_pos (by omega), if_pos (by omega), show N - (P.natDegree - k) = k by omega, hNd]
      rw [leadingCoeff]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (p := P) (show P.natDegree < N by omega), if_pos (by omega),
        if_neg (by omega)]
      ring
  omega

lemma map_truncP {R : Type} [CommRing R] (φ : R →+* ℝ) (Q : R[X]) :
    (truncP Q (Q.map φ).natDegree).map φ = Q.map φ := by
  ext j
  rw [coeff_map, coeff_truncP]
  split_ifs with h
  · rw [coeff_map]
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

lemma sign_remP {R : Type} [CommRing R] (φ : R →+* ℝ) (P Q : R[X]) (hQ : Q.map φ ≠ 0) (t : ℝ)
    (ht : (Q.map φ).eval t = 0) :
    SignType.sign ((P.map φ).eval t) =
      SignType.sign (((remP P Q (Q.map φ).natDegree).map φ).eval t) := by
  have hc : φ (Q.coeff (Q.map φ).natDegree) ≠ 0 := by
    rw [← coeff_map]
    exact leadingCoeff_ne_zero.mpr hQ
  have hmt := map_truncP φ Q
  simp only [remP, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, hmt, eval_sub, eval_mul, eval_C, eval_pow, eval_X, ht, mul_zero, sub_zero,
    map_pow]
  rw [sign_mul, sign_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))), one_mul]

noncomputable def spec {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ) (y : V → ℝ) :
    MvPolynomial V K →+* ℝ := MvPolynomial.eval₂Hom f y

lemma spec_apply {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ) (y : V → ℝ)
    (p : MvPolynomial V K) : spec f y p = MvPolynomial.eval₂ f y p := rfl

def RealSet {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ)
    {ι : Type} (F : ι → Polynomial (MvPolynomial V K)) (σ : ι → SignType) :
    Set (V → ℝ) :=
  {y | ∃ t : ℝ, ∀ i, SignType.sign (((F i).map (spec f y)).eval t) = σ i}

lemma map_coeff_signs {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ)
    {Q : Polynomial (MvPolynomial V K)} {D : ℕ} (hQ : Q.natDegree ≤ D)
    {y₁ y₂ : V → ℝ}
    (h : ∀ j : Fin (D + 1), SignType.sign (spec f y₁ (Q.coeff j)) =
      SignType.sign (spec f y₂ (Q.coeff j))) (j : ℕ) :
    SignType.sign ((Q.map (spec f y₁)).coeff j) = SignType.sign ((Q.map (spec f y₂)).coeff j) := by
  rw [coeff_map, coeff_map]
  by_cases hj : j ≤ D
  · exact h ⟨j, by omega⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), (spec f y₁).map_zero, (spec f y₂).map_zero]

noncomputable def Gfam {K : Type} [CommRing K] {V ι : Type} [DecidableEq ι]
    (F : ι → Polynomial (MvPolynomial V K)) (i₀ : ι) : ι → Polynomial (MvPolynomial V K) :=
  fun i => if i = i₀ then 0 else F i

def dG {ι : Type} [DecidableEq ι] (dF : ι → ι) (i₀ : ι) : ι → ι :=
  fun i => if i = i₀ then i₀ else dF i

def dR (M : ℕ) (j : Fin (M + 2)) : Fin (M + 2) := ⟨min (j.val + 1) (M + 1), by omega⟩

noncomputable def Hfam {K : Type} [CommRing K] {V ι : Type} [DecidableEq ι]
    (F : ι → Polynomial (MvPolynomial V K)) (i₀ : ι) (M : ℕ) :
    ι ⊕ (ι × Fin (M + 1) × Fin (M + 2)) → Polynomial (MvPolynomial V K) :=
  Sum.elim (Gfam F i₀) (fun x => derivative^[x.2.2.val] (remP (F i₀) (Gfam F i₀ x.1) x.2.1.val))

def dH {ι : Type} [DecidableEq ι] (dF : ι → ι) (i₀ : ι) (M : ℕ) :
    ι ⊕ (ι × Fin (M + 1) × Fin (M + 2)) → ι ⊕ (ι × Fin (M + 1) × Fin (M + 2)) :=
  Sum.elim (fun i => Sum.inl (dG dF i₀ i)) (fun x => Sum.inr (x.1, x.2.1, dR M x.2.2))

lemma dF_ne {K : Type} [CommRing K] {V ι : Type}
    {F : ι → Polynomial (MvPolynomial V K)} {dF : ι → ι} {M : ℕ} {i₀ : ι}
    (hdF : ∀ i, F (dF i) = derivative (F i)) (hM : ∀ i, (F i).natDegree ≤ M)
    (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0) (i : ι) : dF i ≠ i₀ := by
  intro h
  have h1 := natDegree_derivative_le (F i)
  rw [← hdF i, h, hi₀] at h1
  have := hM i
  omega

lemma Gfam_closed {K : Type} [CommRing K] {V ι : Type} [DecidableEq ι]
    {F : ι → Polynomial (MvPolynomial V K)} {dF : ι → ι} {M : ℕ} {i₀ : ι}
    (hdF : ∀ i, F (dF i) = derivative (F i)) (hM : ∀ i, (F i).natDegree ≤ M)
    (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0) (i : ι) :
    Gfam F i₀ (dG dF i₀ i) = derivative (Gfam F i₀ i) := by
  unfold Gfam dG
  by_cases hi : i = i₀
  · simp [hi]
  · rw [if_neg hi, if_neg hi, if_neg (dF_ne hdF hM hi₀ hM0 i), hdF]

lemma Hfam_closed {K : Type} [CommRing K] {V ι : Type} [DecidableEq ι]
    {F : ι → Polynomial (MvPolynomial V K)} {dF : ι → ι} {M : ℕ} {i₀ : ι}
    (hdF : ∀ i, F (dF i) = derivative (F i)) (hM : ∀ i, (F i).natDegree ≤ M)
    (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0) (h : ι ⊕ (ι × Fin (M + 1) × Fin (M + 2))) :
    Hfam F i₀ M (dH dF i₀ M h) = derivative (Hfam F i₀ M h) := by
  rcases h with i | ⟨q, k, j⟩
  · exact Gfam_closed hdF hM hi₀ hM0 i
  · simp only [Hfam, dH, Sum.elim_inr, dR]
    have hR : (remP (F i₀) (Gfam F i₀ q) k.val).natDegree < M + 1 := by
      have := natDegree_remP (F i₀) (Gfam F i₀ q) k.val (by rw [hi₀]; omega) (by rw [hi₀]; exact hM0)
      omega
    by_cases hj : j.val + 1 ≤ M + 1
    · rw [min_eq_left hj, Function.iterate_succ_apply']
    · have hj' : j.val = M + 1 := by omega
      rw [min_eq_right (by omega), hj', iterate_derivative_eq_zero hR, derivative_zero]

lemma Hfam_deg {K : Type} [CommRing K] {V ι : Type} [DecidableEq ι]
    {F : ι → Polynomial (MvPolynomial V K)} {M : ℕ} {i₀ : ι}
    (hM : ∀ i, (F i).natDegree ≤ M) (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0)
    (h : ι ⊕ (ι × Fin (M + 1) × Fin (M + 2))) :
    (Hfam F i₀ M h).natDegree ≤ M ∧ (h.isRight → (Hfam F i₀ M h).natDegree < M) := by
  rcases h with i | ⟨q, k, j⟩
  · refine ⟨?_, by simp⟩
    simp only [Hfam, Sum.elim_inl, Gfam]
    split_ifs
    · simp
    · exact hM i
  · simp only [Hfam, Sum.elim_inr]
    have h1 := natDegree_iterate_derivative (remP (F i₀) (Gfam F i₀ q) k.val) j.val
    have h2 := natDegree_remP (F i₀) (Gfam F i₀ q) k.val (by rw [hi₀]; omega) (by rw [hi₀]; exact hM0)
    rw [hi₀] at h2
    constructor
    · omega
    · intro _; omega

lemma count_le_card {K : Type} [CommRing K] {V ι : Type} [Fintype ι]
    (F : ι → Polynomial (MvPolynomial V K)) (M : ℕ) :
    (∑ i, if (F i).natDegree = M then 1 else 0) ≤ Fintype.card ι := by
  calc (∑ i, if (F i).natDegree = M then 1 else 0) ≤ ∑ _i : ι, 1 :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = Fintype.card ι := by simp

lemma Hfam_count {K : Type} [CommRing K] {V ι : Type} [Fintype ι] [DecidableEq ι]
    {F : ι → Polynomial (MvPolynomial V K)} {M : ℕ} {i₀ : ι}
    (hM : ∀ i, (F i).natDegree ≤ M) (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0) :
    (∑ h, if (Hfam F i₀ M h).natDegree = M then 1 else 0) + 1 =
      ∑ i, if (F i).natDegree = M then 1 else 0 := by
  rw [Fintype.sum_sum_type]
  have h2 : (∑ x : ι × Fin (M + 1) × Fin (M + 2),
      if (Hfam F i₀ M (Sum.inr x)).natDegree = M then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hx := (Hfam_deg hM hi₀ hM0 (Sum.inr x)).2 rfl
    rw [if_neg hx.ne]
  rw [h2, add_zero,
    Fintype.sum_eq_add_sum_subtype_ne
      (fun i => if (Hfam F i₀ M (Sum.inl i)).natDegree = M then 1 else 0) i₀,
    Fintype.sum_eq_add_sum_subtype_ne (fun i => if (F i).natDegree = M then 1 else 0) i₀]
  have e1 : (if (Hfam F i₀ M (Sum.inl i₀)).natDegree = M then 1 else 0) = 0 := by
    simp [Hfam, Gfam, Ne.symm hM0]
  have e2 : ∀ i : {i // i ≠ i₀}, (if (Hfam F i₀ M (Sum.inl i.1)).natDegree = M then 1 else 0) =
      (if (F i.1).natDegree = M then 1 else 0) := by
    intro i
    simp [Hfam, Gfam, i.2]
  simp only [e1, e2, if_pos hi₀]
  omega

lemma base_case {K : Type} [CommRing K] {V ι : Type} [Fintype ι]
    (f : K →+* ℝ) (F : ι → Polynomial (MvPolynomial V K)) (hF : ∀ i, (F i).natDegree = 0)
    (σ : ι → SignType) : SAK f (RealSet f F σ) := by
  have : RealSet f F σ =
      {y | (fun i => SignType.sign (MvPolynomial.eval₂ f y ((F i).coeff 0))) ∈ ({σ} : Set _)} := by
    ext y
    simp only [RealSet, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨t, ht⟩
      funext i
      rw [← ht i, eq_C_of_natDegree_eq_zero (hF i)]
      simp [spec_apply]
    · intro h
      refine ⟨0, fun i => ?_⟩
      rw [← h, eq_C_of_natDegree_eq_zero (hF i)]
      simp [spec_apply]
  rw [this]
  exact SAK.of_signs _ _

lemma step {K : Type} [CommRing K] {V ι : Type} [Fintype ι] [DecidableEq ι]
    (f : K →+* ℝ) {F : ι → Polynomial (MvPolynomial V K)} {dF : ι → ι} {M : ℕ} {i₀ : ι}
    (hdF : ∀ i, F (dF i) = derivative (F i)) (hM : ∀ i, (F i).natDegree ≤ M)
    (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0)
    (ih : ∀ σ', SAK f (RealSet f (Hfam F i₀ M) σ')) (σ : ι → SignType) :
    SAK f (RealSet f F σ) := by
  classical
  set G := Gfam F i₀
  set P := F i₀
  set H := Hfam F i₀ M
  have hGdeg : ∀ q, (G q).natDegree ≤ M := fun q => by
    simp only [G, Gfam]; split_ifs
    · simp
    · exact hM q
  let g : (V → ℝ) → Set (ι ⊕ (ι × Fin (M + 1) × Fin (M + 2)) → SignType) ×
      (ι × Fin (M + 1) → SignType) × (Fin (M + 1) → SignType) :=
    fun y => ({τ | y ∈ RealSet f H τ},
      fun x => SignType.sign (MvPolynomial.eval₂ f y ((G x.1).coeff x.2)),
      fun j => SignType.sign (MvPolynomial.eval₂ f y (P.coeff j)))
  refine SAK.of_fibers g ?_ _ ?_
  · rintro ⟨W, v, w⟩
    have hfib : {y | g y = (W, v, w)} =
        ((⋂ τ, (if τ ∈ W then RealSet f H τ else (RealSet f H τ)ᶜ)) ∩
          {y | (fun x : ι × Fin (M + 1) =>
            SignType.sign (MvPolynomial.eval₂ f y ((G x.1).coeff x.2))) ∈ ({v} : Set _)}) ∩
          {y | (fun j : Fin (M + 1) =>
            SignType.sign (MvPolynomial.eval₂ f y (P.coeff j))) ∈ ({w} : Set _)} := by
      ext y
      simp only [g, mem_ofPred_eq, Prod.mk.injEq, mem_inter_iff, mem_iInter, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨fun τ => ?_, h2⟩, h3⟩
        split_ifs with hτ
        · rw [← h1] at hτ; exact hτ
        · intro hy; rw [← h1] at hτ; exact hτ hy
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨?_, h2, h3⟩
        ext τ
        simp only [mem_ofPred_eq]
        have := h1 τ
        split_ifs at this with hτ
        · exact ⟨fun _ => hτ, fun _ => this⟩
        · exact ⟨fun hy => absurd hy this, fun h => absurd h hτ⟩
    rw [hfib]
    refine ((SAK.iInter fun τ => ?_).inter (SAK.of_signs _ _)).inter (SAK.of_signs _ _)
    split_ifs
    · exact ih τ
    · exact (ih τ).compl
  · intro y₁ y₂ hy hy₁
    obtain ⟨t₁, ht₁⟩ := hy₁
    simp only [g, Prod.mk.injEq] at hy
    obtain ⟨hW, hv, hw⟩ := hy
    have hGc : ∀ q j, SignType.sign (((G q).map (spec f y₁)).coeff j) =
        SignType.sign (((G q).map (spec f y₂)).coeff j) := fun q =>
      map_coeff_signs f (hGdeg q) fun j => by
        simpa [spec_apply] using congrFun hv (q, j)
    have hPc : ∀ j, SignType.sign ((P.map (spec f y₁)).coeff j) =
        SignType.sign ((P.map (spec f y₂)).coeff j) :=
      map_coeff_signs f (hM i₀) fun j => by
        simpa [spec_apply] using congrFun hw j
    have hk : ∀ q, ((G q).map (spec f y₁)).natDegree < M + 1 := fun q =>
      Nat.lt_succ_of_le ((natDegree_map_le).trans (hGdeg q))
    have hgood : Good (fun i => (G i).map (spec f y₁)) (fun i => (G i).map (spec f y₂))
        (P.map (spec f y₁)) (P.map (spec f y₂))
        (fun h => (H h).map (spec f y₁)) (fun h => (H h).map (spec f y₂))
        (dG dF i₀) (dF i₀)
        (fun q => Sum.inr (q, ⟨((G q).map (spec f y₁)).natDegree, hk q⟩, 0)) := by
      refine
        { hG₁ := fun i => rfl
          hG₂ := fun i => rfl
          hd₁ := fun i => by
            rw [derivative_map, ← Gfam_closed hdF hM hi₀ hM0 i]
          hd₂ := fun i => by
            rw [derivative_map, ← Gfam_closed hdF hM hi₀ hM0 i]
          hP₁ := by
            simp only [G, Gfam, if_neg (dF_ne hdF hM hi₀ hM0 i₀)]
            rw [derivative_map, hdF]
          hP₂ := by
            simp only [G, Gfam, if_neg (dF_ne hdF hM hi₀ hM0 i₀)]
            rw [derivative_map, hdF]
          hz := fun i => (coeff_data (hGc i)).1
          hdeg := fun i => (coeff_data (hGc i)).2.1
          hlc := fun i => (coeff_data (hGc i)).2.2
          hPdeg := (coeff_data hPc).2.1
          hPlc := (coeff_data hPc).2.2
          hr₁ := fun q t hq ht => ?_
          hr₂ := fun q t hq ht => ?_
          hreal := fun t => ?_ }
      · show SignType.sign ((P.map (spec f y₁)).eval t) = SignType.sign
          (((remP P (G q) ((G q).map (spec f y₁)).natDegree).map (spec f y₁)).eval t)
        exact sign_remP (spec f y₁) P (G q) hq t ht
      · show SignType.sign ((P.map (spec f y₂)).eval t) = SignType.sign
          (((remP P (G q) ((G q).map (spec f y₁)).natDegree).map (spec f y₂)).eval t)
        rw [(coeff_data (hGc q)).2.1]
        exact sign_remP (spec f y₂) P (G q) hq t ht
      · have hmem : y₁ ∈ RealSet f H (fun h => SignType.sign (((H h).map (spec f y₁)).eval t)) :=
          ⟨t, fun h => rfl⟩
        have hmem' : (fun h => SignType.sign (((H h).map (spec f y₁)).eval t)) ∈
            {τ | y₁ ∈ RealSet f H τ} := hmem
        rw [hW] at hmem'
        obtain ⟨t₂, ht₂⟩ := hmem'
        exact ⟨t₂, fun h => (ht₂ h).symm⟩
    obtain ⟨t₂, hG2, hP2⟩ := hgood.transfer t₁
    refine ⟨t₂, fun i => ?_⟩
    by_cases hi : i = i₀
    · subst hi
      rw [← ht₁]
      exact hP2
    · have h1 := hG2 i
      simp only [G, Gfam, if_neg hi] at h1
      rw [← ht₁ i]
      exact h1

theorem claim {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ) (M : ℕ) :
    ∀ (c : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (F : ι → Polynomial (MvPolynomial V K)) (dF : ι → ι),
    (∀ i, F (dF i) = derivative (F i)) → (∀ i, (F i).natDegree ≤ M) →
    (∑ i, if (F i).natDegree = M then 1 else 0) ≤ c → ∀ σ, SAK f (RealSet f F σ) := by
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
  intro c
  induction c with
  | zero =>
    intro ι _ _ F dF hdF hM hc σ
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · exact base_case f F (fun i => Nat.le_zero.mp (hM i)) σ
    · have hlow : ∀ i, (F i).natDegree ≤ M - 1 := by
        intro i
        have h0 := Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hc) i (Finset.mem_univ i)
        have := hM i
        by_cases h : (F i).natDegree = M
        · rw [if_pos h] at h0; exact absurd h0 one_ne_zero
        · omega
      exact ihM (M - 1) (by omega) (Fintype.card ι) ι F dF hdF hlow (count_le_card F _) σ
  | succ c ihc =>
    intro ι _ _ F dF hdF hM hc σ
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · exact base_case f F (fun i => Nat.le_zero.mp (hM i)) σ
    by_cases hex : ∃ i₀, (F i₀).natDegree = M
    · obtain ⟨i₀, hi₀⟩ := hex
      refine step f hdF hM hi₀ hMpos.ne' (fun σ' => ?_) σ
      refine ihc _ (Hfam F i₀ M) (dH dF i₀ M) (Hfam_closed hdF hM hi₀ hMpos.ne')
        (fun h => (Hfam_deg hM hi₀ hMpos.ne' h).1) ?_ σ'
      have := Hfam_count hM hi₀ hMpos.ne'
      omega
    · push Not at hex
      have hlow : ∀ i, (F i).natDegree ≤ M - 1 := fun i => by
        have := hM i; have := hex i; omega
      exact ihM (M - 1) (by omega) (Fintype.card ι) ι F dF hdF hlow (count_le_card F _) σ

lemma realset_SAK {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → Polynomial (MvPolynomial V K))
    (σ : ι → SignType) : SAK f (RealSet f F σ) := by
  classical
  set D := Finset.univ.sup (fun i => (F i).natDegree)
  have hD : ∀ i, (F i).natDegree ≤ D := fun i =>
    Finset.le_sup (f := fun i => (F i).natDegree) (Finset.mem_univ i)
  let F' : ι × Fin (D + 2) → Polynomial (MvPolynomial V K) := fun x => derivative^[x.2.val] (F x.1)
  let dF' : ι × Fin (D + 2) → ι × Fin (D + 2) := fun x => (x.1, dR D x.2)
  have hdF' : ∀ x, F' (dF' x) = derivative (F' x) := by
    rintro ⟨i, j⟩
    simp only [F', dF', dR]
    by_cases hj : j.val + 1 ≤ D + 1
    · rw [min_eq_left hj, Function.iterate_succ_apply']
    · have hj' : j.val = D + 1 := by omega
      rw [min_eq_right (by omega), hj', iterate_derivative_eq_zero (by have := hD i; omega),
        derivative_zero]
  have hdeg' : ∀ x, (F' x).natDegree ≤ D := fun x =>
    (natDegree_iterate_derivative _ _).trans (by have := hD x.1; omega)
  have hall := fun σ' => claim f D (Fintype.card _) _ F' dF' hdF' hdeg' (count_le_card F' D) σ'
  have key : RealSet f F σ =
      ⋃ σ' : {σ' : ι × Fin (D + 2) → SignType // ∀ i, σ' (i, 0) = σ i}, RealSet f F' σ'.1 := by
    ext y
    simp only [mem_iUnion, RealSet, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨⟨fun x => SignType.sign (((F' x).map (spec f y)).eval t),
        fun i => by simpa [F'] using ht i⟩, t, fun x => rfl⟩
    · rintro ⟨⟨σ', hσ'⟩, t, ht⟩
      exact ⟨t, fun i => by rw [← hσ' i]; simpa [F'] using ht (i, 0)⟩
  rw [key]
  exact SAK.iUnion fun σ' => hall σ'.1

lemma exists_signs_SAK {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → Polynomial (MvPolynomial V K)) (W : Set (ι → SignType)) :
    SAK f {y | ∃ t : ℝ, (fun i => SignType.sign (((F i).map (spec f y)).eval t)) ∈ W} := by
  have key : {y | ∃ t : ℝ, (fun i => SignType.sign (((F i).map (spec f y)).eval t)) ∈ W} =
      ⋃ σ : W, RealSet f F σ.1 := by
    ext y
    simp only [mem_iUnion, RealSet, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨⟨_, ht⟩, t, fun i => rfl⟩
    · rintro ⟨⟨σ, hσ⟩, t, ht⟩
      refine ⟨t, ?_⟩
      have h1 : (fun i => SignType.sign (((F i).map (spec f y)).eval t)) = σ := funext ht
      rw [h1]
      exact hσ
  rw [key]
  exact SAK.iUnion fun σ => realset_SAK f F σ.1

lemma eval_map_aeval {K : Type} [CommRing K] {V U : Type} (f : K →+* ℝ)
    (g : U → Polynomial (MvPolynomial V K)) (p : MvPolynomial U K)
    (y : V → ℝ) (u : ℝ) :
    ((MvPolynomial.aeval g p).map (spec f y)).eval u =
      MvPolynomial.eval₂ f (fun v => ((g v).map (spec f y)).eval u) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [spec_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp]

lemma SAK_rename {K : Type} [CommRing K] (f : K →+* ℝ) {V V' : Type} (k : V' → V)
    {S : Set (V' → ℝ)} (h : SAK f S) :
    SAK f {y : V → ℝ | y ∘ k ∈ S} := by
  obtain ⟨κ, _, p, W, rfl⟩ := h
  refine ⟨κ, inferInstance, fun j => MvPolynomial.rename k (p j), W, ?_⟩
  ext y
  simp only [mem_ofPred_eq, MvPolynomial.eval₂_rename]

lemma proj_option {K : Type} [CommRing K] (f : K →+* ℝ) {V : Type} {S : Set (Option V → ℝ)}
    (h : SAK f S) :
    SAK f {y : V → ℝ | ∃ t : ℝ, (fun o => o.elim t y) ∈ S} := by
  classical
  obtain ⟨κ, _, p, W, rfl⟩ := h
  let g : Option V → Polynomial (MvPolynomial V K) := fun o =>
    o.elim Polynomial.X (fun v => Polynomial.C (MvPolynomial.X v))
  have hg : ∀ (y : V → ℝ) (t : ℝ),
      (fun o => ((g o).map (spec f y)).eval t) = (fun o => o.elim t y) := by
    intro y t
    funext o
    cases o <;> simp [g, spec_apply]
  have key : {y : V → ℝ | ∃ t : ℝ, (fun o => o.elim t y) ∈
      {u | (fun j => SignType.sign (MvPolynomial.eval₂ f u (p j))) ∈ W}} =
      {y | ∃ t : ℝ, (fun j => SignType.sign
        (((MvPolynomial.aeval g (p j)).map (spec f y)).eval t)) ∈ W} := by
    ext y
    simp only [mem_ofPred_eq, eval_map_aeval, hg]
  rw [key]
  exact exists_signs_SAK f _ W

lemma proj_fin {K : Type} [CommRing K] (f : K →+* ℝ) (k : ℕ) :
    ∀ {V : Type} {S : Set (V ⊕ Fin k → ℝ)}, SAK f S →
    SAK f {y : V → ℝ | ∃ z : Fin k → ℝ, Sum.elim y z ∈ S} := by
  induction k with
  | zero =>
    intro V S h
    have key : {y : V → ℝ | ∃ z : Fin 0 → ℝ, Sum.elim y z ∈ S} =
        {y : V → ℝ | y ∘ (Sum.elim id Fin.elim0) ∈ S} := by
      ext y
      simp only [mem_ofPred_eq]
      have he : ∀ z : Fin 0 → ℝ, Sum.elim y z = y ∘ (Sum.elim id Fin.elim0) := by
        intro z
        funext v
        cases v with
        | inl v => rfl
        | inr i => exact i.elim0
      constructor
      · rintro ⟨z, hz⟩
        rw [← he z]
        exact hz
      · intro hy
        exact ⟨Fin.elim0, by rw [he]; exact hy⟩
    rw [key]
    exact SAK_rename f (Sum.elim id Fin.elim0) h
  | succ k ih =>
    intro V S h
    let km : V ⊕ Fin (k + 1) → Option (V ⊕ Fin k) :=
      Sum.elim (fun v => some (Sum.inl v)) (fun i => Fin.cases none (fun j => some (Sum.inr j)) i)
    have hT := proj_option f (SAK_rename f km h)
    have hcomb : ∀ (y : V → ℝ) (z' : Fin k → ℝ) (t : ℝ),
        (fun o => o.elim t (Sum.elim y z')) ∘ km = Sum.elim y (Fin.cons t z') := by
      intro y z' t
      funext v
      cases v with
      | inl v => rfl
      | inr i =>
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [km]
        · simp [km]
    have key : {y : V → ℝ | ∃ z : Fin (k + 1) → ℝ, Sum.elim y z ∈ S} =
        {y | ∃ z' : Fin k → ℝ, Sum.elim y z' ∈
          {w : V ⊕ Fin k → ℝ | ∃ t : ℝ, (fun o => o.elim t w) ∈ {u | u ∘ km ∈ S}}} := by
      ext y
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨Fin.tail z, z 0, ?_⟩
        rw [hcomb, Fin.cons_self_tail]
        exact hz
      · rintro ⟨z', t, hz⟩
        rw [hcomb] at hz
        exact ⟨_, hz⟩
    rw [key]
    exact ih hT

lemma proj {K : Type} [CommRing K] (f : K →+* ℝ) {V U : Type} [Fintype U]
    {S : Set (V ⊕ U → ℝ)} (h : SAK f S) :
    SAK f {y : V → ℝ | ∃ z : U → ℝ, Sum.elim y z ∈ S} := by
  let e := Fintype.equivFin U
  have h' := SAK_rename f (Sum.map id e) h
  have key : {y : V → ℝ | ∃ z : U → ℝ, Sum.elim y z ∈ S} =
      {y | ∃ z' : Fin (Fintype.card U) → ℝ, Sum.elim y z' ∈
        {w : V ⊕ Fin (Fintype.card U) → ℝ | w ∘ Sum.map id e ∈ S}} := by
    ext y
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z ∘ e.symm, ?_⟩
      convert hz using 1
      funext v
      cases v <;> simp
    · rintro ⟨z', hz'⟩
      refine ⟨z' ∘ e, ?_⟩
      convert hz' using 1
      funext v
      cases v <;> simp
  rw [key]
  exact proj_fin f _ h'

end OMA.Per

namespace OMA.Per

open Filter Topology Set MeasureTheory

/-- Real algebraic numbers. -/
abbrev KK : Type := integralClosure ℚ ℝ
noncomputable abbrev ph : KK →+* ℝ := algebraMap KK ℝ

/-- Definable predicates: semialgebraic over the real algebraic numbers. -/
def DP {V : Type} (P : (V → ℝ) → Prop) : Prop := SAK ph {y | P y}

/-- Definable functions: definable graph. -/
def DF {V : Type} (g : (V → ℝ) → ℝ) : Prop := DP (fun w : Option V → ℝ => w none = g (w ∘ some))

section
variable {V U : Type}

lemma DP.congr {P Q : (V → ℝ) → Prop} (h : DP P) (e : ∀ y, P y ↔ Q y) : DP Q := by
  have : P = Q := funext fun y => propext (e y)
  exact this ▸ h

lemma DP.not {P : (V → ℝ) → Prop} (h : DP P) : DP (fun y => ¬ P y) := SAK.compl h
lemma DP.and {P Q : (V → ℝ) → Prop} (h : DP P) (h' : DP Q) : DP (fun y => P y ∧ Q y) := SAK.inter h h'
lemma DP.or {P Q : (V → ℝ) → Prop} (h : DP P) (h' : DP Q) : DP (fun y => P y ∨ Q y) := SAK.union h h'
lemma DP.imp {P Q : (V → ℝ) → Prop} (h : DP P) (h' : DP Q) : DP (fun y => P y → Q y) :=
  (h.not.or h').congr fun y => by tauto

lemma DP.all_fin {ι : Type} [Finite ι] {P : ι → (V → ℝ) → Prop} (h : ∀ i, DP (P i)) :
    DP (fun y => ∀ i, P i y) := by
  have := SAK.iInter (f := ph) (S := fun i => {y | P i y}) h
  have e : (⋂ i, {y | P i y}) = {y | ∀ i, P i y} := by ext; simp
  rw [e] at this; exact this

lemma DP.rename {P : (U → ℝ) → Prop} (h : DP P) (k : U → V) : DP (fun y : V → ℝ => P (y ∘ k)) :=
  SAK_rename ph k h

lemma DP.exs [Fintype U] {P : (V → ℝ) → (U → ℝ) → Prop}
    (h : DP (fun w : V ⊕ U → ℝ => P (w ∘ Sum.inl) (w ∘ Sum.inr))) : DP (fun y => ∃ z, P y z) := proj ph h

lemma DP.ex {P : (V → ℝ) → ℝ → Prop}
    (h : DP (fun w : Option V → ℝ => P (w ∘ some) (w none))) : DP (fun y => ∃ t, P y t) := proj_option ph h

lemma DP.all {P : (V → ℝ) → ℝ → Prop}
    (h : DP (fun w : Option V → ℝ => P (w ∘ some) (w none))) : DP (fun y => ∀ t, P y t) :=
  (DP.ex (P := fun y t => ¬ P y t) h.not).not.congr fun y => by push Not; rfl

lemma DP.sign (p : MvPolynomial V KK) (T : Set SignType) :
    DP (fun y => SignType.sign (MvPolynomial.eval₂ ph y p) ∈ T) :=
  SAK.of_signs (f := ph) (fun _ : Unit => p) {s | s () ∈ T}

lemma DP.pos (p : MvPolynomial V KK) : DP (fun y => 0 < MvPolynomial.eval₂ ph y p) :=
  (DP.sign p {1}).congr fun y => by simp [sign_eq_one_iff]
lemma DP.zero (p : MvPolynomial V KK) : DP (fun y => MvPolynomial.eval₂ ph y p = 0) :=
  (DP.sign p {0}).congr fun y => by simp [sign_eq_zero_iff]

lemma DP.subst [Fintype U] {S : (U → ℝ) → Prop} (hS : DP S) {g : U → (V → ℝ) → ℝ} (hg : ∀ u, DF (g u)) :
    DP (fun y => S (fun u => g u y)) := by
  refine (DP.exs (P := fun (y : V → ℝ) (z : U → ℝ) => (∀ u, z u = g u y) ∧ S z) ?_).congr fun y => ?_
  · refine DP.and (DP.all_fin fun u => ?_) (hS.rename Sum.inr)
    exact (DP.rename (hg u) (fun o : Option V => o.elim (Sum.inr u) Sum.inl))
  · constructor
    · rintro ⟨z, h1, h2⟩
      have : z = fun u => g u y := funext h1
      exact this ▸ h2
    · intro h; exact ⟨_, fun _ => rfl, h⟩

lemma DF.congr {f g : (V → ℝ) → ℝ} (h : DF f) (e : ∀ y, f y = g y) : DF g := (funext e : f = g) ▸ h

lemma DF.of_graph {g : (V → ℝ) → ℝ} {R : (V → ℝ) → ℝ → Prop}
    (h : DP (fun w : Option V → ℝ => R (w ∘ some) (w none))) (e : ∀ y t, R y t ↔ t = g y) : DF g :=
  DP.congr h fun _ => e _ _

lemma DF.poly (p : MvPolynomial V KK) : DF (fun y => MvPolynomial.eval₂ ph y p) := by
  refine (DP.zero (MvPolynomial.X none - MvPolynomial.rename some p)).congr fun w => ?_
  simp [MvPolynomial.eval₂_rename, sub_eq_zero]

lemma DF.coord (v : V) : DF (fun y => y v) := (DF.poly (MvPolynomial.X v)).congr fun y => by simp
lemma DF.int (c : ℤ) : DF (fun _ : V → ℝ => (c : ℝ)) :=
  (DF.poly (MvPolynomial.C (c : KK))).congr fun y => by rw [MvPolynomial.eval₂_C]; simp
lemma DF.nat (c : ℕ) : DF (fun _ : V → ℝ => (c : ℝ)) := by simpa using DF.int (V := V) c
lemma DF.zero : DF (fun _ : V → ℝ => (0 : ℝ)) := by simpa using DF.nat (V := V) 0
lemma DF.one : DF (fun _ : V → ℝ => (1 : ℝ)) := by simpa using DF.nat (V := V) 1

lemma DF.comp [Fintype U] {F : (U → ℝ) → ℝ} (hF : DF F) {g : U → (V → ℝ) → ℝ} (hg : ∀ u, DF (g u)) :
    DF (fun y => F (fun u => g u y)) := by
  have := DP.subst (V := Option V) (U := Option U) hF
    (g := fun o w => o.elim (w none) (fun u => g u (w ∘ some))) ?_
  · exact this.congr fun w => by simp [Function.comp_def]
  · rintro (_ | u)
    · exact DF.coord none
    · exact (DP.rename (hg u) (Option.map some)).congr fun w => by
        simp [Function.comp_def]

lemma DF.rename {g : (U → ℝ) → ℝ} (h : DF g) (k : U → V) : DF (fun y : V → ℝ => g (y ∘ k)) :=
  (DP.rename h (Option.map k)).congr fun w => by simp [Function.comp_def]

variable {f g : (V → ℝ) → ℝ}

lemma DF.add (hf : DF f) (hg : DF g) : DF (fun y => f y + g y) :=
  (DF.comp (DF.poly (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) KK)) (g := ![f, g])
    (by intro u; fin_cases u <;> assumption)).congr fun y => by simp
lemma DF.sub (hf : DF f) (hg : DF g) : DF (fun y => f y - g y) :=
  (DF.comp (DF.poly (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) KK)) (g := ![f, g])
    (by intro u; fin_cases u <;> assumption)).congr fun y => by simp
lemma DF.mul (hf : DF f) (hg : DF g) : DF (fun y => f y * g y) :=
  (DF.comp (DF.poly (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) KK)) (g := ![f, g])
    (by intro u; fin_cases u <;> assumption)).congr fun y => by simp
lemma DF.pow (hf : DF f) (n : ℕ) : DF (fun y => f y ^ n) := by
  induction n with
  | zero => simpa using DF.one
  | succ n ih => simpa [pow_succ] using ih.mul hf

lemma DP.lt (hf : DF f) (hg : DF g) : DP (fun y => f y < g y) :=
  (DP.subst (DP.pos (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) KK)) (g := ![f, g])
    (by intro u; fin_cases u <;> assumption)).congr fun y => by simp
lemma DP.le (hf : DF f) (hg : DF g) : DP (fun y => f y ≤ g y) :=
  (DP.lt hg hf).not.congr fun y => not_lt
lemma DP.eq (hf : DF f) (hg : DF g) : DP (fun y => f y = g y) :=
  ((DP.le hf hg).and (DP.le hg hf)).congr fun y => le_antisymm_iff.symm

lemma DF.ite {P : (V → ℝ) → Prop} [DecidablePred P] (hP : DP P) (hf : DF f) (hg : DF g) :
    DF (fun y => if P y then f y else g y) := by
  refine DF.of_graph (R := fun y t => (P y ∧ t = f y) ∨ (¬ P y ∧ t = g y)) ?_ fun y t => ?_
  · exact ((hP.rename some).and hf).or ((hP.rename some).not.and hg)
  · split_ifs with h <;> simp [h]

lemma DF.inv (hf : DF f) : DF (fun y => (f y)⁻¹) := by
  refine DF.of_graph (R := fun y t => (f y = 0 ∧ t = 0) ∨ f y * t = 1) ?_ fun y t => ?_
  · have h := hf.rename (V := Option V) some
    exact ((DP.eq h DF.zero).and (DP.eq (DF.coord none) DF.zero)).or
      (DP.eq (h.mul (DF.coord none)) DF.one)
  · by_cases h : f y = 0
    · simp [h]
    · simp only [h, false_and, false_or]; exact ⟨fun e => eq_inv_of_mul_eq_one_right e, fun e => by rw [e, mul_inv_cancel₀ h]⟩
lemma DF.div (hf : DF f) (hg : DF g) : DF (fun y => f y / g y) := by
  simpa [div_eq_mul_inv] using hf.mul hg.inv

/-- `k`-th root. -/
lemma DF.root (hf : DF f) (h0 : ∀ y, 0 ≤ f y) {k : ℕ} (hk : k ≠ 0) : DF (fun y => f y ^ ((k : ℝ)⁻¹)) := by
  refine DF.of_graph (R := fun y t => 0 ≤ t ∧ t ^ k = f y) ?_ fun y t => ?_
  · exact (DP.le DF.zero (DF.coord none)).and (DP.eq ((DF.coord none).pow k) (hf.rename some))
  · constructor
    · rintro ⟨h1, h2⟩; rw [← h2, Real.pow_rpow_inv_natCast h1 hk]
    · rintro rfl; exact ⟨Real.rpow_nonneg (h0 y) _, Real.rpow_inv_natCast_pow (h0 y) hk⟩

lemma DF.sup' {P : (V → ℝ) → ℝ → Prop} (h : DP (fun w : Option V → ℝ => P (w ∘ some) (w none))) :
    DF (fun y => SupSet.sSup {t | P y t}) := by
  let B : (V → ℝ) → Prop := fun y => (∃ t, P y t) ∧ ∃ b, ∀ t, P y t → t ≤ b
  have hsw : DP (fun w : Option (Option V) → ℝ => P ((w ∘ some) ∘ some) (w none)) :=
    DP.rename h (Option.map some) |>.congr fun w => by simp [Function.comp_def]
  have hB : DP B := by
    refine (DP.ex h).and (DP.ex (P := fun y b => ∀ t, P y t → t ≤ b) ?_)
    exact DP.all (P := fun (y : Option V → ℝ) t => P (y ∘ some) t → t ≤ y none)
      (hsw.imp (DP.le (DF.coord none) (DF.coord (some none))))
  refine DF.of_graph (R := fun y s => (B y ∧ (∀ t, P y t → t ≤ s) ∧
      ∀ u, (∀ t, P y t → t ≤ u) → s ≤ u) ∨ (¬ B y ∧ s = 0)) ?_ fun y s => ?_
  · have hub : DP (fun w : Option V → ℝ => ∀ t, P (w ∘ some) t → t ≤ w none) :=
      DP.all (P := fun (y : Option V → ℝ) t => P (y ∘ some) t → t ≤ y none)
        (hsw.imp (DP.le (DF.coord none) (DF.coord (some none))))
    refine DP.or ((hB.rename some).and (hub.and ?_)) ((hB.rename some).not.and (DP.eq (DF.coord none) DF.zero))
    refine DP.all (P := fun (y : Option V → ℝ) u => (∀ t, P (y ∘ some) t → t ≤ u) → y none ≤ u) ?_
    refine DP.imp ?_ (DP.le (DF.coord (some none)) (DF.coord none))
    exact (DP.rename hub (Option.map some)).congr fun w => by simp [Function.comp_def]
  · by_cases hy : B y
    · have hl : IsLUB {t | P y t} (SupSet.sSup {t | P y t}) := isLUB_csSup hy.1 hy.2
      simp only [hy, true_and, not_true, false_and, or_false]
      constructor
      · rintro ⟨h1, h2⟩
        exact IsLUB.unique (s := {t | P y t}) ⟨h1, fun u hu => h2 u hu⟩ hl
      · rintro rfl
        exact ⟨fun t ht => hl.1 ht, fun u hu => hl.2 hu⟩
    · simp only [hy, false_and, not_false_iff, true_and, false_or]
      have : SupSet.sSup {t | P y t} = 0 := by
        by_cases h1 : ∃ t, P y t
        · refine Real.sSup_of_not_bddAbove fun ⟨b, hb⟩ => hy ⟨h1, b, fun t ht => hb ht⟩
        · have : {t | P y t} = ∅ := by ext t; simp; exact fun h => h1 ⟨t, h⟩
          rw [this, Real.sSup_empty]
      rw [this]

end

/-! Measurability -/

lemma DP.meas {n : ℕ} {P : (Fin n → ℝ) → Prop} (h : DP P) : MeasurableSet {y | P y} := by
  obtain ⟨κ, _, p, W, e⟩ := h
  have e2 : {y | P y} = ⋃ σ ∈ W, ⋂ j, {y | SignType.sign (MvPolynomial.eval₂ ph y (p j)) = σ j} := by
    rw [e]; ext y
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
    exact ⟨fun h => ⟨_, h, fun _ => rfl⟩, fun ⟨σ, h1, h2⟩ => (funext h2 : _ = σ) ▸ h1⟩
  rw [e2]
  refine (Set.toFinite W).measurableSet_biUnion fun σ _ => MeasurableSet.iInter fun j => ?_
  have h1 : Continuous fun y : Fin n → ℝ => MvPolynomial.eval₂ ph y (p j) := by
    simp only [← MvPolynomial.eval_map]; exact MvPolynomial.continuous_eval _
  rcases signType_cases (σ j) with h | h | h <;> rw [h]
  · simp only [sign_eq_zero_iff]; exact (isClosed_eq h1 continuous_const).measurableSet
  · simp only [sign_eq_one_iff]; exact (isOpen_lt continuous_const h1).measurableSet
  · simp only [sign_eq_neg_one_iff]; exact (isOpen_lt h1 continuous_const).measurableSet

lemma DF.rat {V : Type} (q : ℚ) : DF (fun _ : V → ℝ => (q : ℝ)) :=
  ((DF.int q.num).div (DF.nat q.den)).congr fun _ => by exact_mod_cast (Rat.num_div_den q)

lemma DF.meas {n : ℕ} {f : (Fin n → ℝ) → ℝ} (h : DF f) : Measurable f := by
  refine measurable_of_Ioi fun a => ?_
  have : f ⁻¹' Ioi a = ⋃ q : {q : ℚ // a < q}, {y | (q : ℝ) < f y} := by
    ext y
    simp only [mem_preimage, mem_Ioi, mem_iUnion, Subtype.exists]
    constructor
    · intro hy
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn hy
      exact ⟨q, h1, h2⟩
    · rintro ⟨q, h1, h2⟩
      exact lt_trans h1 h2
  rw [this]
  exact MeasurableSet.iUnion fun q => (DP.lt (DF.rat q.1) h).meas

end OMA.Per

namespace OMA.Per

open Filter Topology Set MeasureTheory

/-- Specialization of a polynomial to one variable. -/
noncomputable def sp1 {V : Type} (x : V → ℝ) (p : MvPolynomial (Option V) KK) : Polynomial ℝ :=
  MvPolynomial.eval₂ (Polynomial.C.comp ph) (fun o => o.elim Polynomial.X fun v => Polynomial.C (x v)) p

lemma sp1_eval {V : Type} (x : V → ℝ) (p : MvPolynomial (Option V) KK) (t : ℝ) :
    (sp1 x p).eval t = MvPolynomial.eval₂ ph (fun o => o.elim t x) p := by
  rw [sp1, ← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
  congr 1
  · ext; simp
  · funext o; cases o <;> simp

lemma sp1_deg {V : Type} (x : V → ℝ) (p : MvPolynomial (Option V) KK) :
    (sp1 x p).natDegree ≤ p.support.sup fun s => s none := by
  classical
  rw [sp1, MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  refine le_trans ?_ (Finset.le_sup (f := fun s : Option V →₀ ℕ => s none) hs)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ i ∈ s.support, if i = none then s none else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        cases i with
        | none => simp
        | some v => simp only [Option.elim]; rw [← map_pow, Polynomial.natDegree_C]; simp
    _ ≤ s none := by rw [Finset.sum_ite_eq']; split_ifs <;> simp

/-- `(a, b)` lies in `A` or misses `A`, and `m` is the length of the intersection. -/
def Cut0 (A : ℝ → Prop) (a b m : ℝ) : Prop :=
  ((∀ t, a < t → t < b → A t) ∧ m = b - a) ∨ ((∀ t, a < t → t < b → ¬ A t) ∧ m = 0)

/-- `m` is the length of `A ∩ (a, b)`, witnessed by at most `M` cut points. -/
def Cuts (A : ℝ → Prop) : ℕ → ℝ → ℝ → ℝ → Prop
  | 0, a, b, m => Cut0 A a b m
  | M + 1, a, b, m => ∃ c, ∃ m', (a ≤ c ∧ c ≤ b) ∧ Cut0 A a c m' ∧ Cuts A M c b (m - m')

lemma Cuts.sound {A : ℝ → Prop} : ∀ (M : ℕ) (a b m : ℝ), a ≤ b → Cuts A M a b m →
    0 ≤ m ∧ volume ({t | A t} ∩ Ioo a b) = ENNReal.ofReal m := by
  have h0 : ∀ a b m : ℝ, a ≤ b → Cut0 A a b m →
      0 ≤ m ∧ volume ({t | A t} ∩ Ioo a b) = ENNReal.ofReal m := by
    rintro a b m hab (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · have : {t | A t} ∩ Ioo a b = Ioo a b := inter_eq_right.2 fun t ht => h t ht.1 ht.2
      rw [this, Real.volume_Ioo]; exact ⟨by linarith, rfl⟩
    · have : {t | A t} ∩ Ioo a b = ∅ := by
        ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun ht => h t ht.2.1 ht.2.2 ht.1
      rw [this]; simp
  intro M
  induction M with
  | zero => exact h0
  | succ M ih =>
    rintro a b m hab ⟨c, m', ⟨h1, h2⟩, h3, h4⟩
    obtain ⟨p1, v1⟩ := h0 _ _ _ h1 h3
    obtain ⟨p2, v2⟩ := ih _ _ _ h2 h4
    refine ⟨by linarith, ?_⟩
    have e : m = m' + (m - m') := by ring
    rw [e, ENNReal.ofReal_add p1 p2, ← v1, ← v2, ← measure_inter_add_sdiff _ (measurableSet_Iio (a := c))]
    congr 1
    · congr 1; ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_Iio]
      exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, h.2.2.trans_le h2⟩, h.2.2⟩⟩
    · refine le_antisymm ?_ ?_
      · have : ({t | A t} ∩ Ioo a b) \ Iio c ⊆ ({t | A t} ∩ Ioo c b) ∪ {c} := by
          rintro t ⟨⟨h5, h6⟩, h7⟩
          have h7' : c ≤ t := by simpa using h7
          rcases eq_or_lt_of_le h7' with h | h
          · right; exact h.symm
          · left; exact ⟨h5, h, h6.2⟩
        refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
        simp
      · refine measure_mono ?_
        rintro t ⟨h5, h6⟩
        exact ⟨⟨h5, h1.trans_lt h6.1, h6.2⟩, not_lt.2 h6.1.le⟩

lemma Cuts.complete {A : ℝ → Prop} (R : Finset ℝ)
    (hR : ∀ a b : ℝ, (∀ t ∈ R, ¬ (a < t ∧ t < b)) → (∀ t, a < t → t < b → A t) ∨ (∀ t, a < t → t < b → ¬ A t)) :
    ∀ (M : ℕ) (a b : ℝ), a ≤ b → (R.filter fun t => a < t ∧ t < b).card ≤ M → ∃ m, Cuts A M a b m := by
  have h0 : ∀ a b : ℝ, (∀ t ∈ R, ¬ (a < t ∧ t < b)) → ∃ m, Cut0 A a b m := fun a b h => by
    rcases hR a b h with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  intro M
  induction M with
  | zero =>
    intro a b _ h
    refine h0 a b fun t ht h' => ?_
    have := Finset.card_eq_zero.1 (Nat.le_zero.1 h)
    exact Finset.eq_empty_iff_forall_notMem.1 this t (Finset.mem_filter.2 ⟨ht, h'⟩)
  | succ M ih =>
    intro a b hab h
    obtain ⟨c, hc1, hc2, h1, h2⟩ : ∃ c, a ≤ c ∧ c ≤ b ∧ (∀ t ∈ R, ¬ (a < t ∧ t < c)) ∧
        (R.filter fun t => c < t ∧ t < b).card ≤ M := by
      by_cases hne : (R.filter fun t => a < t ∧ t < b).Nonempty
      · have hm := Finset.min'_mem _ hne
        set c := Finset.min' _ hne with hc
        have hm' := Finset.mem_filter.1 hm
        refine ⟨c, hm'.2.1.le, hm'.2.2.le, fun t ht h' => ?_, ?_⟩
        · have h3 : t ∈ R.filter fun t => a < t ∧ t < b := Finset.mem_filter.2 ⟨ht, h'.1, h'.2.trans hm'.2.2⟩
          have := Finset.min'_le _ t h3
          exact absurd h'.2 (not_lt.2 this)
        · refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) h)
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun t ht => ?_, fun e => ?_⟩
          · have := Finset.mem_filter.1 ht
            exact Finset.mem_filter.2 ⟨this.1, hm'.2.1.trans this.2.1, this.2.2⟩
          · rw [← e] at hm; exact lt_irrefl _ (Finset.mem_filter.1 hm).2.1
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨b, hab, le_rfl, fun t ht h' => ?_, ?_⟩
        · exact Finset.eq_empty_iff_forall_notMem.1 hne t (Finset.mem_filter.2 ⟨ht, h'⟩)
        · rw [Finset.filter_false_of_mem fun t _ h => lt_asymm h.1 h.2]; simp
    obtain ⟨m', hm'⟩ := h0 a c h1
    obtain ⟨m2, hm2⟩ := ih c b hc2 h2
    exact ⟨m' + m2, c, m', ⟨hc1, hc2⟩, hm', by rw [add_sub_cancel_left]; exact hm2⟩

lemma Cuts.dp {V : Type} {A : (V → ℝ) → ℝ → Prop} (hA : DP (fun w : Option V → ℝ => A (w ∘ some) (w none))) :
    ∀ (M : ℕ) {W : Type} (k : V → W) {a b m : (W → ℝ) → ℝ}, DF a → DF b → DF m →
      DP (fun y : W → ℝ => Cuts (A (y ∘ k)) M (a y) (b y) (m y)) := by
  have h0 : ∀ {W : Type} (k : V → W) {a b m : (W → ℝ) → ℝ}, DF a → DF b → DF m →
      DP (fun y : W → ℝ => Cut0 (A (y ∘ k)) (a y) (b y) (m y)) := by
    intro W k a b m ha hb hm
    have hA' : DP (fun w : Option W → ℝ => A ((w ∘ some) ∘ k) (w none)) :=
      (DP.rename hA (Option.map k)).congr fun w => by simp [Function.comp_def]
    have h1 : DP (fun w : Option W → ℝ => a (w ∘ some) < w none) := DP.lt (ha.rename some) (DF.coord none)
    have h2 : DP (fun w : Option W → ℝ => w none < b (w ∘ some)) := DP.lt (DF.coord none) (hb.rename some)
    refine DP.or (DP.and ?_ (DP.eq hm (hb.sub ha))) (DP.and ?_ (DP.eq hm DF.zero))
    · exact DP.all (P := fun y t => a y < t → t < b y → A (y ∘ k) t) (h1.imp (h2.imp hA'))
    · exact DP.all (P := fun y t => a y < t → t < b y → ¬ A (y ∘ k) t) (h1.imp (h2.imp hA'.not))
  intro M
  induction M with
  | zero => exact h0
  | succ M ih =>
    intro W k a b m ha hb hm
    refine DP.ex (P := fun y c => ∃ m', (a y ≤ c ∧ c ≤ b y) ∧ Cut0 (A (y ∘ k)) (a y) c m' ∧
      Cuts (A (y ∘ k)) M c (b y) (m y - m')) ?_
    refine DP.ex (P := fun (w : Option W → ℝ) m' => (a (w ∘ some) ≤ w none ∧ w none ≤ b (w ∘ some)) ∧
      Cut0 (A ((w ∘ some) ∘ k)) (a (w ∘ some)) (w none) m' ∧
      Cuts (A ((w ∘ some) ∘ k)) M (w none) (b (w ∘ some)) (m (w ∘ some) - m')) ?_
    have a' := (ha.rename (V := Option W) some).rename (V := Option (Option W)) some
    have b' := (hb.rename (V := Option W) some).rename (V := Option (Option W)) some
    have m' := (hm.rename (V := Option W) some).rename (V := Option (Option W)) some
    have c' := DF.coord (V := Option (Option W)) (some none)
    have n' := DF.coord (V := Option (Option W)) none
    exact ((DP.le a' c').and (DP.le c' b')).and
      ((h0 (fun v => some (some (k v))) a' c' n').and (ih (fun v => some (some (k v))) c' b' (m'.sub n')))

lemma sign_const {q : Polynomial ℝ} {a b : ℝ} (h : ∀ t, a < t → t < b → q.eval t ≠ 0) {s t : ℝ}
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) : SignType.sign (q.eval s) = SignType.sign (q.eval t) := by
  by_contra hne
  have hc : ContinuousOn (fun t => q.eval t) (Ioo a b) := q.continuous.continuousOn
  have hp := (isPreconnected_Ioo (a := a) (b := b)).image _ hc
  have hoc := hp.ordConnected
  have h0 : (0 : ℝ) ∈ (fun t => q.eval t) '' Ioo a b := by
    rcases lt_or_gt_of_ne (h s hs.1 hs.2) with h1 | h1 <;> rcases lt_or_gt_of_ne (h t ht.1 ht.2) with h2 | h2
    · exact absurd (by rw [sign_neg h1, sign_neg h2]) hne
    · exact hoc.out ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ ⟨h1.le, h2.le⟩
    · exact hoc.out ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ ⟨h2.le, h1.le⟩
    · exact absurd (by rw [sign_pos h1, sign_pos h2]) hne
  obtain ⟨u, hu, hu0⟩ := h0
  exact h u hu.1 hu.2 hu0

/-- Length of the slice in `(0, 1)`. -/
noncomputable def len (A : ℝ → Prop) : ℝ := (volume ({t | A t} ∩ Ioo (0 : ℝ) 1)).toReal

theorem len_DF {V : Type} {A : (V → ℝ) → ℝ → Prop} (hA : DP (fun w : Option V → ℝ => A (w ∘ some) (w none))) :
    DF (fun y => len (A y)) := by
  classical
  obtain ⟨κ, _, p, W, e⟩ := id hA
  let M := ∑ j, (p j).support.sup fun s => s none
  refine DF.of_graph (R := fun y m => Cuts (A y) M 0 1 m)
    (Cuts.dp hA M some DF.zero DF.one (DF.coord none)) fun y m => ?_
  have hmem : ∀ t, A y t ↔ (fun j => SignType.sign ((sp1 y (p j)).eval t)) ∈ W := fun t => by
    have := Set.ext_iff.1 e (fun o => o.elim t y)
    simp only [mem_ofPred_eq, Function.comp_def, Option.elim] at this
    rw [this]; simp only [sp1_eval]; rfl
  have hs : ∀ m, Cuts (A y) M 0 1 m → m = len (A y) := fun m h => by
    obtain ⟨h1, h2⟩ := Cuts.sound M 0 1 m zero_le_one h
    rw [len, h2, ENNReal.toReal_ofReal h1]
  refine ⟨hs m, ?_⟩
  rintro rfl
  obtain ⟨m, hm⟩ := Cuts.complete (A := A y) (Finset.univ.biUnion fun j => (sp1 y (p j)).roots.toFinset) (by
    intro a b h
    by_cases hx : ∃ s, a < s ∧ s < b ∧ A y s
    · obtain ⟨s, h1, h2, h3⟩ := hx
      left
      intro t ht1 ht2
      rw [hmem] at h3 ⊢
      convert h3 using 1
      funext j
      by_cases hz : sp1 y (p j) = 0
      · simp [hz]
      · refine sign_const (fun u hu1 hu2 h0 => ?_) ⟨ht1, ht2⟩ ⟨h1, h2⟩
        refine h u (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ?_⟩) ⟨hu1, hu2⟩
        simp [hz, h0]
    · right; intro t h1 h2 h3; exact hx ⟨t, h1, h2, h3⟩) M 0 1 zero_le_one (by
    refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun j _ => ?_
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (sp1_deg y (p j))))
  rw [← hs m hm]; exact hm

end OMA.Per

namespace OMA.Per

open Filter Topology Set MeasureTheory
open scoped ENNReal

/-- Lebesgue measure on the unit interval. -/
noncomputable abbrev nu : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance : IsProbabilityMeasure nu := ⟨by simp⟩

lemma len_eq {A : ℝ → Prop} (hA : MeasurableSet {t | A t}) : ENNReal.ofReal (len A) = nu {t | A t} := by
  rw [len, ENNReal.ofReal_toReal, Measure.restrict_apply hA]
  exact ne_top_of_le_ne_top (by simp) (measure_mono (inter_subset_right (s := {t | A t}) (t := Ioo (0 : ℝ) 1)))

lemma len_nonneg (A : ℝ → Prop) : 0 ≤ len A := ENNReal.toReal_nonneg

lemma len_le_one (A : ℝ → Prop) : len A ≤ 1 := by
  rw [len]
  have := ENNReal.toReal_mono (by simp) (measure_mono (μ := volume) (inter_subset_right (s := {t | A t}) (t := Ioo (0 : ℝ) 1)))
  simpa using this

section
variable {u : ℝ → ℝ} (hu : Measurable u)
include hu

lemma ms_gt (z : ℝ) : MeasurableSet {t | z < u t} := measurableSet_lt measurable_const hu

lemma weak_le {z : ℝ} (hz : 0 < z) :
    ENNReal.ofReal (z * len (fun t => z < u t)) ≤ ∫⁻ t in {t | z < u t}, ENNReal.ofReal (u t) ∂nu := by
  rw [ENNReal.ofReal_mul hz.le, len_eq (ms_gt hu z), ← setLIntegral_const]
  refine setLIntegral_mono hu.ennreal_ofReal fun t ht => ENNReal.ofReal_le_ofReal ?_
  exact le_of_lt ht

lemma len_tendsto : Tendsto (fun z => len (fun t => z < u t)) atTop (𝓝 0) := by
  have h : Tendsto (fun z : ℝ => nu {t | z < u t}) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := nu) (s := fun z : ℝ => {t | z < u t})
      (fun z => (ms_gt hu z).nullMeasurableSet) (fun a b hab t ht => lt_of_le_of_lt hab ht) ⟨0, measure_ne_top _ _⟩
    have e : (⋂ z : ℝ, {t | z < u t}) = ∅ := by
      ext t; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
      exact ⟨u t, lt_irrefl _⟩
    rwa [e, measure_empty] at this
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h2.congr fun z => ?_
  simp only [Function.comp]
  rw [← len_eq (ms_gt hu z), ENNReal.toReal_ofReal (len_nonneg _)]

variable (hI : ∫⁻ t, ENNReal.ofReal (u t) ∂nu ≠ ∞)
include hI

lemma weak_le' {z : ℝ} (hz : 0 < z) :
    z * len (fun t => z < u t) ≤ (∫⁻ t, ENNReal.ofReal (u t) ∂nu).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hI).1 ((weak_le hu hz).trans (setLIntegral_le_lintegral _ _))

lemma weak_tendsto : Tendsto (fun z => z * len (fun t => z < u t)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun z : ℝ => nu {t | z < u t}) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (len_tendsto hu)
    rw [ENNReal.ofReal_zero] at this
    exact this.congr fun z => len_eq (ms_gt hu z)
  have h1 := tendsto_setLIntegral_zero hI h0
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_gt_atTop 0] with z hz using mul_nonneg hz.le (len_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with z hz
    exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top hI (setLIntegral_le_lintegral _ _))).1 (weak_le hu hz)

end

/-- Moment bound from a tail bound. -/
lemma moment {v : ℝ → ℝ} (hv : Measurable v) (h0 : ∀ t, 0 ≤ v t) {B p r : ℝ} (hB : 0 ≤ B) (hp : 0 < p) (hpr : p < r)
    (h : ∀ s, 1 ≤ s → len (fun t => s < v t) ≤ B * s ^ (-r)) :
    ∫⁻ t, ENNReal.ofReal (v t ^ p) ∂nu ≤ ENNReal.ofReal (1 + B * (p / (r - p))) := by
  have hrp : 0 < r - p := by linarith
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul nu (Eventually.of_forall h0) hv.aemeasurable hp]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), mul_add, ENNReal.ofReal_add zero_le_one (by positivity)]
  refine add_le_add ?_ ?_
  · calc _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p - 1)) := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun t _ => ?_) _
          calc _ ≤ 1 * ENNReal.ofReal (t ^ (p - 1)) := mul_le_mul_left prob_le_one _
            _ = _ := one_mul _
      _ = _ := by
          have hi : IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Ioc 0 1) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
              (intervalIntegral.intervalIntegrable_rpow' (by linarith))
          rw [← ofReal_integral_eq_lintegral_ofReal hi
            ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => Real.rpow_nonneg ht.1.le _)),
            ← ENNReal.ofReal_mul hp.le, ← intervalIntegral.integral_of_le zero_le_one,
            integral_rpow (Or.inl (by linarith))]
          simp [hp.ne']
  · calc _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (B * t ^ (p - 1 - r)) := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) _
          have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
          rw [← len_eq (ms_gt hv t), ← ENNReal.ofReal_mul (len_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ B * t ^ (-r) * t ^ (p - 1) :=
                mul_le_mul_of_nonneg_right (h t (le_of_lt ht)) (Real.rpow_nonneg ht0.le _)
            _ = _ := by rw [mul_assoc, ← Real.rpow_add ht0]; congr 2; ring
      _ = _ := by
          have hi : IntegrableOn (fun t : ℝ => t ^ (p - 1 - r)) (Ioi 1) :=
            integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
          rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul B)
            ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht =>
              mul_nonneg hB (Real.rpow_nonneg (lt_trans one_pos ht).le _))),
            ← ENNReal.ofReal_mul hp.le, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos]
          congr 1
          rw [Real.one_rpow]
          have : p - 1 - r + 1 = -(r - p) := by ring
          rw [this]; field_simp

lemma young {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) : a * b ≤ a ^ (1 + 1 / q) + b ^ (q + 1) := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_mul]; exact add_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hb _)
  rcases hb.eq_or_lt with rfl | hb'
  · rw [mul_zero]; exact add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg le_rfl _)
  rcases le_total b (a ^ (1 / q)) with h | h
  · refine le_add_of_le_of_nonneg ?_ (Real.rpow_nonneg hb _)
    rw [Real.rpow_add ha', Real.rpow_one]; exact mul_le_mul_of_nonneg_left h ha
  · refine le_add_of_nonneg_of_le (Real.rpow_nonneg ha _) ?_
    have : a ≤ b ^ q := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hq.le
      rwa [← Real.rpow_mul ha, one_div_mul_cancel hq.ne', Real.rpow_one] at this
    rw [Real.rpow_add hb', Real.rpow_one]; exact mul_le_mul_of_nonneg_right this hb

/-- From `a ^ N ≤ c` with `a ≤ 1` and `N ≤ K` to `a ≤ c ^ (1 / K)`. -/
lemma root_bound {a c : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) {N K : ℕ} (hK : K ≠ 0) (hNK : N ≤ K) (h : a ^ N ≤ c) :
    a ≤ c ^ ((K : ℝ)⁻¹) := by
  have h1 : a ^ K ≤ c := (pow_le_pow_of_le_one ha ha1 hNK).trans h
  calc a = (a ^ K) ^ ((K : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hK).symm
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg ha _) h1 (by positivity)

/-- The one-dimensional estimate behind the induction step for `E`. -/
lemma est_E {u h : ℝ → ℝ} (hu : Measurable u) (hh : Measurable h) (hu0 : ∀ t, 0 ≤ u t) (hh1 : ∀ t, 1 ≤ h t)
    {S H H3 : ℝ} (hS0 : 0 ≤ S) (hH : 0 ≤ H) (hH3 : 0 ≤ H3) {N N' K k : ℕ} (hK : 1 ≤ K) (hN : N ≤ K) (hN' : N' ≤ K)
    (hk : 2 * K * (2 * K + 1) ≤ k)
    (hS : ∀ z, 0 < z → z * len (fun t => z < u t) ≤ S)
    (hG : 0 < S → ∀ z, S ≤ z → (z * len (fun t => z < u t) / S) ^ N ≤ H * S / z)
    (hL : ∀ s, 1 ≤ s → len (fun t => s < h t) ^ N' ≤ H3 / s) :
    ∫⁻ t, ENNReal.ofReal (u t * h t ^ ((k : ℝ)⁻¹)) ∂nu ≤
      ENNReal.ofReal ((4 * K + 3) * (S * (1 + H + H3) ^ ((K : ℝ)⁻¹))) := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hkr : (2 * K * (2 * K + 1) : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hkr
  rcases hS0.eq_or_lt with hS' | hSp
  · have hz : ∀ᵐ t ∂nu, u t = 0 := by
      have h1 : ∀ n : ℕ, nu {t | 1 / ((n : ℝ) + 1) < u t} = 0 := fun n => by
        have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have h2 := hS _ hp
        rw [← hS'] at h2
        have h3 : len (fun t => 1 / ((n : ℝ) + 1) < u t) = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right h2 hp) (len_nonneg _)
        rw [← len_eq (ms_gt hu _), h3, ENNReal.ofReal_zero]
      have h2 : ∀ᵐ t ∂nu, ∀ n : ℕ, ¬ 1 / ((n : ℝ) + 1) < u t :=
        ae_all_iff.2 fun n => by rw [ae_iff]; simpa using h1 n
      filter_upwards [h2] with t ht
      refine le_antisymm (not_lt.1 fun h => ?_) (hu0 t)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
      exact ht n hn
    have : ∫⁻ t, ENNReal.ofReal (u t * h t ^ ((k : ℝ)⁻¹)) ∂nu = 0 := by
      rw [← lintegral_zero (μ := nu)]
      refine lintegral_congr_ae ?_
      filter_upwards [hz] with t ht; simp [ht]
    rw [this]; exact bot_le
  have hKi : (K : ℝ)⁻¹ = 1 / K := (one_div _).symm
  have m1 := moment (v := fun t => u t / S) (hu.div_const S) (fun t => div_nonneg (hu0 t) hS0)
    (B := H ^ ((K : ℝ)⁻¹)) (p := 1 + 1 / (2 * K)) (r := 1 + (K : ℝ)⁻¹) (Real.rpow_nonneg hH _) (by positivity)
    (by rw [hKi]; have : 1 / (2 * (K : ℝ)) < 1 / K := one_div_lt_one_div_of_lt hK0 (by linarith)
        linarith) (fun s hs => by
      have hs0 : 0 < s := by linarith
      have e : (fun t => s < u t / S) = fun t => S * s < u t := by
        funext t; rw [lt_div_iff₀ hSp, mul_comm]
      rw [e]
      have h1 := hG hSp (S * s) (le_mul_of_one_le_right hS0 hs)
      have h2 := hS (S * s) (by positivity)
      set l := len (fun t => S * s < u t)
      have hl : 0 ≤ l := len_nonneg _
      have h3 : S * s * l / S = s * l := by field_simp
      have h4 : H * S / (S * s) = H / s := by field_simp
      rw [h3, h4] at h1
      have h5 := root_bound (by positivity) (by rw [← h3, div_le_one hSp]; exact h2) (by omega) hN h1
      rw [Real.div_rpow hH hs0.le] at h5
      rw [Real.rpow_neg hs0.le, Real.rpow_add hs0, Real.rpow_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at h5
      linarith)
  have m2 := moment hh (fun t => by linarith [hh1 t]) (B := H3 ^ ((K : ℝ)⁻¹)) (p := 1 / (2 * K)) (r := (K : ℝ)⁻¹)
    (Real.rpow_nonneg hH3 _) (by positivity) (by rw [hKi]; exact one_div_lt_one_div_of_lt hK0 (by linarith))
    (fun s hs => by
      have hs0 : 0 < s := by linarith
      have h5 := root_bound (len_nonneg _) (len_le_one _) (by omega) hN' (hL s hs)
      rwa [Real.div_rpow hH3 hs0.le, div_eq_mul_inv, ← Real.rpow_neg hs0.le] at h5)
  have pt : ∀ t, u t * h t ^ ((k : ℝ)⁻¹) ≤ S * ((u t / S) ^ (1 + 1 / (2 * (K : ℝ))) + h t ^ (1 / (2 * (K : ℝ)))) := by
    intro t
    have hht := hh1 t
    have y := young (a := u t / S) (b := h t ^ ((k : ℝ)⁻¹)) (q := 2 * K) (div_nonneg (hu0 t) hS0)
      (Real.rpow_nonneg (by linarith) _) (by positivity)
    have h2 : (h t ^ ((k : ℝ)⁻¹)) ^ (2 * (K : ℝ) + 1) ≤ h t ^ (1 / (2 * (K : ℝ))) := by
      rw [← Real.rpow_mul (by linarith)]
      refine Real.rpow_le_rpow_of_exponent_le hht ?_
      rw [inv_mul_le_iff₀ hk0, mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    calc u t * h t ^ ((k : ℝ)⁻¹) = S * (u t / S * h t ^ ((k : ℝ)⁻¹)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hS0
  have mv : Measurable fun t => (u t / S) ^ (1 + 1 / (2 * (K : ℝ))) := (hu.div_const S).pow_const _
  calc ∫⁻ t, ENNReal.ofReal (u t * h t ^ ((k : ℝ)⁻¹)) ∂nu
      ≤ ∫⁻ t, ENNReal.ofReal S * (ENNReal.ofReal ((u t / S) ^ (1 + 1 / (2 * (K : ℝ)))) +
          ENNReal.ofReal (h t ^ (1 / (2 * (K : ℝ))))) ∂nu := by
        refine lintegral_mono fun t => ?_
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg (div_nonneg (hu0 t) hS0) _) (Real.rpow_nonneg (by linarith [hh1 t]) _),
          ← ENNReal.ofReal_mul hS0]
        exact ENNReal.ofReal_le_ofReal (pt t)
    _ = ENNReal.ofReal S * (∫⁻ t, ENNReal.ofReal ((u t / S) ^ (1 + 1 / (2 * (K : ℝ)))) ∂nu +
          ∫⁻ t, ENNReal.ofReal (h t ^ (1 / (2 * (K : ℝ)))) ∂nu) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left mv.ennreal_ofReal]
    _ ≤ _ := by
        have hb1 : 0 ≤ H ^ ((K : ℝ)⁻¹) := Real.rpow_nonneg hH _
        have hb3 : 0 ≤ H3 ^ ((K : ℝ)⁻¹) := Real.rpow_nonneg hH3 _
        have e1 : (1 + 1 / (2 * (K : ℝ))) / (1 + (K : ℝ)⁻¹ - (1 + 1 / (2 * (K : ℝ)))) = 2 * K + 1 := by
          field_simp; ring
        have e2 : 1 / (2 * (K : ℝ)) / ((K : ℝ)⁻¹ - 1 / (2 * (K : ℝ))) = 1 := by field_simp; norm_num
        rw [e1] at m1; rw [e2] at m2
        refine (mul_le_mul_right (add_le_add m1 m2) _).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hS0]
        refine ENNReal.ofReal_le_ofReal ?_
        set X := (1 + H + H3) ^ ((K : ℝ)⁻¹)
        have x1 : 1 ≤ X := Real.one_le_rpow (by linarith) (by positivity)
        have x2 : H ^ ((K : ℝ)⁻¹) ≤ X := Real.rpow_le_rpow hH (by linarith) (by positivity)
        have x3 : H3 ^ ((K : ℝ)⁻¹) ≤ X := Real.rpow_le_rpow hH3 (by linarith) (by positivity)
        have : 1 + H ^ ((K : ℝ)⁻¹) * (2 * K + 1) + (1 + H3 ^ ((K : ℝ)⁻¹) * 1) ≤ (4 * K + 3) * X := by
          nlinarith [mul_le_mul_of_nonneg_right x2 (by positivity : (0 : ℝ) ≤ 2 * K + 1)]
        nlinarith [mul_le_mul_of_nonneg_left this hS0]

end OMA.Per

namespace OMA.Per

open Filter Topology Set MeasureTheory
open scoped ENNReal

/-- The transported integrand: `∫ u = ∫ trF` over the unit interval. -/
noncomputable def trF (u : ℝ → ℝ) (S : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  S * len (fun s => S * t < u s) + k * S / t ^ (k + 1) * len (fun s => S / t ^ k < u s)

lemma trF_nonneg (u : ℝ → ℝ) {S : ℝ} (hS : 0 ≤ S) (k : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ trF u S k t :=
  add_nonneg (mul_nonneg hS (len_nonneg _)) (mul_nonneg (by positivity) (len_nonneg _))

lemma trF_int {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ t, 0 ≤ u t) {S : ℝ} (hS : 0 < S) {k : ℕ} (hk : 1 ≤ k) :
    ∫⁻ t, ENNReal.ofReal (u t) ∂nu = ∫⁻ t, ENNReal.ofReal (trF u S k t) ∂nu := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  rw [lintegral_eq_lintegral_meas_lt nu (Eventually.of_forall hu0) hu.aemeasurable,
    ← Ioc_union_Ioi_eq_Ioi hS.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
    setLIntegral_congr (Ioo_ae_eq_Ioc (α := ℝ) (μ := volume)).symm]
  have i1 : (fun t : ℝ => S * t) '' Ioo 0 1 = Ioo 0 S := by
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨mul_pos hS ht.1, by simpa using mul_lt_mul_of_pos_left ht.2 hS⟩
    · intro hz
      exact ⟨z / S, ⟨div_pos hz.1 hS, (div_lt_one hS).2 hz.2⟩, by field_simp⟩
  have i2 : (fun t : ℝ => S * (t ^ k)⁻¹) '' Ioo 0 1 = Ioi S := by
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩
      have h1 : t ^ k < 1 := pow_lt_one₀ ht.1.le ht.2 (by omega)
      have h2 : 1 < (t ^ k)⁻¹ := (one_lt_inv₀ (pow_pos ht.1 _)).2 h1
      simpa using mul_lt_mul_of_pos_left h2 hS
    · intro hz
      have hz0 : 0 < z := lt_trans hS hz
      have hq : 0 < S / z := div_pos hS hz0
      refine ⟨(S / z) ^ ((k : ℝ)⁻¹), ⟨Real.rpow_pos_of_pos hq _, Real.rpow_lt_one hq.le ((div_lt_one hz0).2 hz) (by positivity)⟩, ?_⟩
      simp only
      rw [Real.rpow_inv_natCast_pow hq.le (by omega)]; field_simp
  have j1 : InjOn (fun t : ℝ => S * t) (Ioo 0 1) := fun a _ b _ h => mul_left_cancel₀ hS.ne' h
  have j2 : InjOn (fun t : ℝ => S * (t ^ k)⁻¹) (Ioo 0 1) := fun a ha b hb h => by
    have h1 : a ^ k = b ^ k := inv_injective (mul_left_cancel₀ hS.ne' h)
    exact (pow_left_inj₀ ha.1.le hb.1.le (by omega)).1 h1
  have d1 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => S * t) S (Ioo 0 1) t := fun t _ => by
    simpa using ((hasDerivAt_id t).const_mul S).hasDerivWithinAt
  have d2 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => S * (t ^ k)⁻¹)
      (S * (-(k * t ^ (k - 1)) / (t ^ k) ^ 2)) (Ioo 0 1) t := fun t ht =>
    (((hasDerivAt_pow k t).fun_inv (pow_pos ht.1 k).ne').const_mul S).hasDerivWithinAt
  have hm : Measurable fun z : ℝ => nu {s | z < u s} :=
    Antitone.measurable fun a b hab => measure_mono fun s hs => lt_of_le_of_lt hab hs
  rw [← i1, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo d1 j1, ← i2,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo d2 j2, ← lintegral_add_left]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 := ht.1
    beta_reduce
    rw [← len_eq (ms_gt hu _), ← len_eq (ms_gt hu _), ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (len_nonneg _))
      (mul_nonneg (abs_nonneg _) (len_nonneg _)), trF]
    congr 2
    · rw [abs_of_pos hS]
    · have e : |S * (-(k * t ^ (k - 1)) / (t ^ k) ^ 2)| = k * S / t ^ (k + 1) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [neg_div, mul_neg, abs_neg, abs_of_nonneg (by positivity), Nat.add_sub_cancel]
        field_simp
        try ring
      rw [e, div_eq_mul_inv S]
  · exact (measurable_const).mul (hm.comp (measurable_const.mul measurable_id))

lemma trF_le {u : ℝ → ℝ} {S H : ℝ} (hS : 0 < S) (hH : 0 ≤ H) {N k : ℕ} (hk : 1 ≤ k) (hN : N ≤ k)
    (hw : ∀ z, 0 < z → z * len (fun t => z < u t) ≤ S)
    (hG : ∀ z, S ≤ z → (z * len (fun t => z < u t) / S) ^ N ≤ H * S / z) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    trF u S k t ≤ (k + 1) * (S * (1 + H) ^ ((k : ℝ)⁻¹)) := by
  have ht0 := ht.1
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : 0 < t ^ k := pow_pos ht0 k
  have hz : S ≤ S / t ^ k := by
    rw [le_div_iff₀ hp]; exact mul_le_of_le_one_right hS.le (pow_le_one₀ ht0.le ht.2.le)
  have hz0 : 0 < S / t ^ k := div_pos hS hp
  set l := len (fun s => S / t ^ k < u s) with hl
  have hl0 : 0 ≤ l := len_nonneg _
  have h1 := root_bound (by positivity) ((div_le_one hS).2 (hw _ hz0)) (by omega : k ≠ 0) hN (hG _ hz)
  have e : H * S / (S / t ^ k) = H * t ^ k := by field_simp
  rw [e, Real.mul_rpow hH hp.le, Real.pow_rpow_inv_natCast ht0.le (by omega), ← hl] at h1
  have e2 : S / t ^ k * l / S = l / t ^ k := by field_simp
  rw [e2, div_le_iff₀ hp] at h1
  have h2 : k * S / t ^ (k + 1) * l ≤ k * S * H ^ ((k : ℝ)⁻¹) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), pow_succ]
    calc k * S * l ≤ k * S * (H ^ ((k : ℝ)⁻¹) * t * t ^ k) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have h3 : S * len (fun s => S * t < u s) ≤ S := mul_le_of_le_one_right hS.le (len_le_one _)
  have x1 : 1 ≤ (1 + H) ^ ((k : ℝ)⁻¹) := Real.one_le_rpow (by linarith) (by positivity)
  have x2 : H ^ ((k : ℝ)⁻¹) ≤ (1 + H) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow hH (by linarith) (by positivity)
  rw [trF]
  have h4 : S ≤ S * (1 + H) ^ ((k : ℝ)⁻¹) := le_mul_of_one_le_right hS.le x1
  have h5 := mul_le_mul_of_nonneg_left x2 (by positivity : 0 ≤ k * S)
  nlinarith

/-- `t ↦ 1/(1-t) - 1/t` maps the unit interval onto the line. -/
noncomputable def psi (t : ℝ) : ℝ := (1 - t)⁻¹ - t⁻¹
noncomputable def dpsi (t : ℝ) : ℝ := ((1 - t) ^ 2)⁻¹ + (t ^ 2)⁻¹

lemma dpsi_nonneg (t : ℝ) : 0 ≤ dpsi t := by unfold dpsi; positivity

lemma line_int (g : ℝ → ℝ≥0∞) : ∫⁻ y, g y = ∫⁻ t, ENNReal.ofReal (dpsi t) * g (psi t) ∂nu := by
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt psi (dpsi t) t := fun t ht => by
    have h1 : (1 - t) ≠ 0 := by linarith [ht.2]
    have a := ((hasDerivAt_id t).const_sub 1).fun_inv h1
    have b := (hasDerivAt_id t).fun_inv ht.1.ne'
    have c : HasDerivAt psi _ t := a.sub b
    refine c.congr_deriv ?_
    have h2 := ht.1.ne'
    simp only [dpsi, id]
    rw [neg_neg, neg_div, sub_neg_eq_add, one_div, one_div]
  have hmono : StrictMonoOn psi (Ioo 0 1) := fun a ha b hb hab => by
    have h1 : (1 - a)⁻¹ < (1 - b)⁻¹ := inv_strictAnti₀ (by linarith [hb.2]) (by linarith)
    have h2 : b⁻¹ < a⁻¹ := inv_strictAnti₀ ha.1 hab
    simp only [psi]; linarith
  have him : psi '' Ioo 0 1 = univ := by
    refine eq_univ_of_forall fun y => ?_
    have hy := abs_nonneg y
    set a := (|y| + 3)⁻¹ with ha
    have ha0 : 0 < a := by positivity
    have ha1 : a ≤ 1 / 3 := by rw [ha, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hai : a⁻¹ = |y| + 3 := by rw [ha, inv_inv]
    have hb : (1 - a)⁻¹ ≤ 3 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    have hc : ContinuousOn psi (Icc a (1 - a)) := fun t ht =>
      (hd t ⟨lt_of_lt_of_le ha0 ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt
    have := intermediate_value_Icc (by linarith) hc
    obtain ⟨t, ht, hty⟩ := this (show y ∈ Icc (psi a) (psi (1 - a)) by
      constructor
      · simp only [psi, hai]; linarith [neg_abs_le y]
      · simp only [psi, sub_sub_cancel, hai]; linarith [le_abs_self y])
    exact ⟨t, ⟨lt_of_lt_of_le ha0 ht.1, by linarith [ht.2]⟩, hty⟩
  rw [← setLIntegral_univ, ← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun t ht => (hd t ht).hasDerivWithinAt) hmono.injOn]
  exact lintegral_congr fun t => by rw [abs_of_nonneg (dpsi_nonneg t)]

lemma split_int {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, g w = ∫⁻ x : Fin n → ℝ, ∫⁻ y : ℝ, g (Fin.cons y x) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  rw [← hmp.lintegral_comp hg, Measure.volume_eq_prod]
  refine (lintegral_prod_symm' _ (hg.comp hmp.measurable)).trans ?_
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  change g (Fin.insertNth 0 y x) = _
  rw [Fin.insertNth_zero']

end OMA.Per

namespace OMA.Per

open Filter Topology Set MeasureTheory

/-- Specialization to two variables: the outer one is `T`, the inner one is the value `z`. -/
noncomputable def sp2 {V : Type} (x : V → ℝ) (p : MvPolynomial (Option (Option V)) KK) : Polynomial (Polynomial ℝ) :=
  MvPolynomial.eval₂ (Polynomial.C.comp (Polynomial.C.comp ph))
    (fun o => o.elim (Polynomial.C Polynomial.X) fun o => o.elim Polynomial.X fun v => Polynomial.C (Polynomial.C (x v))) p

lemma sp2_eval {V : Type} (x : V → ℝ) (p : MvPolynomial (Option (Option V)) KK) (T z : ℝ) :
    ((sp2 x p).map (Polynomial.evalRingHom z)).eval T =
      MvPolynomial.eval₂ ph (fun o => o.elim z fun o => o.elim T x) p := by
  rw [sp2, ← Polynomial.coe_evalRingHom, ← Polynomial.coe_mapRingHom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  · ext; simp
  · funext o; rcases o with _ | _ | v <;> simp

lemma sp2_deg {V : Type} (x : V → ℝ) (p : MvPolynomial (Option (Option V)) KK) (i : ℕ) :
    ((sp2 x p).coeff i).natDegree ≤ p.support.sup fun s => s none := by
  classical
  rw [sp2, MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  refine le_trans ?_ (Finset.le_sup (f := fun s : Option (Option V) →₀ ℕ => s none) hs)
  have key : ∀ F : Finset (Option (Option V)), ∃ (a : ℕ) (c : ℝ) (b : ℕ), b ≤ s none ∧ (none ∉ F → b = 0) ∧
      ∏ i ∈ F, (Option.elim i (Polynomial.C Polynomial.X) fun o => o.elim Polynomial.X fun v =>
        Polynomial.C (Polynomial.C (x v)) : Polynomial (Polynomial ℝ)) ^ s i =
      Polynomial.C (Polynomial.C c * Polynomial.X ^ b) * Polynomial.X ^ a := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨0, 1, 0, Nat.zero_le _, fun _ => rfl, by simp⟩
    | insert o F ho ih =>
      obtain ⟨a, c, b, h1, h2, h3⟩ := ih
      rw [Finset.prod_insert ho, h3]
      rcases o with _ | _ | v
      · refine ⟨a, c, s none, le_rfl, fun h => absurd (Finset.mem_insert_self _ _) h, ?_⟩
        rw [h2 ho]; simp only [Option.elim, map_mul, map_pow]; ring
      · refine ⟨s (some none) + a, c, b, h1, fun h => h2 fun h' => h (Finset.mem_insert_of_mem h'), ?_⟩
        simp only [Option.elim, map_mul, map_pow]; ring
      · refine ⟨a, x v ^ s (some (some v)) * c, b, h1, fun h => h2 fun h' => h (Finset.mem_insert_of_mem h'), ?_⟩
        simp only [Option.elim, map_mul, map_pow]; ring
  obtain ⟨a, c, b, h1, -, h3⟩ := key s.support
  rw [h3]
  simp only [RingHom.comp_apply]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  split_ifs
  · rw [mul_one]
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans h1)
  · simp

/-- A nonzero polynomial relation `P(T, z) = 0` forces `z ^ N * T` to be bounded for small `z ≥ 0` and `T ≥ 1`. -/
lemma rel_bound (P : Polynomial (Polynomial ℝ)) (hP : P ≠ 0) (N : ℕ) (hN : P.leadingCoeff.natDegree ≤ N) :
    ∃ C η : ℝ, 0 < η ∧ ∀ T z : ℝ, 1 ≤ T → 0 ≤ z → z ≤ η →
      (P.map (Polynomial.evalRingHom z)).eval T = 0 → z ^ N * T ≤ C := by
  have hq : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP
  set q := P.leadingCoeff with hqd
  obtain ⟨r, hr, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq 0
  set m := Polynomial.rootMultiplicity 0 q
  have hr0 : r.eval 0 ≠ 0 := fun h => hnd (Polynomial.dvd_iff_isRoot.2 h)
  have hm : m ≤ N := by
    refine le_trans ?_ hN
    refine (Polynomial.rootMultiplicity_le_iff hq 0 _).2 fun h => ?_
    have := Polynomial.natDegree_le_of_dvd h hq
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at this; omega
  have hev : ∀ᶠ z in 𝓝 (0 : ℝ), |r.eval 0| / 2 < |r.eval z| :=
    (r.continuous.abs.tendsto 0).eventually_const_lt (half_lt_self (abs_pos.2 hr0))
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 hev
  have hb : ∀ i, ∃ B, ∀ z ∈ Icc (0 : ℝ) 1, |(P.coeff i).eval z| ≤ B := fun i => by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) (P.coeff i).continuous.continuousOn
    exact ⟨B, fun z hz => by simpa using hB z hz⟩
  choose B hB using hb
  have hB0 : ∀ i, 0 ≤ B i := fun i => (abs_nonneg _).trans (hB i 0 (by simp))
  set ρ := |r.eval 0| / 2
  have hρ : 0 < ρ := half_pos (abs_pos.2 hr0)
  set D := ∑ i ∈ Finset.range P.natDegree, B i
  refine ⟨D / ρ, min (η / 2) 1, by positivity, fun T z hT hz hzη h0 => ?_⟩
  have hz1 : z ≤ 1 := hzη.trans (min_le_right _ _)
  have hzr : ρ < |r.eval z| := hη' (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hz]; linarith [hzη.trans (min_le_left _ _)])
  have hqz : q.eval z = z ^ m * r.eval z := by rw [hr]; simp
  have hsum : (P.map (Polynomial.evalRingHom z)).eval T =
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).eval z * T ^ i := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]; rfl
  rw [hsum, Finset.sum_range_succ] at h0
  have hT0 : 0 < T := by linarith
  have h1 : |q.eval z| * T ^ P.natDegree * T ≤ D * T ^ P.natDegree := by
    have e : q.eval z * T ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, (P.coeff i).eval z * T ^ i := by
      rw [hqd, Polynomial.leadingCoeff]; linarith
    have e2 : |q.eval z| * T ^ P.natDegree = |∑ i ∈ Finset.range P.natDegree, (P.coeff i).eval z * T ^ i| := by
      rw [← abs_neg (∑ i ∈ _, _), ← e, abs_mul, abs_of_pos (pow_pos hT0 _)]
    rw [e2]
    calc _ ≤ (∑ i ∈ Finset.range P.natDegree, |(P.coeff i).eval z * T ^ i|) * T :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hT0.le
      _ ≤ D * T ^ P.natDegree := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_of_pos (pow_pos hT0 _), mul_assoc, ← pow_succ]
          exact mul_le_mul (hB i z ⟨hz, hz1⟩) (pow_le_pow_right₀ hT (Finset.mem_range.1 hi)) (by positivity) (hB0 i)
  have h2 : |q.eval z| * T ≤ D := by
    have : 0 < T ^ P.natDegree := pow_pos hT0 _
    nlinarith [mul_right_comm |q.eval z| (T ^ P.natDegree) T, le_of_mul_le_mul_right (a := T ^ P.natDegree) (b := |q.eval z| * T) (c := D) (by linarith [mul_right_comm |q.eval z| (T ^ P.natDegree) T]) this]
  rw [le_div_iff₀ hρ]
  rw [hqz, abs_mul, abs_of_nonneg (pow_nonneg hz _)] at h2
  have h3 : z ^ N ≤ z ^ m := pow_le_pow_of_le_one hz hz1 hm
  have h4 : 0 ≤ z ^ m := pow_nonneg hz _
  calc z ^ N * T * ρ ≤ z ^ m * T * |r.eval z| := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right h3 hT0.le) hzr.le hρ.le (by positivity)
    _ = z ^ m * |r.eval z| * T := by ring
    _ ≤ D := h2

/-- Uniform decay: one exponent works for all parameters. -/
theorem unif {V : Type} {G : (V → ℝ) → ℝ → ℝ} (hG : DF (fun w : Option V → ℝ => G (w ∘ some) (w none))) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ x, (∀ T, 0 ≤ G x T) → Tendsto (G x) atTop (𝓝 0) →
      ∃ C T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T → G x T ^ N * T ≤ C := by
  classical
  obtain ⟨κ, _, p, W, e⟩ := hG
  let M := ∑ j, (p j).support.sup fun s => s none
  refine ⟨M + 1, by omega, fun x h0 hlim => ?_⟩
  have hmem : ∀ T z, z = G x T ↔
      (fun j => SignType.sign (((sp2 x (p j)).map (Polynomial.evalRingHom z)).eval T)) ∈ W := fun T z => by
    have := Set.ext_iff.1 e (fun o => o.elim z fun o => o.elim T x)
    simp only [mem_ofPred_eq, Function.comp_def, Option.elim] at this
    rw [this]; simp only [sp2_eval]; rfl
  have hrel : ∀ T, ∃ j, sp2 x (p j) ≠ 0 ∧ ((sp2 x (p j)).map (Polynomial.evalRingHom (G x T))).eval T = 0 := by
    intro T
    by_contra hcon
    push Not at hcon
    have hev : ∀ᶠ z in 𝓝 (G x T), ∀ j, SignType.sign (((sp2 x (p j)).map (Polynomial.evalRingHom z)).eval T) =
        SignType.sign (((sp2 x (p j)).map (Polynomial.evalRingHom (G x T))).eval T) := by
      refine eventually_all.2 fun j => ?_
      by_cases hz : sp2 x (p j) = 0
      · simp [hz]
      · have hh : ∀ z, ((sp2 x (p j)).map (Polynomial.evalRingHom z)).eval T =
            ((sp2 x (p j)).eval (Polynomial.C T)).eval z := fun z => by
          rw [Polynomial.eval_map, ← Polynomial.coe_evalRingHom (r := z), Polynomial.eval, Polynomial.hom_eval₂]
          simp
        have := hcon j hz
        simp only [hh] at this ⊢
        exact ev_nhds_sign this
    have h1 := (hmem T (G x T)).1 rfl
    have h2 : ∀ᶠ z in 𝓝 (G x T), z = G x T := by
      filter_upwards [hev] with z hz
      rw [hmem, funext hz]; exact h1
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h2
    have := hb (y := G x T + ε / 2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; exact half_lt_self hε)
    linarith
  have hb : ∀ j, ∃ C η : ℝ, 0 < η ∧ (sp2 x (p j) ≠ 0 → ∀ T z : ℝ, 1 ≤ T → 0 ≤ z → z ≤ η →
      ((sp2 x (p j)).map (Polynomial.evalRingHom z)).eval T = 0 → z ^ (M + 1) * T ≤ C) := fun j => by
    by_cases hz : sp2 x (p j) = 0
    · exact ⟨0, 1, one_pos, fun h => absurd hz h⟩
    · obtain ⟨C, η, h1, h2⟩ := rel_bound (sp2 x (p j)) hz (M + 1) (((sp2_deg x (p j) _).trans
        (Finset.single_le_sum (f := fun j => (p j).support.sup fun s => s none) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j))).trans (Nat.le_succ _))
      exact ⟨C, η, h1, fun _ => h2⟩
  choose C η hη hC using hb
  have hev : ∀ᶠ T in atTop, ∀ j, G x T ≤ η j :=
    eventually_all.2 fun j => hlim.eventually_le_const (hη j)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hev
  refine ⟨∑ j, |C j|, max T₁ 1, le_max_right _ _, fun T hT => ?_⟩
  obtain ⟨j, hj1, hj2⟩ := hrel T
  refine (hC j hj1 T _ ((le_max_right _ _).trans hT) (h0 T) (hT₁ T ((le_max_left _ _).trans hT) j) hj2).trans ?_
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

end OMA.Per

namespace OMA.Per

open Filter Topology Set MeasureTheory
open scoped ENNReal

variable {V : Type}

/-- Two-variable definable functions. -/
def DF2 (U : (V → ℝ) → ℝ → ℝ) : Prop := DF (fun w : Option V → ℝ => U (w ∘ some) (w none))

lemma DF2.ren {U : (V → ℝ) → ℝ → ℝ} (h : DF2 U) :
    DF (fun w : Option (Option V) → ℝ => U ((w ∘ some) ∘ some) (w none)) :=
  (DF.rename h (Option.map some)).congr fun w => by simp [Function.comp_def]

lemma len_DF2 {U : (V → ℝ) → ℝ → ℝ} (h : DF2 U) : DF2 (fun x z => len (fun t => z < U x t)) :=
  len_DF (A := fun (w : Option V → ℝ) t => w none < U (w ∘ some) t) (DP.lt (DF.coord (some none)) h.ren)

lemma DF.abs {f : (V → ℝ) → ℝ} (hf : DF f) : DF (fun y => |f y|) := by
  classical
  refine (DF.ite (DP.le DF.zero hf) hf (DF.zero.sub hf)).congr fun y => ?_
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h), zero_sub]

lemma sup2 {P : (V → ℝ) → ℝ → Prop} {g : (V → ℝ) → ℝ → ℝ} (hP : DP (fun w : Option V → ℝ => P (w ∘ some) (w none)))
    (hg : DF2 g) : DF (fun x => SupSet.sSup {w | ∃ z, P x z ∧ w = g x z}) := by
  refine DF.sup' (P := fun x w => ∃ z, P x z ∧ w = g x z) ?_
  refine DP.ex (P := fun (v : Option V → ℝ) z => P (v ∘ some) z ∧ v none = g (v ∘ some) z) ?_
  refine DP.and ?_ (DP.eq (DF.coord (some none)) hg.ren)
  exact (DP.rename hP (Option.map some)).congr fun w => by simp [Function.comp_def]

/-- Weak-type data for a definable family of integrable functions on the unit interval. -/
lemma weak_data {U : (V → ℝ) → ℝ → ℝ} (hU : DF2 U) :
    ∃ (S H : (V → ℝ) → ℝ) (N : ℕ), DF S ∧ DF H ∧ (∀ x, 0 ≤ S x) ∧ (∀ x, 0 ≤ H x) ∧
      ∀ x, Measurable (U x) → ∫⁻ t, ENNReal.ofReal (U x t) ∂nu ≠ ∞ →
        ENNReal.ofReal (S x) ≤ ∫⁻ t, ENNReal.ofReal (U x t) ∂nu ∧
        (∀ z, 0 < z → z * len (fun t => z < U x t) ≤ S x) ∧
        (0 < S x → ∀ z, S x ≤ z → (z * len (fun t => z < U x t) / S x) ^ N ≤ H x * S x / z) := by
  have hl := len_DF2 hU
  obtain ⟨N, hN, hunif⟩ := unif (G := fun x T => |T| * len (fun t => T < U x t)) ((DF.coord none).abs.mul hl)
  let S : (V → ℝ) → ℝ := fun x => SupSet.sSup {w | ∃ z, 0 < z ∧ w = z * len (fun t => z < U x t)}
  let H0 : (V → ℝ) → ℝ := fun x => SupSet.sSup {w | ∃ z, (S x ≤ z ∧ 0 < z) ∧ w = (z * len (fun t => z < U x t)) ^ N * z}
  have hS : DF S := sup2 (P := fun _ z => 0 < z) (DP.lt DF.zero (DF.coord none)) ((DF.coord none).mul hl)
  have hH0 : DF H0 := sup2 (P := fun x z => S x ≤ z ∧ 0 < z)
    ((DP.le (hS.rename some) (DF.coord none)).and (DP.lt DF.zero (DF.coord none)))
    ((((DF.coord none).mul hl).pow N).mul (DF.coord none))
  have S0 : ∀ x, 0 ≤ S x := fun x => Real.sSup_nonneg (by
    rintro w ⟨z, hz, rfl⟩; exact mul_nonneg hz.le (len_nonneg _))
  have H00 : ∀ x, 0 ≤ H0 x := fun x => Real.sSup_nonneg (by
    rintro w ⟨z, hz, rfl⟩; exact mul_nonneg (pow_nonneg (mul_nonneg hz.2.le (len_nonneg _)) _) hz.2.le)
  refine ⟨S, fun x => H0 x / S x ^ (N + 1), N, hS, hH0.div (hS.pow _), S0,
    fun x => div_nonneg (H00 x) (pow_nonneg (S0 x) _), fun x hm hI => ?_⟩
  have hw : ∀ z, 0 < z → z * len (fun t => z < U x t) ≤ (∫⁻ t, ENNReal.ofReal (U x t) ∂nu).toReal :=
    fun z hz => weak_le' hm hI hz
  have hSb : ∀ z, 0 < z → z * len (fun t => z < U x t) ≤ S x := fun z hz =>
    le_csSup ⟨_, by rintro w ⟨z, hz, rfl⟩; exact hw z hz⟩ ⟨z, hz, rfl⟩
  refine ⟨?_, hSb, fun hSp z hz => ?_⟩
  · refine ENNReal.ofReal_le_of_le_toReal (Real.sSup_le ?_ ENNReal.toReal_nonneg)
    rintro w ⟨z, hz, rfl⟩; exact hw z hz
  · obtain ⟨C, T₀, hT₀, hC⟩ := hunif x (fun T => mul_nonneg (abs_nonneg _) (len_nonneg _)) (by
      refine (weak_tendsto hm hI).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with z hz; rw [abs_of_pos hz])
    have hz0 : 0 < z := lt_of_lt_of_le hSp hz
    have hb : (z * len (fun t => z < U x t)) ^ N * z ≤ H0 x := by
      refine le_csSup ⟨max C (S x ^ N * T₀), ?_⟩ ⟨z, ⟨hz, hz0⟩, rfl⟩
      rintro w ⟨z, ⟨-, hz⟩, rfl⟩
      rcases le_total T₀ z with h | h
      · refine le_max_of_le_left ?_
        have := hC z h
        rwa [abs_of_pos hz] at this
      · refine le_max_of_le_right ?_
        exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg hz.le (len_nonneg _)) (hSb z hz) _) h hz.le
          (pow_nonneg (S0 x) _)
    rw [div_pow, le_div_iff₀ hz0]
    have e : H0 x / S x ^ (N + 1) * S x = H0 x / S x ^ N := by field_simp; try ring
    rw [e, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hb (pow_nonneg (S0 x) _)

/-- Tail data for a definable family of finite functions on the unit interval. -/
lemma tail_data {U : (V → ℝ) → ℝ → ℝ} (hU : DF2 U) :
    ∃ (H : (V → ℝ) → ℝ) (N : ℕ), DF H ∧ (∀ x, 0 ≤ H x) ∧
      ∀ x, Measurable (U x) → ∀ s, 1 ≤ s → len (fun t => s < U x t) ^ N ≤ H x / s := by
  have hl := len_DF2 hU
  obtain ⟨N, hN, hunif⟩ := unif (G := fun x T => len (fun t => T < U x t)) hl
  refine ⟨fun x => SupSet.sSup {w | ∃ z, 1 ≤ z ∧ w = len (fun t => z < U x t) ^ N * z}, N,
    sup2 (P := fun _ z => 1 ≤ z) (DP.le DF.one (DF.coord none)) ((hl.pow N).mul (DF.coord none)),
    fun x => Real.sSup_nonneg ?_, fun x hm s hs => ?_⟩
  · rintro w ⟨z, hz, rfl⟩; exact mul_nonneg (pow_nonneg (len_nonneg _) _) (by linarith)
  · obtain ⟨C, T₀, hT₀, hC⟩ := hunif x (fun T => len_nonneg _) (len_tendsto hm)
    rw [le_div_iff₀ (by linarith)]
    refine le_csSup ⟨max C T₀, ?_⟩ ⟨s, hs, rfl⟩
    rintro w ⟨z, hz, rfl⟩
    rcases le_total T₀ z with h | h
    · exact le_max_of_le_left (hC z h)
    · refine le_max_of_le_right ?_
      calc _ ≤ 1 * z := mul_le_mul_of_nonneg_right (pow_le_one₀ (len_nonneg _) (len_le_one _)) (by linarith)
        _ ≤ T₀ := by linarith

/-- Moving the first variable to the unit interval. -/
noncomputable def mv {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) (x : Fin n → ℝ) (t : ℝ) : ℝ := f (Fin.cons (psi t) x)

lemma cons_DF {W : Type} {n : ℕ} {a : (W → ℝ) → ℝ} {b : Fin n → (W → ℝ) → ℝ} (ha : DF a) (hb : ∀ i, DF (b i))
    (i : Fin (n + 1)) : DF (fun w => (Fin.cons (a w) (fun i => b i w) : Fin (n + 1) → ℝ) i) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using ha
  · simpa using hb i

lemma mv_DF2 {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} (hf : DF f) : DF2 (mv f) := by
  have hp : DF (fun w : Option (Fin n) → ℝ => psi (w none)) :=
    ((DF.one.sub (DF.coord none)).inv).sub (DF.coord none).inv
  exact DF.comp hf (cons_DF hp fun i => DF.coord (some i))

lemma dpsi_DF {n : ℕ} : DF (fun w : Option (Fin n) → ℝ => dpsi (w none)) :=
  ((DF.one.sub (DF.coord none)).pow 2).inv.add ((DF.coord none).pow 2).inv

lemma DF2.meas {n : ℕ} {U : (Fin n → ℝ) → ℝ → ℝ} (h : DF2 U) : Measurable fun q : ℝ × (Fin n → ℝ) => U q.2 q.1 := by
  have h1 : DF (fun y : Fin (n + 1) → ℝ => U (fun i => y i.succ) (y 0)) :=
    (DF.rename h (fun o : Option (Fin n) => o.elim 0 Fin.succ)).congr fun y => by simp [Function.comp_def]
  have h2 : Measurable fun q : ℝ × (Fin n → ℝ) => (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ) := by
    refine measurable_pi_lambda _ fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using measurable_fst
    · simpa [Function.comp_def] using (measurable_pi_apply i).comp (measurable_snd (α := ℝ) (β := Fin n → ℝ))
  have := h1.meas.comp h2
  simpa [Function.comp_def] using this

lemma DF2.meas1 {n : ℕ} {U : (Fin n → ℝ) → ℝ → ℝ} (h : DF2 U) (x : Fin n → ℝ) : Measurable (U x) :=
  h.meas.comp (measurable_id.prodMk measurable_const)

lemma int_mv {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} (hf : Measurable f) :
    ∫⁻ y, ENNReal.ofReal (f y) = ∫⁻ x, ∫⁻ t, ENNReal.ofReal (dpsi t * mv f x t) ∂nu := by
  rw [split_int hf.ennreal_ofReal]
  refine lintegral_congr fun x => ?_
  rw [line_int]
  exact lintegral_congr fun t => (ENNReal.ofReal_mul (dpsi_nonneg t)).symm

/-- Integrability is open: an integrable definable function stays integrable after multiplication by a small power. -/
theorem main_E : ∀ (n : ℕ) {f h : (Fin n → ℝ) → ℝ}, DF f → DF h → (∀ y, 0 ≤ f y) → (∀ y, 1 ≤ h y) →
    ∫⁻ y, ENNReal.ofReal (f y) ≠ ∞ →
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∫⁻ y, ENNReal.ofReal (f y * h y ^ ((k : ℝ)⁻¹)) ≠ ∞ := by
  intro n
  induction n with
  | zero =>
    intro f h _ _ _ _ _
    refine ⟨1, le_rfl, fun k _ => ?_⟩
    rw [lintegral_unique]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  | succ n ih =>
    intro f h hf hh f0 h1 hI
    have hU : DF2 (fun x t => dpsi t * mv f x t) := dpsi_DF.mul (mv_DF2 hf)
    have hW : DF2 (mv h) := mv_DF2 hh
    obtain ⟨S, H, N, dS, dH, S0, H0, hw⟩ := weak_data hU
    obtain ⟨H3, N', dH3, H30, ht⟩ := tail_data hW
    rw [int_mv hf.meas] at hI
    have hfin : ∀ᵐ x, ∫⁻ t, ENNReal.ofReal (dpsi t * mv f x t) ∂nu ≠ ∞ := by
      have hm : Measurable fun x => ∫⁻ t, ENNReal.ofReal (dpsi t * mv f x t) ∂nu :=
        hU.meas.ennreal_ofReal.lintegral_prod_left'
      filter_upwards [ae_lt_top hm hI] with x hx using hx.ne
    have hSI : ∫⁻ x, ENNReal.ofReal (S x) ≠ ∞ := by
      refine ne_top_of_le_ne_top hI (lintegral_mono_ae ?_)
      filter_upwards [hfin] with x hx using (hw x (hU.meas1 x) hx).1
    obtain ⟨K₀, hK₀, hK⟩ := ih (h := fun x => 1 + H x + H3 x) dS ((DF.one.add dH).add dH3) S0
      (fun x => by linarith [H0 x, H30 x]) hSI
    let K := max K₀ (max N N')
    have hK1 : 1 ≤ K := hK₀.trans (le_max_left _ _)
    refine ⟨2 * K * (2 * K + 1), by nlinarith, fun k hk => ?_⟩
    have hfh : DF (fun y => f y * h y ^ ((k : ℝ)⁻¹)) :=
      hf.mul (hh.root (fun y => by linarith [h1 y]) (by nlinarith : 0 < k).ne')
    rw [int_mv hfh.meas]
    have hle : ∫⁻ x, ∫⁻ t, ENNReal.ofReal (dpsi t * mv (fun y => f y * h y ^ ((k : ℝ)⁻¹)) x t) ∂nu ≤
        ∫⁻ x, ENNReal.ofReal (4 * K + 3) * ENNReal.ofReal (S x * (1 + H x + H3 x) ^ ((K : ℝ)⁻¹)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hfin] with x hx
      obtain ⟨-, w1, w2⟩ := hw x (hU.meas1 x) hx
      have := est_E (hU.meas1 x) (hW.meas1 x) (fun t => mul_nonneg (dpsi_nonneg t) (f0 _)) (fun t => h1 _)
        (S0 x) (H0 x) (H30 x) hK1 ((le_max_left N N').trans (le_max_right _ _))
        ((le_max_right N N').trans (le_max_right _ _)) hk w1 w2 (ht x (hW.meas1 x))
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine le_trans (le_of_eq (lintegral_congr fun t => ?_)) this
      simp only [mv, mul_assoc]
    refine ne_top_of_le_ne_top ?_ hle
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hK K (le_max_left _ _))

end OMA.Per

namespace OMA.Per

open Filter Topology Set MeasureTheory
open scoped ENNReal

lemma cons_meas {n : ℕ} (x : Fin n → ℝ) : Measurable fun y : ℝ => (Fin.cons y x : Fin (n + 1) → ℝ) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero]; exact measurable_id
  · simp

lemma slice_vol {n : ℕ} {P : (Fin (n + 1) → ℝ) → Prop} (h : MeasurableSet {w | P w}) :
    volume {w | P w} = ∫⁻ x : Fin n → ℝ, volume {y : ℝ | P (Fin.cons y x)} := by
  rw [← lintegral_indicator_one h, split_int (measurable_one.indicator h)]
  refine lintegral_congr fun x => ?_
  have h2 : MeasurableSet {y : ℝ | P (Fin.cons y x)} := cons_meas x h
  rw [← lintegral_indicator_one h2]
  rfl

/-- The zero set of a nonzero polynomial is a null set. -/
lemma null_zeros : ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ), p ≠ 0 → volume {x | MvPolynomial.eval x p = 0} = 0 := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have : {x : Fin 0 → ℝ | MvPolynomial.eval x p = 0} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eval_C]
      intro h; apply hp; rw [MvPolynomial.eq_C_of_isEmpty p, h, map_zero]
    rw [this, measure_empty]
  | succ n ih =>
    intro p hp
    have hm : MeasurableSet {x | MvPolynomial.eval x p = 0} :=
      (isClosed_eq (MvPolynomial.continuous_eval p) continuous_const).measurableSet
    rw [slice_vol hm]
    set q := MvPolynomial.finSuccEquiv ℝ n p
    have hq : q ≠ 0 := by simpa [q] using hp
    have hc := ih _ (Polynomial.leadingCoeff_ne_zero.2 hq)
    have hae : ∀ᵐ x : Fin n → ℝ, MvPolynomial.eval x q.leadingCoeff ≠ 0 := by rw [ae_iff]; simpa using hc
    rw [← lintegral_zero (μ := (volume : Measure (Fin n → ℝ)))]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    have hr : q.map (MvPolynomial.eval x) ≠ 0 := fun h => hx (by
      have := congrArg (fun r => r.coeff q.natDegree) h
      simpa [Polynomial.coeff_map] using this)
    refine measure_mono_null (t := ((q.map (MvPolynomial.eval x)).roots.toFinset : Set ℝ)) (fun y hy => ?_)
      (Finset.measure_zero _ _)
    have h2 : MvPolynomial.eval (Fin.cons y x) p = 0 := hy
    rw [MvPolynomial.eval_eq_eval_mv_eval'] at h2
    simpa [hr] using h2

/-- A definable set has an open definable part of full measure. -/
lemma open_part {n : ℕ} {P : (Fin n → ℝ) → Prop} (h : DP P) :
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ U ⊆ {x | P x} ∧ volume U = volume {x | P x} := by
  obtain ⟨κ, _, p, W, e⟩ := h
  let r : κ → MvPolynomial (Fin n) ℝ := fun j => MvPolynomial.map ph (p j)
  have hr : ∀ x j, MvPolynomial.eval₂ ph x (p j) = MvPolynomial.eval x (r j) := fun x j =>
    (MvPolynomial.eval_map _ _ _).symm
  let Z : Set (Fin n → ℝ) := ⋃ j, {x | r j ≠ 0 ∧ MvPolynomial.eval x (r j) = 0}
  have hZ : volume Z = 0 := by
    refine measure_iUnion_null fun j => ?_
    by_cases hj : r j = 0
    · simp [hj]
    · simpa [hj] using null_zeros n (r j) hj
  refine ⟨{x | P x} \ Z, ?_, sdiff_subset, measure_sdiff_null hZ⟩
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hxZ⟩
  have hev : ∀ᶠ y in 𝓝 x, ∀ j, (r j ≠ 0 → MvPolynomial.eval y (r j) ≠ 0) ∧
      SignType.sign (MvPolynomial.eval y (r j)) = SignType.sign (MvPolynomial.eval x (r j)) := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : r j = 0
    · simp [hj]
    have h0 : MvPolynomial.eval x (r j) ≠ 0 := fun h => hxZ (mem_iUnion.2 ⟨j, hj, h⟩)
    have hc := (MvPolynomial.continuous_eval (r j)).tendsto x
    rcases lt_or_gt_of_ne h0 with h | h
    · filter_upwards [hc.eventually_lt_const h] with y hy
      exact ⟨fun _ => hy.ne, by rw [sign_neg hy, sign_neg h]⟩
    · filter_upwards [hc.eventually_const_lt h] with y hy
      exact ⟨fun _ => hy.ne', by rw [sign_pos hy, sign_pos h]⟩
  filter_upwards [hev] with y hy
  refine ⟨?_, fun hz => ?_⟩
  · rw [e] at hx ⊢
    simp only [mem_ofPred_eq, hr] at hx ⊢
    rw [funext fun j => (hy j).2]; exact hx
  · obtain ⟨j, h1, h2⟩ := mem_iUnion.1 hz
    exact (hy j).1 h1 h2

/-- Grid cubes of side `1 / M`. -/
def cube {n : ℕ} (M : ℕ) (j : Fin n → ℤ) : Set (Fin n → ℝ) :=
  univ.pi fun i => Ico ((j i : ℝ) / M) (((j i : ℝ) + 1) / M)

lemma mem_cube {n M : ℕ} (hM : 0 < M) (j : Fin n → ℤ) (x : Fin n → ℝ) : x ∈ cube M j ↔ ∀ i, ⌊x i * M⌋ = j i := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [cube, mem_univ_pi, mem_Ico, Int.floor_eq_iff, div_le_iff₀ hM', lt_div_iff₀ hM']

lemma cube_vol {n M : ℕ} (hM : 0 < M) (j : Fin n → ℤ) : volume (cube M j) = ((M : ℝ≥0∞) ^ n)⁻¹ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [cube, Real.volume_pi_Ico]
  have : ∀ i, ((j i : ℝ) + 1) / M - (j i : ℝ) / M = (M : ℝ)⁻¹ := fun i => by field_simp; ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_inv_of_pos hM', ENNReal.ofReal_natCast, ENNReal.inv_pow]

lemma cube_DP {n : ℕ} (M : ℕ) (j : Fin n → ℤ) : DP (fun x => x ∈ cube M j) := by
  have : DP (fun x : Fin n → ℝ => ∀ i, (j i : ℝ) / M ≤ x i ∧ x i < ((j i : ℝ) + 1) / M) :=
    DP.all_fin fun i => (DP.le ((DF.int _).div (DF.nat _)) (DF.coord i)).and
      (DP.lt (DF.coord i) (((DF.int _).add DF.one).div (DF.nat _)))
  exact this.congr fun x => by simp [cube]

/-- An open set of volume more than `c` contains grid cubes of total volume exactly `c`. -/
lemma grid {n c : ℕ} {U : Set (Fin n → ℝ)} (hUo : IsOpen U) (hlt : (c : ℝ≥0∞) < volume U) :
    ∃ (M : ℕ) (F : Finset (Fin n → ℤ)), 0 < M ∧ (∀ j ∈ F, cube M j ⊆ U) ∧ F.card = c * M ^ n := by
  classical
  obtain ⟨K, hKU, hK, hKv⟩ := hUo.exists_lt_isCompact hlt
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hUo hKU
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨M, hMm⟩ : ∃ M, M = m + 1 := ⟨_, rfl⟩
  have hM : 0 < M := by omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let J : Set (Fin n → ℤ) := {j | (cube M j ∩ K).Nonempty}
  have hJU : ∀ j ∈ J, cube M j ⊆ U := by
    rintro j ⟨x, hx, hxK⟩ y hy
    refine hδU (Metric.mem_thickening_iff.2 ⟨x, hxK, (dist_pi_lt_iff hδ).2 fun i => ?_⟩)
    have h1 : x i ∈ Ico ((j i : ℝ) / M) (((j i : ℝ) + 1) / M) := hx i (mem_univ _)
    have h2 : y i ∈ Ico ((j i : ℝ) / M) (((j i : ℝ) + 1) / M) := hy i (mem_univ _)
    have h3 : ((j i : ℝ) + 1) / M = (j i : ℝ) / M + 1 / M := by ring
    have h4 : (1 : ℝ) / M < δ := by rw [hMm]; simpa using hm
    rw [Real.dist_eq, abs_lt]
    rw [h3] at h1 h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hKJ : K ⊆ ⋃ j ∈ J, cube M j := fun x hx => by
    have : x ∈ cube M fun i => ⌊x i * M⌋ := (mem_cube hM _ _).2 fun _ => rfl
    exact mem_biUnion (show _ ∈ J from ⟨x, this, hx⟩) this
  have hMn0 : (M : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.ne')
  have hMnt : (M : ℝ≥0∞) ^ n ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top M)
  suffices hs : ∃ F : Finset (Fin n → ℤ), (F : Set _) ⊆ J ∧ F.card = c * M ^ n by
    obtain ⟨F, h1, h2⟩ := hs
    exact ⟨M, F, hM, fun j hj => hJU j (h1 hj), h2⟩
  on_goal 1 =>
    by_cases hf : J.Finite
    · have h1 : volume K ≤ hf.toFinset.card * ((M : ℝ≥0∞) ^ n)⁻¹ := by
        have h2 : K ⊆ ⋃ j ∈ hf.toFinset, cube M j := by simpa using hKJ
        refine (measure_mono h2).trans ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
        simp [cube_vol hM]
      have h2 : (c : ℝ≥0∞) * M ^ n < hf.toFinset.card := by
        have := hKv.trans_le h1
        rwa [← div_eq_mul_inv, ENNReal.lt_div_iff_mul_lt (Or.inl hMn0) (Or.inl hMnt)] at this
      have h3 : c * M ^ n ≤ hf.toFinset.card := by exact_mod_cast h2.le
      obtain ⟨F, hF, hFc⟩ := Finset.exists_subset_card_eq h3
      exact ⟨F, fun j hj => hf.mem_toFinset.1 (hF hj), hFc⟩
    · obtain ⟨F, hF, hFc⟩ := Set.Infinite.exists_subset_card_eq hf (c * M ^ n)
      exact ⟨F, hF, hFc⟩

/-- Removing an integer volume from a definable set. -/
theorem cut {n : ℕ} {P : (Fin n → ℝ) → Prop} (h : DP P) {c : ℕ} {d : ℝ≥0∞} (hd : d ≠ ∞) (hd0 : d ≠ 0)
    (hv : volume {x | P x} = d + c) : ∃ Q : (Fin n → ℝ) → Prop, DP Q ∧ volume {x | Q x} = d := by
  classical
  obtain ⟨U, hUo, hUP, hUv⟩ := open_part h
  have hlt : (c : ℝ≥0∞) < volume U := by
    rw [hUv, hv, add_comm]; exact ENNReal.lt_add_right (ENNReal.natCast_ne_top c) hd0
  obtain ⟨M, F, hM, hFU, hFc⟩ := grid hUo hlt
  have hMn0 : (M : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.ne')
  have hMnt : (M : ℝ≥0∞) ^ n ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top M)
  have hBm : ∀ j : Fin n → ℤ, MeasurableSet (cube M j) := fun j => (cube_DP M j).meas
  obtain ⟨B, hBd⟩ : ∃ B : Set (Fin n → ℝ), B = ⋃ j ∈ F, cube M j := ⟨_, rfl⟩
  have hBms : MeasurableSet B := by rw [hBd]; exact Finset.measurableSet_biUnion _ fun j _ => hBm j
  have hB : volume B = c := by
    have hdis : (F : Set (Fin n → ℤ)).PairwiseDisjoint (cube M) := fun a _ b _ hab => by
      refine Set.disjoint_left.2 fun x h1 h2 => hab ?_
      funext i; rw [← (mem_cube hM a x).1 h1 i, ← (mem_cube hM b x).1 h2 i]
    rw [hBd, measure_biUnion_finset hdis fun j _ => hBm j]
    simp only [cube_vol hM, Finset.sum_const, hFc, nsmul_eq_mul]
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, ENNReal.mul_inv_cancel hMn0 hMnt, mul_one]
  have hBP : B ⊆ {x | P x} := by
    rw [hBd]; exact iUnion₂_subset fun j hj => (hFU j hj).trans hUP
  have hQ : DP (fun x => x ∉ B) := by
    have h1 : DP (fun x => ∀ j : F, ¬ x ∈ cube M j.1) := DP.all_fin fun j => (cube_DP M j.1).not
    refine h1.congr fun x => ?_
    rw [hBd]; simp
  refine ⟨fun x => P x ∧ x ∉ B, h.and hQ, ?_⟩
  have e : {x | P x ∧ x ∉ B} = {x | P x} \ B := rfl
  have hc : (c : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top c
  rw [e, measure_sdiff hBP hBms.nullMeasurableSet (by rw [hB]; exact hc), hv, hB]
  exact ENNReal.add_sub_cancel_right hc

end OMA.Per

namespace OMA.Per

open Filter Topology Set MeasureTheory
open scoped ENNReal

/-- `p` is the finite volume of a definable set in `ℝ ^ n`. -/
def PPn (n : ℕ) (p : ℝ≥0∞) : Prop := p ≠ ∞ ∧ ∃ P : (Fin n → ℝ) → Prop, DP P ∧ volume {x | P x} = p

/-- Finite volumes in positive dimension. -/
def PP (p : ℝ≥0∞) : Prop := ∃ n, PPn (n + 1) p

lemma vol_Ioo01 (a b : ℝ) : volume {y : ℝ | a < y ∧ y < b} = ENNReal.ofReal (b - a) := Real.volume_Ioo

lemma tail_DP {n : ℕ} {P : (Fin n → ℝ) → Prop} (h : DP P) : DP (fun w : Fin (n + 1) → ℝ => P fun i => w i.succ) :=
  DP.rename h Fin.succ

lemma PPn.up {n : ℕ} {p : ℝ≥0∞} (h : PPn n p) : PPn (n + 1) p := by
  obtain ⟨hp, P, hP, rfl⟩ := h
  have hD : DP (fun w : Fin (n + 1) → ℝ => (0 < w 0 ∧ w 0 < 1) ∧ P fun i => w i.succ) :=
    ((DP.lt DF.zero (DF.coord 0)).and (DP.lt (DF.coord 0) DF.one)).and (tail_DP hP)
  refine ⟨hp, _, hD, ?_⟩
  rw [slice_vol hD.meas, ← lintegral_indicator_one hP.meas]
  refine lintegral_congr fun x => ?_
  by_cases hx : P x
  · rw [indicator_of_mem (show x ∈ {x | P x} from hx)]; simp [hx, vol_Ioo01]
  · rw [indicator_of_notMem (show x ∉ {x | P x} from hx)]; simp [hx]

lemma PPn.le {n m : ℕ} {p : ℝ≥0∞} (h : PPn n p) (hnm : n ≤ m) : PPn m p := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.up

lemma PPn.add {n : ℕ} {p q : ℝ≥0∞} (h : PPn n p) (h' : PPn n q) : PPn (n + 1) (p + q) := by
  obtain ⟨hp, P, hP, rfl⟩ := h
  obtain ⟨hq, Q, hQ, rfl⟩ := h'
  have c0 := DF.coord (0 : Fin (n + 1))
  have hA : DP (fun w : Fin (n + 1) → ℝ => (0 < w 0 ∧ w 0 < 1) ∧ P fun i => w i.succ) :=
    ((DP.lt DF.zero c0).and (DP.lt c0 DF.one)).and (tail_DP hP)
  have hB : DP (fun w : Fin (n + 1) → ℝ => (1 < w 0 ∧ w 0 < ((2 : ℕ) : ℝ)) ∧ Q fun i => w i.succ) :=
    ((DP.lt DF.one c0).and (DP.lt c0 (DF.nat 2))).and (tail_DP hQ)
  refine ⟨ENNReal.add_ne_top.2 ⟨hp, hq⟩, _, hA.or hB, ?_⟩
  have e : {w : Fin (n + 1) → ℝ | ((0 < w 0 ∧ w 0 < 1) ∧ P fun i => w i.succ) ∨
      ((1 < w 0 ∧ w 0 < ((2 : ℕ) : ℝ)) ∧ Q fun i => w i.succ)} =
      {w | (0 < w 0 ∧ w 0 < 1) ∧ P fun i => w i.succ} ∪
      {w | (1 < w 0 ∧ w 0 < ((2 : ℕ) : ℝ)) ∧ Q fun i => w i.succ} := rfl
  rw [e, measure_union (Set.disjoint_left.2 fun w h1 h2 => lt_asymm h1.1.2 h2.1.1) hB.meas]
  congr 1
  · rw [slice_vol hA.meas, ← lintegral_indicator_one hP.meas]
    refine lintegral_congr fun x => ?_
    by_cases hx : P x
    · rw [indicator_of_mem (show x ∈ {x | P x} from hx)]; simp [hx, vol_Ioo01]
    · rw [indicator_of_notMem (show x ∉ {x | P x} from hx)]; simp [hx]
  · rw [slice_vol hB.meas, ← lintegral_indicator_one hQ.meas]
    refine lintegral_congr fun x => ?_
    by_cases hx : Q x
    · rw [indicator_of_mem (show x ∈ {x | Q x} from hx)]
      simp only [Fin.cons_zero, Fin.cons_succ, hx, and_true, vol_Ioo01]; norm_num
    · rw [indicator_of_notMem (show x ∉ {x | Q x} from hx)]; simp [hx]

lemma PP.add {p q : ℝ≥0∞} (h : PP p) (h' : PP q) : PP (p + q) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  exact ⟨_, (hn.le (Nat.succ_le_succ (le_max_left n m))).add (hm.le (Nat.succ_le_succ (le_max_right n m)))⟩

/-- The integral of the positive part of a definable function is a volume. -/
lemma PP.region {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : DF g) (hI : ∫⁻ x, ENNReal.ofReal (g x) ≠ ∞) :
    PP (∫⁻ x, ENNReal.ofReal (g x)) := by
  have hD : DP (fun w : Fin (n + 1) → ℝ => 0 < w 0 ∧ w 0 < g fun i => w i.succ) :=
    (DP.lt DF.zero (DF.coord 0)).and (DP.lt (DF.coord 0) (hg.rename Fin.succ))
  refine ⟨n, hI, _, hD, ?_⟩
  rw [slice_vol hD.meas]
  refine lintegral_congr fun x => ?_
  simp [vol_Ioo01]

lemma PP.zero : PP 0 := by
  have := PP.region (n := 0) (g := fun _ => 0) DF.zero (by simp)
  simpa using this

/-- The integral of a definable function is complementary to a volume in a natural number. -/
theorem main_C : ∀ (n : ℕ) {f : (Fin n → ℝ) → ℝ}, DF f → (∀ y, 0 ≤ f y) → ∫⁻ y, ENNReal.ofReal (f y) ≠ ∞ →
    ∃ (c : ℕ) (p : ℝ≥0∞), PP p ∧ (∫⁻ y, ENNReal.ofReal (f y)) + p = c := by
  classical
  intro n
  induction n with
  | zero =>
    intro f hf f0 _
    obtain ⟨c, hc⟩ := exists_nat_ge (f default)
    have hg : DF (fun y => (c : ℝ) - f y) := (DF.nat c).sub hf
    have e : ∀ g : (Fin 0 → ℝ) → ℝ, ∫⁻ y, ENNReal.ofReal (g y) = ENNReal.ofReal (g default) := fun g => by
      rw [volume_pi, Measure.pi_of_empty _ default, lintegral_dirac]
    refine ⟨c, _, PP.region hg (by rw [e]; exact ENNReal.ofReal_ne_top), ?_⟩
    rw [e, e, ← ENNReal.ofReal_add (f0 _) (by linarith), add_sub_cancel, ENNReal.ofReal_natCast]
  | succ n ih =>
    intro f hf f0 hI
    have hU : DF2 (fun x t => dpsi t * mv f x t) := dpsi_DF.mul (mv_DF2 hf)
    set U : (Fin n → ℝ) → ℝ → ℝ := fun x t => dpsi t * mv f x t with hUd
    have U0 : ∀ x t, 0 ≤ U x t := fun x t => mul_nonneg (dpsi_nonneg t) (f0 _)
    obtain ⟨S, H, N, dS, dH, S0, H0, hw⟩ := weak_data hU
    have hIe := int_mv hf.meas
    rw [hIe] at hI ⊢
    have hfin : ∀ᵐ x, ∫⁻ t, ENNReal.ofReal (U x t) ∂nu ≠ ∞ := by
      have hm : Measurable fun x => ∫⁻ t, ENNReal.ofReal (U x t) ∂nu :=
        hU.meas.ennreal_ofReal.lintegral_prod_left'
      filter_upwards [ae_lt_top hm hI] with x hx using hx.ne
    have hSI : ∫⁻ x, ENNReal.ofReal (S x) ≠ ∞ := by
      refine ne_top_of_le_ne_top hI (lintegral_mono_ae ?_)
      filter_upwards [hfin] with x hx using (hw x (hU.meas1 x) hx).1
    obtain ⟨k₀, hk₀, hk⟩ := main_E n (h := fun x => 1 + H x) dS (DF.one.add dH) S0
      (fun x => by linarith [H0 x]) hSI
    obtain ⟨k, hkk, hkN⟩ : ∃ k, k₀ ≤ k ∧ N ≤ k := ⟨max k₀ N, le_max_left _ _, le_max_right _ _⟩
    have hk1 : 1 ≤ k := hk₀.trans hkk
    let G : (Fin n → ℝ) → ℝ := fun x => ((k + 1 : ℕ) : ℝ) * (S x * (1 + H x) ^ ((k : ℝ)⁻¹))
    have dG : DF G := (DF.nat _).mul (dS.mul ((DF.one.add dH).root (fun x => by linarith [H0 x]) (by omega)))
    have G0 : ∀ x, 0 ≤ G x := fun x =>
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (S0 x) (Real.rpow_nonneg (by linarith [H0 x]) _))
    have hGI : ∫⁻ x, ENNReal.ofReal (G x) ≠ ∞ := by
      have : ∀ x, ENNReal.ofReal (G x) = ENNReal.ofReal ((k + 1 : ℕ) : ℝ) *
          ENNReal.ofReal (S x * (1 + H x) ^ ((k : ℝ)⁻¹)) := fun x => ENNReal.ofReal_mul (Nat.cast_nonneg _)
      simp only [this]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hk k hkk)
    let T : (Fin n → ℝ) → ℝ → ℝ := fun x t => if 0 < S x then trF (U x) (S x) k t else 0
    have hl := len_DF2 hU
    have dT : DF2 T := by
      have s' : DF (fun w : Option (Fin n) → ℝ => S (w ∘ some)) := dS.rename some
      have t' : DF (fun w : Option (Fin n) → ℝ => w none) := DF.coord none
      have hc : ∀ {a : (Option (Fin n) → ℝ) → ℝ}, DF a →
          DF (fun w : Option (Fin n) → ℝ => len (fun s => a w < U (w ∘ some) s)) := fun {a} ha =>
        (DF.comp hl (g := fun (o : Option (Fin n)) (w : Option (Fin n) → ℝ) => o.elim (a w) (w ∘ some))
          (by rintro (_ | i); exacts [ha, DF.coord (some i)])).congr fun w => by simp [Function.comp_def]
      have h1 : DF (fun w : Option (Fin n) → ℝ => trF (U (w ∘ some)) (S (w ∘ some)) k (w none)) :=
        (s'.mul (hc (s'.mul t'))).add ((((DF.nat k).mul s').div (t'.pow (k + 1))).mul (hc (s'.div (t'.pow k))))
      exact DF.ite (DP.lt DF.zero s') h1 DF.zero
    have T0 : ∀ x t, t ∈ Ioo (0 : ℝ) 1 → 0 ≤ T x t := fun x t ht => by
      simp only [T]; split_ifs
      · exact trF_nonneg _ (S0 x) k ht.1
      · exact le_rfl
    have hT : ∀ᵐ x, ∫⁻ t, ENNReal.ofReal (U x t) ∂nu = ∫⁻ t, ENNReal.ofReal (T x t) ∂nu ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, T x t ≤ G x := by
      filter_upwards [hfin] with x hx
      obtain ⟨w0, w1, w2⟩ := hw x (hU.meas1 x) hx
      by_cases hS : 0 < S x
      · simp only [T, if_pos hS]
        refine ⟨trF_int (hU.meas1 x) (U0 x) hS hk1, fun t ht => ?_⟩
        refine (trF_le hS (H0 x) hk1 hkN w1 (w2 hS) ht).trans (le_of_eq ?_)
        simp only [G]; push_cast; ring
      · simp only [T, if_neg hS]
        refine ⟨?_, fun t _ => G0 x⟩
        have hS' : S x = 0 := le_antisymm (not_lt.1 hS) (S0 x)
        rw [lintegral_eq_lintegral_meas_lt nu (Eventually.of_forall (U0 x)) (hU.meas1 x).aemeasurable]
        simp only [ENNReal.ofReal_zero, lintegral_zero]
        rw [← lintegral_zero (μ := volume.restrict (Ioi (0 : ℝ)))]
        refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
        have h2 := w1 z hz
        rw [hS'] at h2
        have h3 : len (fun t => z < U x t) = 0 := le_antisymm (nonpos_of_mul_nonpos_right h2 hz) (len_nonneg _)
        beta_reduce
        rw [← len_eq (ms_gt (hU.meas1 x) _), h3, ENNReal.ofReal_zero]
    let D : (Fin (n + 1) → ℝ) → ℝ := fun w =>
      if 0 < w 0 ∧ w 0 < 1 then G (fun i => w i.succ) - T (fun i => w i.succ) (w 0) else 0
    have dD : DF D := by
      refine DF.ite ((DP.lt DF.zero (DF.coord 0)).and (DP.lt (DF.coord 0) DF.one)) ((dG.rename Fin.succ).sub ?_) DF.zero
      exact (DF.rename dT (fun o : Option (Fin n) => o.elim 0 Fin.succ)).congr fun w => by simp [Function.comp_def]
    have hDi : ∫⁻ w, ENNReal.ofReal (D w) = ∫⁻ x, ∫⁻ t, ENNReal.ofReal (G x - T x t) ∂nu := by
      rw [split_int dD.meas.ennreal_ofReal]
      refine lintegral_congr fun x => ?_
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem ht]; simp only [D, Fin.cons_zero, Fin.cons_succ]
        rw [if_pos ⟨ht.1, ht.2⟩]
      · rw [indicator_of_notMem ht]; simp only [D, Fin.cons_zero, Fin.cons_succ]
        rw [if_neg fun h => ht ⟨h.1, h.2⟩, ENNReal.ofReal_zero]
    have hsum : (∫⁻ x, ∫⁻ t, ENNReal.ofReal (U x t) ∂nu) + ∫⁻ w, ENNReal.ofReal (D w) =
        ∫⁻ x, ENNReal.ofReal (G x) := by
      rw [hDi, ← lintegral_add_left (hU.meas.ennreal_ofReal.lintegral_prod_left')]
      refine lintegral_congr_ae ?_
      filter_upwards [hT] with x hx
      rw [hx.1, ← lintegral_add_left (dT.meas1 x).ennreal_ofReal]
      have : ∫⁻ _, ENNReal.ofReal (G x) ∂nu = ENNReal.ofReal (G x) := by simp
      rw [← this]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      beta_reduce
      rw [← ENNReal.ofReal_add (T0 x t ht) (by linarith [hx.2 t ht]), add_sub_cancel]
    have hDfin : ∫⁻ w, ENNReal.ofReal (D w) ≠ ∞ := ne_top_of_le_ne_top (hsum ▸ hGI) le_add_self
    obtain ⟨c, p, hp, hc⟩ := ih dG G0 hGI
    exact ⟨c, _, (PP.region dD hDfin).add hp, by rw [← add_assoc, hsum, hc]⟩

/-- Differences of volumes are volumes. -/
theorem PP.sub {a b d : ℝ≥0∞} (ha : PP a) (hb : PP b) (h : a = b + d) : PP d := by
  classical
  by_cases hd0 : d = 0
  · rw [hd0]; exact PP.zero
  obtain ⟨n, hbt, P, hP, hv⟩ := hb
  have hi : ∫⁻ x, ENNReal.ofReal (if P x then 1 else 0) = b := by
    rw [← hv, ← lintegral_indicator_one hP.meas]
    refine lintegral_congr fun x => ?_
    by_cases hx : P x
    · rw [indicator_of_mem (show x ∈ {x | P x} from hx)]; simp [hx]
    · rw [indicator_of_notMem (show x ∉ {x | P x} from hx)]; simp [hx]
  obtain ⟨c, p, hp, hc⟩ := main_C (n + 1) (f := fun x => if P x then 1 else 0) (DF.ite hP DF.one DF.zero)
    (fun y => by split_ifs <;> norm_num) (by rw [hi]; exact hbt)
  rw [hi] at hc
  have hdt : d ≠ ∞ := by
    obtain ⟨m, hat, -⟩ := ha
    exact ne_top_of_le_ne_top hat (h ▸ le_add_self)
  obtain ⟨m, _, Q, hQ, hQv⟩ := ha.add hp
  obtain ⟨R, hR, hRv⟩ := cut hQ (c := c) hdt hd0 (by rw [hQv, h, ← hc]; ring)
  exact ⟨m, hdt, R, hR, hRv⟩

open OMA.S_mo_405458 in
lemma AS_to_DP {n : ℕ} {s : Set (Fin n → ℝ)} (h : AlgebraicSemialgebraic n s) : DP (fun x => x ∈ s) := by
  induction h with
  | positive p hp =>
    let q : MvPolynomial (Fin n) KK := ∑ m ∈ p.support, MvPolynomial.monomial m (⟨p.coeff m, (hp m).isIntegral⟩ : KK)
    have hq : MvPolynomial.map ph q = p := by
      simp only [q, map_sum, MvPolynomial.map_monomial]
      exact p.support_sum_monomial_coeff
    refine (DP.pos q).congr fun x => ?_
    rw [← MvPolynomial.eval_map, hq]; rfl
  | inter _ _ h1 h2 => exact h1.and h2
  | compl _ h1 => exact h1.not

open OMA.S_mo_405458 in
lemma DP_to_AS {n : ℕ} {P : (Fin n → ℝ) → Prop} (h : DP P) : AlgebraicSemialgebraic n {x | P x} := by
  classical
  have pos : ∀ p : MvPolynomial (Fin n) KK, AlgebraicSemialgebraic n {x | 0 < MvPolynomial.eval₂ ph x p} := fun p => by
    have := AlgebraicSemialgebraic.positive (MvPolynomial.map ph p) fun m => by
      rw [MvPolynomial.coeff_map]
      exact (show IsIntegral ℚ ((p.coeff m : KK) : ℝ) from (p.coeff m).2).isAlgebraic
    simpa only [MvPolynomial.eval_map] using this
  have un : ∀ {s t : Set (Fin n → ℝ)}, AlgebraicSemialgebraic n s → AlgebraicSemialgebraic n t →
      AlgebraicSemialgebraic n (s ∪ t) := fun hs ht => by
    have := (hs.compl.inter ht.compl).compl
    rwa [← compl_union, compl_compl] at this
  have uni : AlgebraicSemialgebraic n univ := by
    have := pos 1
    simpa using this
  obtain ⟨κ, _, p, W, e⟩ := h
  have sg : ∀ (j : κ) (s : SignType), AlgebraicSemialgebraic n {x | SignType.sign (MvPolynomial.eval₂ ph x (p j)) = s} := by
    intro j s
    have h1 := pos (p j)
    have h2 := pos (-p j)
    rcases signType_cases s with rfl | rfl | rfl
    · convert h1.compl.inter h2.compl using 1
      ext x
      simp only [sign_eq_zero_iff, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, MvPolynomial.eval₂_neg, not_lt]
      constructor
      · intro h; rw [h]; simp
      · rintro ⟨h3, h4⟩; linarith
    · convert h1 using 1; ext x; simp [sign_eq_one_iff]
    · convert h2 using 1; ext x; simp [sign_eq_neg_one_iff, MvPolynomial.eval₂_neg]
  have al : ∀ (σ : κ → SignType) (F : Finset κ),
      AlgebraicSemialgebraic n {x | ∀ j ∈ F, SignType.sign (MvPolynomial.eval₂ ph x (p j)) = σ j} := by
    intro σ F
    induction F using Finset.induction_on with
    | empty => simpa using uni
    | insert a F _ ih =>
      convert (sg a (σ a)).inter ih using 1
      ext x; simp
  have fin : ∀ F : Finset (κ → SignType),
      AlgebraicSemialgebraic n {x | (fun j => SignType.sign (MvPolynomial.eval₂ ph x (p j))) ∈ F} := by
    intro F
    induction F using Finset.induction_on with
    | empty => simpa using uni.compl
    | insert a F _ ih =>
      convert un (al a Finset.univ) ih using 1
      ext x; simp [funext_iff]
  rw [e]
  convert fin (Set.toFinite W).toFinset using 1
  ext x; simp

open OMA.S_mo_405458 in
lemma PP_of {d : ℕ} {x : ℝ} (h : RealDegreeLE d x) : PP (ENNReal.ofReal |x|) := by
  rcases h with rfl | ⟨n, s, hn, -, hs, -, hf, hv⟩
  · simpa using PP.zero
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨m, ENNReal.ofReal_ne_top, _, AS_to_DP hs, by rw [← hv, ENNReal.ofReal_toReal hf.ne]; rfl⟩

open OMA.S_mo_405458 in
lemma of_PP {x : ℝ} (h : PP (ENNReal.ofReal |x|)) : ∃ d, RealDegreeLE d x := by
  obtain ⟨n, hf, P, hP, hv⟩ := h
  exact ⟨n + 1, Or.inr ⟨n + 1, _, Nat.succ_pos _, le_rfl, DP_to_AS hP, hP.meas, by rw [hv]; exact hf.lt_top,
    by rw [hv, ENNReal.toReal_ofReal (abs_nonneg x)]⟩⟩

theorem add_closed {x y : ℝ} (hx : PP (ENNReal.ofReal |x|)) (hy : PP (ENNReal.ofReal |y|)) :
    PP (ENNReal.ofReal |x + y|) := by
  have key : ∀ a b : ℝ, 0 ≤ b → b ≤ a → PP (ENNReal.ofReal a) → PP (ENNReal.ofReal b) → PP (ENNReal.ofReal (a - b)) :=
    fun a b hb hab h1 h2 => h1.sub h2 (by rw [← ENNReal.ofReal_add hb (by linarith), add_sub_cancel])
  rcases abs_cases x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases abs_cases y with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
  · rw [abs_of_nonneg (by linarith), ENNReal.ofReal_add hx2 hy2, ← hx1, ← hy1]; exact hx.add hy
  · rcases le_total (-y) x with h | h
    · rw [abs_of_nonneg (by linarith)]
      have := key |x| |y| (abs_nonneg _) (by linarith) hx hy
      rwa [hx1, hy1, sub_neg_eq_add] at this
    · rw [abs_of_nonpos (by linarith)]
      have := key |y| |x| (abs_nonneg _) (by linarith) hy hx
      rwa [hx1, hy1, show -y - x = -(x + y) by ring] at this
  · rcases le_total (-x) y with h | h
    · rw [abs_of_nonneg (by linarith)]
      have := key |y| |x| (abs_nonneg _) (by linarith) hy hx
      rwa [hx1, hy1, show y - -x = x + y by ring] at this
    · rw [abs_of_nonpos (by linarith)]
      have := key |x| |y| (abs_nonneg _) (by linarith) hx hy
      rwa [hx1, hy1, show -x - y = -(x + y) by ring] at this
  · rw [abs_of_neg (by linarith), show -(x + y) = |x| + |y| by rw [hx1, hy1]; ring,
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact hx.add hy

end OMA.Per

/-- Real periods are closed under addition. -/
theorem OMA.solution : OMA.R_mo_405458_R1.H1 := by
  rintro x y ⟨d₁, hx⟩ ⟨d₂, hy⟩
  exact OMA.Per.of_PP (OMA.Per.add_closed (OMA.Per.PP_of hx) (OMA.Per.PP_of hy))
