import OMAStatements.S_arxiv_2609_16677_c2
import Mathlib

namespace BK2609
open MvPowerSeries Filter OMA.S_arxiv_2609_16677_c2

variable {K : Type} [Field K]
abbrev R (K : Type) [Field K] := MvPowerSeries (Fin 2) K

lemma X_mem (s : Fin 2) : (X s : R K) ∈ IsLocalRing.maximalIdeal (R K) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  simp

lemma pow_mem' (I : Ideal (R K)) [Module.Finite K (R K ⧸ I)] (s : Fin 2) :
    (X s : R K) ^ (Module.finrank K (R K ⧸ I)) ∈ I := by
  by_cases hI : I = ⊤
  · rw [hI]; trivial
  have : Nontrivial (R K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsArtinianRing (R K ⧸ I) := IsArtinianRing.of_finite K _
  have : IsLocalRing (R K ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have h1 : IsNilpotent (Ideal.Quotient.mk I (X s : R K)) := by
    have hx : Ideal.Quotient.mk I (X s : R K) ∈ IsLocalRing.maximalIdeal (R K ⧸ I) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
      exact (X_mem (K := K) s) (isUnit_of_map_unit (Ideal.Quotient.mk I) _ hu)
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R K ⧸ I)
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hn
    exact ⟨n, by have := Ideal.pow_mem_pow hx n; rw [hn] at this; exact this⟩
  have h3 : (LinearMap.mulLeft K (Ideal.Quotient.mk I (X s : R K))) ^ (Module.finrank K (R K ⧸ I)) = 0 := by
    obtain ⟨n, hn⟩ := h1
    have h5 : (LinearMap.mulLeft K (Ideal.Quotient.mk I (X s : R K))) ^ n = 0 := by
      rw [LinearMap.pow_mulLeft, hn]; ext; simp
    rw [← LinearMap.ker_eq_top, eq_top_iff]
    refine le_trans ?_ (Module.End.ker_pow_le_ker_pow_finrank _ n)
    rw [h5, LinearMap.ker_zero]
  rw [LinearMap.pow_mulLeft] at h3
  have h4 := LinearMap.congr_fun h3 1
  rw [LinearMap.mulLeft_apply, mul_one, LinearMap.zero_apply, ← map_pow] at h4
  exact Ideal.Quotient.eq_zero_iff_mem.mp h4

lemma reg_sub (I : Ideal (R K)) [Module.Finite K (R K ⧸ I)] (f : R K) {N : ℕ}
    (hN : Module.finrank K (R K ⧸ I) < N) : reg N f - f ∈ IsLocalRing.maximalIdeal (R K) • I := by
  have key : ∀ s : Fin 2, (X s : R K) ^ N ∈ IsLocalRing.maximalIdeal (R K) • I := by
    intro s
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hN
    have : (X s : R K) ^ (Module.finrank K (R K ⧸ I) + k + 1) =
        X s * (X s ^ k * X s ^ Module.finrank K (R K ⧸ I)) := by ring
    rw [this]
    exact Submodule.smul_mem_smul (X_mem s) (I.mul_mem_left _ (pow_mem' I s))
  have : reg N f - f = X 0 ^ N + X 1 ^ N := by unfold reg; ring
  rw [this]
  exact add_mem (key 0) (key 1)

lemma span_eq (f g f' g' : R K) (hf : f' - f ∈ IsLocalRing.maximalIdeal (R K) • Ideal.span {f, g})
    (hg : g' - g ∈ IsLocalRing.maximalIdeal (R K) • Ideal.span {f, g}) :
    Ideal.span {f', g'} = Ideal.span {f, g} := by
  have hle : IsLocalRing.maximalIdeal (R K) • Ideal.span {f, g} ≤ Ideal.span {f, g} := Submodule.smul_le_right
  have mf : f ∈ Ideal.span {f, g} := Ideal.subset_span (by simp)
  have mg : g ∈ Ideal.span {f, g} := Ideal.subset_span (by simp)
  have mf' : f' ∈ Ideal.span {f', g'} := Ideal.subset_span (by simp)
  have mg' : g' ∈ Ideal.span {f', g'} := Ideal.subset_span (by simp)
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · simpa using add_mem (hle hf) mf
    · simpa using add_mem (hle hg) mg
  · refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal (R K))
      (Submodule.fg_span (by simp)) (IsLocalRing.maximalIdeal_le_jacobson _) ?_
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · have := sub_mem (Submodule.mem_sup_left (T := IsLocalRing.maximalIdeal (R K) • Ideal.span {x, g}) mf')
        (Submodule.mem_sup_right (S := Ideal.span {f', g'}) hf)
      simpa using this
    · have := sub_mem (Submodule.mem_sup_left (T := IsLocalRing.maximalIdeal (R K) • Ideal.span {f, x}) mg')
        (Submodule.mem_sup_right (S := Ideal.span {f', g'}) hg)
      simpa using this

/-- restriction to the axis of the variable `s` -/
noncomputable def ax (s : Fin 2) : R K →+* PowerSeries K where
  toFun f := PowerSeries.mk fun n => coeff (Finsupp.single s n) f
  map_one' := by
    ext n
    simp [MvPowerSeries.coeff_one, PowerSeries.coeff_one]
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp
  map_mul' f g := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single,
      Finset.sum_map]
    simp

lemma ax_surj (s : Fin 2) : Function.Surjective (ax (K := K) s) := by
  intro g
  refine ⟨fun m => PowerSeries.coeff (m s) g, ?_⟩
  ext n
  simp only [ax, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  change PowerSeries.coeff ((Finsupp.single s n) s) g = _
  simp

lemma ax_ker (s t : Fin 2) (hst : s ≠ t) (f : R K) : ax s f = 0 ↔ (X t : R K) ∣ f := by
  rw [X_dvd_iff]
  constructor
  · intro h m hm
    have : m = Finsupp.single s (m s) := by
      ext i
      by_cases hi : i = s
      · subst hi; simp
      · have : i = t := by omega
        subst this; simp [hm, hst]
    rw [this]
    simpa [ax] using congrArg (PowerSeries.coeff (m s)) h
  · intro h
    ext n
    simpa [ax] using h (Finsupp.single s n) (by simp [hst])

/-- `dim K⟦x,y⟧/(f, X t)` is the order on the other axis. -/
lemma dim_X (s t : Fin 2) (hst : s ≠ t) (f : R K) (l : ℕ) (h0 : coeff (Finsupp.single s l) f ≠ 0)
    (h1 : ∀ i < l, coeff (Finsupp.single s i) f = 0) :
    Module.Finite K (R K ⧸ Ideal.span {f, X t}) ∧
    Module.finrank K (R K ⧸ Ideal.span {f, X t}) = l := by
  let T : R K →ₗ[K] (Fin l → K) := LinearMap.pi fun i => coeff (Finsupp.single s (i : ℕ))
  have hTa : ∀ r i, T r i = coeff (Finsupp.single s (i : ℕ)) r := fun _ _ => rfl
  have hT : Function.Surjective T := by
    intro v
    obtain ⟨g, hg⟩ := ax_surj (K := K) s (PowerSeries.mk fun n => if h : n < l then v ⟨n, h⟩ else 0)
    refine ⟨g, ?_⟩
    ext i
    have := congrArg (PowerSeries.coeff (i : ℕ)) hg
    rw [hTa]
    simpa [ax] using this
  have hker : LinearMap.ker T = (Ideal.span {f, X t}).restrictScalars K := by
    ext r
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_pair]
    constructor
    · intro hr
      have hX : (PowerSeries.X : PowerSeries K) ^ l ∣ ax s r := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro m hm
        have := congrFun hr ⟨m, hm⟩
        rw [hTa] at this
        simpa [ax] using this
      have hF : (PowerSeries.X : PowerSeries K) ^ l ∣ ax s f := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro m hm
        simpa [ax] using h1 m hm
      obtain ⟨u, hu⟩ := hF
      have huu : IsUnit u := by
        rw [PowerSeries.isUnit_iff_constantCoeff]
        have := congrArg (PowerSeries.coeff l) hu
        rw [PowerSeries.coeff_X_pow_mul'] at this
        simp [ax] at this
        rw [← this]; exact isUnit_iff_ne_zero.mpr h0
      obtain ⟨v, hv⟩ := hX
      obtain ⟨w, hw⟩ := huu.exists_left_inv
      obtain ⟨a, ha⟩ := ax_surj (K := K) s (v * w)
      have : ax s (r - a * f) = 0 := by
        rw [map_sub, map_mul, ha, hu, hv]
        linear_combination (-(PowerSeries.X ^ l * v)) * hw
      rw [ax_ker s t hst] at this
      obtain ⟨b, hb⟩ := this
      exact ⟨a, b, by rw [mul_comm b, ← hb]; ring⟩
    · rintro ⟨a, b, rfl⟩
      ext i
      have hF : (PowerSeries.X : PowerSeries K) ^ l ∣ ax s (a * f + b * X t) := by
        have h2 : ax s (X t : R K) = 0 := (ax_ker s t hst _).2 dvd_rfl
        rw [map_add, map_mul, map_mul, h2, mul_zero, add_zero]
        apply Dvd.dvd.mul_left
        rw [PowerSeries.X_pow_dvd_iff]
        intro m hm
        simpa [ax] using h1 m hm
      rw [PowerSeries.X_pow_dvd_iff] at hF
      rw [hTa]
      simpa [ax] using hF i i.2
  let e : (R K ⧸ Ideal.span {f, X t}) ≃ₗ[K] (Fin l → K) :=
    (Submodule.Quotient.restrictScalarsEquiv K (Ideal.span {f, X t})).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker.symm).trans (T.quotKerEquivOfSurjective hT))
  exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq]; simp⟩

/-- additivity -/
lemma dim_mul (f h G : R K) (hc : ∀ r a b : R K, h * r = a * f + b * (h * G) → h ∣ a) (hh : h ≠ 0)
    (F1 : Module.Finite K (R K ⧸ Ideal.span {f, h})) (F2 : Module.Finite K (R K ⧸ Ideal.span {f, G})) :
    Module.Finite K (R K ⧸ Ideal.span {f, h * G}) ∧
    Module.finrank K (R K ⧸ Ideal.span {f, h * G}) =
      Module.finrank K (R K ⧸ Ideal.span {f, h}) + Module.finrank K (R K ⧸ Ideal.span {f, G}) := by
  let i : (R K ⧸ Ideal.span {f, G}) →ₗ[R K] (R K ⧸ Ideal.span {f, h * G}) :=
    Submodule.mapQ _ _ (LinearMap.mulLeft (R K) h) (by
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.subset_span (by simp))
  have hle : Ideal.span {f, h * G} ≤ Ideal.span {f, h} := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  let π : (R K ⧸ Ideal.span {f, h * G}) →ₗ[R K] (R K ⧸ Ideal.span {f, h}) := Submodule.factor hle
  have hi : Function.Injective i := by
    rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    intro hx
    have hx' : h * r ∈ Ideal.span {f, h * G} := (Submodule.Quotient.mk_eq_zero _).1 hx
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hx'
    obtain ⟨c, rfl⟩ := hc r a b hab.symm
    refine (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_span_pair.2 ⟨c, b, ?_⟩)
    apply mul_left_cancel₀ hh
    rw [← hab]; ring
  have hp : Function.Surjective π := Submodule.factor_surjective hle
  have hex : Function.Exact i π := by
    intro x
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    constructor
    · intro hx
      have hx' : r ∈ Ideal.span {f, h} := (Submodule.Quotient.mk_eq_zero _).1 hx
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hx'
      refine ⟨Submodule.Quotient.mk b, ?_⟩
      change Submodule.Quotient.mk (h * b) = _
      rw [Submodule.Quotient.eq]
      refine Ideal.mem_span_pair.2 ⟨-a, 0, ?_⟩
      rw [← hab]; ring
    · rintro ⟨y, hy⟩
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [← hy]
      change Submodule.Quotient.mk (h * b) = _
      exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  have F3 : Module.Finite K (R K ⧸ Ideal.span {f, h * G}) :=
    Module.Finite.of_exact (f := i.restrictScalars K) (g := π.restrictScalars K) hex hp
  refine ⟨F3, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (π.restrictScalars K)
  have h2 : LinearMap.ker (π.restrictScalars K) = LinearMap.range (i.restrictScalars K) :=
    LinearMap.exact_iff.1 hex
  have h3 : Module.finrank K (LinearMap.range (i.restrictScalars K)) = Module.finrank K (R K ⧸ Ideal.span {f, G}) :=
    LinearMap.finrank_range_of_inj (f := i.restrictScalars K) hi
  have h4 : LinearMap.range (π.restrictScalars K) = ⊤ := LinearMap.range_eq_top.2 hp
  rw [h2, h3, h4, finrank_top] at h1
  exact h1.symm

lemma X_cop (s t : Fin 2) (hst : s ≠ t) (f : R K) (h0 : ax s f ≠ 0) (G r a b : R K)
    (h : X t * r = a * f + b * (X t * G)) : (X t : R K) ∣ a := by
  rw [← ax_ker s t hst]
  have h2 : ax s (X t : R K) = 0 := (ax_ker s t hst _).2 dvd_rfl
  have := congrArg (ax s) h
  simp only [map_mul, map_add, h2, zero_mul, mul_zero, add_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_right h0

lemma X_ne (t : Fin 2) : (X t : R K) ≠ 0 := by
  intro h
  have := congrArg (coeff (Finsupp.single t 1)) h
  simp at this

lemma dim_pow (s t : Fin 2) (hst : s ≠ t) (f G : R K) (l n : ℕ) (h0 : coeff (Finsupp.single s l) f ≠ 0)
    (h1 : ∀ i < l, coeff (Finsupp.single s i) f = 0)
    (F : Module.Finite K (R K ⧸ Ideal.span {f, G})) (a : ℕ)
    (hn : Module.finrank K (R K ⧸ Ideal.span {f, G}) = n) :
    Module.Finite K (R K ⧸ Ideal.span {f, X t ^ a * G}) ∧
    Module.finrank K (R K ⧸ Ideal.span {f, X t ^ a * G}) = a * l + n := by
  induction a with
  | zero => rw [pow_zero, one_mul, zero_mul, zero_add]; exact ⟨F, hn⟩
  | succ a ih =>
    have hne : ax s f ≠ 0 := by
      intro h
      apply h0
      simpa [ax] using congrArg (PowerSeries.coeff l) h
    obtain ⟨A, B⟩ := dim_X s t hst f l h0 h1
    have := dim_mul f (X t) (X t ^ a * G) (fun r a' b h => X_cop s t hst f hne _ r a' b h) (X_ne t) A ih.1
    rw [B, ih.2, ← mul_assoc, ← pow_succ'] at this
    exact ⟨this.1, by rw [this.2]; ring⟩

lemma dims (f U : R K) (a b lx ly : ℕ) (hU : IsUnit U)
    (x0 : coeff (Finsupp.single 0 lx) f ≠ 0) (x1 : ∀ i < lx, coeff (Finsupp.single 0 i) f = 0)
    (y0 : coeff (Finsupp.single 1 ly) f ≠ 0) (y1 : ∀ i < ly, coeff (Finsupp.single 1 i) f = 0) :
    Module.Finite K (R K ⧸ Ideal.span {f, X 0 ^ a * X 1 ^ b * U}) ∧
    Module.finrank K (R K ⧸ Ideal.span {f, X 0 ^ a * X 1 ^ b * U}) = a * ly + b * lx := by
  have ht : Ideal.span {f, U} = ⊤ := Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) hU
  have : Subsingleton (R K ⧸ Ideal.span {f, U}) := by rw [ht]; infer_instance
  have h1 := dim_pow 0 1 (by simp) f U lx 0 x0 x1 inferInstance b Module.finrank_zero_of_subsingleton
  have h2 := dim_pow 1 0 (by simp) f _ ly _ y0 y1 h1.1 a h1.2
  rw [mul_assoc]
  simpa using h2

lemma pt0 (i : ℕ) : pt i 0 = Finsupp.single 0 i := by simp [pt]
lemma pt1 (i : ℕ) : pt 0 i = Finsupp.single 1 i := by simp [pt]

lemma diag_orders (f : R K) (E : List (ℕ × ℕ)) (h : IsDiagram f E) :
    coeff (Finsupp.single 0 (E.map Prod.fst).sum) f ≠ 0 ∧
    (∀ i < (E.map Prod.fst).sum, coeff (Finsupp.single 0 i) f = 0) ∧
    coeff (Finsupp.single 1 (E.map Prod.snd).sum) f ≠ 0 ∧
    (∀ i < (E.map Prod.snd).sum, coeff (Finsupp.single 1 i) f = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [pt0] using h.vertex E.length le_rfl
  · intro i hi
    by_contra hc
    rw [← pt0] at hc
    rcases List.eq_nil_or_concat E with rfl | ⟨L, e, rfl⟩
    · simp at hi
    · have := h.above i 0 hc L.length (by simp)
      have hp := h.pos e (by simp)
      simp at this hi
      nlinarith [hp.1, hp.2]
  · simpa [pt1] using h.vertex 0 (Nat.zero_le _)
  · intro i hi
    by_contra hc
    rw [← pt1] at hc
    rcases E with _ | ⟨e, L⟩
    · simp at hi
    · have := h.above 0 i hc 0 (by simp)
      have hp := h.pos e (by simp)
      simp at this hi
      nlinarith [hp.1, hp.2]


lemma pt_eq (i j : ℕ) (s : Fin 2 →₀ ℕ) : pt i j = s ↔ i = s 0 ∧ j = s 1 := by
  constructor
  · rintro rfl; simp [pt]
  · rintro ⟨rfl, rfl⟩
    ext k
    fin_cases k <;> simp [pt]

lemma cg0 (U : R K) (a b i j : ℕ) (h : coeff (pt i j) (X 0 ^ a * X 1 ^ b * U) ≠ 0) : a ≤ i ∧ b ≤ j := by
  constructor
  · by_contra hc
    exact h (X_pow_dvd_iff.1 (⟨X 1 ^ b * U, by ring⟩ : (X 0 : R K) ^ a ∣ _) _ (by simp [pt]; omega))
  · by_contra hc
    exact h (X_pow_dvd_iff.1 (⟨X 0 ^ a * U, by ring⟩ : (X 1 : R K) ^ b ∣ _) _ (by simp [pt]; omega))

lemma cg1 (U : R K) (hU : IsUnit U) (a b : ℕ) : coeff (pt a b) (X 0 ^ a * X 1 ^ b * U) ≠ 0 := by
  have h : (X 0 : R K) ^ a * X 1 ^ b = monomial (pt a b) 1 := by
    rw [X_pow_eq, X_pow_eq, monomial_mul_monomial]; simp [pt]
  rw [h]
  have := coeff_add_monomial_mul (pt a b) 0 U (1 : K)
  rw [add_zero, one_mul] at this
  rw [this]
  rw [MvPowerSeries.isUnit_iff_constantCoeff] at hU
  simpa using hU.ne_zero

lemma creg (g : R K) (N i j : ℕ) : coeff (pt i j) (reg N g) =
    coeff (pt i j) g + (if i = N ∧ j = 0 then 1 else 0) + (if i = 0 ∧ j = N then 1 else 0) := by
  unfold reg
  rw [map_add, map_add, coeff_X_pow, coeff_X_pow]
  simp [pt_eq]

lemma covol_sum (E : List (ℕ × ℕ)) (F : ℕ × ℕ → ℕ) (a b : ℕ) (h : ∀ e ∈ E, F e = a * e.2 + b * e.1) :
    (E.map F).sum = a * (E.map Prod.snd).sum + b * (E.map Prod.fst).sum := by
  induction E with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun e he => h e (by simp [he]), h e (by simp)]
    ring

lemma bound (E : List (ℕ × ℕ)) (e : ℕ × ℕ) (he : e ∈ E) :
    e.1 ≤ (E.map Prod.fst).sum ∧ e.2 ≤ (E.map Prod.snd).sum :=
  ⟨List.single_le_sum (by simp) _ (List.mem_map_of_mem he), List.single_le_sum (by simp) _ (List.mem_map_of_mem he)⟩

lemma diag_reg (U : R K) (hU : IsUnit U) (a b : ℕ) (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, 0 < e.1 ∧ 0 < e.2)
    (N : ℕ) (hN : (a + b + 1) * ((E.map Prod.fst).sum + (E.map Prod.snd).sum + 1) + a + b < N) :
    ∃ E', IsDiagram (reg N (X 0 ^ a * X 1 ^ b * U)) E' ∧
      mixedCovol E E' = a * (E.map Prod.snd).sum + b * (E.map Prod.fst).sum := by
  have hab : a + b < N := by omega
  have supp : ∀ i j, coeff (pt i j) (reg N (X 0 ^ a * X 1 ^ b * U)) ≠ 0 →
      (a ≤ i ∧ b ≤ j) ∨ (i = N ∧ j = 0) ∨ (i = 0 ∧ j = N) := by
    intro i j h
    by_contra hc
    simp only [not_or] at hc
    rw [creg, if_neg hc.2.1, if_neg hc.2.2, add_zero, add_zero] at h
    exact hc.1 (cg0 U a b i j h)
  have v1 : coeff (pt a b) (reg N (X 0 ^ a * X 1 ^ b * U)) ≠ 0 := by
    rw [creg, if_neg (by omega), if_neg (by omega), add_zero, add_zero]
    exact cg1 U hU a b
  have v2 : 0 < b → coeff (pt N 0) (reg N (X 0 ^ a * X 1 ^ b * U)) ≠ 0 := by
    intro hb
    have : coeff (pt N 0) (X 0 ^ a * X 1 ^ b * U) = 0 := by
      by_contra h
      have := cg0 U a b _ _ h
      omega
    rw [creg, this, if_pos (by omega), if_neg (by omega)]; simp
  have v3 : 0 < a → coeff (pt 0 N) (reg N (X 0 ^ a * X 1 ^ b * U)) ≠ 0 := by
    intro hb
    have : coeff (pt 0 N) (X 0 ^ a * X 1 ^ b * U) = 0 := by
      by_contra h
      have := cg0 U a b _ _ h
      omega
    rw [creg, this, if_neg (by omega), if_pos (by omega)]; simp
  have big : ∀ e ∈ E, a * e.2 + a + b ≤ N ∧ b * e.1 + a + b ≤ N := by
    intro e he
    have := bound E e he
    constructor <;> nlinarith
  rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos b with hb | hb
  · subst ha hb
    refine ⟨[], ⟨by simp, ?_, by simp⟩, ?_⟩
    · intro k hk
      simpa using v1
    · simp [mixedCovol]
  · subst ha
    refine ⟨[(N, b)], ⟨by simp; omega, ?_, ?_⟩, ?_⟩
    · intro k hk
      simp at hk
      interval_cases k
      · simpa using v1
      · simpa using v2 hb
    · intro i j h k hk
      simp at hk
      subst hk
      rcases supp i j h with h | h | h
      · simp; nlinarith [h.1, h.2, Nat.zero_le (b * i)]
      · simp [h.1, h.2, mul_comm]
      · simp [h.1, h.2]; nlinarith
    · apply covol_sum
      intro e he
      have := big e he
      have h2 := hE e he
      have e2 : min (e.1 * b) (N * e.2) = b * e.1 := by rw [min_eq_left (by nlinarith), mul_comm]
      simp [e2]
  · subst hb
    refine ⟨[(a, N)], ⟨by simp; omega, ?_, ?_⟩, ?_⟩
    · intro k hk
      simp at hk
      interval_cases k
      · simpa using v3 ha
      · simpa using v1
    · intro i j h k hk
      simp at hk
      subst hk
      rcases supp i j h with h | h | h
      · simp; nlinarith [h.1, h.2, Nat.zero_le (a * j)]
      · simp [h.1, h.2]; nlinarith
      · simp [h.1, h.2]
    · apply covol_sum
      intro e he
      have := big e he
      have h2 := hE e he
      simp
      nlinarith
  · obtain ⟨A, hA⟩ : ∃ A, N = A + a := ⟨N - a, by omega⟩
    obtain ⟨B, hB⟩ : ∃ B, N = B + b := ⟨N - b, by omega⟩
    refine ⟨[(a, B), (A, b)], ⟨by simp; omega, ?_, ?_⟩, ?_⟩
    · intro k hk
      simp at hk
      interval_cases k
      · simpa [← hB] using v3 ha
      · simpa using v1
      · have := v2 hb
        rw [hA, add_comm] at this
        simpa [hA, add_comm] using this
    · intro i j h k hk
      simp at hk
      interval_cases k
      · rcases supp i j h with h | h | h
        · simp; nlinarith [h.1, h.2]
        · simp [h.1, h.2]; nlinarith
        · simp [h.1, h.2]; nlinarith
      · rcases supp i j h with h | h | h
        · simp; nlinarith [h.1, h.2]
        · simp [h.1, h.2]; nlinarith
        · simp [h.1, h.2]; nlinarith
    · apply covol_sum
      intro e he
      have := big e he
      have h2 := hE e he
      have e1 : min (e.1 * B) (a * e.2) = a * e.2 := min_eq_right (by nlinarith)
      have e2 : min (e.1 * b) (A * e.2) = b * e.1 := by rw [min_eq_left (by nlinarith), mul_comm]
      simp [e1, e2]

end BK2609

open BK2609 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_16677_c2.main := by
  intro K _
  refine ⟨?_, ?_⟩
  · intro f g F M N hM hN
    have h1 := span_eq f g _ _ (reg_sub _ f hM) (reg_sub _ g hN)
    have h2 := span_eq f g f _ (by simp) (reg_sub _ g hN)
    refine ⟨h1, ?_, h2, ?_⟩
    · unfold OMA.S_arxiv_2609_16677_c2.mult; rw [h1]
    · unfold OMA.S_arxiv_2609_16677_c2.mult; rw [h2]
  · intro f U E a b hE hU
    obtain ⟨x0, x1, y0, y1⟩ := diag_orders f E hE
    obtain ⟨h1, h2⟩ := dims f U a b _ _ hU x0 x1 y0 y1
    refine ⟨h1, h2, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop
      ((a + b + 1) * ((E.map Prod.fst).sum + (E.map Prod.snd).sum + 1) + a + b)] with N hN
    obtain ⟨E', h3, h4⟩ := diag_reg U hU a b E hE.pos N hN
    exact ⟨E', h3, by rw [h4]; exact h2⟩
