import OMAStatements.S_mo_459641_c2

open OMA.S_mo_459641_c2 MeasureTheory

namespace BoundaryQuotient

variable {Ω : Set E} (D : Spectrum Ω) (s : ℝ)

lemma one_at (n : ℕ) : oneCoeff D n = if n = 0 then D.scale else 0 := by
  unfold oneCoeff coeff
  rw [map_smul, D.basis.repr_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : n = 0
  · subst n
    rw [lp.single_apply_self, mul_one, if_pos rfl]
  · rw [lp.single_apply_ne _ _ _ h, mul_zero, if_neg h]

lemma one_mem : oneCoeff D ∈ Hs D s := by
  change Memℓp (fun n => (1 + D.eigen n) ^ (s / 2) * oneCoeff D n) 2
  refine (memℓp_zero ?_).of_exponent_ge zero_le
  refine (Set.finite_singleton 0).subset ?_
  intro n hn
  change n = 0
  by_contra h
  exact hn (by simp [one_at, h])

lemma same (u v : Hs D s) :
    project D s u = project D s v ↔ ∃ c : ℝ, u.val = v.val + c • oneCoeff D := by
  unfold project
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change u.val - v.val ∈ Submodule.span ℝ {oneCoeff D} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc]; abel⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc]; abel⟩

lemma same_tail (u v : Hs D s) :
    project D s u = project D s v ↔ ∀ n : ℕ, n ≠ 0 → u.val n = v.val n := by
  rw [same]
  constructor
  · rintro ⟨c, hc⟩ n hn
    simp [hc, one_at, hn]
  · intro h
    refine ⟨(u.val 0 - v.val 0) / D.scale, ?_⟩
    funext n
    by_cases hn : n = 0
    · subst n
      change u.val 0 = v.val 0 + ((u.val 0 - v.val 0) / D.scale) * oneCoeff D 0
      rw [one_at, if_pos rfl, div_mul_cancel₀ _ D.scale_pos.ne']
      abel
    · simp [one_at, hn, h n hn]

lemma translate_iff (f g : Scalar Ω) (c : ℝ) :
    coeff D g = coeff D f + c • oneCoeff D ↔ ∀ᵐ x ∂area Ω, g x = f x + c := by
  have hrepr : coeff D (f + c • (D.scale • D.basis 0)) =
      coeff D f + c • oneCoeff D := by
    unfold oneCoeff coeff
    rw [map_add, map_smul D.basis.repr c]
    rfl
  have hinj : Function.Injective (coeff D) := by
    intro a b hab
    exact D.basis.repr.injective (lp.ext hab)
  rw [← hrepr, hinj.eq_iff]
  have hae : ⇑(f + c • (D.scale • D.basis 0)) =ᵐ[area Ω] fun x => f x + c := by
    filter_upwards [Lp.coeFn_add f (c • (D.scale • D.basis 0)),
      Lp.coeFn_smul c (D.scale • D.basis 0), D.normalized] with x h₁ h₂ h₃
    simp only [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃, mul_one]
  constructor
  · rintro rfl
    exact hae
  · intro h
    apply Lp.ext
    filter_upwards [h, hae] with x hx hy
    exact hx.trans hy.symm

lemma min_norm (u v : Hs D s) (hu : u.val 0 = 0)
    (h : project D s u = project D s v) : sobolevNorm D s u ≤ sobolevNorm D s v := by
  unfold sobolevNorm
  apply lp.norm_mono (p := 2) (by norm_num)
  intro n
  change ‖(1 + D.eigen n) ^ (s / 2) * u.val n‖ ≤ ‖(1 + D.eigen n) ^ (s / 2) * v.val n‖
  by_cases hn : n = 0
  · subst n
    rw [hu, mul_zero, norm_zero]
    exact norm_nonneg _
  · rw [(same_tail D s u v).mp h n hn]

lemma has_representative (hs : 0 ≤ s) (u : Hs D s) :
    ∃ f : Scalar Ω, u.val = coeff D f := by
  have hw : Memℓp (fun n => (1 + D.eigen n) ^ (s / 2) * u.val n) 2 := u.property
  have hu : Memℓp u.val 2 := by
    refine hw.mono' ?_
    intro n
    rw [norm_mul]
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact (Real.one_le_rpow (le_add_of_nonneg_right (D.nonneg n))
      (div_nonneg hs (by norm_num : (0 : ℝ) ≤ 2))).trans (Real.le_norm_self _)
  let a : lp (fun _ : ℕ => ℝ) 2 := ⟨u.val, hu⟩
  refine ⟨D.basis.repr.symm a, ?_⟩
  funext n
  unfold coeff
  rw [D.basis.repr.apply_symm_apply]

end BoundaryQuotient

open BoundaryQuotient

theorem OMA.solution : type_of% @OMA.S_mo_459641_c2.main := by
  intro Ω
  constructor
  · rw [memLp_const_iff (by norm_num) (by simp)]
    simp
  intro D s
  refine ⟨?_, ?_, same_tail D s, has_representative D s, ?_⟩
  · intro u
    ext a
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨c, hc⟩ := (same D s v u).mp hv
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩
      let v : Hs D s := ⟨u.val + c • oneCoeff D,
        (Hs D s).add_mem u.property ((Hs D s).smul_mem c (one_mem D s))⟩
      exact ⟨v, (same D s v u).mpr ⟨c, rfl⟩, rfl⟩
  · intro q
    obtain ⟨w, hw⟩ := (constants D s).mkQ_surjective q
    change project D s w = q at hw
    let c := -w.val 0 / D.scale
    let u : Hs D s := ⟨w.val + c • oneCoeff D,
      (Hs D s).add_mem w.property ((Hs D s).smul_mem c (one_mem D s))⟩
    have hu : project D s u = q := ((same D s u w).mpr ⟨c, rfl⟩).trans hw
    have hz : u.val 0 = 0 := by
      change w.val 0 + (-w.val 0 / D.scale) * oneCoeff D 0 = 0
      rw [one_at, if_pos rfl, div_mul_cancel₀ _ D.scale_pos.ne', add_neg_cancel]
    refine ⟨u, ⟨hu, hz, fun v hv => min_norm D s u v hz (hu.trans hv.symm)⟩, ?_⟩
    rintro v ⟨hv, hvz, _⟩
    apply Subtype.ext
    funext n
    by_cases hn : n = 0
    · subst n
      exact hvz.trans hz.symm
    · exact (same_tail D s v u).mp (hv.trans hu.symm) n hn
  · intro u v f g hf hg
    rw [eq_comm, same D s v u, hf, hg]
    exact exists_congr (translate_iff D f g)
