import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Burnside's two-prime theorem, specialized to the perfect-group obstruction.

The trace, arithmetic, scalar-kernel and group-theoretic endgame lemmas below
are adapted from the CFSG formalization by Axiom Math and contributors
(Apache License 2.0, see LICENSE in the repository).
Source: https://github.com/AxiomMath/CFSG/tree/a41915e0ff87cecea74bdae2913db9b498a39c90/CFSG
Files: Mathlib/NumberTheory/ClassNumber/Finite and CharacterTheory/Burnside/
{FiniteOrderTrace, IntegralTraceScalar, CharacterArithmetic, ScalarKernel,
GroupEndgame, CharacterObstruction}.lean.

Backport changes for Lean 4.33.1 include API adjustments and a single-file
layout. The intervening character-selection proof uses direct decomposition
by Maschke's theorem and Mathlib's character orthogonality. The class sum
uses the integral group ring directly. These replace the class-function
and character-basis development in the source.
-/

namespace BurnsideTwoPrime
noncomputable section
theorem finiteOrder_trace_integral
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) {n : ℕ} (hn : 0 < n) (hpow : f ^ n = 1) :
    IsIntegral ℤ (LinearMap.trace ℂ V f) := by
  let s : Multiset ℂ := (LinearMap.charpoly f).roots
  have hroot_pow : ∀ z ∈ s, z ^ n = 1 := by
    intro z hz
    have heig : f.HasEigenvalue z :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly f z).2
        (Polynomial.isRoot_of_mem_roots hz)
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hvpow := hv.pow_apply n
    rw [hpow, Module.End.one_apply] at hvpow
    have hzsmul : (z ^ n - 1) • v = 0 := by
      rw [sub_smul, one_smul, ← hvpow, sub_self]
    rcases smul_eq_zero.mp hzsmul with hz | hvzero
    · exact sub_eq_zero.mp hz
    · exact (hv.2 hvzero).elim
  have hroot_integral : ∀ z ∈ s, IsIntegral ℤ z := by
    intro z hz
    apply IsIntegral.of_pow hn
    rw [hroot_pow z hz]
    exact isIntegral_one
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits
    (f := f) (IsAlgClosed.splits (LinearMap.charpoly f))]
  exact IsIntegral.multiset_sum hroot_integral

namespace Burnside

private theorem Multiset.eq_of_mem_of_mem_of_norm_average_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    (s : Multiset E) (hs : s ≠ 0) (hnorm : ∀ z ∈ s, ‖z‖ ≤ 1)
    (hav : ‖((s.card : ℝ)⁻¹) • s.sum‖ = 1)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) : x = y := by
  classical
  by_contra hxy
  have hcard_nat : s.card ≠ 0 := by
    intro h
    apply hs
    exact Multiset.card_eq_zero.mp h
  have hcard : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast hcard_nat
  have hsum_count : ∑ z ∈ s.toFinset, (Multiset.count z s : ℝ) / s.card = 1 := by
    rw [← Finset.sum_div]
    rw [← Nat.cast_sum, Multiset.toFinset_sum_count_eq, div_self hcard]
  have hpos_x : (Multiset.count x s : ℝ) / s.card ≠ 0 := by
    apply div_ne_zero
    · exact_mod_cast Multiset.count_ne_zero.mpr hx
    · exact hcard
  have hpos_y : (Multiset.count y s : ℝ) / s.card ≠ 0 := by
    apply div_ne_zero
    · exact_mod_cast Multiset.count_ne_zero.mpr hy
    · exact hcard
  have hlt := norm_sum_lt_of_strictConvexSpace
    (t := s.toFinset)
    (w := fun z => (Multiset.count z s : ℝ) / s.card)
    (r := 1) (z := fun z => z)
    (by intro z hz; positivity)
    hsum_count
    (show x ∈ s.toFinset from Multiset.mem_toFinset.mpr hx)
    (show y ∈ s.toFinset from Multiset.mem_toFinset.mpr hy)
    hxy hpos_x hpos_y
    (by
      intro z hz
      exact hnorm z (Multiset.mem_toFinset.mp hz))
  have hweighted :
      ∑ z ∈ s.toFinset, ((Multiset.count z s : ℝ) / s.card) • z =
        ((s.card : ℝ)⁻¹) • s.sum := by
    rw [Finset.sum_multiset_count s]
    simp_rw [div_eq_inv_mul, mul_smul, Nat.cast_smul_eq_nsmul]
    rw [Finset.smul_sum]
  rw [hweighted, hav] at hlt
  exact (lt_irrefl 1 hlt)

private theorem Module.End.eq_smul_one_of_pow_eq_one_of_norm_trace_div_finrank_eq_one
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (f : Module.End ℂ V) {n : ℕ} (hn : 0 < n) (hpow : f ^ n = 1)
    (htrace : ‖LinearMap.trace ℂ V f / (Module.finrank ℂ V : ℂ)‖ = 1) :
    f = (LinearMap.trace ℂ V f / (Module.finrank ℂ V : ℂ)) • 1 := by
  classical
  let s : Multiset ℂ := (LinearMap.charpoly f).roots
  have hfinrank : 0 < Module.finrank ℂ V := Module.finrank_pos
  have hcard : s.card = Module.finrank ℂ V := by
    dsimp [s]
    rw [IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree]
  have hs : s ≠ 0 := by
    intro hs0
    have : s.card = 0 := Multiset.card_eq_zero.mpr hs0
    rw [hcard] at this
    omega
  have hroot_pow : ∀ z ∈ s, z ^ n = 1 := by
    intro z hz
    have heig : f.HasEigenvalue z :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly f z).2
        (Polynomial.isRoot_of_mem_roots hz)
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hvpow := hv.pow_apply n
    rw [hpow, Module.End.one_apply] at hvpow
    have hzsmul : (z ^ n - 1) • v = 0 := by
      rw [sub_smul, one_smul, ← hvpow, sub_self]
    rcases smul_eq_zero.mp hzsmul with hz | hvzero
    · exact sub_eq_zero.mp hz
    · exact (hv.2 hvzero).elim
  have hnorm : ∀ z ∈ s, ‖z‖ ≤ 1 := by
    intro z hz
    rw [Complex.norm_eq_one_of_pow_eq_one (hroot_pow z hz) hn.ne']
  have htrace_sum : LinearMap.trace ℂ V f = s.sum := by
    simpa [s] using
      (Module.End.trace_eq_sum_roots_charpoly_of_splits
        (f := f) (IsAlgClosed.splits (LinearMap.charpoly f)))
  have hav : ‖((s.card : ℝ)⁻¹) • s.sum‖ = 1 := by
    rw [hcard, ← htrace_sum]
    simpa [div_eq_mul_inv, mul_comm] using htrace
  obtain ⟨ζ, hζ⟩ := Multiset.exists_mem_of_ne_zero hs
  have hall : ∀ z ∈ s, z = ζ := by
    intro z hz
    exact Multiset.eq_of_mem_of_mem_of_norm_average_eq_one s hs hnorm hav hz hζ
  have hsrep : s = Multiset.replicate (Module.finrank ℂ V) ζ := by
    rw [Multiset.eq_replicate_of_mem hall, hcard]
  have hscalar_trace :
      LinearMap.trace ℂ V f / (Module.finrank ℂ V : ℂ) = ζ := by
    rw [htrace_sum, hsrep]
    simp [hfinrank.ne']
  have hsemisimple : f.IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    · apply Polynomial.Separable.squarefree
      exact Polynomial.X_pow_sub_one_separable_iff.mpr (by exact_mod_cast hn.ne')
    · simp [hpow]
  have hcharpoly :
      LinearMap.charpoly f =
        (Polynomial.X - Polynomial.C ζ) ^ Module.finrank ℂ V := by
    calc
      LinearMap.charpoly f =
          (Multiset.map (fun z => Polynomial.X - Polynomial.C z) s).prod := by
        simpa [s] using
          (IsAlgClosed.splits (LinearMap.charpoly f)).eq_prod_roots_of_monic
            (LinearMap.charpoly_monic f)
      _ = (Polynomial.X - Polynomial.C ζ) ^ Module.finrank ℂ V := by
        rw [hsrep]
        simp
  have hnilpotent : IsNilpotent (f - algebraMap ℂ (Module.End ℂ V) ζ) := by
    refine ⟨Module.finrank ℂ V, ?_⟩
    have hch := LinearMap.aeval_self_charpoly f
    rw [hcharpoly] at hch
    simpa using hch
  have hshift_semisimple :
      (f - algebraMap ℂ (Module.End ℂ V) ζ).IsSemisimple :=
    Module.End.isSemisimple_sub_algebraMap_iff.mpr hsemisimple
  have hshift_zero : f - algebraMap ℂ (Module.End ℂ V) ζ = 0 :=
    Module.End.eq_zero_of_isNilpotent_isSemisimple hnilpotent hshift_semisimple
  rw [sub_eq_zero] at hshift_zero
  rw [hscalar_trace]
  simpa only [Algebra.smul_def, mul_one] using hshift_zero

theorem Module.End.eq_smul_one_of_pow_eq_one_of_trace_div_finrank_pow_eq_one
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (f : Module.End ℂ V) {n m : ℕ} (hn : 0 < n) (hpow : f ^ n = 1)
    (hm : 0 < m)
    (htrace_pow :
      (LinearMap.trace ℂ V f / (Module.finrank ℂ V : ℂ)) ^ m = 1) :
    f = (LinearMap.trace ℂ V f / (Module.finrank ℂ V : ℂ)) • 1 := by
  apply Module.End.eq_smul_one_of_pow_eq_one_of_norm_trace_div_finrank_eq_one
    f hn hpow
  exact Complex.norm_eq_one_of_pow_eq_one htrace_pow hm.ne'

end Burnside

namespace Burnside

theorem Module.End.eq_smul_one_of_pow_eq_one_of_isIntegral_trace_div_finrank
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (f : Module.End ℂ V) {n : ℕ} (hn : 0 < n) (hpow : f ^ n = 1)
    (htrace0 : LinearMap.trace ℂ V f / (Module.finrank ℂ V : ℂ) ≠ 0)
    (htraceint :
      IsIntegral ℤ (LinearMap.trace ℂ V f / (Module.finrank ℂ V : ℂ))) :
    f = (LinearMap.trace ℂ V f / (Module.finrank ℂ V : ℂ)) • 1 := by
  classical
  let s : Multiset ℂ := (LinearMap.charpoly f).roots
  have hfinrank : 0 < Module.finrank ℂ V := Module.finrank_pos
  have hcard : s.card = Module.finrank ℂ V := by
    dsimp [s]
    rw [IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree]
  have hroot_pow : ∀ z ∈ s, z ^ n = 1 := by
    intro z hz
    have heig : f.HasEigenvalue z :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly f z).2
        (Polynomial.isRoot_of_mem_roots hz)
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hvpow := hv.pow_apply n
    rw [hpow, Module.End.one_apply] at hvpow
    have hzsmul : (z ^ n - 1) • v = 0 := by
      rw [sub_smul, one_smul, ← hvpow, sub_self]
    rcases smul_eq_zero.mp hzsmul with hz | hvzero
    · exact sub_eq_zero.mp hz
    · exact (hv.2 hvzero).elim
  have htrace_sum : LinearMap.trace ℂ V f = s.sum := by
    simpa [s] using
      (Module.End.trace_eq_sum_roots_charpoly_of_splits
        (f := f) (IsAlgClosed.splits (LinearMap.charpoly f)))
  let T : Set ℂ := ↑s.toFinset
  have hTfinite : T.Finite := by
    simp [T]
  let : Fintype T := hTfinite.fintype
  have hTint : ∀ z ∈ T, IsIntegral ℚ z := by
    intro z hz
    apply IsIntegral.of_pow hn
    rw [hroot_pow z (by simpa [T] using hz)]
    exact isIntegral_one
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ T
  let : FiniteDimensional ℚ K := by
    dsimp only [K]
    exact IntermediateField.finiteDimensional_adjoin hTint
  let : NumberField K := NumberField.of_module_finite ℚ K
  let rootsK : Multiset K := s.attach.map fun z =>
    ⟨z.1, IntermediateField.mem_adjoin_of_mem ℚ
      (show z.1 ∈ T by simpa [T] using z.2)⟩
  have hcoe_rootsK : Multiset.map (fun z : K => (z : ℂ)) rootsK = s := by
    simp [rootsK, Multiset.attach_map_val]
  let x : K := rootsK.sum / (Module.finrank ℂ V : K)
  have hxcoe : (x : ℂ) =
      LinearMap.trace ℂ V f / (Module.finrank ℂ V : ℂ) := by
    dsimp only [x]
    change ((rootsK.sum : K) : ℂ) / (((Module.finrank ℂ V : K) : ℂ)) =
      LinearMap.trace ℂ V f / (Module.finrank ℂ V : ℂ)
    have hsumcoe : ((rootsK.sum : K) : ℂ) = s.sum := by
      rw [← hcoe_rootsK]
      simp
    rw [hsumcoe, ← htrace_sum]
    norm_cast
  have hx0 : x ≠ 0 := by
    intro hx
    apply htrace0
    rw [← hxcoe, hx]
    rfl
  have hxint : IsIntegral ℤ x := by
    apply IntermediateField.coe_isIntegral_iff.mp
    rwa [hxcoe]
  have hrootK_pow : ∀ z ∈ rootsK, z ^ n = 1 := by
    intro z hz
    rcases Multiset.mem_map.mp hz with ⟨a, ha, rfl⟩
    apply Subtype.ext
    exact hroot_pow a.1 a.2
  have hemb : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ 1 := by
    intro φ
    let rootsφ : Multiset ℂ := rootsK.map φ
    have hnormφ : ∀ z ∈ rootsφ, ‖z‖ = 1 := by
      intro z hz
      rcases Multiset.mem_map.mp hz with ⟨a, ha, rfl⟩
      apply Complex.norm_eq_one_of_pow_eq_one
      · rw [← map_pow, hrootK_pow a ha, map_one]
      · exact hn.ne'
    have hsum_le : ‖rootsφ.sum‖ ≤ (Module.finrank ℂ V : ℝ) := by
      have hmapnorm : rootsφ.map (fun z => ‖z‖) =
          Multiset.replicate rootsφ.card (1 : ℝ) := by
        have h := Multiset.eq_replicate_of_mem
          (s := rootsφ.map (fun z => ‖z‖)) (a := (1 : ℝ)) (by
            intro r hr
            obtain ⟨z, hz, hrz⟩ := Multiset.mem_map.mp hr
            subst r
            exact hnormφ z hz)
        simpa using h
      calc
        ‖rootsφ.sum‖ ≤ (rootsφ.map fun z => ‖z‖).sum := norm_multiset_sum_le rootsφ
        _ = (rootsφ.card : ℝ) := by rw [hmapnorm]; simp
        _ = (Module.finrank ℂ V : ℝ) := by simp [rootsφ, rootsK, hcard]
    have hφx : φ x = rootsφ.sum / (Module.finrank ℂ V : ℂ) := by
      simp [x, rootsφ, map_multiset_sum]
    rw [hφx, norm_div, Complex.norm_natCast]
    have hdpos : 0 < (Module.finrank ℂ V : ℝ) := by exact_mod_cast hfinrank
    exact (div_le_one₀ hdpos).mpr hsum_le
  obtain ⟨m, hm, hxm⟩ :=
    NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hx0 hxint hemb
  apply Module.End.eq_smul_one_of_pow_eq_one_of_trace_div_finrank_pow_eq_one
    f hn hpow hm
  calc
    (LinearMap.trace ℂ V f / (Module.finrank ℂ V : ℂ)) ^ m =
        ((x ^ m : K) : ℂ) := by rw [← hxcoe]; rfl
    _ = ((1 : K) : ℂ) := congrArg (fun y : K => (y : ℂ)) hxm
    _ = 1 := rfl

end Burnside

namespace Burnside

theorem Representation.isIntegral_character_of_isOfFinOrder
    {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) (hg : IsOfFinOrder g) :
    IsIntegral ℤ (ρ.character g) := by
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  apply finiteOrder_trace_integral (ρ g) hn
  rw [← map_pow, hgn, map_one]

private theorem isIntegral_of_coprime_mul
    {z : ℂ} {c d : ℕ} (hcop : c.Coprime d)
    (hc : IsIntegral ℤ ((c : ℂ) * z))
    (hd : IsIntegral ℤ ((d : ℂ) * z)) :
    IsIntegral ℤ z := by
  have hbez :
      (1 : ℤ) = (c.gcdA d) * (c : ℤ) + (c.gcdB d) * (d : ℤ) := by
    rw [mul_comm (c.gcdA d), mul_comm (c.gcdB d), ← Nat.gcd_eq_gcd_ab]
    simp [hcop.gcd_eq_one]
  have hbezC :
      (1 : ℂ) = (c.gcdA d : ℂ) * (c : ℂ) + (c.gcdB d : ℂ) * (d : ℂ) := by
    exact_mod_cast hbez
  have hi : IsIntegral ℤ
      ((c.gcdA d : ℂ) * ((c : ℂ) * z) +
        (c.gcdB d : ℂ) * ((d : ℂ) * z)) := by
    simpa only [zsmul_eq_mul] using
      (hc.zsmul (c.gcdA d)).add (hd.zsmul (c.gcdB d))
  have heqz :
      (c.gcdA d : ℂ) * ((c : ℂ) * z) +
        (c.gcdB d : ℂ) * ((d : ℂ) * z) = z := by
    calc
      (c.gcdA d : ℂ) * ((c : ℂ) * z) +
          (c.gcdB d : ℂ) * ((d : ℂ) * z) =
          ((c.gcdA d : ℂ) * (c : ℂ) +
            (c.gcdB d : ℂ) * (d : ℂ)) * z := by ring
      _ = (1 : ℂ) * z := by rw [← hbezC]
      _ = z := one_mul z
  rw [heqz] at hi
  exact hi

theorem isIntegral_div_of_coprime_mul_eq_mul
    {χ ell : ℂ} {c d : ℕ} (hd0 : d ≠ 0) (hcop : c.Coprime d)
    (hχ : IsIntegral ℤ χ) (hell : IsIntegral ℤ ell)
    (heq : (c : ℂ) * χ = (d : ℂ) * ell) :
    IsIntegral ℤ (χ / (d : ℂ)) := by
  apply isIntegral_of_coprime_mul hcop
  · have hcdiv : (c : ℂ) * (χ / (d : ℂ)) = ell := by
      calc
        (c : ℂ) * (χ / (d : ℂ)) = ((c : ℂ) * χ) / (d : ℂ) := by ring
        _ = ((d : ℂ) * ell) / (d : ℂ) := by rw [heq]
        _ = ell := by field_simp
    rw [hcdiv]
    exact hell
  · have hddiv : (d : ℂ) * (χ / (d : ℂ)) = χ := by
      field_simp
    rw [hddiv]
    exact hχ

end Burnside

namespace Burnside.ScalarKernel

universe u v

variable {G : Type u} [Group G]
variable {V : Type v} [AddCommGroup V] [Module ℂ V]

def projectiveKernel (ρ : Representation ℂ G V) : Subgroup G :=
  Subgroup.comap ρ.asGroupHom (Subgroup.center ((Module.End ℂ V)ˣ))

theorem projectiveKernel_normal (ρ : Representation ℂ G V) : (projectiveKernel ρ).Normal :=
  Subgroup.normal_comap ρ.asGroupHom

private theorem mem_projectiveKernel_of_eq_smul_id (ρ : Representation ℂ G V)
    {g : G} {c : ℂ} (hg : ρ g = c • LinearMap.id) :
    g ∈ projectiveKernel ρ := by
  change ρ.asGroupHom g ∈ Subgroup.center ((Module.End ℂ V)ˣ)
  rw [Subgroup.mem_center_iff]
  intro A
  apply Units.ext
  change (A : Module.End ℂ V) * ρ g = ρ g * (A : Module.End ℂ V)
  rw [hg]
  ext x
  simp

theorem no_nonidentity_scalar_of_isSimpleGroup
    [Finite G] [IsSimpleGroup G]
    (ρ : Representation ℂ G V)
    (hρ : ρ ≠ 1) (hnoncomm : ¬ ∀ x y : G, x * y = y * x) :
    ∀ {g : G}, g ≠ 1 → ¬ ∃ c : ℂ, ρ g = c • LinearMap.id := by
  have hker_ne_top : ρ.asGroupHom.ker ≠ ⊤ := by
    intro hker
    apply hρ
    ext x v
    have hxmem : x ∈ ρ.asGroupHom.ker := by rw [hker]; trivial
    have hxunit : ρ.asGroupHom x = 1 := hxmem
    have hxend := congrArg (fun A : (Module.End ℂ V)ˣ => (A : Module.End ℂ V)) hxunit
    have hxmap : ρ x = 1 := by
      simpa only [Representation.asGroupHom_apply, Units.val_one] using hxend
    simp only [hxmap, MonoidHom.one_apply]
  have hker_bot : ρ.asGroupHom.ker = ⊥ := by
    rcases (haveI := (MonoidHom.normal_ker ρ.asGroupHom); IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.asGroupHom.ker inferInstance) with h | h
    · exact h
    · exact (hker_ne_top h).elim
  have hρinj : Function.Injective ρ.asGroupHom :=
    (MonoidHom.ker_eq_bot_iff ρ.asGroupHom).mp hker_bot
  intro g hg ⟨c, hc⟩
  have hgmem : g ∈ projectiveKernel ρ :=
    mem_projectiveKernel_of_eq_smul_id ρ hc
  have hprojective_ne_bot : projectiveKernel ρ ≠ ⊥ := by
    intro hbot
    have : g ∈ (⊥ : Subgroup G) := hbot ▸ hgmem
    exact hg (Subgroup.mem_bot.mp this)
  have hprojective_top : projectiveKernel ρ = ⊤ := by
    rcases (IsSimpleGroup.eq_bot_or_eq_top_of_normal (projectiveKernel ρ) (projectiveKernel_normal ρ)) with h | h
    · exact (hprojective_ne_bot h).elim
    · exact h
  apply hnoncomm
  intro x y
  apply hρinj
  rw [map_mul, map_mul]
  have hxcenter : ρ.asGroupHom x ∈ Subgroup.center ((Module.End ℂ V)ˣ) := by
    have hxmem : x ∈ projectiveKernel ρ := by rw [hprojective_top]; trivial
    exact hxmem
  exact ((Subgroup.mem_center_iff.mp hxcenter) (ρ.asGroupHom y)).symm

end Burnside.ScalarKernel

namespace Burnside.GroupEndgame

universe u

private theorem dvd_prime_pow_mul_prime_pow {p q a b d : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hd : d ∣ p ^ a * q ^ b) :
    ∃ c ≤ a, ∃ e ≤ b, d = p ^ c * q ^ e := by
  obtain ⟨d₁, d₂, hd₁, hd₂, hdeq⟩ := (Nat.dvd_mul.mp hd)
  obtain ⟨c, hc, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₁
  obtain ⟨e, he, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd₂
  exact ⟨c, hc, e, he, hdeq.symm⟩

private theorem exists_nonidentity_conjClass_card_eq_prime_pow
    {H : Type u} [Group H] [Fintype H] {r s m e : ℕ}
    (hr : Nat.Prime r) (hs : Nat.Prime s) (hm : 0 < m)
    (hcard : Nat.card H = r ^ m * s ^ e) :
    ∃ x : H, x ≠ 1 ∧ ∃ k ≤ e,
      Nat.card (ConjClasses.mk x).carrier = s ^ k := by
  let : Fact (Nat.Prime r) := ⟨hr⟩
  let P : Sylow r H := Classical.choice inferInstance
  have hrpow_dvd_H : r ^ m ∣ Nat.card H := ⟨s ^ e, hcard⟩
  have hrpow_dvd_P : r ^ m ∣ Nat.card P :=
    P.pow_dvd_card_of_pow_dvd_card hrpow_dvd_H
  have hPcard : 1 < Nat.card P :=
    lt_of_lt_of_le (Nat.one_lt_pow (Nat.ne_of_gt hm) hr.one_lt)
      (Nat.le_of_dvd Nat.card_pos hrpow_dvd_P)
  let : Nontrivial P := (Finite.one_lt_card_iff_nontrivial).mp hPcard
  let : Nontrivial (Subgroup.center P) := P.isPGroup'.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center P)
  let x : H := z.1.1
  have hx : x ≠ 1 := by
    intro hx1
    apply hz
    apply Subtype.ext
    apply Subtype.ext
    exact hx1
  have hP_le : (P : Subgroup H) ≤ Subgroup.centralizer {x} := by
    intro y hy
    rw [Subgroup.mem_centralizer_iff]
    intro w hw
    simp only [Set.mem_singleton_iff] at hw
    subst w
    have hcomm := (Subgroup.mem_center_iff.mp z.property) ⟨y, hy⟩
    change z.1.1 * y = y * z.1.1
    exact (congrArg Subtype.val hcomm).symm
  have hrpow_dvd_centralizer :
      r ^ m ∣ Nat.card (Subgroup.centralizer {x}) :=
    hrpow_dvd_P.trans (Subgroup.card_dvd_of_le hP_le)
  have hrpow_dvd_stabilizer :
      r ^ m ∣ Nat.card (MulAction.stabilizer (ConjAct H) x) := by
    rw [← Subgroup.nat_card_centralizer_nat_card_stabilizer x]
    exact hrpow_dvd_centralizer
  obtain ⟨t, ht⟩ := hrpow_dvd_stabilizer
  let : Fintype (MulAction.orbit (ConjAct H) x) := Fintype.ofFinite _
  let : Fintype (MulAction.stabilizer (ConjAct H) x) := Fintype.ofFinite _
  have horbit_mul :
      Nat.card (MulAction.orbit (ConjAct H) x) *
        Nat.card (MulAction.stabilizer (ConjAct H) x) = Nat.card H := by
    simpa only [Nat.card_eq_fintype_card, ConjAct.card] using
      MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct H) x
  have hcancel :
      r ^ m * (Nat.card (MulAction.orbit (ConjAct H) x) * t) =
        r ^ m * s ^ e := by
    calc
      r ^ m * (Nat.card (MulAction.orbit (ConjAct H) x) * t) =
          Nat.card (MulAction.orbit (ConjAct H) x) * (r ^ m * t) := by
            ac_rfl
      _ = Nat.card H := by rw [← ht]; exact horbit_mul
      _ = r ^ m * s ^ e := hcard
  have horbit_times_t :
      Nat.card (MulAction.orbit (ConjAct H) x) * t = s ^ e :=
    (Nat.mul_right_inj (pow_ne_zero m hr.ne_zero)).mp hcancel
  obtain ⟨k, hk, horbit⟩ := (Nat.dvd_prime_pow hs).mp
    (show Nat.card (MulAction.orbit (ConjAct H) x) ∣ s ^ e from
      ⟨t, horbit_times_t.symm⟩)
  refine ⟨x, hx, k, hk, ?_⟩
  rw [← ConjAct.orbit_eq_carrier_conjClasses x]
  exact horbit

theorem isSolvable_of_card_eq_prime_pow_mul_prime_pow_of_simple_case
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (simple_case : ∀ (H : Type u) [Group H] [Fintype H] (c e : ℕ),
      Nat.card H = p ^ c * q ^ e → IsSimpleGroup H → Group.IsSolvable H) :
    ∀ (G : Type u) [Group G] [Fintype G] (a b : ℕ),
      Nat.card G = p ^ a * q ^ b → Group.IsSolvable G := by
  intro G _ _ a b hcard
  let P : ℕ → Prop := fun n => ∀ (H : Type u) [Group H] [Fintype H] (c e : ℕ),
    Nat.card H = n → n = p ^ c * q ^ e → Group.IsSolvable H
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H _ _ c e hHcard hn
      by_cases hsimple : IsSimpleGroup H
      · exact simple_case H c e (hHcard.trans hn) hsimple
      · by_cases hnontrivial : Nontrivial H
        · rw [isSimpleGroup_iff] at hsimple
          simp only [hnontrivial, true_and] at hsimple
          push Not at hsimple
          obtain ⟨N, hNnormal, hNbot, hNtop⟩ := hsimple
          let : N.Normal := hNnormal
          let : Fintype N := Fintype.ofFinite N
          let : Fintype (H ⧸ N) := Fintype.ofFinite (H ⧸ N)
          have hNcard_lt : Nat.card N < n := by
            rw [← hHcard]
            exact lt_of_le_of_ne (N.card_le_card_group)
              (fun heq => hNtop (N.eq_top_of_le_card heq.ge))
          have hQcard_lt : Nat.card (H ⧸ N) < n := by
            rw [← hHcard]
            rw [N.card_eq_card_quotient_mul_card_subgroup]
            exact (Nat.lt_mul_iff_one_lt_right Nat.card_pos).2
              ((N.one_lt_card_iff_ne_bot).2 hNbot)
          obtain ⟨cN, -, eN, -, hNcard⟩ :=
            dvd_prime_pow_mul_prime_pow hp hq
              ((hHcard.trans hn) ▸ N.card_subgroup_dvd_card)
          obtain ⟨cQ, -, eQ, -, hQcard⟩ :=
            dvd_prime_pow_mul_prime_pow hp hq
              ((hHcard.trans hn) ▸ N.card_quotient_dvd_card)
          have hsN : Group.IsSolvable N :=
            ih (Nat.card N) hNcard_lt N cN eN rfl hNcard
          have hsQ : Group.IsSolvable (H ⧸ N) :=
            ih (Nat.card (H ⧸ N)) hQcard_lt (H ⧸ N) cQ eQ rfl hQcard
          exact (Group.isSolvable_iff_subgroup_quotient N).2 ⟨hsN, hsQ⟩
        · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnontrivial
          exact Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _
  exact hP (Nat.card G) G a b rfl hcard

theorem isSolvable_of_card_eq_prime_pow_mul_prime_pow_of_no_prime_pow_conjClass
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (no_prime_pow_conjClass :
      ∀ (H : Type u) [Group H] [Fintype H],
        IsSimpleGroup H →
        (¬ ∀ x y : H, x * y = y * x) →
        ∀ (x : H), x ≠ 1 → ∀ (r k : ℕ), Nat.Prime r →
          Nat.card (ConjClasses.mk x).carrier ≠ r ^ k) :
    ∀ (G : Type u) [Group G] [Fintype G] (a b : ℕ),
      Nat.card G = p ^ a * q ^ b → Group.IsSolvable G := by
  apply isSolvable_of_card_eq_prime_pow_mul_prime_pow_of_simple_case hp hq
  intro H _ _ c e hcard hsimple
  by_cases hcomm : ∀ x y : H, x * y = y * x
  · exact Group.isSolvable_of_comm hcomm
  · exfalso
    let : IsSimpleGroup H := hsimple
    have hcard_one_lt : 1 < Nat.card H :=
      (Finite.one_lt_card_iff_nontrivial).2 inferInstance
    by_cases hc : c = 0
    · have he : 0 < e := by
        by_contra he
        have he0 : e = 0 := Nat.eq_zero_of_not_pos he
        rw [hcard, hc, he0] at hcard_one_lt
        simp at hcard_one_lt
      obtain ⟨x, hx, k, -, hk⟩ :=
        exists_nonidentity_conjClass_card_eq_prime_pow hq hp he
          (hcard.trans (Nat.mul_comm _ _))
      exact (no_prime_pow_conjClass H hsimple hcomm x hx p k hp) hk
    · have hcpos : 0 < c := Nat.pos_of_ne_zero hc
      obtain ⟨x, hx, k, -, hk⟩ :=
        exists_nonidentity_conjClass_card_eq_prime_pow hp hq hcpos hcard
      exact (no_prime_pow_conjClass H hsimple hcomm x hx q k hq) hk

end Burnside.GroupEndgame
end
end BurnsideTwoPrime

namespace BurnsideTwoPrime.Burnside

open _root_.Representation
open scoped MonoidAlgebra
noncomputable section
variable {G : Type} [Group G] [Fintype G]
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Fintype G] in
/-- Character additivity for a complementary pair of subrepresentations. -/
theorem char_split (ρ : Representation ℂ G V) (A B : Subrepresentation ρ)
    (h : IsCompl A B) (x : G) :
    ρ.character x = A.toRepresentation.character x + B.toRepresentation.character x := by
  have h' : IsCompl A.toSubmodule B.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.sup_eq_top)⟩
  let e := A.toSubmodule.prodEquivOfIsCompl B.toSubmodule h'
  have he : e.conj (LinearMap.prodMap (A.toRepresentation x) (B.toRepresentation x)) = ρ x := by
    apply LinearMap.ext
    intro v
    obtain ⟨⟨a,b⟩, rfl⟩ := e.surjective v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
    exact (map_add (ρ x) a.val b.val).symm
  unfold Representation.character
  rw [← he, LinearMap.trace_conj', LinearMap.trace_prodMap']

theorem char_regular (x : G) (hx : x ≠ 1) :
    (leftRegular ℂ G).character x = 0 := by
  classical
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis G ℂ),
    Matrix.trace]
  apply Finset.sum_eq_zero
  intro y _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply,
    Representation.ofMulAction_single]
  change (MonoidAlgebra.single (x * y) (1 : ℂ)).coeff y = 0
  have hxy : x * y ≠ y := by simpa using hx
  simp [MonoidAlgebra.coeff_single, Ne.symm hxy]

def simpleChar (χ : G → ℂ) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
    (τ : Representation ℂ G W), τ.IsIrreducible ∧ τ.character = χ

def pairing (χ ψ : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ y : G, χ y * ψ y⁻¹

theorem simple_orthog (ρ : Representation ℂ G V) [ρ.IsIrreducible] (χ : G → ℂ)
    (hχ : simpleChar χ) : pairing ρ.character χ = if ρ.character = χ then 1 else 0 := by
  classical
  obtain ⟨W, _, _, _, σ, hi, rfl⟩ := hχ
  unfold pairing
  rw [char_orthonormal]
  split
  · next h => rw [if_pos (char_iso h.some).symm]
  · next h =>
      split
      · next he =>
          have ho := char_orthonormal ρ σ
          rw [if_neg h, ← he, char_orthonormal ρ ρ, if_pos ⟨Representation.Equiv.refl ρ⟩] at ho
          norm_num at ho
      · rfl

def supportsChar (x : G) (ρ : Representation ℂ G V) (S : Finset (G → ℂ)) : Prop :=
  (∀ χ ∈ S, simpleChar χ) ∧ ∀ T : Finset (G → ℂ), S ⊆ T → (∀ χ ∈ T, simpleChar χ) →
    ρ.character x = ∑ χ ∈ T, pairing ρ.character χ * χ x

theorem supportsChar_exists (x : G) :
    ∀ n : ℕ, ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
      Module.finrank ℂ W = n → ∀ τ : Representation ℂ G W, ∃ S, supportsChar x τ S := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro W _ _ _ hn τ
      cases subsingleton_or_nontrivial W with
      | inl hs =>
        have hz : ∀ g, τ.character g = 0 := fun g => by
          rw [Representation.character, Subsingleton.elim (τ g) 0, map_zero]
        refine ⟨∅, by simp, ?_⟩
        intros
        simp [pairing, hz]
      | inr hw =>
        have : Nontrivial (Subrepresentation τ) := ⟨⊥, ⊤, fun he =>
          bot_ne_top (α := Submodule ℂ W) (congrArg Subrepresentation.toSubmodule he)⟩
        by_cases hi : τ.IsIrreducible
        · refine ⟨{τ.character}, ?_, ?_⟩
          · simpa only [Finset.mem_singleton, forall_eq] using
              (show simpleChar τ.character from ⟨W, _, _, inferInstance, τ, hi, rfl⟩)
          intro T hT hs
          rw [Finset.sum_eq_single_of_mem τ.character (hT (Finset.mem_singleton_self _))]
          · rw [simple_orthog τ _ (hs _ (hT (Finset.mem_singleton_self _))), if_pos rfl, one_mul]
          · intro χ hχ hne
            rw [simple_orthog τ _ (hs _ hχ), if_neg (Ne.symm hne), zero_mul]
        rw [Representation.IsIrreducible, isSimpleOrder_iff] at hi
        push Not at hi
        obtain ⟨A,hA,hAt⟩ := hi inferInstance
        obtain ⟨B,hB⟩ := exists_isCompl A
        have hBt : B ≠ ⊤ := fun ht => hA (by simpa [ht] using hB.inf_eq_bot)
        have hsmall (C : Subrepresentation τ) (hc : C ≠ ⊤) :
            Module.finrank ℂ C.toSubmodule < n := by
          rw [← hn]
          exact Submodule.finrank_lt (fun he => hc (Subrepresentation.toSubmodule_injective he))
        obtain ⟨S, hs, hs'⟩ := ih _ (hsmall A hAt) _ rfl A.toRepresentation
        obtain ⟨T, ht, ht'⟩ := ih _ (hsmall B hBt) _ rfl B.toRepresentation
        refine ⟨S ∪ T, fun χ hχ => (Finset.mem_union.mp hχ).elim (hs χ) (ht χ), ?_⟩
        intro U hu hU
        rw [char_split τ A B hB, hs' U (Finset.subset_union_left.trans hu) hU,
          ht' U (Finset.subset_union_right.trans hu) hU, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro χ _
        simp only [pairing, char_split τ A B hB, add_mul, Finset.sum_add_distrib, mul_add]

omit [Fintype G] in
theorem trivial_simple : simpleChar (1 : G → ℂ) := by
  let σ := (1 : Representation ℂ G ℂ)
  refine ⟨ℂ, _, _, inferInstance, σ, ?_, ?_⟩
  · rw [Representation.IsIrreducible, isSimpleOrder_iff]
    refine ⟨⟨⊥, ⊤, fun he => bot_ne_top (α := Submodule ℂ ℂ)
      (congrArg Subrepresentation.toSubmodule he)⟩, ?_⟩
    intro A
    exact (IsSimpleOrder.eq_bot_or_eq_top A.toSubmodule).imp
      (fun h => Subrepresentation.toSubmodule_injective h)
      (fun h => Subrepresentation.toSubmodule_injective h)
  · funext y
    simp [σ, Representation.character]

theorem ne_one_of_char_ne_one (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hne : ρ.character ≠ 1) : ρ ≠ 1 := by
  classical
  have ho := simple_orthog ρ 1 trivial_simple
  rw [if_neg hne] at ho
  intro he
  have hc : ∀ y : G, ρ.character y = ρ.character 1 := by
    intro y
    simp [he, Representation.character]
  have hp : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hp' : ρ.character 1 = 0 := by
    simpa only [pairing, hc, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.card_eq_nat_card, ← mul_assoc, inv_mul_cancel₀ hp, one_mul] using ho
  have ho' := simple_orthog ρ ρ.character ⟨V, _, _, inferInstance, ρ, inferInstance, rfl⟩
  simp [pairing, hc, hp'] at ho'

theorem char_selection (x : G) (hx : x ≠ 1) (p : ℕ) (hp : Nat.Prime p) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (τ : Representation ℂ G W), τ.IsIrreducible ∧ τ ≠ 1 ∧
        τ.character x ≠ 0 ∧ ¬ p ∣ Module.finrank ℂ W := by
  classical
  by_contra! h
  let R := leftRegular ℂ G
  obtain ⟨S, hs, hs'⟩ := supportsChar_exists x _ _ rfl R
  let T := insert (1 : G → ℂ) S
  have ht : ∀ χ ∈ T, simpleChar χ := by
    intro χ hχ
    rcases Finset.mem_insert.mp hχ with rfl | hmem
    · exact trivial_simple
    · exact hs _ hmem
  have hpai : ∀ χ : G → ℂ, pairing R.character χ = χ 1 := by
    intro χ
    have hc : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    rw [pairing, Fintype.sum_eq_single 1, char_one, Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℂ),
      Fintype.card_eq_nat_card, inv_one, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    intro y hy
    rw [show R.character y = 0 from char_regular y hy, zero_mul]
  have hsum := hs' T (Finset.subset_insert _ _) ht
  rw [show R.character x = 0 from char_regular x hx,
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self 1 S), hpai, Pi.one_apply, Pi.one_apply,
    one_mul] at hsum
  have hi : IsIntegral ℤ (∑ χ ∈ T.erase 1, pairing R.character χ * χ x / p) := by
    apply IsIntegral.sum
    intro χ hχ
    obtain ⟨hne, ht'⟩ := Finset.mem_erase.mp hχ
    rw [hpai]
    obtain ⟨W, _, _, _, τ, hi, rfl⟩ := ht _ ht'
    by_cases hz : τ.character x = 0
    · rw [hz, mul_zero, zero_div]
      exact isIntegral_zero
    obtain ⟨k,hk⟩ := h W _ _ inferInstance τ hi (ne_one_of_char_ne_one τ hne) hz
    rw [char_one, hk, Nat.cast_mul, mul_assoc, mul_div_cancel_left₀ _
      (by exact_mod_cast hp.ne_zero : (p : ℂ) ≠ 0)]
    exact (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := k)).mul
      (Representation.isIntegral_character_of_isOfFinOrder τ x (isOfFinOrder_of_finite x))
  rw [← Finset.sum_div, show ∑ χ ∈ T.erase 1, pairing R.character χ * χ x = -1 from
    eq_neg_of_add_eq_zero_right hsum.symm] at hi
  have hrat : IsIntegral ℤ (-1 / (p : ℚ)) := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp
    simpa using hi
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat
  have ha' : a * (p : ℤ) = -1 := by
    have he := (eq_div_iff (by exact_mod_cast hp.ne_zero : (p : ℚ) ≠ 0)).mp ha
    change (a : ℚ) * (p : ℚ) = -1 at he
    exact_mod_cast he
  exact hp.not_dvd_one (by exact_mod_cast (show (p : ℤ) ∣ 1 from
    ⟨-a, by linear_combination ha'⟩))
end
end BurnsideTwoPrime.Burnside

namespace BurnsideTwoPrime.Burnside
open _root_.Representation
open scoped MonoidAlgebra
noncomputable section
variable {G : Type} [Group G] [Fintype G]
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The conjugacy-class sum acts as a scalar by Schur's lemma.
It is integral since it is the image of an element of the finite free
integral group ring. -/
theorem classRelation (ρ : Representation ℂ G V) [ρ.IsIrreducible] [Nontrivial V]
    (x : G) : ∃ c : ℂ, IsIntegral ℤ c ∧
      (Nat.card (ConjClasses.mk x).carrier : ℂ) * ρ.character x =
        (Module.finrank ℂ V : ℂ) * c := by
  classical
  let C := (ConjClasses.mk x).carrier
  have hmem : ∀ y : G, y ∈ C ↔ IsConj y x := fun y =>
    ConjClasses.mem_carrier_iff_mk_eq.trans ConjClasses.mk_eq_mk_iff_isConj
  let f : Module.End ℂ V := ∑ y : C, ρ y.val
  have hf (g : G) : f ∘ₗ ρ g = ρ g ∘ₗ f := by
    change f * ρ g = ρ g * f
    have hc (a : G) (y : C) : a * y.val * a⁻¹ ∈ C :=
      (hmem _).mpr ((isConj_iff.mpr ⟨a,rfl⟩).symm.trans ((hmem _).mp y.property))
    let e : C ≃ C := {
      toFun := fun y => ⟨_, hc g⁻¹ y⟩
      invFun := fun y => ⟨_, hc g y⟩
      left_inv := fun y => Subtype.ext (by group)
      right_inv := fun y => Subtype.ext (by group) }
    rw [show f = ∑ y : C, ρ y.val from rfl, Finset.sum_mul, Finset.mul_sum]
    apply Fintype.sum_equiv e
    intro y
    rw [← map_mul, ← map_mul]
    change ρ (y.val * g) = ρ (g * (g⁻¹ * y.val * (g⁻¹)⁻¹))
    exact congrArg ρ (by group)
  let m : ρ.IntertwiningMap ρ := ⟨f, hf⟩
  obtain ⟨c,hc⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 m
  have he : c • (1 : Module.End ℂ V) = f := by
    rw [IntertwiningMap.algebraMap_apply] at hc
    exact congrArg IntertwiningMap.toLinearMap hc
  refine ⟨c, ?_, ?_⟩
  · have hi : IsIntegral ℤ f := by
      let z : ℤ[G] := ∑ y : C, MonoidAlgebra.single y.val (1 : ℤ)
      let φ := MonoidAlgebra.lift ℤ (Module.End ℂ V) G ρ
      have hz := (IsIntegral.of_finite ℤ z).map φ
      simpa only [φ, z, map_sum, MonoidAlgebra.lift_single, one_smul] using hz
    apply (isIntegral_algebraMap_iff (algebraMap ℂ (Module.End ℂ V)).injective).mp
    rwa [Algebra.algebraMap_eq_smul_one, he]
  · have htr : LinearMap.trace ℂ V f = (Nat.card C : ℂ) * ρ.character x := by
      rw [show f = ∑ y : C, ρ y.val from rfl, map_sum]
      have hv : ∀ y : C, LinearMap.trace ℂ V (ρ y.val) = ρ.character x := by
        intro y
        obtain ⟨g,hg⟩ := isConj_iff.mp ((hmem _).mp y.property).symm
        change ρ.character y.val = ρ.character x
        rw [← hg, char_conj]
      simp only [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    rw [← htr, ← he, map_smul, LinearMap.trace_one, smul_eq_mul, mul_comm]
end
end BurnsideTwoPrime.Burnside

namespace BurnsideTwoPrime.Burnside
open scoped MonoidAlgebra

theorem no_prime_pow_conjClass
    (G : Type) [Group G] [Fintype G] [IsSimpleGroup G]
    (hnoncomm : ¬ ∀ y z : G, y * z = z * y)
    (x : G) (hx : x ≠ 1) (r k : ℕ) (hr : Nat.Prime r) :
    Nat.card (ConjClasses.mk x).carrier ≠ r ^ k := by
  classical
  intro hclasspow
  obtain ⟨V, _, _, _, ρ, hi, hrho, hxchar, hrdim⟩ := char_selection x hx r hr
  have : Nontrivial V := IsSimpleModule.nontrivial ℂ[G] ρ.asModule
  obtain ⟨c, hc, he⟩ := classRelation ρ x
  let d := Module.finrank ℂ V
  have hcop : (Nat.card (ConjClasses.mk x).carrier).Coprime d := by
    rw [hclasspow]
    exact (hr.coprime_pow_of_not_dvd hrdim).symm
  have hd0 : d ≠ 0 := (Module.finrank_pos (R := ℂ) (M := V)).ne'
  have hcharInt : IsIntegral ℤ (ρ.character x) :=
    Representation.isIntegral_character_of_isOfFinOrder ρ x (isOfFinOrder_of_finite x)
  have hnormalizedInt : IsIntegral ℤ (ρ.character x / (d : ℂ)) :=
    isIntegral_div_of_coprime_mul_eq_mul hd0 hcop hcharInt hc he
  obtain ⟨n, hn, hxn⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite x)
  have hrhoPow : ρ x ^ n = 1 := by rw [← map_pow, hxn, map_one]
  have htraceNe : ρ.character x / (d : ℂ) ≠ 0 := div_ne_zero hxchar (by exact_mod_cast hd0)
  have hscalarRho : ρ x = (ρ.character x / (d : ℂ)) • (1 : Module.End ℂ V) :=
    Module.End.eq_smul_one_of_pow_eq_one_of_isIntegral_trace_div_finrank
      (ρ x) hn hrhoPow htraceNe hnormalizedInt
  exact ScalarKernel.no_nonidentity_scalar_of_isSimpleGroup ρ hrho hnoncomm hx
    ⟨_, hscalarRho⟩

theorem solvable_two_pow (G : Type) [Group G] [Finite G] (p r s : ℕ)
    (hp : p.Prime) (hcard : Nat.card G = 2^r * p^s) : Group.IsSolvable G := by
  let _ : Fintype G := Fintype.ofFinite G
  exact GroupEndgame.isSolvable_of_card_eq_prime_pow_mul_prime_pow_of_no_prime_pow_conjClass
    Nat.prime_two hp (fun H _ _ hs => @no_prime_pow_conjClass H _ _ hs) G r s hcard

end BurnsideTwoPrime.Burnside

theorem OMA.solution : OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro G _ _ hperf p r s hp hG heq
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hG
  have := BurnsideTwoPrime.Burnside.solvable_two_pow G p r s hp heq
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne hperf
