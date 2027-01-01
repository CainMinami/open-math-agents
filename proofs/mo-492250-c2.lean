import OMAStatements.S_mo_492250_c2
import Mathlib

open OMA.S_mo_492250_c2 PrimeSpectrum

namespace ScatAux

variable {R : Type} [CommRing R]

lemma max_of_le (hR : ∀ a : R, ∃ b : R, a = a * b * a) {p q : PrimeSpectrum R}
    (h : p.asIdeal ≤ q.asIdeal) : p = q := by
  refine PrimeSpectrum.ext (le_antisymm h fun a ha => ?_)
  obtain ⟨b, hb⟩ := hR a
  have h0 : a * (1 - b * a) ∈ p.asIdeal := by
    have : a * (1 - b * a) = 0 := by linear_combination hb
    rw [this]; exact zero_mem _
  rcases p.isPrime.mem_or_mem h0 with h1 | h1
  · exact h1
  · exact absurd ((Ideal.eq_top_iff_one _).2 (by
      have := add_mem (h h1) (Ideal.mul_mem_left _ b ha)
      simpa using this)) q.isPrime.ne_top

lemma mem_of_forall (hR : ∀ a : R, ∃ b : R, a = a * b * a) (I : Ideal R) (a : R)
    (h : ∀ p : PrimeSpectrum R, I ≤ p.asIdeal → a ∈ p.asIdeal) : a ∈ I := by
  have hr : a ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J ⟨hJ, hp⟩
    exact h ⟨J, hp⟩ hJ
  obtain ⟨n, hn⟩ := hr
  obtain ⟨b, hb⟩ := hR a
  have key : ∀ n : ℕ, a = a ^ (n + 1) * b ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      calc a = a * b * a := hb
        _ = a * b * (a ^ (k + 1) * b ^ k) := by rw [← ih]
        _ = _ := by ring
  rw [key n, pow_succ, mul_assoc]
  exact I.mul_mem_right _ hn

/-- A module element whose annihilator is a prime gives a nonzero map from the residue field. -/
lemma map_of_ann {M : Type} [AddCommGroup M] [Module R M] (p : PrimeSpectrum R) (y : M) (hy : y ≠ 0)
    (h : ∀ r ∈ p.asIdeal, r • y = 0) : ∃ f : (R ⧸ p.asIdeal) →ₗ[R] M, f ≠ 0 := by
  refine ⟨Submodule.liftQ p.asIdeal (LinearMap.toSpanSingleton R M y) fun r hr => by
    simpa using h r hr, fun h0 => hy ?_⟩
  have h1 := LinearMap.congr_fun h0 (Submodule.Quotient.mk (1 : R))
  rw [Submodule.liftQ_apply] at h1
  simpa using h1

end ScatAux

open ScatAux in
theorem OMA.solution : type_of% @OMA.S_mo_492250_c2.main := by
  intro R _ hR
  constructor
  · intro hD Z hZ
    -- a relatively isolated point of the closure of `Z`
    let I : Ideal R := vanishingIdeal Z
    have hcl : ∀ q : PrimeSpectrum R, I ≤ q.asIdeal → q ∈ closure Z := by
      intro q hq
      rw [← zeroLocus_vanishingIdeal_eq_closure]
      exact hq
    have hsub : ∀ q ∈ Z, I ≤ q.asIdeal := fun q hq a ha => (mem_vanishingIdeal Z a).1 ha q hq
    have hne : ¬ Subsingleton (R ⧸ I) := by
      intro hs
      obtain ⟨q, hq⟩ := hZ
      have hI : I = ⊤ := Ideal.Quotient.subsingleton_iff.1 hs
      exact q.isPrime.ne_top (top_le_iff.1 (hI ▸ hsub q hq))
    have : ∃ p : PrimeSpectrum R, ∃ f : (R ⧸ p.asIdeal) →ₗ[R] (R ⧸ I), f ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (hD _ hcon)
    obtain ⟨p, f, hf⟩ := this
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f (Ideal.Quotient.mk _ 1))
    have hxI : x ∉ I := by
      intro hxI
      apply hf
      refine LinearMap.ext fun y => ?_
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h1 : (Ideal.Quotient.mk p.asIdeal r) = r • Ideal.Quotient.mk p.asIdeal 1 := by
        rw [← Ideal.Quotient.mk_eq_mk, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul]
        simp
      rw [h1, map_smul, ← hx, Ideal.Quotient.eq_zero_iff_mem.2 hxI]
      simp
    have hann : ∀ r ∈ p.asIdeal, r * x ∈ I := by
      intro r hr
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, hx]
      have h1 : r • Ideal.Quotient.mk p.asIdeal 1 = 0 := by
        rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul]
        simpa [Ideal.Quotient.eq_zero_iff_mem] using hr
      have h2 := congrArg f h1
      rw [map_smul, map_zero] at h2
      rw [← h2, Algebra.smul_def]
      rfl
    have huniq : ∀ q : PrimeSpectrum R, I ≤ q.asIdeal → x ∉ q.asIdeal → q = p := fun q hq hxq =>
      (max_of_le hR fun r hr => (q.isPrime.mem_or_mem (hq (hann r hr))).resolve_right hxq).symm
    obtain ⟨q, hqZ, hxq⟩ : ∃ q ∈ Z, x ∉ q.asIdeal := by
      by_contra hcon
      push Not at hcon
      exact hxI ((mem_vanishingIdeal Z x).2 hcon)
    have hqp := huniq q (hsub q hqZ) hxq
    subst hqp
    refine ⟨q, hqZ, basicOpen x, (basicOpen x).isOpen, ?_⟩
    ext r
    constructor
    · rintro ⟨h1, h2⟩
      exact huniq r (hsub r h2) h1
    · rintro rfl
      exact ⟨hxq, hqZ⟩
  · intro hS M _ _ hM
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    let I : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R M x)
    have hI : ∀ r, r ∈ I ↔ r • x = 0 := fun r => by simp [I]
    have hItop : I ≠ ⊤ := fun h => hx (by simpa using (hI 1).1 (h ▸ Submodule.mem_top))
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hItop
    obtain ⟨p, hp, U, hU, hUp⟩ := hS (zeroLocus (I : Set R)) ⟨⟨m, hm.isPrime⟩, hIm⟩
    have hpU : p ∈ U := (hUp.symm ▸ Set.mem_singleton p : p ∈ U ∩ _).1
    obtain ⟨_, ⟨s, rfl⟩, hps, hsU⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpU hU
    have hps' : s ∉ p.asIdeal := hps
    obtain ⟨f, hf⟩ := map_of_ann p (s • x)
      (fun h => hps' (hp ((hI s).2 h))) (fun r hr => by
        rw [smul_smul, ← hI]
        refine mem_of_forall hR I _ fun q hq => ?_
        by_cases hsq : s ∈ q.asIdeal
        · exact Ideal.mul_mem_left _ _ hsq
        · have : q ∈ U ∩ zeroLocus (I : Set R) := ⟨hsU hsq, hq⟩
          rw [hUp] at this
          obtain rfl : q = p := this
          exact Ideal.mul_mem_right _ _ hr)
    exact hf (hM p f)
