import OMAStatements.S_mo_458150_c2
import Mathlib

open OMA.S_mo_458150_c2

private lemma pow_le_of_top {A : Type} [CommRing A] {I J : Ideal A}
    (h : I.adicTopology = J.adicTopology) : ∃ n : ℕ, J ^ n ≤ I := by
  have h1 : (I : Set A) ∈ @nhds A I.adicTopology 0 := by
    have := (I.hasBasis_nhds_zero_adic).mem_of_mem (i := 1) trivial
    simpa using this
  rw [h] at h1
  obtain ⟨n, -, hn⟩ := (J.hasBasis_nhds_zero_adic).mem_iff.mp h1
  exact ⟨n, hn⟩

private lemma top_eq {A : Type} [CommRing A] {I J : Ideal A} {m n : ℕ}
    (h1 : I ^ m ≤ J) (h2 : J ^ n ≤ I) : I.adicTopology = J.adicTopology := by
  have key : ∀ {I J : Ideal A} {m : ℕ}, I ^ m ≤ J →
      @nhds A I.adicTopology 0 ≤ @nhds A J.adicTopology 0 := by
    intro I J m h
    refine (I.hasBasis_nhds_zero_adic.le_basis_iff J.hasBasis_nhds_zero_adic).mpr ?_
    intro k _
    refine ⟨m * k, trivial, ?_⟩
    have : I ^ (m * k) ≤ J ^ k := by rw [pow_mul]; exact Ideal.pow_right_mono h k
    exact this
  refine IsTopologicalAddGroup.ext ?_ ?_ (le_antisymm (key h1) (key h2))
  · let _ := I.adicTopology
    infer_instance
  · let _ := J.adicTopology
    infer_instance

private lemma X_pow_mem {R : Type} [CommRing R] {a : R} {n : ℕ}
    (h : (PowerSeries.X : PowerSeries R) ^ n ∈ coeffIdeal a) : IsUnit a := by
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.mp h
  have := congrArg (PowerSeries.coeff n) hf
  rw [mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self] at this
  exact IsUnit.of_mul_eq_one _ this

private lemma C_pow_mem {R : Type} [CommRing R] {a : R} {n : ℕ}
    (h : (PowerSeries.C a : PowerSeries R) ^ n ∈ varIdeal R) : IsNilpotent a := by
  rw [varIdeal, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at h
  exact ⟨n, by simpa using h⟩

theorem OMA.solution : type_of% @OMA.S_mo_458150_c2.main := by
  intro R _ a
  have hc : coeffIdeal a ≤ bothIdeal a := Ideal.span_mono (by simp)
  have hv : varIdeal R ≤ bothIdeal a := Ideal.span_mono (by simp)
  have hX : (PowerSeries.X : PowerSeries R) ∈ bothIdeal a := Ideal.subset_span (by simp)
  have hC : (PowerSeries.C a : PowerSeries R) ∈ bothIdeal a := Ideal.subset_span (by simp)
  have A : top (coeffIdeal a) = top (bothIdeal a) ↔ IsUnit a := by
    constructor
    · intro h
      obtain ⟨n, hn⟩ := pow_le_of_top h
      exact X_pow_mem (hn (Ideal.pow_mem_pow hX n))
    · intro h
      have e : coeffIdeal a = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self _) (h.map PowerSeries.C)
      exact top_eq (m := 1) (n := 1) (by simpa using hc) (by simp [e])
  have B : top (varIdeal R) = top (bothIdeal a) ↔ IsNilpotent a := by
    constructor
    · intro h
      obtain ⟨n, hn⟩ := pow_le_of_top h
      exact C_pow_mem (hn (Ideal.pow_mem_pow hC n))
    · rintro ⟨n, hn⟩
      refine top_eq (m := 1) (n := n + 1) (by simpa using hv) ?_
      have e : bothIdeal a = coeffIdeal a ⊔ varIdeal R := by
        rw [bothIdeal, coeffIdeal, varIdeal, ← Ideal.span_union]; rfl
      have z : coeffIdeal a ^ n = ⊥ := by
        rw [coeffIdeal, Ideal.span_singleton_pow, ← map_pow, hn]; simp
      rw [e]
      refine (Ideal.sup_pow_add_le_pow_sup_pow (n := n) (m := 1)).trans ?_
      rw [z]; simp
  have D : top (coeffIdeal a) = top (varIdeal R) ↔ Subsingleton R := by
    constructor
    · intro h
      obtain ⟨n, hn⟩ := pow_le_of_top h
      obtain ⟨m, hm⟩ := pow_le_of_top h.symm
      have u : IsUnit a := X_pow_mem (hn (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n))
      obtain ⟨k, hk⟩ : IsNilpotent a :=
        C_pow_mem (hm (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m))
      have := u.pow k
      rw [hk] at this
      exact isUnit_zero_iff.mp this |> fun h => subsingleton_of_zero_eq_one h
    · intro _
      have : Subsingleton (PowerSeries R) := inferInstance
      congr 1
      exact Subsingleton.elim _ _
  refine ⟨D, A, B, fun hu hn => ⟨fun h => ?_, fun h => hu (A.mp h), fun h => hn (B.mp h)⟩⟩
  have := D.mp h
  exact hu (isUnit_of_subsingleton a)
