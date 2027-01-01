import OMAStatements.S_mo_120573

open Filter TrivSqZeroExt OMA.S_mo_120573
noncomputable section

private abbrev S := PowerSeries ℚ
private abbrev R := DualNumber S

local instance : IsLocalRing R := by
  let : Nontrivial R := inferInstanceAs (Nontrivial (S × S))
  apply IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add
  intro x y
  simp only [isUnit_iff_isUnit_fst, fst_add]
  exact IsLocalRing.isUnit_or_isUnit_of_isUnit_add

local instance : IsNoetherianRing R := by
  let : Module.Finite S R := inferInstanceAs (Module.Finite S (S × S))
  exact IsNoetherianRing.of_finite S R

private def g : S →ₐ[ℚ] S := PowerSeries.expand 2 (by decide)

-- Substitute X² for X and Xε for ε.
private def f : R →+* R where
  toFun x := inl (g x.fst) + inr (g x.snd * PowerSeries.X)
  map_one' := by ext1 <;> simp
  map_mul' x y := by
    ext1 <;> simp [mul_add, add_mul]
    ring
  map_zero' := by ext1 <;> simp
  map_add' x y := by ext1 <;> simp [add_mul]

private def X : R := inl PowerSeries.X
private def ε : R := inr 1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120573.main) := by
  intro h
  let m := IsLocalRing.maximalIdeal R
  let a := Ideal.span {ε}
  have mem (x : R) : x ∈ m ↔ PowerSeries.X ∣ x.fst := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_fst,
      ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
      PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton]
  have hx : X ∈ m := (mem X).mpr (dvd_refl _)
  have he : ε ∈ m := (mem ε).mpr (dvd_zero _)
  have gen (I : Ideal R) (u : X ∈ I) (v : ε ∈ I) : m ≤ I := by
    intro z hz
    obtain ⟨r, hr⟩ := (mem z).mp hz
    have e : z = inl r * X + inl z.snd * ε := by
      ext1
      · simpa [X, ε, mul_comm] using hr
      · simp [X, ε]
    rw [e]
    exact I.add_mem (I.mul_mem_left _ u) (I.mul_mem_left _ v)
  have fx : f X = X^2 := by ext1 <;> simp [X, f, g, PowerSeries.expand_X]
  have fe : f ε = X*ε := by ext1 <;> simp [X, ε, f]
  have nil : ε^2 = 0 := by ext1 <;> simp [ε]
  have sq : m.map f ≤ m^2 := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply gen
    · rw [Ideal.mem_comap, fx]
      exact Ideal.pow_mem_pow hx 2
    · rw [Ideal.mem_comap, fe, pow_two]
      exact Ideal.mul_mem_mul hx he
  have sub := sq.trans (Ideal.pow_le_self (by decide))
  have rad : (m.map f).radical = m := by
    refine le_antisymm ((Ideal.radical_mono sub).trans_eq (Ideal.IsPrime.radical inferInstance))
      (gen _ ⟨2, fx ▸ Ideal.mem_map_of_mem f hx⟩ ⟨2, by rw [nil]; exact Ideal.zero_mem _⟩)
  have ev : ∀ᶠ n in atTop, m.map (ringIter f n) ≤ m^2 := by
    have bound (n : ℕ) : m.map (ringIter f n) ≤ m := by
      induction n with
      | zero => simp [ringIter]
      | succ n ih =>
        rw [ringIter, ← Ideal.map_map]
        exact (Ideal.map_mono ih).trans sub
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain _ | n := n
    · omega
    rw [ringIter, ← Ideal.map_map]
    exact (Ideal.map_mono (bound n)).trans sq
  have inv : a.map f ≤ a := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, fe]
    exact a.mul_mem_left X (Ideal.subset_span rfl)
  have ra : (a.map f).radical = a.radical := by
    refine le_antisymm (Ideal.radical_mono inv) (Ideal.radical_le_radical_iff.mpr ?_)
    rw [Ideal.span_singleton_le_iff_mem]
    exact ⟨2, by rw [nil]; exact Ideal.zero_mem _⟩
  have nz (n : ℕ) : (ringIter f n ε).snd ≠ 0 := by
    induction n with
    | zero => simp [ringIter, ε]
    | succ n ih =>
      change (0 : S) + g (ringIter f n ε).snd * PowerSeries.X ≠ 0
      rw [zero_add]
      refine mul_ne_zero (fun eq => ih ?_) PowerSeries.X_ne_zero
      ext k
      simpa [g, PowerSeries.coeff_expand_mul] using congrArg (PowerSeries.coeff (2*k)) eq
  obtain ⟨n,hn⟩ := (h R f a rad ev inv ra).exists
  have z : ringIter f n ε ∈ a^2 := hn (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))
  rw [Ideal.span_singleton_pow, nil, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at z
  exact nz n (by rw [z]; rfl)
