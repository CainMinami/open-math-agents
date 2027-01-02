import OMAStatements.S_mo_323029_c2

open OMA.S_mo_323029_c2 Polynomial

private theorem tau_apply (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K]
    (n : ℕ) (x : K) : (tau F ^ n : Module.End F K) x = x ^ (Fintype.card F ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ (Fintype.card F), pow_mul]
    rfl

private theorem intertwine {F K : Type} [Field F] [Field K] [Algebra F K]
    (f S G : Module.End F K) (h : ∀ z, f (S z) = G (f z))
    (a : F[X]) (z : K) : f (aeval S a z) = aeval G a (f z) := by
  induction a using Polynomial.induction_on generalizing z with
  | C c =>
    rw [aeval_C, aeval_C]
    exact map_smul f c z
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | monomial n c ha =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval G), aeval_X, aeval_X, Module.End.mul_apply, Module.End.mul_apply,
      ha, h]

theorem OMA.solution : type_of% @OMA.S_mo_323029_c2.main := by
  intro F K _ _ _ _ φ S
  let L : Module.End F K :=
    ∑ i ∈ Finset.range φ.rank, φ.coeff i • (tau F ^ i : Module.End F K)
  let D : Module.End F (Module.End F K) := {
    toFun := fun f => φ.lead⁻¹ • (f * S - L * f)
    map_add' := by
      intro f g
      rw [add_mul, mul_add, add_sub_add_comm, smul_add]
    map_smul' := by
      intro c f
      ext z
      simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        Module.End.mul_apply, map_smul, smul_sub]
      rw [smul_comm φ.lead⁻¹ c, smul_comm φ.lead⁻¹ c]
  }
  have formula (f : Module.End F K) (z : K) :
      D f z = (f (S z) - ∑ i ∈ Finset.range φ.rank,
          φ.coeff i * (f z) ^ (Fintype.card F ^ i)) / φ.lead := by
    change φ.lead⁻¹ * (f (S z) - L (f z)) = _
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, tau_apply,
      div_eq_mul_inv, mul_comm φ.lead⁻¹]
  refine ⟨D, ⟨formula, ?_⟩, ?_⟩
  · intro f
    have eqn (z : K) : D f z = (f z) ^ (Fintype.card F ^ φ.rank) ↔
        f (S z) = generator F φ (f z) := by
      rw [formula, div_eq_iff φ.nonzero, sub_eq_iff_eq_add]
      simp only [generator, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, tau_apply]
      rw [mul_comm _ φ.lead, add_comm]
    constructor
    · intro h
      exact intertwine f S (generator F φ) (fun z => (eqn z).mp (h z))
    · intro h z
      apply (eqn z).mpr
      simpa only [action, aeval_X] using h X z
  · intro E h
    ext f z
    exact (h.1 f z).trans (formula f z).symm
