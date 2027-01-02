import OMAStatements.S_mo_286503_c2

open Polynomial Module
open scoped nonZeroDivisors

private theorem finiteTests {F E V : Type} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (A : V →ₗ[F] LaurentSeries E) (P : V → Prop)
    (h : ∀ S : Finset ℤ, ∃ u, P u ∧ ∀ n ∈ S, (A u).coeff n = 0) :
    ∃ u, P u ∧ A u = 0 := by
  classical
  let W (S : Finset ℤ) : Submodule F V :=
    { carrier := {u | ∀ n ∈ S, (A u).coeff n = 0}
      zero_mem' := by simp
      add_mem' := by
        intro u w hu hw n hn
        rw [map_add, HahnSeries.coeff_add, hu n hn, hw n hn, add_zero]
      smul_mem' := by
        intro a u hu n hn
        rw [map_smul, HahnSeries.coeff_smul, hu n hn, smul_zero] }
  have ex : ∃ m : ℕ, ∃ S, finrank F (W S) = m := ⟨_, ∅, rfl⟩
  obtain ⟨S, hS⟩ := Nat.find_spec ex
  obtain ⟨u, hu, hSu⟩ := h S
  refine ⟨u, hu, HahnSeries.ext (funext fun n => ?_)⟩
  have le : W (insert n S) ≤ W S :=
    fun _ hw i hi => hw i (Finset.mem_insert_of_mem hi)
  have eq : W (insert n S) = W S := Submodule.eq_of_le_of_finrank_le le (by
    rw [hS]
    exact Nat.find_min' ex ⟨insert n S, rfl⟩)
  have hu' : u ∈ W (insert n S) := eq.symm ▸ (show u ∈ W S from hSu)
  exact hu' n (Finset.mem_insert_self _ _)

theorem OMA.solution : type_of% @OMA.S_mo_286503_c2.main := by
  classical
  intro F k Γ E _ _ _ v _ _ _ _ _ ι _ b L j r _ hr f
  let R : RatFunc F →ₐ[F] LaurentSeries E := { r with commutes' := hr }
  let D := algebraMap F[X] (RatFunc F)
  let T := algebraMap (RatFunc F) k
  have ev (p : F[X]) : aeval (r RatFunc.X) p = j (T (D p)) := by
    change aeval (R RatFunc.X) p = R (D p)
    rw [aeval_algHom_apply, RatFunc.aeval_X_left_eq_algebraMap]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite
      F[X]⁰ (fun i => b.repr z i)
    have hp : ∀ i, ∃ p : F[X], D p = D q * b.repr z i := by
      intro i
      obtain ⟨p, hp⟩ := hq i
      exact ⟨p, by rw [Algebra.smul_def] at hp; exact hp⟩
    choose p hp using hp
    obtain ⟨d, hd⟩ := span_of_finite_le_degreeLT
      ((Set.finite_range p).insert (q : F[X]))
    refine ⟨d, fun S => ⟨⟨q, hd (Submodule.subset_span (Set.mem_insert _ _))⟩,
      fun h => nonZeroDivisors.ne_zero q.property (congrArg Subtype.val h),
      fun i => ⟨p i, hd (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_range_self i)))⟩, ?_⟩⟩
    intro n _
    have hz : T (D q) * z = ∑ i, T (D (p i)) * b i := by
      calc
        _ = T (D q) * ∑ i, b.repr z i • b i := by rw [b.sum_repr]
        _ = _ := by
          rw [Finset.mul_sum]
          simp only [hp, map_mul, Algebra.smul_def, mul_assoc, T]
    simp only [ev, ← map_mul, ← map_sum, hz, sub_self, HahnSeries.coeff_zero]
  · rintro ⟨d, h⟩
    let _ : FiniteDimensional F (degreeLT F d) :=
      Module.Finite.of_injective (degreeLTEquiv F d).toLinearMap (degreeLTEquiv F d).injective
    let A : (degreeLT F d × (ι → degreeLT F d)) →ₗ[F] LaurentSeries E :=
      { toFun := fun u => aeval (r RatFunc.X) (u.1 : F[X]) * f -
          ∑ i, aeval (r RatFunc.X) (u.2 i : F[X]) * j (b i)
        map_add' := by
          intro u w
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add,
            map_add, add_mul, Finset.sum_add_distrib]
          abel
        map_smul' := by
          intro a u
          have ha (y : LaurentSeries E) : a • y = algebraMap F (LaurentSeries E) a * y := by
            rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
            ext
            simp [Algebra.smul_def]
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul_of_tower,
            RingHom.id_apply, ha, Algebra.smul_def, map_mul, AlgHom.commutes,
            mul_sub, Finset.mul_sum, mul_assoc] }
    obtain ⟨⟨q, p⟩, hq, he⟩ := finiteTests A (fun u => u.1 ≠ 0) (by
      intro S
      obtain ⟨q, hq, p, hp⟩ := h S
      exact ⟨(q, p), hq, hp⟩)
    have eq : aeval (r RatFunc.X) (q : F[X]) * f =
        ∑ i, aeval (r RatFunc.X) (p i : F[X]) * j (b i) := sub_eq_zero.mp he
    simp only [ev] at eq
    have hn : (q : F[X]) ≠ 0 := fun h0 => hq (Subtype.ext h0)
    have hD : D q ≠ 0 := (map_ne_zero_iff D (IsFractionRing.injective F[X] (RatFunc F))).mpr hn
    refine ⟨(∑ i, T (D (p i)) * b i) / T (D q), ?_⟩
    rw [map_div₀, div_eq_iff ((_root_.map_ne_zero j).mpr ((_root_.map_ne_zero T).mpr hD)), mul_comm, eq, map_sum]
    simp only [map_mul]
