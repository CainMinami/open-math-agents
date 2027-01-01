import OMAStatements.S_mo_489896_c2

open OMA.S_mo_489896_c2
open Module LinearMap
open scoped DirectSum

namespace IntegralConnes

section Matrix
variable {M N L ι : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup L]

/- 用像子模的 Smith 基构造三个矩阵。像是自由 ℤ 模，所以到像的满射有线性右逆。 -/
theorem diagonalize [Finite ι] (f : M →ₗ[ℤ] N) (b : Basis ι ℤ N) :
    Nonempty (Diag f ι) := by
  obtain ⟨k, s⟩ := (range f).smithNormalForm b
  let := Module.Free.of_basis s.bN
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨⟨k, s.f, s.a, ?_, s.bM.equivFun, g.comp s.bN.equivFun.symm.toLinearMap,
    s.bN.equivFun.toLinearMap.comp f.rangeRestrict, ?_, ?_, ?_⟩⟩
  · intro j hj
    apply s.bN.ne_zero j
    apply Subtype.ext
    rw [s.snf, hj, zero_smul]
    rfl
  · intro y
    have he : ∀ z, f.rangeRestrict (g z) = z := fun z => LinearMap.congr_fun hg z
    change s.bN.equivFun (f.rangeRestrict (g (s.bN.equivFun.symm y))) = y
    rw [he, LinearEquiv.apply_symm_apply]
  · intro x j
    change s.bM.repr (f.rangeRestrict x).val (s.f j) =
      s.a j * s.bN.repr (f.rangeRestrict x) j
    rw [s.repr_apply_embedding_eq_repr_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  · intro x i hi
    exact s.repr_eq_zero_of_notMem_range (f.rangeRestrict x) hi

variable {f : M →ₗ[ℤ] N}

theorem project_range (d : Diag f ι) : range d.project = ker f := by
  ext x
  rw [mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    change f (y - d.U (d.V y)) = 0
    rw [map_sub, sub_eq_zero]
    apply d.E.injective
    funext i
    by_cases h : i ∈ Set.range d.pos
    · obtain ⟨j, rfl⟩ := h
      rw [d.onRow, d.onRow, d.split]
    · rw [d.offRow _ i h, d.offRow _ i h]
  · intro hx
    have hv : d.V x = 0 := by
      funext j
      have he := (d.onRow x j).symm
      rw [hx, map_zero, Pi.zero_apply] at he
      exact (mul_eq_zero.mp he).resolve_left (d.nz j)
    exact ⟨x, by change x - d.U (d.V x) = x; rw [hv, map_zero, sub_zero]⟩

theorem solve_block (g : M →ₗ[ℤ] N) (h : L →ₗ[ℤ] N) (d : Diag (g.coprod (-h)) ι) :
    range ((LinearMap.fst ℤ M L).comp d.project) = (range h).comap g := by
  rw [range_comp, project_range]
  ext x
  simp only [Submodule.mem_map, mem_ker, coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg,
    sub_eq_zero, fst_apply, Submodule.mem_comap, mem_range]
  constructor
  · rintro ⟨⟨z, y⟩, he, rfl⟩
    exact ⟨y, he.symm⟩
  · rintro ⟨y, he⟩
    exact ⟨(x, y), he.symm, rfl⟩

variable [DecidableEq ι]

theorem modulus_pos (d : Diag f ι) (j : Fin d.k) :
    d.modulus (d.pos j) = (d.a j).natAbs := by
  simp [Diag.modulus]

theorem modulus_off (d : Diag f ι) (i : ι) (hi : i ∉ Set.range d.pos) :
    d.modulus i = 0 := by
  have h : ∀ j, d.pos j ≠ i := fun j hj => hi ⟨j, hj⟩
  simp [Diag.modulus, h]

/- 将 E 给出的坐标分别对相应对角元的绝对值取模。 -/
def residue (d : Diag f ι) : N →ₗ[ℤ] ((i : ι) → ZMod (d.modulus i)) :=
  LinearMap.pi fun i => (Int.castAddHom (ZMod (d.modulus i))).toIntLinearMap.comp
    ((LinearMap.proj i).comp d.E.toLinearMap)

theorem residue_surj (d : Diag f ι) : Function.Surjective (residue d) := by
  intro y
  choose z hz using fun i => ZMod.intCast_surjective (y i)
  refine ⟨d.E.symm z, ?_⟩
  funext i
  change ((d.E (d.E.symm z) i : ℤ) : ZMod (d.modulus i)) = y i
  rw [LinearEquiv.apply_symm_apply, hz]

theorem residue_ker (d : Diag f ι) : ker (residue d) = range f := by
  ext x
  rw [mem_ker, funext_iff]
  change (∀ i, (↑(d.E x i) : ZMod (d.modulus i)) = 0) ↔ _
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hx
    have hd : ∀ j, d.a j ∣ d.E x (d.pos j) := by
      intro j
      have h := hx (d.pos j)
      rwa [modulus_pos, Int.natAbs_dvd] at h
    choose z hz using hd
    refine ⟨d.U z, d.E.injective ?_⟩
    funext i
    by_cases h : i ∈ Set.range d.pos
    · obtain ⟨j, rfl⟩ := h
      rw [d.onRow, d.split, hz]
    · have hi := hx i
      rw [modulus_off d i h, Nat.cast_zero, zero_dvd_iff] at hi
      rw [d.offRow _ i h, hi]
  · rintro ⟨y, rfl⟩ i
    by_cases h : i ∈ Set.range d.pos
    · obtain ⟨j, rfl⟩ := h
      rw [modulus_pos, Int.natAbs_dvd, d.onRow]
      exact dvd_mul_right _ _
    · rw [d.offRow _ i h]
      exact dvd_zero _

end Matrix

variable {r : Option ℕ} {n w : ℕ}

theorem exists_calculation (r : Option ℕ) (w n : ℕ) : Nonempty (Calculation r w n) := by
  obtain ⟨d⟩ := diagonalize (first r w n) (Pi.basisFun ℤ (Word r w n))
  obtain ⟨e⟩ := diagonalize (second d) (Pi.basisFun ℤ (Word r w (n + 1)))
  obtain ⟨h⟩ := diagonalize (third e)
    ((Pi.basisFun ℤ (Word r w (n + 1))).prod (Pi.basisFun ℤ (Word r w n)))
  exact ⟨⟨d, e, h⟩⟩

theorem generator_range (d : D₁ r w n) : range (generators d) = cycles r w n :=
  solve_block (boundary r w n) (relations r w n) d

theorem presentation (c : Calculation r w n) :
    range (third c.e) = (boundaries r w n).comap (generators c.d) := by
  unfold boundaries
  rw [← range_coprod]
  exact solve_block (generators c.d)
    ((relations r w (n + 1)).coprod (boundary r w (n + 1))) c.e

theorem quotient_factors {X Y T : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup T]
    (Z B : Submodule ℤ Y) (g : X →ₗ[ℤ] Y) (t : X →ₗ[ℤ] T)
    (hg : range g = Z) (ht : Function.Surjective t) (hk : ker t = B.comap g) :
    Nonempty ((Z ⧸ B.comap Z.subtype) ≃+ T) := by
  let p := g.codRestrict Z (fun x => hg ▸ mem_range_self g x)
  have hp : Function.Surjective p := by
    intro z
    have hz : z.val ∈ range g := hg.symm ▸ z.property
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, Subtype.ext hx⟩
  let q := (B.comap Z.subtype).mkQ.comp p
  have hq : Function.Surjective q := (B.comap Z.subtype).mkQ_surjective.comp hp
  have he : ker q = ker t := by
    rw [hk]
    ext x
    rw [mem_ker]
    exact Submodule.Quotient.mk_eq_zero (B.comap Z.subtype)
  exact ⟨((q.quotKerEquivOfSurjective hq).symm.trans
    ((Submodule.quotEquivOfEq _ _ he).trans (t.quotKerEquivOfSurjective ht))).toAddEquiv⟩

theorem calculate (c : Calculation r w n) : Nonempty (WeightH r w n ≃+ Factors c) :=
  quotient_factors (cycles r w n) (boundaries r w n) (generators c.d) (residue c.h)
    (generator_range c.d) (residue_surj c.h) ((residue_ker c.h).trans (presentation c))

theorem assemble (c : ∀ w : ℕ, Calculation r w n) :
    Nonempty (ConnesH r n ≃+ ⨁ w : ℕ, Factors (c w)) := by
  refine quotient_factors (fullCycles r n) (fullBoundaries r n)
    (DirectSum.lmap fun w => generators (c w).d)
    (DirectSum.lmap fun w => residue (c w).h) ?_ ?_ ?_
  · ext x
    simp only [fullCycles, DirectSum.range_lmap, Submodule.mem_comap, Submodule.mem_pi,
      DirectSum.coeFnLinearMap_apply, DirectSum.lmap_apply, generator_range, cycles]
  · exact (DirectSum.lmap_surjective _).mpr fun w => residue_surj (c w).h
  · ext x
    simp only [fullBoundaries, DirectSum.ker_lmap, DirectSum.range_lmap, Submodule.mem_comap,
      Submodule.mem_pi, DirectSum.coeFnLinearMap_apply, DirectSum.lmap_apply,
      residue_ker, presentation, boundaries, range_coprod]

theorem cutoff (r n w : ℕ) (hw : (n + 1) * (r - 1) < w) :
    Subsingleton (WeightH (some r) w n) := by
  let : IsEmpty (Word (some r) w (n + 1)) := ⟨by
    intro x
    apply hw.not_ge
    calc
      w = ∑ i, (x.val i).val := x.property.1.symm
      _ ≤ ∑ _i : Fin (n + 1), (r - 1) := Finset.sum_le_sum fun i _ => by
        have hi : (x.val i).val < r := x.property.2 i
        omega
      _ = _ := by simp⟩
  infer_instance

end IntegralConnes

open IntegralConnes

theorem OMA.solution : type_of% @OMA.S_mo_489896_c2.main := by
  exact ⟨fun r n => ⟨fun w => exists_calculation r w n, fun _ c => calculate c,
    fun c => assemble c⟩, cutoff⟩
