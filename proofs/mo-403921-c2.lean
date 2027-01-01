import OMAStatements.S_mo_403921_c2

open OMA.S_mo_403921_c2 PowerSeries

namespace Examples403921
noncomputable section

private abbrev P := PowerSeries (ZMod 2)

/-- 取前两个系数的行列式，检测 1 ∧ X 的像。 -/
private def det : P [⋀^Fin 2]→ₗ[ℤ] ZMod 2 where
  toFun v := constantCoeff (v 0) * coeff 1 (v 1) - constantCoeff (v 1) * coeff 1 (v 0)
  map_update_add' := by
    intro inst v i x y
    fin_cases i <;> simp <;> ring
  map_update_smul' := by
    intro inst v i c x
    have h : coeff 1 ((c : P) * x) = (c : ZMod 2) * coeff 1 x := by
      rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    fin_cases i <;> simp [h] <;> ring
  map_eq_zero_of_eq' := by
    intro v i j h ne
    fin_cases i <;> fin_cases j <;> simp_all

private theorem nonzero : Nontrivial (Coinvariants P) := by
  let f := exteriorPower.alternatingMapLinearEquiv det
  have h : relations P ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,a,b,rfl⟩
    have hu : constantCoeff (u : P) = 1 := by
      have hn := (u.isUnit.map (constantCoeff (R := ZMod 2))).ne_zero
      exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hn
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp only [f, wedge, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change constantCoeff _ * coeff 1 _ - constantCoeff _ * coeff 1 _ =
      constantCoeff a * coeff 1 b - constantCoeff b * coeff 1 a
    simp [coeff_one_mul, hu]
    ring
  refine ⟨⟨Submodule.Quotient.mk (wedge P 1 X), 0, ?_⟩⟩
  intro he
  have hf := LinearMap.mem_ker.mp (h ((Submodule.Quotient.mk_eq_zero _).mp he))
  simp only [f, wedge, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at hf
  change constantCoeff (1 : P) * coeff 1 (X : P) - constantCoeff (X : P) * coeff 1 (1 : P) = 0 at hf
  simp at hf

private abbrev D := ℤ_[2]

private theorem oddUnit (n : ℕ) (hn : (n : ZMod 2) ≠ 0) : IsUnit (n : D) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast]
  exact hn

/-- 由于 5 可逆，模 16 的整数近似也是模 80 的近似。 -/
private theorem approx (a : D) : ∃ (n : ℤ) (x : D), a = n • (1 : D) + (80 : ℤ) • x := by
  obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec 4 a)
  obtain ⟨y,hy⟩ := (show (5 : D) ∣ x from (show IsUnit (5 : D) by exact_mod_cast oddUnit 5 (by decide)).dvd)
  refine ⟨a.appr 4, y, ?_⟩
  rw [hy] at hx
  norm_num [zsmul_eq_mul] at hx ⊢
  linear_combination hx

private theorem vanishes : Subsingleton (Coinvariants D) := by
  let q := (relations D).mkQ
  let g := q.compAlternatingMap (exteriorPower.ιMulti ℤ 2)
  have swap (a b : D) : g ![a,b] = -g ![b,a] := by
    have e : ![a,b] = ![b,a] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext i
      fin_cases i <;> simp
    rw [e, g.map_swap _ (by decide : (0 : Fin 2) ≠ 1)]
  -- 单位 3 在外平方上的作用为乘以 81。
  have kill (a b : D) : (80 : ℤ) • g ![a,b] = 0 := by
    have hu : IsUnit (3 : D) := by exact_mod_cast oddUnit 3 (by decide)
    have h : q (wedge D ((3 : D)^2 * a) ((3 : D)^2 * b) - wedge D a b) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact Submodule.subset_span ⟨hu.unit,a,b,by rw [hu.unit_spec]⟩
    rw [map_sub] at h
    change g ![(3 : D)^2 * a, (3 : D)^2 * b] - g ![a,b] = 0 at h
    have e (x : D) : (3 : D)^2 * x = (9 : ℤ) • x := by norm_num [zsmul_eq_mul]
    rw [e, e, g.map_vecCons_smul, swap a, g.map_vecCons_smul, swap b] at h
    convert h using 1
    module
  have reduce (a b : D) : ∃ n : ℤ, g ![a,b] = n • g ![1,b] := by
    obtain ⟨n,x,rfl⟩ := approx a
    exact ⟨n, by rw [g.map_vecCons_add, g.map_vecCons_smul, g.map_vecCons_smul, kill, add_zero]⟩

  have full : (⊤ : Submodule ℤ (⋀[ℤ]^2 D)) ≤ LinearMap.ker q := by
    rw [← exteriorPower.ιMulti_span ℤ 2 D, Submodule.span_le]
    rintro _ ⟨v,rfl⟩
    change g v = 0
    have e : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    obtain ⟨n,hn⟩ := reduce (v 0) (v 1)
    obtain ⟨m,hm⟩ := reduce (v 1) 1
    have hz : g ![1,1] = 0 := g.map_eq_zero_of_eq _ (by rfl) (by decide : (0 : Fin 2) ≠ 1)
    rw [e, hn, swap, hm, hz, smul_zero, neg_zero, smul_zero]
  have hz (z : Coinvariants D) : z = 0 := by
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact LinearMap.mem_ker.mp (full (Submodule.mem_top : x ∈ (⊤ : Submodule ℤ _)))
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

private theorem nonfield {R : Type} [CommRing R] (x : R) (hx : x ≠ 0)
    (h : ¬ IsUnit x) : ¬ IsField R := by
  intro hf
  obtain ⟨y,hy⟩ := hf.mul_inv_cancel hx
  exact h ⟨⟨x,y,hy,(mul_comm y x).trans hy⟩,rfl⟩

end
end Examples403921

open Examples403921

theorem OMA.solution : type_of% @OMA.S_mo_403921_c2.main := by
  refine ⟨⟨D, inferInstance, inferInstance, inferInstance, ?_, ⟨PadicInt.residueField⟩, vanishes⟩,
    ⟨P, inferInstance, inferInstance, inferInstance, ?_, ⟨residueFieldOfPowerSeries⟩, nonzero⟩⟩
  · apply nonfield (2 : D) (by norm_num)
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, not_not, RingHom.mem_ker]
    rw [map_ofNat]; decide
  · apply nonfield (X : P) X_ne_zero
    simp [isUnit_iff_constantCoeff]
