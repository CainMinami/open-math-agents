import OMAStatements.S_mo_479756_c2

namespace OMA.S_mo_479756_c2

variable {d q p : ℕ} (D : LocalData d q p)
    {χ : DirichletCharacter ℂ q}

private theorem trivial_iff [NeZero q] (hχ : χ.IsPrimitive) (j : ℕ) :
    (∀ g ∈ D.H j, χ.toUnitHom (D.cyc g) = 1) ↔ D.level j = q := by
  have h : (∀ g ∈ D.H j, χ.toUnitHom (D.cyc g) = 1) ↔
      χ.FactorsThrough (D.level j) := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (D.divides j),
      ← D.reciprocity]
    constructor
    · intro ht u hu
      obtain ⟨g, hg, rfl⟩ := hu
      exact MonoidHom.mem_ker.mpr (ht g hg)
    · intro ht g hg
      exact MonoidHom.mem_ker.mp (ht (Subgroup.mem_map.mpr ⟨g, hg, rfl⟩))
  rw [h]
  constructor
  · intro hf
    have hl : χ.conductor ≤ D.level j :=
      Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).mpr hf)
    rw [show χ.conductor = q from hχ] at hl
    exact le_antisymm (Nat.le_of_dvd (NeZero.pos q) (D.divides j)) hl
  · intro he
    rw [he]
    exact DirichletCharacter.FactorsThrough.same_level χ

private theorem deep [NeZero q] (hχ : χ.IsPrimitive) {j : ℕ}
    (hj : q.factorization p * D.e ≤ j) :
    fixed D χ.toUnitHom j = fixed D 1 j := by
  have hle : q.factorization p ≤ j / D.e :=
    (Nat.le_div_iff_mul_le D.pos).mpr hj
  have ht := (trivial_iff D hχ j).mpr (by simp [D.depth, Nat.sub_eq_zero_of_le hle])
  ext x
  change (_ ∧ ∀ g ∈ D.H j, (χ.toUnitHom (D.cyc g) : ℂ) • D.ρ g x = x) ↔
    (_ ∧ ∀ g ∈ D.H j, ((1 : (ZMod q)ˣ →* ℂˣ) (D.cyc g) : ℂ) • D.ρ g x = x)
  simp only [MonoidHom.one_apply, Units.val_one, one_smul]
  exact and_congr_right fun _ => forall_congr' fun g =>
    forall_congr' fun hg => by rw [ht g hg, Units.val_one, one_smul]

private theorem shallow [NeZero q] (hp : p.Prime) (hχ : χ.IsPrimitive)
    (hz : mass D 1 = 0) {j : ℕ} (hj : j < q.factorization p * D.e) :
    fixed D χ.toUnitHom j = ⊥ := by
  have hl : D.level j < q := by
    rw [D.depth]
    exact Nat.div_lt_self (NeZero.pos q) (one_lt_pow₀ hp.one_lt
      (Nat.sub_pos_of_lt ((Nat.div_lt_iff_lt_mul D.pos).mpr hj)).ne')
  have ht := mt (trivial_iff D hχ j).mp hl.ne
  push Not at ht
  obtain ⟨g, hg, hne⟩ := ht
  unfold mass at hz
  have hdim := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz
    j (Finset.mem_range.mpr (hj.trans_le D.bound))
  have hall : fixed D 1 j = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _) (by
      simpa [V] using Nat.sub_eq_zero_iff_le.mp hdim)
  apply eq_bot_iff.mpr
  intro x hx
  have hx' : x ∈ fixed D 1 j := by rw [hall]; trivial
  have hfix : D.ρ g x = x := by simpa using hx'.2 g hg
  have hmul := hx.2 g hg
  rw [hfix] at hmul
  have hzero : ((χ.toUnitHom (D.cyc g) : ℂ) - 1) • x = 0 := by
    rw [sub_smul, one_smul, hmul, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left
    (fun h => hne (Units.ext (sub_eq_zero.mp h)))

private theorem local_mass [NeZero q] (hp : p.Prime) (hχ : χ.IsPrimitive)
    (hz : p ∣ q → mass D 1 = 0) :
    mass D χ.toUnitHom = q.factorization p * D.e * d + mass D 1 := by
  by_cases h : p ∣ q
  · rw [hz h, add_zero]
    unfold mass
    let a := q.factorization p * D.e
    have ha : a ≤ D.B := D.bound
    rw [← Nat.add_sub_of_le ha, Finset.sum_range_add]
    have hfirst : (∑ j ∈ Finset.range a, (d - Module.finrank ℂ
        (fixed D χ.toUnitHom j))) = a * d := by
      calc
        _ = ∑ _j ∈ Finset.range a, d := Finset.sum_congr rfl fun j hj => by
          rw [shallow D hp hχ (hz h) (Finset.mem_range.mp hj)]
          simp
        _ = _ := by simp
    rw [hfirst]
    have hm := hz h
    unfold mass at hm
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hm
    refine (congrArg (a * d + ·) (Finset.sum_eq_zero fun i hi => ?_)).trans (Nat.add_zero _)
    rw [deep D hχ (Nat.le_add_right a i)]
    exact he (a+i) (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
  · have h0 := Nat.factorization_eq_zero_of_not_dvd h
    simp only [h0, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun j _ => by
      rw [deep D hχ (j := j) (by simp [h0])]

end OMA.S_mo_479756_c2

open OMA.S_mo_479756_c2

theorem OMA.solution : type_of% @OMA.S_mo_479756_c2.main := by
  intro d q r _ hq χ hχ π hr hc n
  let : NeZero q := ⟨hq.ne'⟩
  have hpos : 0 < q ^ d * r := Nat.mul_pos (pow_pos hq _) hr.1
  have hmass (p : ℕ) (hp : p.Prime) :
      mass (π p hp) χ.toUnitHom = (q ^ d * r).factorization p * (π p hp).e := by
    have hz (h : p ∣ q) : mass (π p hp) 1 = 0 := by
      have hn : ¬p ∣ r := fun hpr => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h hpr)
      rw [hr.2 p hp, Nat.factorization_eq_zero_of_not_dvd hn, zero_mul]
    rw [local_mass (π p hp) hp hχ hz, hr.2 p hp,
      Nat.factorization_mul (pow_ne_zero d hq.ne') hr.1.ne', Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro hn
    apply Nat.eq_of_factorization_eq hn.1.ne' hpos.ne'
    intro p
    by_cases hp : p.Prime
    · exact Nat.eq_of_mul_eq_mul_right (π p hp).pos ((hn.2 p hp).symm.trans (hmass p hp))
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · rintro rfl
    exact ⟨hpos, hmass⟩
