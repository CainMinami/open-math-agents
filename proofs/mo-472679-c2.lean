import OMAStatements.S_mo_472679_c2

open OMA.S_mo_472679_c2

namespace IntegralClassification
variable {n : ℕ} {G : Type} [Group G] [Finite G]

private theorem smith (H : Submodule ℤ (L n)) :
    ∃ (p : L n →ₗ[ℤ] L n) (d : ℕ), 0 < d ∧
      (∀ x ∈ H, p x = x) ∧ ∀ x, (d : ℤ) • p x ∈ H := by
  classical
  obtain ⟨r, s⟩ := H.smithNormalForm (Pi.basisFun ℤ (Fin n))
  let p := s.bM.constr ℤ fun j => if j ∈ Set.range s.f then s.bM j else 0
  let a := ∏ i, s.a i
  have ha : a ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _ hi
    apply s.bN.ne_zero i
    apply Subtype.ext
    rw [s.snf, hi, zero_smul]
    rfl
  refine ⟨p, a.natAbs, Int.natAbs_pos.mpr ha, ?_, ?_⟩
  · have he : p.comp H.subtype = H.subtype := by
      apply s.bN.ext
      intro i
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, s.snf, map_smul]
      rw [Module.Basis.constr_basis, if_pos (Set.mem_range_self i)]
    intro x hx
    exact DFunLike.congr_fun he (⟨x, hx⟩ : H)
  · intro x
    rw [← s.bM.sum_repr x, map_sum, Finset.smul_sum]
    apply H.sum_mem
    intro j _
    rw [map_smul, smul_comm, Module.Basis.constr_basis]
    apply H.smul_mem
    split
    · next hj =>
        obtain ⟨i, rfl⟩ := hj
        have hd : s.a i ∣ (a.natAbs : ℤ) :=
          Int.dvd_natAbs.mpr (Finset.dvd_prod_of_mem s.a (Finset.mem_univ i))
        obtain ⟨b, hb⟩ := hd
        rw [hb, mul_comm, mul_smul, ← s.snf]
        exact H.smul_mem b (s.bN i).property
    · simp

private theorem divisible {d : ℕ} {x : L n} (h : residue d x = 0) :
    ∃ y : L n, x = (d : ℤ) • y := by
  have hv : ∀ i, (d : ℤ) ∣ x i :=
    fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
  choose y hy using hv
  exact ⟨y, funext hy⟩

variable {ρ : G →* L n ≃ₗ[ℤ] L n} {H S : Submodule ℤ (L n)}

private theorem average (h : ∀ g : G, ∀ x ∈ H, ρ g x ∈ H) :
    ∃ S, Projected ρ S ∧ H ≤ S ∧ ∃ d : ℕ, 0 < d ∧ ∀ x ∈ S, (d : ℤ) • x ∈ H := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨p,d,hd,fixp,hp⟩ := smith H
  let F := fun g : G => (ρ g).toLinearMap.comp (p.comp (ρ g⁻¹).toLinearMap)
  let P := ∑ g, F g
  have ev (x : L n) : P x = ∑ g : G, ρ g (p (ρ g⁻¹ x)) := by
    rw [show P = ∑ g, F g from rfl, LinearMap.sum_apply]
    rfl
  have commute (g : G) (x : L n) : P (ρ g x) = ρ g (P x) := by
    rw [ev, ev, map_sum, ← Equiv.sum_comp (Equiv.mulLeft g)
      (fun k : G => ρ k (p (ρ k⁻¹ (ρ g x))))]
    apply Finset.sum_congr rfl
    intro k _
    simp [mul_inv_rev, map_mul]
  have fixP (x : L n) (hx : x ∈ H) : P x = (Nat.card G : ℤ) • x := by
    rw [ev]
    calc
      _ = ∑ _g : G, x := by
        apply Finset.sum_congr rfl
        intro g _
        rw [fixp _ (h _ x hx)]
        change (ρ g * ρ g⁻¹) x = x
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      _ = _ := by simp [Nat.card_eq_fintype_card]
  have hdP (x : L n) : (d : ℤ) • P x ∈ H := by
    rw [ev, Finset.smul_sum]
    apply H.sum_mem
    intro g _
    rw [← map_smul]
    exact h g _ (hp _)
  let S := LinearMap.ker (P - (Nat.card G : ℤ) • LinearMap.id)
  have mem (x : L n) : x ∈ S ↔ P x = (Nat.card G : ℤ) • x := by
    simp [S, sub_eq_zero]
  refine ⟨S, ⟨P, commute, ?_, mem⟩, fun x hx => (mem x).mpr (fixP x hx),
    d * Nat.card G, Nat.mul_pos hd Nat.card_pos, ?_⟩
  · intro x
    apply (mem _).mpr
    apply (smul_right_inj (show (d : ℤ) ≠ 0 by omega)).mp
    rw [← map_smul, fixP _ (hdP x), smul_comm]
  · intro x hx
    rw [Nat.cast_mul, mul_smul, ← (mem x).mp hx]
    exact hdP x

private theorem saturated (hs : Projected ρ S) {d : ℕ} (hd : 0 < d)
    {x : L n} (hx : (d : ℤ) • x ∈ S) : x ∈ S := by
  obtain ⟨P, _, _, mem⟩ := hs
  apply (mem _).mpr
  apply (smul_right_inj (show (d : ℤ) ≠ 0 by omega)).mp
  rw [← map_smul, (mem _).mp hx, smul_comm]

private theorem stable (hs : Projected ρ S) (g : G) {x : L n} (hx : x ∈ S) :
    ρ g x ∈ S := by
  obtain ⟨P, comm, _, mem⟩ := hs
  apply (mem _).mpr
  rw [comm, (mem _).mp hx, map_smul]

private theorem recover (hs : Projected ρ S) (le : H ≤ S)
    {d : ℕ} (hd : 0 < d) (hk : ∀ x ∈ S, (d : ℤ) • x ∈ H) (x : L n) :
    x ∈ H ↔ x ∈ S ∧ residue d x ∈ H.map (residue d) := by
  refine ⟨fun hx => ⟨le hx, x, hx, rfl⟩, ?_⟩
  rintro ⟨hx, y, hy, eq⟩
  obtain ⟨z, hz⟩ := divisible (x := x - y) (d := d) (by rw [map_sub, eq, sub_self])
  have hzS := S.sub_mem hx (le hy)
  rw [hz] at hzS
  have hsub := hk z (saturated hs hd hzS)
  rw [← hz] at hsub
  simpa using H.add_mem hsub hy

omit [Finite G] in
private theorem uniqueCode {d : ℕ} {C : Submodule ℤ (Fin n → ZMod d)}
    (hc : Code ρ S d C) (he : ∀ x, x ∈ H ↔ x ∈ S ∧ residue d x ∈ C) :
    C = H.map (residue d) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := hc.1 hv
    exact ⟨x, (he x).mpr ⟨hx, hv⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ((he x).mp hx).2

end IntegralClassification

open IntegralClassification

theorem OMA.solution : type_of% @OMA.S_mo_472679_c2.main := by
  classical
  intro G _ _ n ρ H
  constructor
  · intro h
    obtain ⟨S, hs, le, bound⟩ := average h
    let A : Set ℕ := {k | 0 < k ∧ ∀ x ∈ S, (k : ℤ) • x ∈ H}
    have ne : ∃ k, k ∈ A := bound
    let d := Nat.find ne
    have least : IsLeast A d := ⟨Nat.find_spec ne, fun _ hk => Nat.find_min' ne hk⟩
    have recov := recover hs le least.1.1 least.1.2
    refine ⟨S, ⟨hs, d, least, H.map (residue d), ⟨⟨Submodule.map_mono le, ?_⟩,
      recov⟩, ?_⟩, ?_⟩
    · intro g x hx hc
      exact ((recov _).mp (h g x ((recov x).mpr ⟨hx, hc⟩))).2
    · intro C hc
      exact uniqueCode hc.1 hc.2
    · rintro T ⟨ht, k, hk, C, ⟨_, e⟩, _⟩
      apply le_antisymm
      · intro x hx
        exact saturated hs hk.1.1 (le (hk.1.2 x hx))
      · intro x hx
        exact saturated ht least.1.1 ((e _).mp (least.1.2 x hx)).1
  · rintro ⟨S, ⟨hs, d, _, C, ⟨hc, he⟩, _⟩, _⟩ g x hx
    obtain ⟨xs, xc⟩ := (he x).mp hx
    exact (he _).mpr ⟨stable hs g xs, hc.2 g x xs xc⟩
