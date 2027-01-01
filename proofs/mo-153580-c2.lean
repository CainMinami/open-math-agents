import OMAStatements.S_mo_153580_c2

namespace OMA.S_mo_153580_c2

variable {g : ℕ} {q r J : Lin g} {H : Subgroup (Lin g)} {Y : Set (Lin g)}

private theorem sim_mul (hq : positiveSim q) (hr : positiveSim r) :
    positiveSim (q * r) := by
  obtain ⟨a, ha, eq⟩ := hq
  obtain ⟨b, hb, er⟩ := hr
  refine ⟨a * b, mul_pos ha hb, ?_⟩
  rw [Units.val_mul, Matrix.transpose_mul]
  calc
    _ = r.val.transpose * (q.val.transpose * omega g * q.val) * r.val := by
      simp only [mul_assoc]
    _ = _ := by rw [eq, Matrix.mul_smul, Matrix.smul_mul, er, mul_smul]

private theorem rational_mul {m n : Mat g} (hm : rationalEntries m) (hn : rationalEntries n) :
    rationalEntries (m * n) := by
  intro i j
  choose a ha using hm i
  choose b hb using fun k => hn k j
  refine ⟨∑ k, a k * b k, ?_⟩
  simp only [Matrix.mul_apply, ha, hb, Rat.cast_sum, Rat.cast_mul]

private theorem branch_sim (hq : rationalSim q) (hr : r ∈ gamma g) :
    rationalSim (q * r) := by
  obtain ⟨eq, h, k⟩ := hr
  have rat : ∀ m : Mat g, (∀ i j, ∃ a : ℤ, m i j = (a : ℝ)) → rationalEntries m := by
    intro m hm i j
    obtain ⟨a, ha⟩ := hm i j
    exact ⟨a, by simpa using ha⟩
  refine ⟨sim_mul hq.1 ⟨1, one_pos, by rwa [one_smul]⟩,
    rational_mul hq.2.1 (rat _ h), ?_⟩
  rw [mul_inv_rev]
  exact rational_mul (rat _ k) hq.2.2

private theorem sim_siegel (hq : positiveSim q) (hJ : J ∈ siegel g) :
    MulAut.conj q J ∈ siegel g := by
  obtain ⟨u, hu, hj⟩ := hJ
  refine ⟨q * u, sim_mul hq hu, ?_⟩
  simp only [MulAut.conj_apply, mul_inv_rev, Units.val_mul, hj, mul_assoc]

private theorem poly_sum (s : Finset (Idx g)) (f : Idx g → Lin g → ℝ)
    (hf : ∀ i, QPoly (f i)) : QPoly (fun u => ∑ i ∈ s, f i u) := by
  induction s using Finset.induction_on with
  | empty => simpa using (QPoly.const (g := g) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact QPoly.add (hf i) ih

private theorem poly_conj (ha : rationalEntries q.val) (hb : rationalEntries (q⁻¹).val)
    {f : Lin g → ℝ} (hf : QPoly f) : QPoly (fun u => f (MulAut.conj q u)) := by
  induction hf with
  | const a => exact QPoly.const a
  | add _ _ ih ik => exact QPoly.add ih ik
  | mul _ _ ih ik => exact QPoly.mul ih ik
  | coord i j =>
    simp only [MulAut.conj_apply, Units.val_mul, Matrix.mul_apply]
    apply poly_sum
    intro k
    apply QPoly.mul
    · apply poly_sum
      intro l
      obtain ⟨a, h⟩ := ha i l
      rw [h]
      exact QPoly.mul (QPoly.const a) (QPoly.coord l k)
    · obtain ⟨b, h⟩ := hb k j
      rw [h]
      exact QPoly.const b

private theorem overQ_preimage (ha : rationalEntries q.val) (hb : rationalEntries (q⁻¹).val)
    (hH : overQ H) : overQ (H.comap (MulAut.conj q).toMonoidHom) := by
  intro x hx
  change MulAut.conj q x ∈ H
  apply hH
  intro f hf hzero
  exact hx _ (poly_conj ha hb hf) (fun h hh => hzero _ hh)

private theorem mt_overQ (Y : Set (Lin g)) : overQ (MT Y) := by
  intro x hx
  apply Subgroup.mem_sInf.mpr
  intro L hL
  apply hL.1
  intro f hf hzero
  have hle : MT Y ≤ L := sInf_le hL
  exact hx f hf (fun h hh => hzero h (hle hh))

private theorem hodge_le (hJ : J ∈ Y) : hodge J ⊆ MT Y := by
  intro x hx
  exact Subgroup.mem_sInf.mpr fun _ hL => hL.2 J hJ hx

private theorem hodge_conj (q : Lin g) {x : Lin g} (hx : x ∈ hodge J) :
    MulAut.conj q x ∈ hodge (MulAut.conj q J) := by
  obtain ⟨a,b,he⟩ := hx
  refine ⟨a,b,?_⟩
  simp only [MulAut.conj_apply, Units.val_mul, he, mul_add, add_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_one, Units.mul_inv]

private theorem mt_preimage (ha : rationalEntries q.val) (hb : rationalEntries (q⁻¹).val)
    {Z : Set (Lin g)} (h : Set.MapsTo (MulAut.conj q) Y Z) :
    MT Y ≤ (MT Z).comap (MulAut.conj q).toMonoidHom := by
  apply sInf_le
  exact ⟨overQ_preimage ha hb (mt_overQ Z),
    fun J hJ _ hx => hodge_le (h hJ) (hodge_conj q hx)⟩

private theorem mt_translate (hq : rationalSim q) (Y : Set (Lin g)) :
    MT (translate q Y) = conjugate q (MT Y) := by
  apply le_antisymm
  · unfold conjugate
    refine le_trans ?_ (Subgroup.map_equiv_eq_comap_symm (MulAut.conj q) (MT Y)).symm.le
    have hinv : rationalEntries ((q⁻¹)⁻¹).val := by simpa using hq.2.1
    have back : Set.MapsTo (MulAut.conj q⁻¹) (translate q Y) Y := by
      rintro _ ⟨y, hy, rfl⟩
      simpa only [MulAut.conj_apply, inv_inv, inv_mul_cancel_left, mul_assoc, inv_mul_cancel,
        mul_one] using hy
    have h := mt_preimage hq.2.2 hinv back
    intro x hx
    change (MulAut.conj q).symm x ∈ MT Y
    have he : MulAut.conj q⁻¹ x ∈ MT Y := h hx
    simpa only [MulAut.conj_apply, MulAut.conj_symm_apply, inv_inv] using he
  · exact Subgroup.map_le_iff_le_comap.mpr (mt_preimage hq.2.1 hq.2.2
      (fun _ hy => Set.mem_image_of_mem _ hy))

private theorem base_mem (H : Subgroup (Lin g)) (J : Lin g) :
    J ∈ (fun h => MulAut.conj h J) '' (H : Set (Lin g)) :=
  ⟨1, H.one_mem, by simp⟩

private theorem undo_conj (q x : Lin g) :
    MulAut.conj q⁻¹ (MulAut.conj q x) = x := by
  simp [MulAut.conj_apply, mul_assoc]

/-- 泛点在子域中，而整个实轨道的 Hodge 环面都包含在同一个群中。 -/
private theorem special_mt (hs : special H Y) : overQ H ∧ MT Y = H := by
  obtain ⟨_, J, rfl, rfl⟩ := hs
  refine ⟨mt_overQ _, le_antisymm ?_ ?_⟩
  · apply sInf_le
    refine ⟨mt_overQ _, ?_⟩
    intro K hK x hx
    obtain ⟨h, hh, rfl⟩ := connectedComponentIn_subset _ _ hK
    have he := hodge_conj h⁻¹ hx
    rw [undo_conj] at he
    have hm : MulAut.conj h⁻¹ x ∈ MT {J} := hodge_le (Set.mem_singleton J) he
    have hmem := (MT {J}).mul_mem ((MT {J}).mul_mem hh hm) ((MT {J}).inv_mem hh)
    simpa [MulAut.conj_apply, mul_assoc] using hmem
  · apply sInf_le
    refine ⟨mt_overQ _, ?_⟩
    rintro K (rfl : K = J)
    exact hodge_le (mem_connectedComponentIn (base_mem _ _))

private theorem orbit_image (q J : Lin g) (H : Subgroup (Lin g)) :
    MulAut.conj q '' ((fun h => MulAut.conj h J) '' (H : Set (Lin g))) =
      (fun h => MulAut.conj h (MulAut.conj q J)) '' (conjugate q H : Set (Lin g)) := by
  change _ = (fun h => MulAut.conj h (MulAut.conj q J)) ''
    (MulAut.conj q '' (H : Set (Lin g)))
  rw [Set.image_image, Set.image_image]
  apply Set.image_congr
  intro h _
  simp only [MulAut.conj_apply]
  group

private theorem special_translate (hq : rationalSim q) (hs : special H Y) :
    special (conjugate q H) (translate q Y) := by
  obtain ⟨hs, J, hJ, hY⟩ := hs
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact sim_siegel hq.1 (hs hx)
  refine ⟨MulAut.conj q J, ?_, ?_⟩
  · rw [hJ, ← mt_translate hq]
    simp [translate]
  · let e : Lin g ≃ₜ Lin g :=
      { toEquiv := (MulAut.conj q).toEquiv
        continuous_toFun := by
          change Continuous (fun x : Lin g => q * x * q⁻¹)
          exact (continuous_const.mul continuous_id).mul continuous_const
        continuous_invFun := by
          change Continuous (fun x : Lin g => q⁻¹ * x * q)
          exact (continuous_const.mul continuous_id).mul continuous_const }
    rw [hY, ← orbit_image]
    exact e.image_connectedComponentIn (base_mem H J)

private theorem hecke_union (q : Lin g) (Y : Set (Lin g)) :
    hecke q (saturate Y) = ⋃ δ ∈ gamma g, saturate (translate (q * δ) Y) := by
  ext x
  simp only [hecke, saturate, translate, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨a, ha, _, ⟨_, ⟨δ, hδ, y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨δ, hδ, a, ha, _, ⟨y, hy, rfl⟩, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]
  · rintro ⟨δ, hδ, a, ha, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨a, ha, _, ⟨_, ⟨δ, hδ, y, hy, rfl⟩, rfl⟩, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

end OMA.S_mo_153580_c2

open OMA.S_mo_153580_c2

theorem OMA.solution : type_of% @OMA.S_mo_153580_c2.main := by
  intro g _ q H Y hq hs
  obtain ⟨hH, hY⟩ := special_mt hs
  refine ⟨hH, hY, hecke_union q Y, ?_⟩
  intro δ hδ
  have hr := branch_sim hq hδ
  refine ⟨special_translate hr hs, (mt_translate hr Y).trans (congrArg _ hY), ?_⟩
  intro J _
  simpa only [OMA.S_mo_153580_c2.translate, Set.image_singleton] using mt_translate hr {J}
