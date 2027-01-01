import OMAStatements.S_mo_312003_c2
import Mathlib

namespace OMA.Aux312003c2

open OMA.S_mo_312003_c2 MeasureTheory Filter Topology

/-- Laurent monomial -/
noncomputable def mono {n : ℕ} (a : Fin n → ℤ) (z : Fin n → ℂ) : ℂ := ∏ i, z i ^ a i

/-- Agrees with a Laurent polynomial where no coordinate vanishes. -/
def IsLaurent {n : ℕ} (f : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℂ) (a : Fin m → Fin n → ℤ),
    ∀ z, (∀ i, z i ≠ 0) → f z = ∑ k, c k * mono (a k) z

lemma IsLaurent.of_fintype {n : ℕ} {f : (Fin n → ℂ) → ℂ} {ι : Type} [Fintype ι]
    (c : ι → ℂ) (a : ι → Fin n → ℤ)
    (h : ∀ z, (∀ i, z i ≠ 0) → f z = ∑ k, c k * mono (a k) z) : IsLaurent f := by
  refine ⟨Fintype.card ι, c ∘ (Fintype.equivFin ι).symm, a ∘ (Fintype.equivFin ι).symm, ?_⟩
  intro z hz
  rw [h z hz]
  exact ((Fintype.equivFin ι).symm.sum_comp (fun k => c k * mono (a k) z)).symm

lemma mono_mul {n : ℕ} (a b : Fin n → ℤ) (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) :
    mono a z * mono b z = mono (a + b) z := by
  simp only [mono, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (hz i)]

lemma mono_mul_arg {n : ℕ} (a : Fin n → ℤ) (u z : Fin n → ℂ) :
    mono a (fun i => u i * z i) = mono a u * mono a z := by
  simp only [mono, ← Finset.prod_mul_distrib, mul_zpow]

lemma IsLaurent.add {n : ℕ} {f g : (Fin n → ℂ) → ℂ} (hf : IsLaurent f) (hg : IsLaurent g) :
    IsLaurent (fun z => f z + g z) := by
  obtain ⟨m, c, a, h⟩ := hf
  obtain ⟨m', c', a', h'⟩ := hg
  refine IsLaurent.of_fintype (ι := Fin m ⊕ Fin m') (Sum.elim c c') (Sum.elim a a') ?_
  intro z hz
  simp [h z hz, h' z hz]

lemma IsLaurent.mul {n : ℕ} {f g : (Fin n → ℂ) → ℂ} (hf : IsLaurent f) (hg : IsLaurent g) :
    IsLaurent (fun z => f z * g z) := by
  obtain ⟨m, c, a, h⟩ := hf
  obtain ⟨m', c', a', h'⟩ := hg
  refine IsLaurent.of_fintype (ι := Fin m × Fin m') (fun k => c k.1 * c' k.2)
    (fun k => a k.1 + a' k.2) ?_
  intro z hz
  simp only [h z hz, h' z hz, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← mono_mul _ _ z hz]; ring

lemma IsLaurent.const {n : ℕ} (c : ℂ) : IsLaurent (fun _ : Fin n → ℂ => c) :=
  IsLaurent.of_fintype (ι := Unit) (fun _ => c) (fun _ => 0) (by simp [mono])

lemma IsLaurent.div {n : ℕ} (i j : Fin n) : IsLaurent (fun z : Fin n → ℂ => z i / z j) := by
  refine IsLaurent.of_fintype (ι := Unit) (fun _ => 1)
    (fun _ => Pi.single i 1 + Pi.single j (-1)) ?_
  intro z hz
  have h1 : ∀ (l : Fin n) (e : ℤ), mono (Pi.single l e) z = z l ^ e := by
    intro l e
    rw [mono, Finset.prod_eq_single l]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp
  simp [← mono_mul _ _ z hz, h1, div_eq_mul_inv]

lemma IsLaurent.prod {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → (Fin n → ℂ) → ℂ)
    (h : ∀ e ∈ s, IsLaurent (f e)) : IsLaurent (fun z => ∏ e ∈ s, f e z) := by
  induction s using Finset.induction_on with
  | empty => simpa using IsLaurent.const 1
  | insert e s he ih =>
    simp only [Finset.prod_insert he]
    exact (h e (by simp)).mul (ih fun e' h' => h e' (by simp [h']))

lemma quotient_laurent {n : ℕ} (e : Sym2 (Fin n)) :
    IsLaurent (fun z : Fin n → ℂ => quotientFactor z e) := by
  induction e using Sym2.ind with
  | _ i j =>
    have := ((IsLaurent.div i j).add (IsLaurent.div j i)).add (IsLaurent.const (-2 : ℂ))
    simpa [quotientFactor, sub_eq_add_neg] using this

/-- the torus -/
abbrev Torus (n : ℕ) := Fin n → AddCircle (1 : ℝ)

/-- the point of `ℂⁿ` given by a point of the torus -/
noncomputable def pt {n : ℕ} (t : Torus n) : Fin n → ℂ := fun i => (AddCircle.toCircle (t i) : ℂ)

lemma pt_ne {n : ℕ} (t : Torus n) (i : Fin n) : pt t i ≠ 0 := Circle.coe_ne_zero _

lemma pt_norm {n : ℕ} (t : Torus n) (i : Fin n) : ‖pt t i‖ = 1 := Circle.norm_coe _

lemma pt_cont {n : ℕ} : Continuous (pt : Torus n → Fin n → ℂ) := by
  refine continuous_pi fun i => ?_
  exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply i))

lemma pt_add {n : ℕ} (s t : Torus n) : pt (s + t) = fun i => pt s i * pt t i := by
  funext i; simp [pt, AddCircle.toCircle_add]

/-- A nonzero exponent is detected by some torus point. -/
lemma exists_torus {n : ℕ} (a : Fin n → ℤ) (ha : a ≠ 0) : ∃ t : Torus n, mono a (pt t) ≠ 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have hi : a i ≠ 0 := hi
  refine ⟨Pi.single i (((1 / (2 * a i) : ℝ)) : AddCircle (1 : ℝ)), ?_⟩
  rw [mono, Finset.prod_eq_single i]
  · simp only [pt, Pi.single_eq_same]
    rw [← Circle.coe_zpow, ← AddCircle.toCircle_zsmul, ← AddCircle.coe_zsmul,
      AddCircle.toCircle_apply_mk]
    have hr : (a i : ℝ) ≠ 0 := by exact_mod_cast hi
    have : 2 * Real.pi / 1 * (a i • (1 / (2 * (a i : ℝ)))) = Real.pi := by
      rw [zsmul_eq_mul]; field_simp
    rw [this]
    simp only [Circle.coe_exp, Complex.exp_pi_mul_I]
    norm_num
  · intro b _ hb; simp [pt, Pi.single_eq_of_ne hb]
  · simp

lemma mono_cont {n : ℕ} (a : Fin n → ℤ) : ContinuousOn (mono a) {z | ∀ i, z i ≠ 0} := by
  unfold mono
  refine continuousOn_finsetProd _ fun i _ => ?_
  exact ContinuousOn.zpow₀ (continuous_apply i).continuousOn _ fun z hz => Or.inl (hz i)

lemma mono_pt_cont {n : ℕ} (a : Fin n → ℤ) : Continuous fun t : Torus n => mono a (pt t) :=
  (mono_cont a).comp_continuous pt_cont fun t i => pt_ne t i

lemma torus_mono {n : ℕ} (a : Fin n → ℤ) :
    ∫ t : Torus n, mono a (pt t) = if a = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [mono, Measure.real, volume_pi, Measure.pi_univ, AddCircle.measure_univ]
  · obtain ⟨s, hs⟩ := exists_torus a h
    have h1 := integral_add_left_eq_self (μ := (volume : Measure (Torus n)))
      (fun t => mono a (pt t)) s
    simp only [pt_add, mono_mul_arg, integral_const_mul] at h1
    have : (mono a (pt s) - 1) * ∫ t : Torus n, mono a (pt t) = 0 := by
      rw [sub_mul, h1]; ring
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hs)

/-- rotation of the coordinates -/
noncomputable def rot {n : ℕ} (t : Torus n) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i => pt t i * z i

lemma rot_mp {n : ℕ} (t : Torus n) : MeasurePreserving (rot t) volume volume := by
  refine volume_preserving_pi (f := fun i (w : ℂ) => pt t i * w) fun i => ?_
  exact (rotation (AddCircle.toCircle (t i))).measurePreserving

lemma rot_emb {n : ℕ} (t : Torus n) : MeasurableEmbedding (rot t) := by
  have h : (rot t) = (Homeomorph.piCongrRight fun i =>
      (rotation (AddCircle.toCircle (t i))).toHomeomorph) := by
    funext z i; rfl
  rw [h]; exact Homeomorph.measurableEmbedding _

lemma rot_norm {n : ℕ} (t : Torus n) (z : Fin n → ℂ) (i : Fin n) : ‖rot t z i‖ = ‖z i‖ := by
  simp [rot, pt_norm]

lemma rot_trunc {n : ℕ} (t : Torus n) (ε : ℝ) : rot t ⁻¹' truncated n ε = truncated n ε := by
  ext z; simp [truncated, annulus, rot_norm]

lemma annulus_open (n : ℕ) : IsOpen (annulus n) := by
  have h : Continuous fun z : Fin n → ℂ => √(∑ i, ‖z i‖ ^ 2) := by fun_prop
  exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

lemma truncated_open (n : ℕ) (ε : ℝ) : IsOpen (truncated n ε) := by
  have : truncated n ε = annulus n ∩ ⋂ i, {z | ε < ‖z i‖} := by
    ext z; simp [truncated]
  rw [this]
  exact (annulus_open n).inter (isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (by fun_prop))

lemma annulus_le {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ annulus n) (i : Fin n) : ‖z i‖ ≤ 2 := by
  have h1 : ‖z i‖ ≤ √(∑ i, ‖z i‖ ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ i)
  exact h1.trans hz.2.le

/-- a compact set containing the truncated annulus -/
def box (n : ℕ) (ε : ℝ) : Set (Fin n → ℂ) :=
  Set.pi Set.univ fun _ => {w : ℂ | ε ≤ ‖w‖ ∧ ‖w‖ ≤ 2}

lemma box_compact (n : ℕ) (ε : ℝ) : IsCompact (box n ε) := by
  refine isCompact_univ_pi fun _ => ?_
  have : {w : ℂ | ε ≤ ‖w‖ ∧ ‖w‖ ≤ 2} = {w : ℂ | ε ≤ ‖w‖} ∩ Metric.closedBall 0 2 := by
    ext w; simp
  rw [this]
  exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)

lemma trunc_box (n : ℕ) (ε : ℝ) : truncated n ε ⊆ box n ε := fun _ hz i _ =>
  ⟨(hz.2 i).le, annulus_le hz.1 i⟩

lemma integrable_trunc {n : ℕ} {ε : ℝ} (hε : 0 < ε) {f : (Fin n → ℂ) → ℂ}
    (hf : ContinuousOn f {z | ∀ i, z i ≠ 0}) : IntegrableOn f (truncated n ε) := by
  refine IntegrableOn.mono_set ?_ (trunc_box n ε)
  refine (hf.mono ?_).integrableOn_compact (box_compact n ε)
  intro z hz i h0
  have := (hz i trivial).1
  rw [h0, norm_zero] at this
  linarith

/-- averaging over rotations -/
lemma averaging {n : ℕ} {ε : ℝ} (hε : 0 < ε) (W : (Fin n → ℂ) → ℂ) (hW : Continuous W)
    (hrot : ∀ t z, W (rot t z) = W z) {f : (Fin n → ℂ) → ℂ} (hf : IsLaurent f) :
    ∫ z in truncated n ε, W z * f z = (∫ z in truncated n ε, W z) * ∫ t : Torus n, f (pt t) := by
  have hmono : ∀ a : Fin n → ℤ, ∫ z in truncated n ε, W z * mono a z =
      (∫ z in truncated n ε, W z) * ∫ t : Torus n, mono a (pt t) := by
    intro a
    rw [torus_mono]
    split_ifs with h
    · subst h; simp [mono]
    · obtain ⟨s, hs⟩ := exists_torus a h
      have h1 := (rot_mp s).setIntegral_preimage_emb (rot_emb s) (fun z => W z * mono a z)
        (truncated n ε)
      have h2 : ∀ z, W (rot s z) * mono a (rot s z) = mono a (pt s) * (W z * mono a z) := by
        intro z
        rw [hrot, show mono a (rot s z) = _ from mono_mul_arg a (pt s) z]; ring
      simp only [rot_trunc, h2, integral_const_mul] at h1
      have : (mono a (pt s) - 1) * ∫ z in truncated n ε, W z * mono a z = 0 := by
        rw [sub_mul, h1]; ring
      rw [(mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hs), mul_zero]
  obtain ⟨m, c, a, h⟩ := hf
  have e1 : ∫ z in truncated n ε, W z * f z =
      ∫ z in truncated n ε, ∑ k, c k * (W z * mono (a k) z) := by
    refine setIntegral_congr_fun (truncated_open n ε).measurableSet fun z hz => ?_
    have hz' : ∀ i, z i ≠ 0 := fun i => norm_pos_iff.mp (hε.trans (hz.2 i))
    simp only [h z hz', Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∫ t : Torus n, f (pt t) = ∫ t : Torus n, ∑ k, c k * mono (a k) (pt t) :=
    integral_congr_ae (.of_forall fun t => h _ (pt_ne t))
  rw [e1, e2, integral_finsetSum, integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_const_mul, hmono]; ring
  · intro k _
    exact ((mono_pt_cont (a k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  · intro k _
    exact (integrable_trunc hε (hW.continuousOn.mul (mono_cont (a k)))).const_mul _

/-- one end of a pair -/
noncomputable def fstEnd {n : ℕ} (e : Sym2 (Fin n)) : Fin n := (Quot.out e).1

/-- the other end of a pair -/
noncomputable def sndEnd {n : ℕ} (e : Sym2 (Fin n)) : Fin n := (Quot.out e).2

lemma ends {n : ℕ} (e : Sym2 (Fin n)) : s(fstEnd e, sndEnd e) = e := Quot.out_eq e

lemma fst_mem {n : ℕ} (e : Sym2 (Fin n)) : fstEnd e ∈ e := by
  have h := Sym2.mem_mk_left (fstEnd e) (sndEnd e)
  rwa [ends] at h

lemma snd_mem {n : ℕ} (e : Sym2 (Fin n)) : sndEnd e ∈ e := by
  have h := Sym2.mem_mk_right (fstEnd e) (sndEnd e)
  rwa [ends] at h

lemma ends_ne {n : ℕ} {e : Sym2 (Fin n)} (h : ¬ e.IsDiag) : fstEnd e ≠ sndEnd e := by
  rw [← ends e] at h; simpa using h

lemma dist_eq {n : ℕ} (z : Fin n → ℂ) (e : Sym2 (Fin n)) :
    distanceFactor z e = ((‖z (fstEnd e) - z (sndEnd e)‖ ^ 2 : ℝ) : ℂ) := by
  conv_lhs => rw [← ends e]
  rfl

lemma quot_eq {n : ℕ} (z : Fin n → ℂ) (e : Sym2 (Fin n)) :
    quotientFactor z e = z (fstEnd e) / z (sndEnd e) + z (sndEnd e) / z (fstEnd e) - 2 := by
  conv_lhs => rw [← ends e]
  rfl

/-- product of the squared moduli of selected coordinates -/
noncomputable def weight {n : ℕ} (F : Finset (Sym2 (Fin n))) (r : Sym2 (Fin n) → Fin n)
    (z : Fin n → ℂ) : ℝ := ∏ e ∈ F, ‖z (r e)‖ ^ 2

lemma weight_cont {n : ℕ} (F : Finset (Sym2 (Fin n))) (r : Sym2 (Fin n) → Fin n) :
    Continuous (weight F r) := by unfold weight; fun_prop

lemma perm_mp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun z : Fin n → ℂ => fun i => z (σ i)) volume volume ∧
    MeasurableEmbedding (fun z : Fin n → ℂ => fun i => z (σ i)) := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℂ) σ.symm
  have e : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℂ) σ.symm : (Fin n → ℂ) → Fin n → ℂ)
      = fun z i => z (σ i) := by
    funext z i
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℂ) σ.symm z (σ i)
    rw [Equiv.symm_apply_apply] at this
    exact this
  rw [← e]
  exact ⟨h, MeasurableEquiv.measurableEmbedding _⟩

lemma perm_trunc {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : ℝ) :
    (fun z : Fin n → ℂ => fun i => z (σ i)) ⁻¹' truncated n ε = truncated n ε := by
  ext z
  simp only [truncated, annulus, Set.mem_preimage, Set.mem_ofPred_eq,
    Equiv.sum_comp σ (fun i => ‖z i‖ ^ 2)]
  rw [σ.forall_congr_left]
  simp

/-- the integral of the weight does not depend on the selection -/
lemma weight_indep {n : ℕ} (F : Finset (Sym2 (Fin n))) (hF : PairsDisjoint F)
    (r r' : Sym2 (Fin n) → Fin n) (hr : ∀ e, r e ∈ e) (hr' : ∀ e, r' e ∈ e) (ε : ℝ) :
    ∫ z in truncated n ε, weight F r z = ∫ z in truncated n ε, weight F r' z := by
  classical
  have inj : ∀ r : Sym2 (Fin n) → Fin n, (∀ e, r e ∈ e) → Set.InjOn r F := by
    intro r hr e he f hf hef
    by_contra hne
    exact hF e he f hf hne (r e) (hr e) (hef ▸ hr f)
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), ∀ e ∈ F, σ (r e) = r' e := by
    let g : F → Fin n := fun e => r e
    let g' : F → Fin n := fun e => r' e
    have hg : Function.Injective g := fun a b h => Subtype.ext (inj r hr a.2 b.2 h)
    have hg' : Function.Injective g' := fun a b h => Subtype.ext (inj r' hr' a.2 b.2 h)
    let E := (Equiv.ofInjective g hg).symm.trans (Equiv.ofInjective g' hg')
    refine ⟨E.extendSubtype, fun e he => ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem E (r e) ⟨⟨e, he⟩, rfl⟩]
    have : (Equiv.ofInjective g hg).symm ⟨r e, ⟨⟨e, he⟩, rfl⟩⟩ = ⟨e, he⟩ :=
      Equiv.ofInjective_symm_apply hg ⟨e, he⟩
    simp [E, this, g']
  have h := (perm_mp σ).1.setIntegral_preimage_emb (perm_mp σ).2 (weight F r) (truncated n ε)
  rw [perm_trunc] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun z => ?_)
  exact Finset.prod_congr rfl fun e he => by simp only [hσ e he]

lemma split_dist {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) (e : Sym2 (Fin n)) :
    distanceFactor z e =
      ((‖z (sndEnd e)‖ ^ 2 : ℝ) : ℂ) * (1 - z (fstEnd e) / z (sndEnd e)) +
      ((‖z (fstEnd e)‖ ^ 2 : ℝ) : ℂ) * (1 - z (sndEnd e) / z (fstEnd e)) := by
  have h1 := hz (fstEnd e)
  have h2 := hz (sndEnd e)
  rw [dist_eq]
  push_cast
  simp only [← Complex.mul_conj', map_sub]
  field_simp
  ring

/-- the selection attached to a subset -/
noncomputable def sel {n : ℕ} (t : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) : Fin n :=
  if e ∈ t then sndEnd e else fstEnd e

lemma sel_mem {n : ℕ} (t : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) : sel t e ∈ e := by
  unfold sel; split_ifs
  exacts [snd_mem e, fst_mem e]

/-- the Laurent polynomial attached to a selection -/
noncomputable def lau {n : ℕ} (E F t : Finset (Sym2 (Fin n))) (z : Fin n → ℂ) : ℂ :=
  (∏ e ∈ E, quotientFactor z e) * ((∏ e ∈ t, (1 - z (fstEnd e) / z (sndEnd e))) *
    ∏ e ∈ F \ t, (1 - z (sndEnd e) / z (fstEnd e)))

lemma lau_laurent {n : ℕ} (E F t : Finset (Sym2 (Fin n))) : IsLaurent (lau E F t) := by
  classical
  have h : ∀ i j : Fin n, IsLaurent (fun z : Fin n → ℂ => 1 - z i / z j) := by
    intro i j
    have := (IsLaurent.const (1 : ℂ)).add ((IsLaurent.const (-1 : ℂ)).mul (IsLaurent.div i j))
    simpa [sub_eq_add_neg] using this
  unfold lau
  exact (IsLaurent.prod E _ fun e _ => quotient_laurent e).mul
    ((IsLaurent.prod t _ fun e _ => h _ _).mul (IsLaurent.prod _ _ fun e _ => h _ _))

lemma expand {n : ℕ} (E F : Finset (Sym2 (Fin n))) (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) :
    integrand E F z = ∑ t ∈ F.powerset, (weight F (sel t) z : ℂ) * lau E F t z := by
  classical
  unfold integrand
  rw [Finset.prod_congr rfl fun e _ => split_dist z hz e, Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht := Finset.mem_powerset.mp ht
  have hw : (weight F (sel t) z : ℂ) = (∏ e ∈ t, ((‖z (sndEnd e)‖ ^ 2 : ℝ) : ℂ)) *
      ∏ e ∈ F \ t, ((‖z (fstEnd e)‖ ^ 2 : ℝ) : ℂ) := by
    unfold weight
    rw [Complex.ofReal_prod, ← Finset.prod_sdiff ht, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun e he => by simp [sel, he]
    · exact Finset.prod_congr rfl fun e he => by simp [sel, (Finset.mem_sdiff.mp he).2]
  rw [hw, lau]
  simp only [Finset.prod_mul_distrib]
  ring

lemma quot_cont {n : ℕ} (e : Sym2 (Fin n)) :
    ContinuousOn (fun z : Fin n → ℂ => quotientFactor z e) {z | ∀ i, z i ≠ 0} := by
  simp only [quot_eq]
  have h : ∀ i j : Fin n, ContinuousOn (fun z : Fin n → ℂ => z i / z j) {z | ∀ i, z i ≠ 0} :=
    fun i j => (continuous_apply i).continuousOn.div (continuous_apply j).continuousOn
      fun z hz => hz j
  exact ((h _ _).add (h _ _)).sub continuousOn_const

lemma integrand_cont {n : ℕ} (E F : Finset (Sym2 (Fin n))) :
    ContinuousOn (integrand E F) {z | ∀ i, z i ≠ 0} := by
  unfold integrand
  refine (continuousOn_finsetProd _ fun e _ => quot_cont e).mul
    (continuousOn_finsetProd _ fun e _ => ?_)
  simp only [dist_eq]
  exact Continuous.continuousOn (by fun_prop)

lemma lau_cont {n : ℕ} (E F t : Finset (Sym2 (Fin n))) :
    ContinuousOn (lau E F t) {z | ∀ i, z i ≠ 0} := by
  have h : ∀ i j : Fin n, ContinuousOn (fun z : Fin n → ℂ => 1 - z i / z j)
      {z | ∀ i, z i ≠ 0} :=
    fun i j => continuousOn_const.sub ((continuous_apply i).continuousOn.div
      (continuous_apply j).continuousOn fun z hz => hz j)
  unfold lau
  exact (continuousOn_finsetProd _ fun e _ => quot_cont e).mul
    ((continuousOn_finsetProd _ fun e _ => h _ _).mul (continuousOn_finsetProd _ fun e _ => h _ _))

/-- integral of the integrand over the torus -/
noncomputable def torusInt {n : ℕ} (E F : Finset (Sym2 (Fin n))) : ℂ :=
  ∫ t : Torus n, integrand E F (pt t)

/-- The core identity. -/
lemma core {n : ℕ} (E F : Finset (Sym2 (Fin n))) (hF : PairsDisjoint F) {ε : ℝ} (hε : 0 < ε) :
    ∫ z in truncated n ε, integrand E F z =
      ((∫ z in truncated n ε, weight F fstEnd z : ℝ) : ℂ) * torusInt E F := by
  have hnz : ∀ z ∈ truncated n ε, ∀ i, z i ≠ 0 := fun z hz i =>
    norm_pos_iff.mp (hε.trans (hz.2 i))
  have hWc : ∀ t, Continuous fun z => (weight F (sel t) z : ℂ) := fun t =>
    Complex.continuous_ofReal.comp (weight_cont F _)
  rw [setIntegral_congr_fun (truncated_open n ε).measurableSet
    fun z hz => expand E F z (hnz z hz), integral_finsetSum]
  · have h1 : ∀ t ∈ F.powerset, ∫ z in truncated n ε, (weight F (sel t) z : ℂ) * lau E F t z =
        ((∫ z in truncated n ε, weight F fstEnd z : ℝ) : ℂ) * ∫ s : Torus n, lau E F t (pt s) := by
      intro t _
      rw [averaging hε _ (hWc t) (fun s z => by simp [weight, rot_norm]) (lau_laurent E F t),
        integral_complex_ofReal, weight_indep F hF (sel t) fstEnd (sel_mem t) fst_mem]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, torusInt, ← integral_finsetSum]
    · congr 1
      refine integral_congr_ae (.of_forall fun s => ?_)
      simp only
      rw [expand E F _ (pt_ne s)]
      exact Finset.sum_congr rfl fun t _ => by simp [weight, pt_norm]
    · intro t _
      exact ((lau_cont E F t).comp_continuous pt_cont fun s i => pt_ne s i).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · intro t _
    exact integrable_trunc hε ((hWc t).continuousOn.mul (lau_cont E F t))

/-- the absolute value of the integrand on the torus -/
noncomputable def tor {n : ℕ} (E F : Finset (Sym2 (Fin n))) (t : Torus n) : ℝ :=
  (∏ e ∈ E, ‖pt t (fstEnd e) - pt t (sndEnd e)‖ ^ 2) *
    ∏ e ∈ F, ‖pt t (fstEnd e) - pt t (sndEnd e)‖ ^ 2

lemma torus_value {n : ℕ} (E F : Finset (Sym2 (Fin n))) (t : Torus n) :
    integrand E F (pt t) = (((-1) ^ E.card * tor E F t : ℝ) : ℂ) := by
  have h : ∀ e : Sym2 (Fin n), quotientFactor (pt t) e =
      -1 * ((‖pt t (fstEnd e) - pt t (sndEnd e)‖ ^ 2 : ℝ) : ℂ) := by
    intro e
    rw [← dist_eq, split_dist _ (pt_ne t), quot_eq]
    simp only [pt_norm]; push_cast; ring
  unfold integrand tor
  rw [Finset.prod_congr rfl fun e _ => h e, Finset.prod_congr rfl fun e _ => dist_eq _ e,
    Finset.prod_mul_distrib, Finset.prod_const]
  push_cast; ring

lemma tor_pos {n : ℕ} (E F : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hF : ∀ e ∈ F, ¬ e.IsDiag) : 0 < ∫ t : Torus n, tor E F t := by
  have hc : Continuous (tor E F) := by
    have h : ∀ i, Continuous fun t : Torus n => pt t i := fun i =>
      (continuous_apply i).comp pt_cont
    unfold tor
    refine (continuous_finsetProd _ fun e _ => ?_).mul (continuous_finsetProd _ fun e _ => ?_) <;>
    exact (((h _).sub (h _)).norm).pow 2
  let t₀ : Torus n := fun i => (((i : ℝ) / n : ℝ) : AddCircle (1 : ℝ))
  have hinj : Function.Injective (pt t₀) := by
    intro i j hij
    have h1 : t₀ i = t₀ j := AddCircle.injective_toCircle one_ne_zero (Subtype.ext hij)
    have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
    have hI : ∀ k : Fin n, ((k : ℝ) / n) ∈ Set.Ico (0 : ℝ) (0 + 1) := fun k =>
      ⟨by positivity, by rw [zero_add, div_lt_one hn]; exact_mod_cast k.2⟩
    have h2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hp := ⟨one_pos⟩) (hI i) (hI j)).mp h1
    have h3 : (i : ℝ) = j := by field_simp at h2; exact h2
    exact Fin.ext (by exact_mod_cast h3)
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun t => by simp only [Pi.zero_apply]; unfold tor; positivity) (x := t₀) ?_
  unfold tor
  have h : ∀ e : Sym2 (Fin n), ¬ e.IsDiag → ‖pt t₀ (fstEnd e) - pt t₀ (sndEnd e)‖ ^ 2 ≠ 0 := by
    intro e he
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hinj.ne (ends_ne he))))
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun e he => h e (hE e he))
    (Finset.prod_ne_zero_iff.mpr fun e he => h e (hF e he))

lemma torusInt_eq {n : ℕ} (E F : Finset (Sym2 (Fin n))) :
    torusInt E F = (((-1) ^ E.card * ∫ t : Torus n, tor E F t : ℝ) : ℂ) := by
  unfold torusInt
  simp only [torus_value]
  rw [integral_complex_ofReal, integral_const_mul]

lemma ae_ne {n : ℕ} : ∀ᵐ z : Fin n → ℂ, ∀ i, z i ≠ 0 :=
  ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℂ)) i 0

/-- For an integrable function the truncated integrals converge to the integral. -/
lemma tendsto_trunc {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : (Fin n → ℂ) → G) (hf : IntegrableOn f (annulus n)) :
    Tendsto (fun ε : ℝ => ∫ z in truncated n ε, f z) (𝓝[>] 0) (𝓝 (∫ z in annulus n, f z)) := by
  have hA := (annulus_open n).measurableSet
  have hsub : ∀ ε, truncated n ε ⊆ annulus n := fun ε z hz => hz.1
  have h1 : ∀ ε, ∫ z in truncated n ε, f z =
      ∫ z in annulus n, (truncated n ε).indicator f z := by
    intro ε
    rw [setIntegral_indicator (truncated_open n ε).measurableSet,
      Set.inter_eq_self_of_subset_right (hsub ε)]
  simp only [h1]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖) ?_ ?_ hf.norm ?_
  · exact .of_forall fun ε => (hf.1.indicator (truncated_open n ε).measurableSet)
  · exact .of_forall fun ε => .of_forall fun z => norm_indicator_le_norm_self _ _
  · filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae ae_ne] with z hz hne
    refine tendsto_const_nhds.congr' ?_
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ε < ‖z i‖ := by
      rw [eventually_all]
      exact fun i => nhdsWithin_le_nhds (eventually_lt_nhds (norm_pos_iff.mpr (hne i)))
    filter_upwards [h2] with ε hε
    exact (Set.indicator_of_mem (show z ∈ truncated n ε from ⟨hz, hε⟩) f).symm

lemma weight_integrable {n : ℕ} (F : Finset (Sym2 (Fin n))) (r : Sym2 (Fin n) → Fin n) :
    IntegrableOn (weight F r) (annulus n) := by
  refine IntegrableOn.mono_set ?_ (fun z hz i _ => ⟨norm_nonneg _, annulus_le hz i⟩ :
    annulus n ⊆ box n 0)
  exact (weight_cont F r).continuousOn.integrableOn_compact (box_compact n 0)

/-- a rescaled vector lies on the sphere of radius `3/2` -/
lemma scaled_mem {n : ℕ} (a : Fin n → ℝ) (h : ∃ i, a i ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ (fun i => ((c * a i : ℝ) : ℂ)) ∈ annulus n := by
  obtain ⟨i, hi⟩ := h
  have hS : 0 < ∑ i, a i ^ 2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
  have hs : 0 < √(∑ i, a i ^ 2) := Real.sqrt_pos.mpr hS
  refine ⟨3 / 2 / √(∑ i, a i ^ 2), by positivity, ?_⟩
  have : √(∑ i, ‖((3 / 2 / √(∑ i, a i ^ 2) * a i : ℝ) : ℂ)‖ ^ 2) = 3 / 2 := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
    rw [div_pow, Real.sq_sqrt hS.le, div_mul_cancel₀ _ hS.ne', Real.sqrt_sq (by norm_num)]
  simp only [annulus, Set.mem_ofPred_eq, this]
  norm_num

lemma weight_pos {n : ℕ} (hn : 1 ≤ n) (F : Finset (Sym2 (Fin n))) (r : Sym2 (Fin n) → Fin n) :
    0 < ∫ z in annulus n, weight F r z := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun z => by
    simp only [Pi.zero_apply]; unfold weight; positivity) (weight_integrable F r)]
  obtain ⟨c, hc, hmem⟩ := scaled_mem (n := n) (fun _ => 1) ⟨⟨0, hn⟩, one_ne_zero⟩
  have hne : (truncated n 0).Nonempty := ⟨_, hmem, fun i => by simp [hc.ne']⟩
  refine ((truncated_open n 0).measure_pos volume hne).trans_le (measure_mono ?_)
  intro z hz
  refine ⟨?_, hz.1⟩
  simp only [Function.mem_support, weight]
  exact Finset.prod_ne_zero_iff.mpr fun e _ => pow_ne_zero _ (hz.2 _).ne'

/-! ### When the integrand is integrable -/

lemma quot_norm {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) (e : Sym2 (Fin n)) :
    ‖quotientFactor z e‖ =
      ‖z (fstEnd e) - z (sndEnd e)‖ ^ 2 / (‖z (fstEnd e)‖ * ‖z (sndEnd e)‖) := by
  have h1 := hz (fstEnd e)
  have h2 := hz (sndEnd e)
  rw [quot_eq, ← norm_pow, ← norm_mul, ← norm_div]
  congr 1
  field_simp
  ring

lemma inv_integrable {n : ℕ} : IntegrableOn (fun z : Fin n → ℂ => ∏ i, 2 * ‖z i‖⁻¹) (annulus n) := by
  have h0 : IntegrableOn (fun w : ℂ => 2 * ‖w‖⁻¹) (Metric.ball 0 3) := by
    refine Integrable.const_mul ?_ _
    refine (integrableOn_fun_norm_addHaar (volume : Measure ℂ) (f := fun x : ℝ => x⁻¹)).mpr ?_
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 3) := by simp
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioo
    have := hy.1.ne'
    simp [Complex.finrank_real_complex, this]
  have h2 : IntegrableOn (fun z : Fin n → ℂ => ∏ i, 2 * ‖z i‖⁻¹)
      (Set.univ.pi fun _ => Metric.ball 0 3) := by
    rw [IntegrableOn, volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod (f := fun _ (w : ℂ) => 2 * ‖w‖⁻¹) fun _ => h0
  refine h2.mono_set fun z hz i _ => ?_
  have := annulus_le hz i
  simp only [Metric.mem_ball, dist_zero_right]; linarith

lemma integrand_meas {n : ℕ} (E F : Finset (Sym2 (Fin n))) : Measurable (integrand E F) := by
  unfold integrand
  simp only [quot_eq, dist_eq]
  fun_prop

lemma dist_le {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ annulus n) (i j : Fin n) :
    ‖z i - z j‖ ^ 2 ≤ 16 := by
  have h : ‖z i - z j‖ ≤ 4 := by
    linarith [norm_sub_le (z i) (z j), annulus_le hz i, annulus_le hz j]
  nlinarith [norm_nonneg (z i - z j)]

lemma integrable_of_disjoint {n : ℕ} (E F : Finset (Sym2 (Fin n))) (hd : ∀ e ∈ E, ¬ e.IsDiag)
    (hE : PairsDisjoint E) : IntegrableOn (integrand E F) (annulus n) := by
  classical
  refine Integrable.mono' (inv_integrable.const_mul (16 ^ E.card * 16 ^ F.card))
    (integrand_meas E F).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (annulus_open n).measurableSet, ae_restrict_of_ae ae_ne]
    with z hz hne
  have hg : ∀ i, 1 ≤ 2 * ‖z i‖⁻¹ := by
    intro i
    have h1 : 0 < ‖z i‖ := norm_pos_iff.mpr (hne i)
    rw [← div_eq_mul_inv, le_div_iff₀ h1]; linarith [annulus_le hz i]
  have hE1 : ∏ e ∈ E, ‖quotientFactor z e‖ ≤
      ∏ e ∈ E, 16 * ∏ i ∈ ({fstEnd e, sndEnd e} : Finset (Fin n)), 2 * ‖z i‖⁻¹ := by
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun e he => ?_
    rw [Finset.prod_pair (ends_ne (hd e he)), quot_norm z hne, div_eq_mul_inv, mul_inv]
    have h1 : 0 ≤ ‖z (fstEnd e)‖⁻¹ * ‖z (sndEnd e)‖⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (dist_le hz (fstEnd e) (sndEnd e)) h1]
  have hdisj : (E : Set (Sym2 (Fin n))).PairwiseDisjoint
      fun e => ({fstEnd e, sndEnd e} : Finset (Fin n)) := by
    intro e he f hf hef
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi hi'
    have hm : ∀ e : Sym2 (Fin n), i ∈ ({fstEnd e, sndEnd e} : Finset (Fin n)) → i ∈ e := by
      intro e h
      rcases Finset.mem_insert.mp h with h | h
      · exact h ▸ fst_mem e
      · exact Finset.mem_singleton.mp h ▸ snd_mem e
    exact hE e he f hf hef i (hm e hi) (hm f hi')
  have hE2 : ∏ e ∈ E, ‖quotientFactor z e‖ ≤ 16 ^ E.card * ∏ i, 2 * ‖z i‖⁻¹ := by
    refine hE1.trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_biUnion hdisj]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.prod_sdiff (Finset.subset_univ
      (E.biUnion fun e => ({fstEnd e, sndEnd e} : Finset (Fin n))))]
    refine le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => by positivity) ?_
    exact Finset.one_le_prod fun i _ => hg i
  have hF1 : ∏ e ∈ F, ‖distanceFactor z e‖ ≤ 16 ^ F.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun e he => ?_
    rw [dist_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact dist_le hz _ _
  rw [integrand, norm_mul, norm_prod, norm_prod]
  calc _ ≤ (16 ^ E.card * ∏ i, 2 * ‖z i‖⁻¹) * 16 ^ F.card :=
        mul_le_mul hE2 hF1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => by positivity))
    _ = _ := by ring

lemma not_integrable_inv_sq {δ : ℝ} (hδ : 0 < δ) :
    ¬ IntegrableOn (fun w : ℂ => (‖w‖ ^ 2)⁻¹) (Metric.ball 0 δ) := by
  intro h
  have h1 := (integrableOn_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun x : ℝ => (x ^ 2)⁻¹)).mp h
  have h2 : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo 0 δ) := by
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioo
    have := hy.1.ne'
    simp only [Complex.finrank_real_complex, smul_eq_mul]
    field_simp
    simp
  have h3 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).mpr h2
  rcases intervalIntegrable_inv_iff.mp h3 with h | h
  · exact hδ.ne h
  · exact h Set.left_mem_uIcc

/-- the numerator of the integrand -/
noncomputable def numer {n : ℕ} (E F : Finset (Sym2 (Fin n))) (z : Fin n → ℂ) : ℝ :=
  (∏ e ∈ E, ‖z (fstEnd e) - z (sndEnd e)‖ ^ 2) * ∏ e ∈ F, ‖z (fstEnd e) - z (sndEnd e)‖ ^ 2

lemma disjoint_of_integrable {n : ℕ} (E F : Finset (Sym2 (Fin n)))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hF : ∀ e ∈ F, ¬ e.IsDiag)
    (hint : IntegrableOn (integrand E F) (annulus n)) : PairsDisjoint E := by
  classical
  intro e₁ h₁ e₂ h₂ hne v hv₁ hv₂
  -- a base point with coordinate `v` equal to zero and all coordinates different
  let a : Fin n → ℝ := fun i => if i = v then 0 else (i : ℝ) + 1
  have ha : Function.Injective a := by
    intro i j hij
    simp only [a] at hij
    split_ifs at hij with h h' h'
    · rw [h, h']
    · exact absurd hij (by positivity)
    · exact absurd hij (by positivity)
    · exact Fin.ext (by exact_mod_cast add_right_cancel hij)
  have ha0 : ∃ i, a i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact ends_ne (hE e₁ h₁) (ha ((hcon _).trans (hcon _).symm))
  obtain ⟨c, hc, hb⟩ := scaled_mem a ha0
  set b : Fin n → ℂ := fun i => ((c * a i : ℝ) : ℂ) with hbdef
  have hbv : b v = 0 := by simp [hbdef, a]
  have hbinj : Function.Injective b := by
    intro i j hij
    have : c * a i = c * a j := Complex.ofReal_injective hij
    exact ha (mul_left_cancel₀ hc.ne' this)
  have hncont : Continuous (numer E F) := by unfold numer; fun_prop
  have hnb : 0 < numer E F b := by
    have h : ∀ e : Sym2 (Fin n), ¬ e.IsDiag → 0 < ‖b (fstEnd e) - b (sndEnd e)‖ ^ 2 := by
      intro e he
      have := norm_pos_iff.mpr (sub_ne_zero.mpr (hbinj.ne (ends_ne he)))
      positivity
    exact mul_pos (Finset.prod_pos fun e he => h e (hE e he))
      (Finset.prod_pos fun e he => h e (hF e he))
  set κ := numer E F b / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  have hopen : IsOpen (annulus n ∩ {z | κ < numer E F z}) :=
    (annulus_open n).inter (isOpen_lt continuous_const hncont)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen b
    ⟨hb, show κ < numer E F b by rw [hκ]; linarith⟩
  -- lower bound for the integrand on the ball
  have hbound : ∀ z ∈ Metric.ball b δ, (∀ i, z i ≠ 0) →
      (‖z v‖ ^ 2)⁻¹ ≤ 4 ^ E.card / κ * ‖integrand E F z‖ := by
    intro z hz hnz
    obtain ⟨hzA, hzκ⟩ := hball hz
    have hzκ : κ < numer E F z := hzκ
    have hpos : ∀ i, 0 < ‖z i‖ := fun i => norm_pos_iff.mpr (hnz i)
    have hle : ∀ i, ‖z i‖ ≤ 2 := annulus_le hzA
    let D : Sym2 (Fin n) → ℝ := fun e => ‖z (fstEnd e)‖ * ‖z (sndEnd e)‖
    have hD0 : ∀ e, 0 < D e := fun e => mul_pos (hpos _) (hpos _)
    have hD4 : ∀ e, D e ≤ 4 := fun e => by
      have := mul_le_mul (hle (fstEnd e)) (hle (sndEnd e)) (norm_nonneg _) zero_le_two
      simp only [D]; linarith
    have hDv : ∀ e, v ∈ e → D e ≤ 4 * ‖z v‖ := by
      intro e hve
      rw [← ends e, Sym2.mem_iff] at hve
      have h0 := hpos v
      rcases hve with h | h
      · simp only [D, ← h]; nlinarith [hle (sndEnd e)]
      · simp only [D, ← h]; nlinarith [hle (fstEnd e)]
    have hDprod : ∏ e ∈ E, D e ≤ 4 ^ E.card * ‖z v‖ ^ 2 := by
      have h₂' : e₂ ∈ E.erase e₁ := Finset.mem_erase.mpr ⟨hne.symm, h₂⟩
      rw [← Finset.mul_prod_erase E D h₁, ← Finset.mul_prod_erase _ D h₂']
      have hc1 : E.card = ((E.erase e₁).erase e₂).card + 1 + 1 := by
        rw [Finset.card_erase_add_one h₂', Finset.card_erase_add_one h₁]
      have hr : ∏ e ∈ (E.erase e₁).erase e₂, D e ≤ 4 ^ ((E.erase e₁).erase e₂).card := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod (fun e _ => (hD0 e).le) fun e _ => hD4 e
      calc D e₁ * (D e₂ * ∏ e ∈ (E.erase e₁).erase e₂, D e)
          ≤ (4 * ‖z v‖) * ((4 * ‖z v‖) * 4 ^ ((E.erase e₁).erase e₂).card) := by
            refine mul_le_mul (hDv e₁ hv₁) (mul_le_mul (hDv e₂ hv₂) hr ?_ (by positivity)) ?_
              (by positivity)
            · exact Finset.prod_nonneg fun e _ => (hD0 e).le
            · exact mul_nonneg (hD0 e₂).le (Finset.prod_nonneg fun e _ => (hD0 e).le)
        _ = 4 ^ E.card * ‖z v‖ ^ 2 := by rw [hc1]; ring
    have hPD : 0 < ∏ e ∈ E, D e := Finset.prod_pos fun e _ => hD0 e
    have hval : ‖integrand E F z‖ = numer E F z / ∏ e ∈ E, D e := by
      rw [integrand, norm_mul, norm_prod, norm_prod,
        Finset.prod_congr rfl fun e _ => quot_norm z hnz e, Finset.prod_div_distrib, numer]
      have : ∀ e ∈ F, ‖distanceFactor z e‖ = ‖z (fstEnd e) - z (sndEnd e)‖ ^ 2 := by
        intro e _
        rw [dist_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [Finset.prod_congr rfl this]
      ring
    have hv0 := hpos v
    rw [hval, div_mul_div_comm, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hq : (0 : ℝ) < 4 ^ E.card * ‖z v‖ ^ 2 := by positivity
    calc 1 * (κ * ∏ e ∈ E, D e) ≤ κ * (4 ^ E.card * ‖z v‖ ^ 2) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hDprod hκ0.le
      _ ≤ numer E F z * (4 ^ E.card * ‖z v‖ ^ 2) := mul_le_mul_of_nonneg_right hzκ.le hq.le
      _ = 4 ^ E.card * numer E F z * ‖z v‖ ^ 2 := by ring
  have hI : IntegrableOn (fun z : Fin n → ℂ => (‖z v‖ ^ 2)⁻¹) (Metric.ball b δ) := by
    refine Integrable.mono' ((hint.mono_set fun z hz => (hball hz).1).norm.const_mul
      (4 ^ E.card / κ))
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, ae_restrict_of_ae ae_ne]
      with z hz hnz
    rw [Real.norm_of_nonneg (by positivity)]
    exact hbound z hz hnz
  -- push forward to coordinate `v`
  rw [ball_pi b hδ, IntegrableOn, volume_pi, Measure.restrict_pi_pi] at hI
  have hmeas : Measurable fun w : ℂ => (‖w‖ ^ 2)⁻¹ := by fun_prop
  have hm : Integrable (fun w : ℂ => (‖w‖ ^ 2)⁻¹) (Measure.map (Function.eval v)
      (Measure.pi fun i => volume.restrict (Metric.ball (b i) δ))) :=
    (integrable_map_measure hmeas.aestronglyMeasurable
      (measurable_pi_apply v).aemeasurable).mpr hI
  rw [Measure.pi_map_eval, integrable_smul_measure, hbv] at hm
  · exact not_integrable_inv_sq hδ hm
  · refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    simpa using (Metric.measure_ball_pos volume (b j) hδ).ne'
  · refine ENNReal.prod_ne_top fun j _ => ?_
    simpa using (measure_ball_lt_top (μ := volume) (x := b j) (r := δ)).ne

theorem final (n : ℕ) (hn : 1 ≤ n) (E F : Finset (Sym2 (Fin n)))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hF : ∀ e ∈ F, ¬ e.IsDiag) (hM : PairsDisjoint F) :
    (IntegrableOn (integrand E F) (annulus n) → ∫ z in annulus n, integrand E F z ≠ 0) ∧
    (IntegrableOn (integrand E F) (annulus n) ↔ PairsDisjoint E) ∧
    ∃ L : ℝ, 0 < (-1) ^ E.card * L ∧
      (∀ ε > 0, IntegrableOn (integrand E F) (truncated n ε)) ∧
      Tendsto (fun ε : ℝ => ∫ z in truncated n ε, integrand E F z) (𝓝[>] 0) (𝓝 (L : ℂ)) ∧
      (IntegrableOn (integrand E F) (annulus n) →
        ∫ z in annulus n, integrand E F z = (L : ℂ)) := by
  set V := ∫ z in annulus n, weight F fstEnd z with hV
  set K := ∫ t : Torus n, tor E F t with hK
  have hVpos : 0 < V := weight_pos hn F fstEnd
  have hKpos : 0 < K := tor_pos E F hE hF
  have hsign : ((-1 : ℝ) ^ E.card) * (-1) ^ E.card = 1 := by
    rw [← mul_pow]; simp
  have hL : 0 < (-1) ^ E.card * (V * ((-1) ^ E.card * K)) := by
    have : (-1) ^ E.card * (V * ((-1) ^ E.card * K)) =
      (((-1 : ℝ) ^ E.card) * (-1) ^ E.card) * (V * K) := by ring
    rw [this, hsign, one_mul]; positivity
  have hlim : Tendsto (fun ε : ℝ => ∫ z in truncated n ε, integrand E F z) (𝓝[>] 0)
      (𝓝 ((V * ((-1) ^ E.card * K) : ℝ) : ℂ)) := by
    have h1 := (tendsto_trunc _ (weight_integrable F fstEnd)).mul_const ((-1) ^ E.card * K)
    refine ((Complex.continuous_ofReal.tendsto _).comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [core E F hM hε, torusInt_eq]
    simp [hK]
  have heq : IntegrableOn (integrand E F) (annulus n) →
      ∫ z in annulus n, integrand E F z = ((V * ((-1) ^ E.card * K) : ℝ) : ℂ) :=
    fun h => tendsto_nhds_unique (tendsto_trunc _ h) hlim
  refine ⟨fun h => ?_, ⟨disjoint_of_integrable E F hE hF, integrable_of_disjoint E F hE⟩,
    _, hL, fun ε hε => integrable_trunc hε (integrand_cont E F), hlim, heq⟩
  rw [heq h]
  intro h0
  have h0 := Complex.ofReal_eq_zero.mp h0
  rw [h0, mul_zero] at hL
  exact lt_irrefl _ hL

end OMA.Aux312003c2

theorem OMA.solution : type_of% @OMA.S_mo_312003_c2.main :=
  fun n hn E F hE hF hM => OMA.Aux312003c2.final n hn E F hE hF hM
