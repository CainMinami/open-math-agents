import OMAStatements.S_mo_275039_c2
import Mathlib

namespace SymplProof
open OMA.S_mo_275039_c2 Set
open scoped ContDiff

lemma contractible {n : ℕ} {A B : Set (E n)} {b : E n} (hB : B.Nonempty) (hs : StarConvex ℝ b B)
    (h : Symplectomorphic A B) : ContractibleSpace A := by
  obtain ⟨f, g, hf, hg, hfm, hgm, hinv, -⟩ := h
  have : ContractibleSpace B := hs.contractibleSpace hB
  let e : A ≃ₜ B :=
    { toFun := fun x => ⟨f x, hfm x.2⟩
      invFun := fun y => ⟨g y, hgm y.2⟩
      left_inv := fun x => Subtype.ext (hinv.1 x.2)
      right_inv := fun y => Subtype.ext (hinv.2 y.2)
      continuous_toFun := (continuousOn_iff_continuous_restrict.1 hf.continuousOn).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_restrict.1 hg.continuousOn).subtype_mk _ }
  exact e.contractibleSpace

/-- The shear `p_i ↦ p_i + c q_i²` in one pair of coordinates. -/
noncomputable def shear {n : ℕ} (i : Fin n) (c : ℝ) (x : E n) : E n :=
  x + (c * x (.inl i) ^ 2) • (Pi.single (.inr i) 1 : E n)

lemma shear_ne {n : ℕ} (i : Fin n) (c : ℝ) (x : E n) (j : Fin n ⊕ Fin n) (hj : j ≠ .inr i) :
    shear i c x j = x j := by
  simp [shear, Pi.single_eq_of_ne hj]

lemma shear_p {n : ℕ} (i : Fin n) (c : ℝ) (x : E n) :
    shear i c x (.inr i) = x (.inr i) + c * x (.inl i) ^ 2 := by
  simp [shear]

lemma shear_shear {n : ℕ} (i : Fin n) (c : ℝ) (x : E n) : shear i (-c) (shear i c x) = x := by
  funext j
  by_cases hj : j = .inr i
  · subst hj
    rw [shear_p, shear_p, shear_ne i c x _ (by simp)]; ring
  · rw [shear_ne _ _ _ _ hj, shear_ne _ _ _ _ hj]

lemma shear_shear' {n : ℕ} (i : Fin n) (c : ℝ) (x : E n) : shear i c (shear i (-c) x) = x := by
  simpa using shear_shear i (-c) x

lemma shear_smooth {n : ℕ} (i : Fin n) (c : ℝ) : ContDiff ℝ ∞ (shear i c) := by
  unfold shear; fun_prop

lemma shear_fderiv {n : ℕ} (i : Fin n) (c : ℝ) (x u : E n) :
    fderiv ℝ (shear i c) x u = u + (2 * c * x (.inl i) * u (.inl i)) • (Pi.single (.inr i) 1 : E n) := by
  have h1 : HasFDerivAt (fun x : E n => x (.inl i)) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (.inl i)) x :=
    hasFDerivAt_apply _ _
  have h2 := (hasFDerivAt_id x).add (((h1.pow 2).const_mul c).smul_const (Pi.single (.inr i) 1 : E n))
  have h3 : HasFDerivAt (shear i c) _ x := h2
  rw [h3.fderiv]
  ext j
  simp
  left; ring

lemma shear_sympl {n : ℕ} (i : Fin n) (α : ℝ) (u v : E n) :
    sform (u + (α * u (.inl i)) • (Pi.single (.inr i) 1 : E n)) (v + (α * v (.inl i)) • (Pi.single (.inr i) 1 : E n))
      = sform u v := by
  unfold sform
  have h : ∀ k : Fin n, (Pi.single (.inr i) 1 : E n) (.inr k) = if k = i then 1 else 0 := by
    intro k; by_cases hk : k = i <;> simp [hk, Pi.single_apply]
  have h' : ∀ k : Fin n, (Pi.single (.inr i) 1 : E n) (.inl k) = 0 := by intro k; simp
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, h']
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp; ring
  · intro k _ hk; simp [hk]
  · simp

/-- The sum of squares minus one. -/
def rho {n : ℕ} (x : E n) : ℝ := ∑ j, x j ^ 2 - 1

lemma rho_smooth {n : ℕ} : ContDiff ℝ ∞ (rho (n := n)) := by unfold rho; fun_prop

lemma rho_fderiv {n : ℕ} (x : E n) (hx : rho x = 0) : fderiv ℝ rho x ≠ 0 := by
  intro h
  have hd : HasFDerivAt (rho (n := n)) (fderiv ℝ rho x) x :=
    (rho_smooth.differentiable (by simp) x).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => t • x) x 1 := by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h2 : HasDerivAt (fun t : ℝ => rho (t • x)) (fderiv ℝ rho x x) 1 :=
    HasFDerivAt.comp_hasDerivAt (l := rho (n := n)) (f := fun t : ℝ => t • x) (1 : ℝ) (by rw [one_smul]; exact hd) h1
  have h3 : (fun t : ℝ => rho (t • x)) = fun t => t ^ 2 - 1 := by
    funext t
    have hs : ∑ j, x j ^ 2 = 1 := by unfold rho at hx; linarith
    simp only [rho, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hs, mul_one]
  have h4 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) 2 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).sub_const 1
  rw [h3, h] at h2
  have := h2.unique h4
  simp at this

lemma rho_bounded {n : ℕ} : IsCompact {x : E n | rho x ≤ 0} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le rho_smooth.continuous continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : E n)) (r := 1)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have h1 : x j ^ 2 ≤ ∑ k, x k ^ 2 := Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ k, x k ^ 2 - 1 ≤ 0 := hx
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  linarith

/-- The bent ball. -/
def bent {n : ℕ} (i : Fin n) : Set (E n) := {x | rho (shear i (-10) x) < 0}

lemma bent_sympl {n : ℕ} (i : Fin n) : Symplectomorphic (bent i) (unitBall n) := by
  refine ⟨shear i (-10), shear i 10, (shear_smooth i _).contDiffOn, (shear_smooth i _).contDiffOn, ?_, ?_,
    ⟨fun x _ => shear_shear' i 10 x, fun x _ => shear_shear i 10 x⟩, ?_⟩
  · intro x hx
    have : rho (shear i (-10) x) < 0 := hx
    unfold rho at this
    change ∑ j, _ < (1 : ℝ)
    linarith
  · intro x hx
    have : ∑ j, x j ^ 2 < 1 := hx
    change rho (shear i (-10) (shear i 10 x)) < 0
    rw [shear_shear]
    unfold rho; linarith
  · intro x _ u v
    rw [shear_fderiv, shear_fderiv]
    exact shear_sympl i _ u v

lemma bent_smooth {n : ℕ} (i : Fin n) : IsBoundedSmoothDomain (bent i) := by
  refine ⟨fun x => rho (shear i (-10) x), rho_smooth.comp (shear_smooth i _), rfl, ?_, ?_⟩
  · have : {x : E n | rho (shear i (-10) x) ≤ 0} ⊆ shear i 10 '' {x | rho x ≤ 0} := fun x hx =>
      ⟨shear i (-10) x, hx, shear_shear' i 10 x⟩
    exact ((rho_bounded.image (shear_smooth i 10).continuous).isBounded).subset this
  · intro x hx h
    apply rho_fderiv (shear i (-10) x) hx
    have h1 : rho = (fun x => rho (shear i (-10) x)) ∘ shear i 10 := by
      funext y; simp only [Function.comp]; rw [shear_shear]
    have h2 : DifferentiableAt ℝ (fun x => rho (shear i (-10) x)) (shear i 10 (shear i (-10) x)) :=
      (rho_smooth.comp (shear_smooth i _)).differentiable (by simp) _
    rw [h1, fderiv_comp _ h2 ((shear_smooth i _).differentiable (by simp) _), shear_shear', h]
    simp

lemma bent_coord {n : ℕ} {i : Fin n} {x : E n} (hx : x ∈ bent i) :
    x (.inl i) ^ 2 + (x (.inr i) - 10 * x (.inl i) ^ 2) ^ 2 < 1 := by
  have h : ∑ j, shear i (-10) x j ^ 2 - 1 < 0 := hx
  rw [Fintype.sum_sum_type] at h
  have h1 := Finset.single_le_sum (f := fun k => shear i (-10) x (.inl k) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 := Finset.single_le_sum (f := fun k => shear i (-10) x (.inr k) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  simp only [shear_p] at h2
  simp only [shear_ne i (-10) x (.inl i) (by simp)] at h1
  have h3 : x (.inr i) - 10 * x (.inl i) ^ 2 = x (.inr i) + -10 * x (.inl i) ^ 2 := by ring
  rw [h3]
  linarith

/-- The two tips used to show that the bent ball is not star-shaped. -/
lemma tip_mem {n : ℕ} (i : Fin n) (s : ℝ) (hs : s ^ 2 < 1) :
    shear i 10 (Pi.single (.inl i) s) ∈ bent i := by
  change rho (shear i (-10) (shear i 10 _)) < 0
  rw [shear_shear]
  unfold rho
  rw [Finset.sum_eq_single (.inl i)]
  · simp only [Pi.single_eq_same]; linarith
  · intro b _ hb; rw [Pi.single_eq_of_ne hb]; norm_num
  · simp

lemma bent_not_star {n : ℕ} (i : Fin n) (a : E n) : ¬ StarConvex ℝ a (bent i) := by
  intro hstar
  have ha : a ∈ bent i := hstar.mem ⟨_, tip_mem i 0 (by norm_num)⟩
  have key : ∀ s : ℝ, s ^ 2 < 1 →
      ((a (.inr i) + 10 * s ^ 2) / 2 - 10 * ((a (.inl i) + s) / 2) ^ 2) ^ 2 < 1 := by
    intro s hs
    have h := hstar (tip_mem i s hs) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have h1 := bent_coord h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, shear_p, shear_ne i 10 _ (.inl i) (by simp),
      Pi.single_eq_same] at h1
    rw [Pi.single_eq_of_ne (by simp)] at h1
    have h2 := sq_nonneg (1 / 2 * a (.inl i) + 1 / 2 * s)
    have h3 : (a (.inr i) + 10 * s ^ 2) / 2 - 10 * ((a (.inl i) + s) / 2) ^ 2 =
      1 / 2 * a (.inr i) + 1 / 2 * (0 + 10 * s ^ 2) - 10 * (1 / 2 * a (.inl i) + 1 / 2 * s) ^ 2 := by ring
    rw [h3]; linarith
  have h0 := bent_coord ha
  have hδ : -1 < a (.inr i) - 10 * a (.inl i) ^ 2 := by nlinarith [sq_nonneg (a (.inl i))]
  rcases le_total 0 (a (.inl i)) with hq | hq
  · have h := key (-(9 / 10)) (by norm_num)
    nlinarith
  · have h := key (9 / 10) (by norm_num)
    nlinarith

lemma ball_star (n : ℕ) : StarConvex ℝ (0 : E n) (unitBall n) := by
  rw [starConvex_zero_iff]
  intro x hx a ha0 ha1
  have h : ∑ j, x j ^ 2 < 1 := hx
  change ∑ j, (a • x) j ^ 2 < 1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  have h0 : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : a ^ 2 ≤ 1 := by nlinarith
  nlinarith

end SymplProof

theorem OMA.solution : type_of% @OMA.S_mo_275039_c2.main := by
  refine ⟨fun n A B b _ hB hs h => SymplProof.contractible hB hs h, fun n hn => ?_⟩
  refine ⟨SymplProof.bent ⟨0, hn⟩, ?_, SymplProof.bent_smooth _, ?_, SymplProof.bent_not_star _,
    SymplProof.bent_sympl _⟩
  · exact isOpen_lt (SymplProof.rho_smooth.comp (SymplProof.shear_smooth _ _)).continuous continuous_const
  · exact SymplProof.contractible ⟨0, by simp [OMA.S_mo_275039_c2.unitBall]⟩ (SymplProof.ball_star n)
      (SymplProof.bent_sympl _)
