import OMAStatements.S_mo_380698_c2
import Mathlib

/-!
Proof for `mo-380698-c2`. The lattice `L = ker (A - 1)` is a direct summand of `ℤ^m`, so it gives an
embedding `C` of a torus with an integral left inverse `R`. For a fixed vector `x` the difference
`x - C R x` is killed by 2, hence it is constant on the connected fixed set.
-/

namespace Mo380698C2

open OMA.S_mo_380698_c2

/-- The homomorphism of tori given by an integer matrix. -/
def act {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) (x : Torus q) : Torus p :=
  fun i => ∑ j, M i j • x j

lemma act_cont {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) : Continuous (act M) :=
  continuous_pi fun i => continuous_finset_sum _ fun j _ => (continuous_apply j).zsmul _

lemma act_mul {p q r : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) (N : Matrix (Fin q) (Fin r) ℤ)
    (x : Torus r) : act (M * N) x = act M (act N x) := by
  funext i
  simp only [act, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

lemma act_one {p : ℕ} (x : Torus p) : act 1 x = x := by
  funext i
  simp [act, Matrix.one_apply, ite_smul]

lemma act_add {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) (x y : Torus q) :
    act M (x + y) = act M x + act M y := by
  funext i
  simp [act, smul_add, Finset.sum_add_distrib]

lemma act_sub {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) (x y : Torus q) :
    act M (x - y) = act M x - act M y := by
  funext i
  simp [act, smul_sub, Finset.sum_sub_distrib]

lemma add_act {p q : ℕ} (M N : Matrix (Fin p) (Fin q) ℤ) (x : Torus q) :
    act (M + N) x = act M x + act N x := by
  funext i
  simp [act, add_smul, Finset.sum_add_distrib]

/-- An integer matrix acting trivially on the torus is the identity. -/
lemma eq_one {p : ℕ} (M : Matrix (Fin p) (Fin p) ℤ) (h : ∀ x : Torus p, act M x = x) : M = 1 := by
  have hc : ∀ c : ℤ, (∀ t : UnitAddCircle, c • t = 0) → c = 0 := by
    intro c hc
    by_contra h0
    have h1 := hc (((1 / (2 * c) : ℝ)) : UnitAddCircle)
    rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have h0' : (c : ℝ) ≠ 0 := by exact_mod_cast h0
    have h2 : (n : ℝ) * 2 = 1 := by
      rw [zsmul_eq_mul, zsmul_eq_mul] at hn
      field_simp at hn
      linarith
    have h3 : n * 2 = 1 := by exact_mod_cast h2
    omega
  ext i j
  rw [← sub_eq_zero]
  apply hc
  intro t
  have h1 := congrFun (h (Pi.single j t)) i
  have h2 := congrFun (act_one (Pi.single j t : Torus p)) i
  simp only [act] at h1 h2
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)] at h1 h2
  rw [Pi.single_eq_same] at h1 h2
  rw [sub_smul, h1, h2, sub_self]

/-- The fixed lattice is a direct summand: inclusion `C` and integral left inverse `R`. -/
lemma lattice {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (hA : A * A = 1) :
    ∃ (C : Matrix (Fin m) (Fin (Module.finrank ℤ (LinearMap.ker (Matrix.toLin' A - LinearMap.id)))) ℤ)
      (R : Matrix (Fin (Module.finrank ℤ (LinearMap.ker (Matrix.toLin' A - LinearMap.id)))) (Fin m) ℤ),
      R * C = 1 ∧ A * C = C ∧ C * R * (1 + A) = 1 + A := by
  set f := Matrix.toLin' A - LinearMap.id with hf
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 f.surjective_rangeRestrict)
  have hs' : ∀ y, f (s y) = y := fun y => congrArg Subtype.val (LinearMap.congr_fun hs y)
  let r : (Fin m → ℤ) →ₗ[ℤ] LinearMap.ker f :=
    (LinearMap.id - s ∘ₗ f.rangeRestrict).codRestrict _ (fun x => by
      change f (x - s (f.rangeRestrict x)) = 0
      rw [map_sub, hs']
      simp)
  have hr : ∀ x : LinearMap.ker f, r x = x := by
    intro x
    apply Subtype.ext
    have : f.rangeRestrict x = 0 := Subtype.ext x.2
    change (x : Fin m → ℤ) - s (f.rangeRestrict x) = x
    rw [this, map_zero, sub_zero]
  let c := Module.finBasis ℤ (LinearMap.ker f)
  have hff : ∀ x, x ∈ LinearMap.ker f ↔ A.mulVec x = x := by
    intro x
    rw [LinearMap.mem_ker, hf, LinearMap.sub_apply, sub_eq_zero]
    simp
  refine ⟨LinearMap.toMatrix' ((LinearMap.ker f).subtype ∘ₗ c.equivFun.symm.toLinearMap),
    LinearMap.toMatrix' (c.equivFun.toLinearMap ∘ₗ r), ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    apply LinearMap.ext
    intro x
    change c.equivFun (r ((c.equivFun.symm x : LinearMap.ker f) : Fin m → ℤ)) = x
    rw [hr, LinearEquiv.apply_symm_apply]
  · apply (Matrix.toLin' (R := ℤ)).injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    exact (hff _).1 (c.equivFun.symm x).2
  · apply (Matrix.toLin' (R := ℤ)).injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    have hx : Matrix.toLin' (1 + A) x ∈ LinearMap.ker f := by
      rw [hff, Matrix.toLin'_apply, Matrix.mulVec_mulVec, mul_add, hA, mul_one, add_comm]
    have h1 := hr ⟨_, hx⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact congrArg Subtype.val h1

lemma two_torsion_finite (m : ℕ) : {x : Torus m | (2 : ℕ) • x = 0}.Finite := by
  have h := Set.Finite.pi (fun _ : Fin m => AddCircle.finite_torsion (1 : ℝ) (n := 2) (by norm_num))
  refine h.subset fun x hx i _ => ?_
  exact congrFun hx i

end Mo380698C2

open Mo380698C2 OMA.S_mo_380698_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_380698_c2.main := by
  intro m X _ e σ A b hσ hA hcon
  have haff : ∀ x, affine A b x = act A x + b := fun x => rfl
  have hinv : ∀ x, act A (act A x + b) + b = x := by
    intro x
    have h1 := hA (σ (e.symm x))
    rw [hσ, hA, haff, haff, e.apply_symm_apply] at h1
    exact h1.symm
  have hAA : A * A = 1 := by
    apply eq_one
    intro x
    have h1 := hinv x
    have h0 := hinv 0
    rw [act_add] at h1 h0
    have h00 : act A (0 : Torus m) = 0 := by funext i; simp [act]
    rw [h00, h00, zero_add] at h0
    rw [act_mul]
    rwa [add_assoc, h0, add_zero] at h1
  obtain ⟨C, R, hRC, hAC, hCR⟩ := lattice A hAA
  obtain ⟨⟨p, hp⟩, hpre⟩ := hcon
  have hp' : act A (e p) + b = e p := by rw [← haff, ← hA, hp]
  have hfix : ∀ x, σ x = x ↔ act A (e x - e p) = e x - e p := by
    intro x
    rw [← e.injective.eq_iff, hA, haff, act_sub]
    have : act A (e p) = e p - b := eq_sub_of_add_eq hp'
    rw [this]
    constructor
    · intro h
      rw [eq_sub_of_add_eq h]; abel
    · intro h
      have h2 : act A (e x) = (e x - e p) + (e p - b) := eq_add_of_sub_eq h
      rw [h2]; abel
  let q : X → Torus m := fun x => (e x - e p) - act C (act R (e x - e p))
  have hq : Continuous q := by
    have h1 : Continuous fun x => e x - e p := e.continuous.sub continuous_const
    exact h1.sub ((act_cont C).comp ((act_cont R).comp h1))
  have hq2 : ∀ x ∈ {x | σ x = x}, (2 : ℕ) • q x = 0 := by
    intro x hx
    have h1 := (hfix x).1 hx
    set y := e x - e p with hy
    have h2 : act (1 + A) y = y + y := by rw [add_act, act_one, h1]
    have h3 : act C (act R (y + y)) = y + y := by
      rw [← h2, ← act_mul, ← act_mul, hCR]
    change (2 : ℕ) • (y - act C (act R y)) = 0
    rw [act_add, act_add] at h3
    rw [two_nsmul, sub_add_sub_comm, h3, sub_self]
  have hq0 : ∀ x, σ x = x → q x = 0 := by
    intro x hx
    have h1 : (q '' {x | σ x = x}).Subsingleton :=
      (two_torsion_finite m).countable.isTotallyDisconnected _
        (by rintro _ ⟨z, hz, rfl⟩; exact hq2 z hz) (hpre.image q hq.continuousOn)
    have h2 := h1 ⟨x, hx, rfl⟩ ⟨p, hp, rfl⟩
    rw [h2]
    have h00 : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℤ), act M (0 : Torus b) = 0 := by
      intro a b M; funext i; simp [act]
    simp only [q, sub_self, h00]
  refine ⟨⟨⟨fun x => act R (e x.1 - e p), fun t => ⟨e.symm (act C t + e p), ?_⟩, ?_, ?_⟩, ?_, ?_⟩⟩
  · rw [hfix, e.apply_symm_apply, add_sub_cancel_right, ← act_mul, hAC]
  · rintro ⟨x, hx⟩
    apply Subtype.ext
    have h1 := hq0 x hx
    have h2 : act C (act R (e x - e p)) = e x - e p := (sub_eq_zero.1 h1).symm
    simp only [h2, sub_add_cancel, e.symm_apply_apply]
  · intro t
    simp only [e.apply_symm_apply, add_sub_cancel_right]
    rw [← act_mul, hRC, act_one]
  · exact (act_cont R).comp ((e.continuous.comp continuous_subtype_val).sub continuous_const)
  · exact (e.symm.continuous.comp ((act_cont C).add continuous_const)).subtype_mk _
