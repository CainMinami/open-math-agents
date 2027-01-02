import OMAStatements.S_mo_315757_c2
import Mathlib

namespace P315757
open Matrix

variable {R : Type} [CommRing R] {m : ℕ}

lemma diag_mul (a b : R) : diagonal (Pi.mulSingle (0 : Fin (m + 1)) a) *
    diagonal (Pi.mulSingle 0 b) = diagonal (Pi.mulSingle 0 (a * b)) := by
  rw [diagonal_mul_diagonal, Pi.mulSingle_mul]; rfl

lemma diag_one : diagonal (Pi.mulSingle (0 : Fin (m + 1)) (1 : R)) = 1 := by
  rw [Pi.mulSingle_one]; exact diagonal_one

/-- `u ↦ diag(u, 1, ..., 1)`. -/
def D : Rˣ →* GL (Fin (m + 1)) R where
  toFun u := ⟨diagonal (Pi.mulSingle 0 (u : R)), diagonal (Pi.mulSingle 0 ((u⁻¹ : Rˣ) : R)),
    by rw [diag_mul, Units.mul_inv, diag_one], by rw [diag_mul, Units.inv_mul, diag_one]⟩
  map_one' := Units.ext diag_one
  map_mul' u v := Units.ext
    ((congrArg (fun x : R => diagonal (Pi.mulSingle (0 : Fin (m + 1)) x))
      (Units.val_mul u v)).trans (diag_mul (u : R) (v : R)).symm)

lemma det_D (u : Rˣ) : GeneralLinearGroup.det (D u : GL (Fin (m + 1)) R) = u := by
  apply Units.ext
  change Matrix.det (diagonal (Pi.mulSingle 0 (u : R))) = u
  rw [det_diagonal, Finset.prod_pi_mulSingle']
  simp

lemma det_coe (A : SpecialLinearGroup (Fin (m + 1)) R) :
    GeneralLinearGroup.det (A : GL (Fin (m + 1)) R) = 1 := by
  apply Units.ext
  exact A.2

/-- An element of `GL` of determinant one, as an element of `SL`. -/
def toS (g : GL (Fin (m + 1)) R) (h : GeneralLinearGroup.det g = 1) :
    SpecialLinearGroup (Fin (m + 1)) R := ⟨g.val, congrArg Units.val h⟩

lemma coe_toS (g : GL (Fin (m + 1)) R) (h : GeneralLinearGroup.det g = 1) :
    ((toS g h : SpecialLinearGroup (Fin (m + 1)) R) : GL (Fin (m + 1)) R) = g := by
  apply Units.ext; rfl

lemma coe_inj {A B : SpecialLinearGroup (Fin (m + 1)) R}
    (h : (A : GL (Fin (m + 1)) R) = B) : A = B := Subtype.ext (congrArg Units.val h)

lemma det_conj (u : Rˣ) (A : SpecialLinearGroup (Fin (m + 1)) R) :
    GeneralLinearGroup.det (D u * (A : GL (Fin (m + 1)) R) * (D u)⁻¹) = 1 := by
  rw [map_mul, map_mul, det_coe, map_inv, mul_one, mul_inv_cancel]

lemma coe_mul' (A B : SpecialLinearGroup (Fin (m + 1)) R) :
    ((A * B : SpecialLinearGroup (Fin (m + 1)) R) : GL (Fin (m + 1)) R) = A * B :=
  map_mul SpecialLinearGroup.toGL A B

/-- Conjugation by `D u` on `SL`. -/
def conjE (u : Rˣ) : MulAut (SpecialLinearGroup (Fin (m + 1)) R) where
  toFun A := toS _ (det_conj u A)
  invFun A := toS _ (det_conj u⁻¹ A)
  left_inv A := coe_inj (by rw [coe_toS, coe_toS, map_inv]; group)
  right_inv A := coe_inj (by rw [coe_toS, coe_toS, map_inv]; group)
  map_mul' A B := coe_inj (by rw [coe_toS, coe_mul', coe_mul', coe_toS, coe_toS]; group)

lemma coe_conjE (u : Rˣ) (A : SpecialLinearGroup (Fin (m + 1)) R) :
    ((conjE u A : SpecialLinearGroup (Fin (m + 1)) R) : GL (Fin (m + 1)) R)
      = D u * (A : GL (Fin (m + 1)) R) * (D u)⁻¹ := coe_toS _ (det_conj u A)

def phi : Rˣ →* MulAut (SpecialLinearGroup (Fin (m + 1)) R) :=
  MonoidHom.mk' conjE fun u v => by
    ext1 A
    apply coe_inj
    rw [MulAut.mul_apply, coe_conjE, coe_conjE, coe_conjE, map_mul]; group

/-- The multiplication map `SL ⋊ Rˣ → GL`. -/
def f : SpecialLinearGroup (Fin (m + 1)) R ⋊[phi] Rˣ →* GL (Fin (m + 1)) R :=
  SemidirectProduct.lift SpecialLinearGroup.toGL D fun u => by
    ext1 A
    exact coe_conjE u A

lemma det_f (x : SpecialLinearGroup (Fin (m + 1)) R ⋊[phi] Rˣ) :
    GeneralLinearGroup.det (f x) = x.right := by
  change GeneralLinearGroup.det ((x.left : GL (Fin (m + 1)) R) * D x.right) = _
  rw [map_mul, det_coe, det_D, one_mul]

lemma f_bij : Function.Bijective (f (R := R) (m := m)) := by
  constructor
  · intro x y h
    have h2 : x.right = y.right := by rw [← det_f, ← det_f, h]
    refine SemidirectProduct.ext (coe_inj ?_) h2
    change (x.left : GL (Fin (m + 1)) R) * D x.right
      = (y.left : GL (Fin (m + 1)) R) * D y.right at h
    rw [h2] at h
    exact mul_right_cancel h
  · intro g
    have hd : GeneralLinearGroup.det (g * (D (GeneralLinearGroup.det g))⁻¹) = 1 := by
      rw [map_mul, map_inv, det_D, mul_inv_cancel]
    refine ⟨⟨toS _ hd, GeneralLinearGroup.det g⟩, ?_⟩
    change ((toS _ hd : SpecialLinearGroup (Fin (m + 1)) R) : GL (Fin (m + 1)) R) * D _ = g
    rw [coe_toS, inv_mul_cancel_right]

lemma part1 (R : Type) [CommRing R] (m : ℕ) :
      ∃ (φ : Rˣ →* MulAut (SpecialLinearGroup (Fin (m + 1)) R))
        (e : GL (Fin (m + 1)) R ≃* SpecialLinearGroup (Fin (m + 1)) R ⋊[φ] Rˣ),
        (∀ g, (e g).right = GeneralLinearGroup.det g) ∧
        (∀ A : SpecialLinearGroup (Fin (m + 1)) R, e (A : GL (Fin (m + 1)) R) = SemidirectProduct.inl A) ∧
        ∀ u : Rˣ, (e.symm (SemidirectProduct.inr u)).val = diagonal (Pi.mulSingle 0 (u : R)) := by
  let e := (MulEquiv.ofBijective f (f_bij (R := R) (m := m)))
  have he : ∀ x, e x = f x := fun _ => rfl
  refine ⟨phi, e.symm, ?_, ?_, ?_⟩
  · intro g
    rw [← det_f, ← he, e.apply_symm_apply]
  · intro A
    rw [MulEquiv.symm_apply_eq, he]
    change _ = (A : GL (Fin (m + 1)) R) * D 1
    rw [map_one, mul_one]
  · intro u
    rw [MulEquiv.symm_symm, he]
    change (((1 : SpecialLinearGroup (Fin (m + 1)) R) : GL (Fin (m + 1)) R) * D u).val = _
    have : ((1 : SpecialLinearGroup (Fin (m + 1)) R) : GL (Fin (m + 1)) R) = 1 :=
      map_one SpecialLinearGroup.toGL
    rw [this, one_mul]; rfl

lemma part2 (R : Type) [CommRing R] (m : ℕ) (g : GL (Fin (m + 1)) R) :
      (∃ (A : SpecialLinearGroup (Fin (m + 1)) R) (c : Rˣ), g.val = (c : R) • A.val) ↔
        ∃ c : Rˣ, GeneralLinearGroup.det g = c ^ (m + 1) := by
  constructor
  · rintro ⟨A, c, h⟩
    refine ⟨c, Units.ext ?_⟩
    change Matrix.det g.val = _
    rw [h, det_smul, A.2, mul_one, Fintype.card_fin, Units.val_pow_eq_pow_val]
  · rintro ⟨c, h⟩
    have hg : Matrix.det g.val = (c : R) ^ (m + 1) := by
      have := congrArg Units.val h
      rwa [Units.val_pow_eq_pow_val] at this
    refine ⟨⟨((c⁻¹ : Rˣ) : R) • g.val, ?_⟩, c, ?_⟩
    · rw [det_smul, hg, Fintype.card_fin, ← mul_pow, Units.inv_mul, one_pow]
    · change g.val = (c : R) • ((c⁻¹ : Rˣ) : R) • g.val
      rw [smul_smul, Units.mul_inv, one_smul]

lemma part3 (m : ℕ) (hm : 1 ≤ m) : ∃ g : GL (Fin (m + 1)) ℚ,
      ¬ ∃ (A : SpecialLinearGroup (Fin (m + 1)) ℚ) (c : ℚˣ), g.val = (c : ℚ) • A.val := by
  refine ⟨D (Units.mk0 2 two_ne_zero), ?_⟩
  rw [part2, det_D]
  rintro ⟨c, hc⟩
  have h1 : (2 : ℚ) = (c : ℚ) ^ (m + 1) := by
    have := congrArg Units.val hc
    rwa [Units.val_pow_eq_pow_val] at this
  have h2 := congrArg (padicValRat 2) h1
  rw [padicValRat.pow] at h2
  have h3 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num)
    exact_mod_cast this
  rw [h3] at h2
  have h4 : ((m + 1 : ℕ) : ℤ) ∣ 1 := ⟨_, h2⟩
  have h5 := Int.le_of_dvd one_pos h4
  push_cast at h5
  omega

lemma card_mul (F : Type) [Field F] [Fintype F] (m : ℕ) :
    Nat.card (GL (Fin (m + 1)) F)
      = Nat.card (SpecialLinearGroup (Fin (m + 1)) F) * (Fintype.card F - 1) := by
  obtain ⟨φ, e, -⟩ := part1 F m
  classical
  rw [Nat.card_congr e.toEquiv, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
    Nat.card_units, Nat.card_eq_fintype_card (α := F)]

lemma gl_density (F : Type) [Field F] [Fintype F] (m : ℕ) :
    (Nat.card (GL (Fin (m + 1)) F) : ℝ) / (Fintype.card F : ℝ) ^ ((m + 1) ^ 2)
      = ∏ i ∈ Finset.Icc 1 (m + 1), (1 - 1 / (Fintype.card F : ℝ) ^ i) := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hpow : (Fintype.card F : ℝ) ^ ((m + 1) ^ 2)
      = ∏ _i : Fin (m + 1), (Fintype.card F : ℝ) ^ (m + 1) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, pow_two]
  rw [card_GL_field, Nat.cast_prod, hpow, ← Finset.prod_div_distrib,
    Fin.prod_univ_eq_prod_range
      (fun i => ((Fintype.card F ^ (m + 1) - Fintype.card F ^ i : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ (m + 1)),
    ← Finset.prod_range_reflect, Finset.range_eq_Ico, Finset.prod_Ico_eq_prod_range]
  rw [show Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 1 + 1) from rfl, Finset.prod_Ico_eq_prod_range]
  refine Finset.prod_congr (by simp) fun i hi => ?_
  have hi' : i < m + 1 := by simpa using hi
  rw [Nat.cast_sub (Nat.pow_le_pow_right hq1 (by omega)), Nat.cast_pow, Nat.cast_pow, sub_div,
    div_self (by positivity)]
  congr 1
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  congr 1
  omega

lemma part4 (F : Type) [Field F] [Fintype F] (m : ℕ) :
      (1 - 1 / (Fintype.card F : ℝ))⁻¹ *
          (Nat.card (GL (Fin (m + 1)) F) / (Fintype.card F : ℝ) ^ ((m + 1) ^ 2)) =
        Nat.card (SpecialLinearGroup (Fin (m + 1)) F) / (Fintype.card F : ℝ) ^ ((m + 1) ^ 2 - 1) ∧
      (Nat.card (SpecialLinearGroup (Fin (m + 1)) F) : ℝ) / (Fintype.card F : ℝ) ^ ((m + 1) ^ 2 - 1) =
        ∏ i ∈ Finset.Icc 2 (m + 1), (1 - 1 / (Fintype.card F : ℝ) ^ i) := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have h0 : (1 - 1 / (Fintype.card F : ℝ)) ≠ 0 := by
    have : 1 / (Fintype.card F : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hq
    linarith
  have A : (1 - 1 / (Fintype.card F : ℝ))⁻¹ *
          (Nat.card (GL (Fin (m + 1)) F) / (Fintype.card F : ℝ) ^ ((m + 1) ^ 2)) =
        Nat.card (SpecialLinearGroup (Fin (m + 1)) F) / (Fintype.card F : ℝ) ^ ((m + 1) ^ 2 - 1) := by
    rw [inv_mul_eq_iff_eq_mul₀ h0, card_mul, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one]
    have e : (Fintype.card F : ℝ) ^ ((m + 1) ^ 2)
        = (Fintype.card F : ℝ) ^ ((m + 1) ^ 2 - 1) * Fintype.card F := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (Nat.succ_pos m))]
    rw [e]
    have : (Fintype.card F : ℝ) ≠ 0 := by linarith
    field_simp
  refine ⟨A, ?_⟩
  rw [← A, gl_density, inv_mul_eq_iff_eq_mul₀ h0,
    ← Finset.insert_Icc_succ_left_eq_Icc (show 1 ≤ m + 1 by omega), Finset.prod_insert (by simp), pow_one]
  rfl

end P315757

open P315757 in
theorem OMA.solution : type_of% @OMA.S_mo_315757_c2.main := by
  refine ⟨?_, ?_, part3, ?_⟩
  · intro R _ m; exact part1 R m
  · intro R _ m g; exact part2 R m g
  · intro F _ _ m; exact part4 F m
