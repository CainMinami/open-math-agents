import OMAStatements.S_mo_446499_c2

open Matrix OMA.S_mo_446499_c2
open scoped ComplexConjugate
namespace HermitianOuter
variable {n : ℕ}

@[simp] lemma twice (A : M n) : bar (bar A) = A := by
  ext i j
  exact star_star (A i j)

lemma bs (A : M n) : bar (star A) = star (bar A) := by
  ext i j
  rfl

lemma middle {A B : M n} (e : A * B = 1) (C : M n) : A * (B * C) = C := by
  rw [← mul_assoc, e, one_mul]

lemma iso {A H K : M n} (e : star A * H * A = K) (C : M n) :
    star A * (H * (A * C)) = K * C := by rw [← e, mul_assoc, mul_assoc]

lemma existsJ (H : M n) (h : H.IsHermitian) : ∃ B, Compatible H B := by
  let U : M n := h.eigenvectorUnitary.val
  let D : M n := diagonal (RCLike.ofReal ∘ h.eigenvalues)
  have hd : bar D = D := by
    ext i j
    change conj (D i j) = D i j
    by_cases e : i = j <;> simp [D, e]
  have spec : H = U * D * star U := by
    simpa only [Unitary.conjStarAlgAut_apply] using h.spectral_theorem
  have l : star U * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have r : U * star U = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have lb : star (bar U) * bar U = 1 := by
    rw [← bs, ← map_mul, l, map_one]
  refine ⟨U * star (bar U), ?_, ?_⟩
  · rw [map_mul, bs, twice, mul_assoc, middle lb, r]
  · rw [spec, star_mul, star_star, map_mul, map_mul, hd, bs]
    simp only [mul_assoc, middle l]

variable {H B : M n}
noncomputable def act (B A : M n) := B * bar A * bar B

lemma back (h : Compatible H B) : bar B * B = 1 := by
  simpa only [map_mul, twice, map_one] using congrArg bar h.1

lemma product (h : Compatible H B) (A C : M n) :
    act B (A * C) = act B A * act B C := by
  simp only [act, map_mul, mul_assoc, middle (back h)]

lemma invol (h : Compatible H B) (A : M n) : act B (act B A) = A := by
  simp only [act, map_mul, twice, mul_assoc, middle h.1, h.1, mul_one]

lemma preserve (h : Compatible H B) {A : M n} (e : star A * H * A = H) :
    star (act B A) * H * act B A = H := by
  have ea := congrArg bar e
  have eb := congrArg bar h.2
  simp only [map_mul, bs, twice] at ea eb
  simp only [act, star_mul, mul_assoc, iso h.2, iso ea]
  exact (mul_assoc _ _ _).symm.trans eb

lemma determinant (h : Compatible H B) {A : M n} (e : A.det = 1) :
    (act B A).det = 1 := by
  have ea : (bar A).det = 1 := by
    unfold bar
    rw [← RingHom.map_det, e, map_one]
  rw [act, det_mul, det_mul, ea, mul_one, ← det_mul, h.1, det_one]

noncomputable def liftAct (h : Compatible H B) (s : Bool) (a : G H s) : G H s :=
  let f : (M n)ˣ := {
    val := act B a.val.val
    inv := act B a.val.inv
    val_inv := by rw [← product h, a.val.val_inv, act, map_one, mul_one, h.1]
    inv_val := by rw [← product h, a.val.inv_val, act, map_one, mul_one, h.1] }
  ⟨f, preserve h a.property.1, fun hs => determinant h (a.property.2 hs)⟩

lemma liftInv (h : Compatible H B) (s : Bool) : Function.Involutive (liftAct h s) :=
  fun a => Subtype.ext (Units.ext (invol h a.val.val))

noncomputable def sigma (h : Compatible H B) (s : Bool) : MulAut (G H s) :=
  ⟨⟨liftAct h s, liftAct h s, liftInv h s, liftInv h s⟩,
    fun a b => Subtype.ext (Units.ext (product h a.val.val b.val.val))⟩

lemma root (hn : 3 ≤ n) : ∃ z : ℂ, z ^ n = 1 ∧ z * conj z = 1 ∧ conj z ≠ z := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z n :=
    ⟨_, Complex.isPrimitiveRoot_exp n hn0⟩
  have e : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hn0]
    simp
  refine ⟨z, hz.pow_eq_one, e, fun he => ?_⟩
  rw [he, ← pow_two] at e
  have := Nat.le_of_dvd (by decide : 0 < 2) ((hz.pow_eq_one_iff_dvd 2).mp e)
  omega

lemma scalarBar (z : ℂ) : bar (z • (1 : M n)) = conj z • (1 : M n) := by
  ext i j
  change conj (z * (1 : M n) i j) = conj z * (1 : M n) i j
  by_cases e : i = j <;> simp [Matrix.one_apply, e]

lemma outer (hn : 3 ≤ n) (h : Compatible H B) (s : Bool) :
    ¬ ∃ g : G H s, ∀ a, sigma h s a = g * a * g⁻¹ := by
  rintro ⟨g, hg⟩
  obtain ⟨z, zn, zu, ne⟩ := root hn
  have uz : conj z * z = 1 := (mul_comm _ _).trans zu
  let u : (M n)ˣ := {
    val := z • (1 : M n)
    inv := conj z • (1 : M n)
    val_inv := by rw [smul_mul_assoc, one_mul, smul_smul, zu, one_smul]
    inv_val := by rw [smul_mul_assoc, one_mul, smul_smul, uz, one_smul] }
  have mem : u ∈ G H s := by
    constructor
    · change star (z • (1 : M n)) * H * (z • (1 : M n)) = H
      rw [star_smul, star_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
        smul_smul, Complex.star_def, zu, one_smul]
    · intro _
      change (z • (1 : M n)).det = 1
      rw [det_smul, Fintype.card_fin, zn, det_one, one_mul]
  let a : G H s := ⟨u, mem⟩
  have comm : g * a = a * g := by
    apply Subtype.ext
    apply Units.ext
    change g.val.val * (z • (1 : M n)) = (z • (1 : M n)) * g.val.val
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have fix := hg a
  rw [comm, mul_assoc, mul_inv_cancel, mul_one] at fix
  have eq := congrArg (fun x : G H s => x.val.val) fix
  change B * bar (z • (1 : M n)) * bar B = z • (1 : M n) at eq
  rw [scalarBar, mul_smul_comm, mul_one, smul_mul_assoc, h.1] at eq
  let i : Fin n := ⟨0, by omega⟩
  apply ne
  simpa using congrArg (fun A : M n => A i i) eq

end HermitianOuter

open HermitianOuter in
theorem OMA.solution : type_of% @OMA.S_mo_446499_c2.main := by
  intro n hn H herm _
  refine ⟨existsJ H herm, ?_⟩
  intro B h s
  exact ⟨sigma h s, fun _ => rfl, liftInv h s, outer hn h s⟩
