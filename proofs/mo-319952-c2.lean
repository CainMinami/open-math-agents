import OMAStatements.S_mo_319952_c2

open Matrix Polynomial
namespace Example319952
noncomputable section
abbrev I := Fin 2
abbrev A := Matrix I I ℚ[X]
def half : A := single 0 0 (C (1/2 : ℚ))
def gens : Finset A := by
  classical
  exact insert half (Finset.univ.image fun ij : I × I => single ij.1 ij.2 X)
def S := Subring.closure (gens : Set A)
def entry (i j : I) : S :=
  ⟨single i j X, Subring.subset_closure (by
    classical
    change single i j X ∈ gens
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩))⟩
def h : S := ⟨half, Subring.subset_closure (by
  classical
  change half ∈ gens
  exact Finset.mem_insert_self ..)⟩

lemma fg : ∃ F : Finset S, Subring.closure (F : Set S) = ⊤ := by
  classical
  let g : {x // x ∈ gens} → S := fun x => ⟨x.val, Subring.subset_closure x.property⟩
  let F := gens.attach.image g
  refine ⟨F, top_unique fun x _ => ?_⟩
  let T := (Subring.closure (F : Set S)).map S.subtype
  have le : S ≤ T := by
    apply Subring.closure_le.mpr
    intro a ha
    exact ⟨g ⟨a,ha⟩, Subring.subset_closure (Finset.mem_image.mpr
      ⟨⟨a,ha⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩
  obtain ⟨y, hy, he⟩ := le x.property
  exact (show y = x from Subtype.ext he) ▸ hy

lemma bottomRow (a : S) : constantCoeff (a.val 1 0) = 0 ∧
    ∃ z : ℤ, constantCoeff (a.val 1 1) = (z : ℚ) := by
  classical
  obtain ⟨a, ha⟩ := a
  change constantCoeff (a 1 0) = 0 ∧ ∃ z : ℤ, constantCoeff (a 1 1) = (z : ℚ)
  induction ha using Subring.closure_induction with
  | mem x hx =>
    change x ∈ gens at hx
    unfold gens at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨by simp [half], 0, by simp [half]⟩
    obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp hx
    fin_cases i <;> fin_cases j <;> exact ⟨by simp, 0, by simp⟩
  | zero => exact ⟨by simp, 0, by simp⟩
  | one => exact ⟨by simp, 1, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨ha, i, hi⟩ := ha
    obtain ⟨hb, j, hj⟩ := hb
    simp at ha hb hi hj
    exact ⟨by simp [ha,hb], i+j, by simp [hi,hj]⟩
  | neg a _ ha =>
    obtain ⟨ha, i, hi⟩ := ha
    simp at ha hi
    exact ⟨by simp [ha], -i, by simp [hi]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨ha, i, hi⟩ := ha
    obtain ⟨hb, j, hj⟩ := hb
    simp at ha hb hi hj
    exact ⟨by simp [mul_apply, Fin.sum_univ_two, ha,hb], i*j,
      by simp [mul_apply, Fin.sum_univ_two, ha,hi,hj]⟩

lemma primeS (a b : S) (hab : ∀ x : S, a * x * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : ∀ i j, a.val i j = 0
  · exact Or.inl (Subtype.ext (Matrix.ext ha))
  push Not at ha
  obtain ⟨i,j,hij⟩ := ha
  right
  apply Subtype.ext
  apply Matrix.ext
  intro k l
  have e := congrArg (fun x : S => x.val i l) (hab (entry j k))
  change (a.val * single j k (X : ℚ[X]) * b.val : A) i l = 0 at e
  change b.val k l = 0
  fin_cases j <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, single_apply, X_ne_zero] at e <;>
    exact e.resolve_left hij

lemma reg : IsRegular (2 : S) := by
  have inj : Function.Injective (fun a : S => a + a) := by
    intro a b eq
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    have e := congrArg (fun x : S => x.val i j) eq
    change a.val i j + a.val i j = b.val i j + b.val i j at e
    rw [← two_mul, ← two_mul] at e
    exact mul_left_cancel₀ (by norm_num : (2 : ℚ[X]) ≠ 0) e
  constructor
  · intro a b eq
    exact inj (by simpa only [two_mul] using eq)
  · intro a b eq
    exact inj (by simpa only [mul_two] using eq)

lemma nonunit : ¬ IsUnit (2 : S) := by
  intro hu
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  rw [two_mul] at hb
  obtain ⟨z,hz⟩ := (bottomRow b).2
  have e := congrArg (fun x : S => constantCoeff (x.val 1 1)) hb
  change constantCoeff (b.val 1 1 + b.val 1 1) = constantCoeff (1 : ℚ[X]) at e
  rw [map_add, hz, map_one] at e
  have ez : z + z = 1 := by exact_mod_cast e
  omega

def poly : FreeAlgebra ℤ (Fin 3) :=
  let x := FreeAlgebra.ι ℤ (0 : Fin 3)
  let y := FreeAlgebra.ι ℤ (1 : Fin 3)
  let z := FreeAlgebra.ι ℤ (2 : Fin 3)
  (x*y-y*x)^2*z-z*(x*y-y*x)^2

set_option maxHeartbeats 1000000 in
lemma primitive (d : ℕ) (hd : 1 < d) : ¬ ∃ q, poly = d • q := by
  rintro ⟨q,hq⟩
  let f : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ :=
    ![single 0 1 1, single 1 0 1, single 0 2 1]
  have e := congrArg (fun p => FreeAlgebra.lift ℤ f p 0 2) hq
  have ev : FreeAlgebra.lift ℤ f poly 0 2 = 1 := by
    have hf : f 2 = single 0 2 1 := rfl
    have hg : f 1 = single 1 0 1 := rfl
    have hh : f 0 = single 0 1 1 := rfl
    norm_num [poly, hf, hg, hh, pow_two, Matrix.mul_apply, Fin.sum_univ_succ, single_apply]
    decide
  rw [ev, map_nsmul, Matrix.smul_apply, nsmul_eq_mul] at e
  have dv : (d : ℤ) ∣ 1 := ⟨_, e⟩
  have dn : d ∣ 1 := by exact_mod_cast dv
  exact (ne_of_gt hd) (Nat.eq_one_of_dvd_one dn)

set_option maxHeartbeats 1500000 in
lemma identityS (f : Fin 3 → S) : FreeAlgebra.lift ℤ f poly = 0 := by
  simp only [poly, map_sub, map_mul, map_pow, FreeAlgebra.lift_ι_apply]
  apply Subtype.ext
  let a := (f 0).val
  let b := (f 1).val
  let c := (f 2).val
  change (a*b-b*a)^2*c-c*(a*b-b*a)^2 = (0 : A)
  simp only [pow_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def M : Submodule S S where
  carrier := {a | a * (2*h) = a}
  add_mem' := by
    intro a b ha hb
    change a * (2*h) = a at ha
    change b * (2*h) = b at hb
    change (a+b) * (2*h) = a+b
    rw [add_mul,ha,hb]
  zero_mem' := zero_mul _
  smul_mem' := by
    intro a b hb
    change b * (2*h) = b at hb
    change a*b*(2*h) = a*b
    rw [mul_assoc,hb]

lemma idem : h * (2*h) = h := by
  rw [two_mul, mul_add]
  apply Subtype.ext
  change half * half + half * half = half
  unfold half
  rw [single_mul_single_same, ← single_add, ← map_mul, ← map_add]
  norm_num

lemma central (a : S) : 2 * a = a * 2 := by rw [two_mul,mul_two]

lemma onto (a : S) (ha : a ∈ M) : ∃ b ∈ M, (2:S) • b = a := by
  change a * (2*h) = a at ha
  refine ⟨a*h, ?_, ?_⟩
  · change a*h*(2*h) = a*h
    rw [mul_assoc,idem]
  · change 2*(a*h) = a
    rw [← mul_assoc,central a,mul_assoc,ha]

end
end Example319952

open Example319952 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319952_c2.main) := by
  intro claim
  obtain ⟨r,hr,ann⟩ := claim S primeS fg ⟨3,poly,primitive,identityS⟩ 2 central reg
    nonunit S ⟨1,fun x => ⟨x,mul_one x⟩⟩ M onto
  have hh : h ≠ 0 := by
    intro he
    have eq := congrArg (fun a : S => Polynomial.constantCoeff (a.val 0 0)) he
    change Polynomial.constantCoeff (half 0 0) = Polynomial.constantCoeff (0 : ℚ[X]) at eq
    norm_num [half, Matrix.single_apply] at eq
  apply hh
  apply (primeS r h _).resolve_left hr
  intro x
  rw [mul_assoc]
  exact ann (x*h) (show x*h*(2*h) = x*h by rw [mul_assoc,idem])
