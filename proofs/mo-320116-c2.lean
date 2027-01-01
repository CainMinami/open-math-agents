import OMAStatements.S_mo_320116_c2
open OMA.S_mo_320116_c2
namespace Counterexample

def rows : NonUnitalSubring (SquareMatrix ℤ 2) where
  carrier := {a | ∀ j, a 1 j = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro a b ha hb j
    exact (congrArg₂ (· + ·) (ha j) (hb j)).trans (zero_add _)
  neg_mem' := by
    intro a ha j
    exact (congrArg Neg.neg (ha j)).trans neg_zero
  mul_mem' := by
    intro a b ha _ j
    simp [Matrix.mul_apply, show ∀ k, a 1 k = 0 from ha]

abbrev R := ↥rows
def e : R := ⟨!![1,0;0,0], fun j => by fin_cases j <;> rfl⟩
def x : R := ⟨!![0,1;0,0], fun j => by fin_cases j <;> rfl⟩

lemma tor : TorOneVanishes R := by
  apply top_unique
  intro a _
  apply AddSubgroup.subset_closure
  refine ⟨(e,a), ?_⟩
  apply Subtype.ext
  change e.val * a.val = a.val
  have ha : ∀ j, a.val 1 j = 0 := a.property
  ext i j
  fin_cases i <;> simp [e, Matrix.mul_apply, Fin.sum_univ_two, ha]

lemma annihilate (a : R) : x * a = 0 := by
  apply Subtype.ext
  change x.val * a.val = 0
  have ha : ∀ j, a.val 1 j = 0 := a.property
  ext i j
  fin_cases i <;> simp [x, Matrix.mul_apply, Fin.sum_univ_two, ha]

abbrev U := Unitization ℤ R
def t : Uˣ where
  val := 1 + (x : U)
  inv := 1 - (x : U)
  val_inv := by simp [mul_sub, add_mul, ← Unitization.inr_mul, annihilate]
  inv_val := by simp [mul_add, sub_mul, ← Unitization.inr_mul, annihilate]

def liftOne (u : Uˣ) : (SquareMatrix U 1)ˣ where
  val := Matrix.of fun _ _ => u.val
  inv := Matrix.of fun _ _ => u.inv
  val_inv := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_one, Subsingleton.elim i j, Matrix.one_apply_eq]
    exact u.val_inv
  inv_val := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_one, Subsingleton.elim i j, Matrix.one_apply_eq]
    exact u.inv_val

def g : CongruenceGL R 1 :=
  ⟨liftOne t, by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change (1 + (x : U)).fst = (1 : SquareMatrix ℤ 1) i j
    simp [Matrix.one_apply, Subsingleton.elim i j]⟩

lemma obstruction (s : BlockSumSymmetry R) : False := by
  let G := matrixOf (s.swap 1 1)
  have hg : (G 1 1).fst = 1 := by
    have h : augmentation R 2 G = 1 := congrArg Units.val (s.swap 1 1).property
    exact (congrArg (fun A : SquareMatrix ℤ 2 => A 1 1) h).trans (Matrix.one_apply_eq _)
  have h := congrArg (fun A : SquareMatrix U 2 => A 1 1) (s.naturality 1 1 g 1)
  change (G * _) 1 1 = (_ * G) 1 1 at h
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
  change G 1 0 * 0 + G 1 1 * 1 = 0 * G 0 1 + (1 + (x : U)) * G 1 1 at h
  have h' := congrArg (fun y : U => y.snd) h
  simp [add_mul, Unitization.snd_mul, hg, annihilate] at h'
  have hx : x ≠ 0 := by
    intro he
    have bad : (1 : ℤ) = 0 := congrArg (fun a : R => a.val 0 1) he
    contradiction
  exact hx (by simpa [eq_comm] using h')
end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320116_c2.main) := by
  rintro ⟨D⟩
  exact Counterexample.obstruction (D.symm Counterexample.R Counterexample.tor)
