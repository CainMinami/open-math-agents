import OMAStatements.S_mo_407341_c2

open OMA.S_mo_407341_c2
namespace Counterexample

variable {D : Type} [DivisionRing D]

lemma centralMul {A B : Mat D} (a : Central A) (b : Central B) : Central (A * B) := by
  obtain ⟨x,hx,cx,rfl⟩ := a
  obtain ⟨y,hy,cy,rfl⟩ := b
  refine ⟨x*y, mul_ne_zero hx hy, fun t => ?_, ?_⟩
  · rw [mul_assoc, cy, ← mul_assoc, cx, mul_assoc]
  · simp

lemma centralComm {Z : Mat D} (h : Central Z) (M : Mat D) : M * Z = Z * M := by
  obtain ⟨z,_,c,rfl⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, c]

lemma reverseEq {A X Y Z : Mat D} (x : Central (X*X)) (y : Central (Y*Y))
    (z : Central Z) (e : A = Z * (X*Y)) :
    ∃ W, Central W ∧ A * X * A = W * X := by
  refine ⟨Z * (Z * ((X*X)*(Y*Y))), centralMul z (centralMul z (centralMul x y)), ?_⟩
  rw [e, ← mul_assoc _ Z (X*Y), centralComm z]
  have key : Y * (X * (X * Y)) = (X * X) * (Y * Y) := by
    rw [← mul_assoc X X Y, ← mul_assoc Y, centralComm x Y, mul_assoc (X*X)]
  have last : (X*X)*(Y*Y)*X = X*((X*X)*(Y*Y)) := by
    rw [mul_assoc (X*X), ← centralComm y X]
    simp only [mul_assoc]
  rw [mul_assoc Z (Z * _) X, mul_assoc Z ((X*X)*(Y*Y)) X, last]
  simp only [mul_assoc, key]

lemma diagSL (u v : D) (h : u*v = 1) (k : v*u = 1) : SL !![u,0;0,v] := by
  have w (a b : D) (hab : a*b = 1) (hba : b*a = 1) : SL !![0,a;-b,0] := by
    have t := (SL.upper a).mul ((SL.lower (-b)).mul (SL.upper a))
    simp [hab, hba] at t
    exact t
  have t := (w u v h k).mul (w (-1) (-1) (by simp) (by simp))
  simpa [Matrix.mul_fin_two] using t

open scoped Quaternion

def a : (Quaternion ℚ) := ⟨0,2,0,0⟩
def b : (Quaternion ℚ) := ⟨1/2,0,0,0⟩
def j : (Quaternion ℚ) := ⟨0,0,1,0⟩
def A : Mat (Quaternion ℚ) := !![a,0;0,b]

lemma memberA : SL A := by
  let u : (Quaternion ℚ) := ⟨1,1,0,0⟩
  let v : (Quaternion ℚ) := ⟨1/2,-1/2,0,0⟩
  let r : (Quaternion ℚ) := ⟨0,0,-1/2,1/2⟩
  let s : (Quaternion ℚ) := ⟨0,0,1,-1⟩
  let d : (Quaternion ℚ) := ⟨2,0,0,0⟩
  have p := diagSL u v (by apply Quaternion.ext <;> simp <;> norm_num [u,v]) (by apply Quaternion.ext <;> simp <;> norm_num [u,v])
  have q := diagSL j (-j) (by apply Quaternion.ext <;> simp <;> norm_num [j]) (by apply Quaternion.ext <;> simp <;> norm_num [j])
  have t := diagSL r s (by apply Quaternion.ext <;> simp <;> norm_num [r,s]) (by apply Quaternion.ext <;> simp <;> norm_num [r,s])
  have f := diagSL d b (by apply Quaternion.ext <;> simp <;> norm_num [d,b]) (by apply Quaternion.ext <;> simp <;> norm_num [d,b])
  have m := ((p.mul q).mul t).mul f
  simp at m
  have e : u * j * r * d = a := by apply Quaternion.ext <;> simp <;> norm_num [u,j,r,d,a]
  have g : -(v * j * s * b) = b := by apply Quaternion.ext <;> simp <;> norm_num [v,j,s,b]
  rw [e,g] at m
  exact m

lemma bcomm (x : (Quaternion ℚ)) : x*b = b*x := by apply Quaternion.ext <;> simp <;> norm_num [b] <;> ring

lemma impossible (X : Mat (Quaternion ℚ)) (hx : Central (X*X)) (W : Mat (Quaternion ℚ))
    (hw : Central W) (e : A * X * A = W * X) : False := by
  obtain ⟨z,_,c,rfl⟩ := hw
  have entry (i k : Fin 2) := congrArg (fun M : Mat (Quaternion ℚ) => M i k) e
  have h := entry 0 1
  have g := entry 1 1
  have f := entry 0 0
  simp [A, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] at h g f
  have off : X 0 1 = 0 := by
    by_contra hn
    rw [bcomm, ← mul_assoc] at h
    have ez : b*a = z := mul_right_cancel₀ hn h
    have bad := c j
    rw [← ez] at bad
    have := congrArg QuaternionAlgebra.imK bad
    simp at this
    norm_num [a,b,j] at this
  obtain ⟨w,hw',_,he⟩ := hx
  have nz (i : Fin 2) : X i i ≠ 0 := by
    intro hi
    apply hw'
    have he' := congrArg (fun M : Mat (Quaternion ℚ) => M i i) he
    fin_cases i <;> simp at hi <;> simp [Matrix.mul_apply, Fin.sum_univ_two, off, hi] at he'
      <;> exact he'.symm
  rw [bcomm, ← mul_assoc] at g
  have ez : b*b = z := mul_right_cancel₀ (nz 1) g
  rw [← ez] at f
  apply nz 0
  have fr := congrArg QuaternionAlgebra.re f
  have fi := congrArg QuaternionAlgebra.imI f
  have fj := congrArg QuaternionAlgebra.imJ f
  have fk := congrArg QuaternionAlgebra.imK f
  simp at fr fi fj fk
  norm_num [a,b] at fr fi fj fk
  apply Quaternion.ext <;> simp <;> linarith

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407341_c2.main) := by
  intro h
  obtain ⟨X,Y,hx,hy,Z,hz,e⟩ := h _ _ Counterexample.memberA
  obtain ⟨W,hw,eq⟩ := Counterexample.reverseEq hx.2.2 hy.2.2 hz e
  exact Counterexample.impossible X hx.2.2 W hw eq
