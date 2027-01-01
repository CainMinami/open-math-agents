import OMAStatements.S_mo_461362_c2

open OMA.S_mo_461362_c2

variable {K : Type} [CommRing K]

private theorem restrictF (k : Fin 10 → K) (u v : Vec K) (s t : K) :
    F k (fun i => s * u i + t * v i) =
    s^3 * F k u + s^2*t*C k u v + s*t^2*C k v u + t^3*F k v := by
  unfold F C
  ring

private theorem dup (a b c d : K) :
    let n := c^2 - 4*b*d
    let s := a*(4*a*d)
    let t := a*n
    (-(a^2*(8*a*d^2+c*n)))^2 =
      s^3*d + s^2*t*c + s*t^2*b + t^3*a := by
  dsimp
  ring

private theorem scaleF (k : Fin 10 → K) (x : Vec K) (s : K) :
    F k (fun i => s * x i) = s^3 * F k x := by
  unfold F
  ring

private theorem scaleC (k : Fin 10 → K) (x : Vec K) (s t : K) :
    C k (fun i => s * x i) (fun i => t * x i) = 3*s^2*t*F k x := by
  unfold C F
  ring

theorem OMA.solution : type_of% @OMA.S_mo_461362_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K inst k u v
    unfold Q R
    dsimp only
    rw [restrictF]
    exact dup (F k v) (C k v u) (C k u v) (F k u)
  · intro k x y hy h
    have h₁ := scaleC k x 1 y⁻¹
    have h₂ := scaleC k x y⁻¹ 1
    simp only [one_mul, one_pow, mul_one] at h₁ h₂
    refine ⟨x, fun i => y⁻¹ * x i, ?_, ?_⟩
    · funext i
      simp only [Q, scaleF, h₁, h₂, ← h]
      field_simp
      <;> ring
    · simp only [R, scaleF, h₁, h₂, ← h]
      field_simp
      <;> ring
  · refine ⟨fun _ => 1, ![1,0,0], ![0,1,0], ?_⟩
    decide
