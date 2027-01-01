import OMAStatements.S_mo_507083_c2

open MvPolynomial

private theorem octagon (a b : ℝ) :
    (|3*a| ≤ 6 ∧ |3*b| ≤ 6 ∧ |2*(a+b)| ≤ 6 ∧ |2*(a-b)| ≤ 6) ↔
    ∃ u v p q : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ |p| ≤ 1/2 ∧ |q| ≤ 1/2 ∧
      a = u + p + q ∧ b = v + p - q := by
  simp only [abs_le]
  constructor
  · intro h
    let u := max (-1) (min 1 a)
    let v := max (-1) (min 1 b)
    refine ⟨u, v, ((a-u)+(b-v))/2, ((a-u)-(b-v))/2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [u]
    · simp [v]
    · unfold u v
      grind
    · unfold u v
      grind
    · ring
    · ring
  · rintro ⟨u,v,p,q,hu,hv,hp,hq,rfl,rfl⟩
    grind

theorem OMA.solution : type_of% @OMA.S_mo_507083_c2.main := by
  let x : MvPolynomial (Fin 3) ℝ := X 0
  let y : MvPolynomial (Fin 3) ℝ := X 1
  let t : MvPolynomial (Fin 3) ℝ := X 2
  let L : Fin 4 → MvPolynomial (Fin 3) ℝ :=
    ![C 3 * x, C 3 * y, C 2 * (x + y), C 2 * (x - y)]
  let F := (∏ i, (L i + t)) + ∏ i, (L i - t)
  have hx : x.IsHomogeneous 1 := isHomogeneous_X ℝ _
  have hy : y.IsHomogeneous 1 := isHomogeneous_X ℝ _
  have ht : t.IsHomogeneous 1 := isHomogeneous_X ℝ _
  have hL (i) : (L i).IsHomogeneous 1 := by
    fin_cases i
    · exact (isHomogeneous_C (Fin 3) (3 : ℝ)).mul hx
    · exact (isHomogeneous_C (Fin 3) (3 : ℝ)).mul hy
    · exact (isHomogeneous_C (Fin 3) (2 : ℝ)).mul (hx.add hy)
    · exact (isHomogeneous_C (Fin 3) (2 : ℝ)).mul (hx.sub hy)
  have hF : F.IsHomogeneous 4 := by
    simpa [F] using
      (IsHomogeneous.prod Finset.univ (fun i => L i + t) (fun _ => 1)
        (fun i _ => (hL i).add ht)).add
      (IsHomogeneous.prod Finset.univ (fun i => L i - t) (fun _ => 1)
        (fun i _ => (hL i).sub ht))
  have axis : eval ![0,0,1] F = 2 := by
    simp [F, Fin.prod_univ_four, L, x, y, t] <;> norm_num
  refine ⟨F, hF, hF.totalDegree ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [h, map_zero] at axis
    norm_num at axis
  · intro a b
    simpa [Fin.forall_fin_succ, x, y] using octagon a b
  · intro a b
    change eval ![a,b,0] F = 2 * ∏ j, eval ![a,b,0] (L j)
    simp [F, map_prod, t, two_mul]
  · intro z i
    change (eval z (L i + t) = 0 → eval z F = ∏ j, eval z (L j - t)) ∧
      (eval z (L i - t) = 0 → eval z F = ∏ j, eval z (L j + t))
    unfold F
    constructor
    · intro h
      rw [map_add, map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) h, zero_add]
    · intro h
      have hz : (∏ j, eval z (L j - t)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h
      rw [map_add, map_prod, map_prod, hz, add_zero]
  · rintro ⟨c,a,b,d,h⟩
    have hd : d 0 ≠ 0 := by
      intro hz
      rw [h] at axis
      simp [Fin.prod_univ_four, hz] at axis
    let s := -(a 0 * 2 + b 0) / d 0
    have hs : a 0 * 2 + b 0 + d 0 * s = 0 := by
      dsimp [s]
      field_simp
      ring
    have hz : eval ![2,1,s] F = 0 := by
      rw [h]
      simp [Fin.prod_univ_four, hs]
    have hp : eval ![2,1,s] F = 2 * (s^4 + 102 * s^2 + 216) := by
      simp [F, Fin.prod_univ_four, L, x, y, t]
      ring
    rw [hp] at hz
    exact (by positivity : 0 < 2 * (s^4 + 102 * s^2 + 216)).ne' hz
