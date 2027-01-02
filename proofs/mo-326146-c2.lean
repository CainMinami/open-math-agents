import OMAStatements.S_mo_326146_c2

open Matrix MvPolynomial OMA.S_mo_326146_c2

namespace GeneralPoints326146

private def sample : Fin 10 → Point :=
  ![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1],
    ![1,1,0,0], ![1,0,1,0], ![1,0,0,1], ![0,1,1,0],
    ![0,1,0,1], ![0,0,1,1]]

set_option maxHeartbeats 2000000 in
private lemma sample_det : (Matrix.of fun i => quad (sample i)).det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    fin_cases i <;> simp [sample, quad, Matrix.cons_val]
  · intro i j h
    change i < j at h
    fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | simp [sample, quad, Matrix.cons_val]

variable {n : ℕ}

private abbrev Poly (n : ℕ) := MvPolynomial (Fin n × Fin 4) ℂ

private noncomputable def minor (e : Fin 4 ↪ Fin n) : Poly n :=
  (Matrix.of fun i j => X (e i, j)).det

private noncomputable def qminor (e : Fin 10 ↪ Fin n) : Poly n :=
  (Matrix.of fun i => quad (fun j => X (e i, j))).det

private lemma eval_minor (p : Fin n → Point) (e : Fin 4 ↪ Fin n) :
    eval (Function.uncurry p) (minor e) = (Matrix.of fun i => p (e i)).det := by
  unfold minor
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Function.uncurry]

private lemma eval_qminor (p : Fin n → Point) (e : Fin 10 ↪ Fin n) :
    eval (Function.uncurry p) (qminor e) = (Matrix.of fun i => quad (p (e i))).det := by
  unfold qminor
  rw [RingHom.map_det]
  congr 1
  ext i j
  fin_cases j <;> simp [quad, Function.uncurry]

private lemma generic (f : Fin 10 ↪ Fin n) :
    ∃ p : Fin n → Point, (Matrix.of fun i => quad (p (f i))).det ≠ 0 ∧
      ∀ e : Fin 4 ↪ Fin n, (Matrix.of fun i => p (e i)).det ≠ 0 := by
  classical
  have hq : qminor f ≠ 0 := by
    intro h
    have H := eval_qminor (Function.extend f sample 0) f
    simp only [h, map_zero, f.injective.extend_apply] at H
    exact sample_det H.symm
  have hm (e : Fin 4 ↪ Fin n) : minor e ≠ 0 := by
    intro h
    let rows : Fin 4 → Point := (1 : Matrix (Fin 4) (Fin 4) ℂ)
    have H := eval_minor (Function.extend e rows 0) e
    simp only [h, map_zero, e.injective.extend_apply] at H
    change (0 : ℂ) = (1 : Matrix (Fin 4) (Fin 4) ℂ).det at H
    simp at H
  let F := qminor f * ∏ e : Fin 4 ↪ Fin n, minor e
  have hF : F ≠ 0 := mul_ne_zero hq (Finset.prod_ne_zero_iff.mpr fun e _ => hm e)
  obtain ⟨x, hx⟩ : ∃ x, eval x F ≠ 0 := by
    by_contra! h
    exact hF (MvPolynomial.funext fun x => by rw [h, map_zero])
  let p : Fin n → Point := Function.curry x
  change eval (Function.uncurry p) F ≠ 0 at hx
  simp only [F, map_mul, map_prod, eval_minor, eval_qminor, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at hx
  exact ⟨p, hx⟩

end GeneralPoints326146

namespace GeneralPoints326146

variable {n : ℕ} {p : Fin n → Point}

private lemma three (hn : 3 ≤ n) (p : Fin n → Point) : hasPlane p 3 := by
  let e : Fin 3 ↪ Fin n := Fin.castLEEmb hn
  let A : Matrix (Fin 3) (Fin 4) ℂ := Matrix.of fun i => p (e i)
  have h : ¬ Function.Injective A.mulVecLin := by
    intro hi
    have := LinearMap.finrank_le_finrank_of_injective hi
    simp at this
  unfold Function.Injective at h
  push Not at h
  obtain ⟨a,b,hab,hne⟩ := h
  refine ⟨Finset.univ.map e, a - b, by simp, sub_ne_zero.mpr hne, ?_⟩
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  have hz : A.mulVecLin (a - b) = 0 := by rw [map_sub, hab, sub_self]
  exact congrFun hz j

private lemma pairRows (hn : 4 ≤ n)
    (hm : ∀ e : Fin 4 ↪ Fin n, (Matrix.of fun i => p (e i)).det ≠ 0)
    (i j : Fin n) : p i ≠ 0 ∧ ∀ a : ℂ, p i = a • p j → i = j := by
  obtain ⟨s, hs, _, hc⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ ({i,j} : Finset (Fin n)))
    (n := 4) (by by_cases h : i = j <;> simp [h]) (by simpa using hn)
  let e := s.orderEmbOfFin hc
  have li : LinearIndependent ℂ (fun k => p (e k)) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (hm e.toEmbedding)
  have hr : Set.range e = (s : Set (Fin n)) := s.range_orderEmbOfFin hc
  obtain ⟨u, hu⟩ : i ∈ Set.range e := by rw [hr]; exact hs (by simp)
  obtain ⟨v, hv⟩ : j ∈ Set.range e := by rw [hr]; exact hs (by simp)
  rw [← hu, ← hv]
  refine ⟨li.ne_zero u, fun a h => congrArg e ?_⟩
  exact li.eq_of_smul_apply_eq_smul_apply 1 a u v one_ne_zero (by simpa using h)

end GeneralPoints326146

open GeneralPoints326146

theorem OMA.solution : type_of% @OMA.S_mo_326146_c2.main := by
  intro d
  constructor
  · intro n p hp
    have := hp.1
    exact three (by omega) p
  intro N
  let n := N + 3 * d + 10 + 4 ^ d
  have hbase : N + 3 * d + 10 ≤ n := Nat.le_add_right _ _
  have hn : 10 ≤ n := by omega
  let f : Fin 10 ↪ Fin n := Fin.castLEEmb hn
  obtain ⟨p, hq, hm⟩ := generic f
  have hp := pairRows (by omega) hm
  refine ⟨n, p, by omega, ⟨by omega, fun i => (hp i i).1,
    fun i j => (hp i j).2, ?_, ?_⟩, ?_⟩
  · intro hs
    have h := LinearMap.finrank_le_finrank_of_surjective hs
    simp only [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin] at h
    unfold n at h
    omega
  · intro c hc
    apply Matrix.mulVec_injective_of_det_ne_zero hq
    rw [Matrix.mulVec_zero]
    exact funext fun i => hc (f i)
  · rintro ⟨Z, a, hz, ha, h⟩
    obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq hz
    apply ha
    apply Matrix.mulVec_injective_of_det_ne_zero (hm (s.orderEmbOfFin hc).toEmbedding)
    rw [Matrix.mulVec_zero]
    exact funext fun i => h _ (hs (s.orderEmbOfFin_mem hc i))
