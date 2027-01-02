import OMAStatements.S_mo_148677_c2

open OMA.S_mo_148677_c2 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_148677_c2.main := by
  intro F _ n G h
  let H := G⁻¹
  have hg (x : Fin n → F) : G.mulVec (H.mulVec x) = x := by
    rw [mulVec_mulVec, show G * H = 1 from mul_nonsing_inv G (Matrix.isUnit_iff_isUnit_det G |>.mp h), one_mulVec]
  have hh (x : Fin n → F) : H.mulVec (G.mulVec x) = x := by
    rw [mulVec_mulVec, show H * G = 1 from nonsing_inv_mul G (Matrix.isUnit_iff_isUnit_det G |>.mp h), one_mulVec]
  let C := fun i j k : Fin n => ∑ t, G i t * (H t j * H t k)
  have hc : represents G C := by
    intro a b i
    conv_lhs =>
      rw [← hh a, ← hh b]
    generalize G.mulVec a = x
    generalize G.mulVec b = y
    simp only [C, mulVec, dotProduct, Pi.mul_apply, Finset.sum_mul, Finset.mul_sum]
    conv_rhs =>
      arg 2
      ext j
      rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have unique (L) (hl : represents G L) : L = C := by
    funext i j k
    let e := fun u v : Fin n => if v = u then (1 : F) else 0
    have eq := hl (H.mulVec (e j)) (H.mulVec (e k)) i
    rw [hg, hg] at eq
    simpa [C, e, mulVec, dotProduct, mul_ite, ite_mul] using eq.symm
  refine ⟨⟨C, hc, unique⟩, ?_, ?_⟩
  · intro allowed
    constructor
    · rintro ⟨L, hl, hz⟩
      rw [unique L hl] at hz
      exact hz
    · exact fun hz => ⟨C, hc, hz⟩
  · intro s
    let d := fun u v : Fin n => if v = u then s else 0
    have hd (u t : Fin n) : H.mulVec (d u) t = s * H t u := by
      simp [mulVec, dotProduct, d, mul_ite, mul_comm]
    let p := fun j k t : Fin n => H t j * H t k
    constructor
    · intro hl t j k
      have eq : d (j + k) = G.mulVec (p j k) := by
        funext i
        exact congrFun (congrFun (congrFun (unique _ hl) i) j) k
      change p j k t = s * H t (j + k)
      rw [← hd, eq, hh]
    · intro hp
      suffices (fun i j k => d (j + k) i) = C by
        rw [this]
        exact hc
      funext i j k
      have eq : p j k = H.mulVec (d (j + k)) := by
        funext t
        rw [hd]
        exact hp t j k
      change d (j + k) i = G.mulVec (p j k) i
      rw [eq, hg]
