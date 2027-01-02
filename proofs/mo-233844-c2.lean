import OMAStatements.S_mo_233844_c2
import Mathlib

namespace W2_233844

variable {F : Type} [Field F]

def vec : Option F → (Fin 2 → F)
  | none => ![0, 1]
  | some a => ![1, a]

theorem vec_ind (i j : Option F) (hij : i ≠ j) : LinearIndependent F ![vec i, vec j] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  rcases i with _ | a <;> rcases j with _ | b
  · exact absurd rfl hij
  · simp [vec] at h0 h1
    subst h0; simp at h1; exact ⟨h1, rfl⟩
  · simp [vec] at h0 h1
    subst h0; simp at h1; exact ⟨rfl, h1⟩
  · simp [vec] at h0 h1
    have hab : a ≠ b := fun h => hij (h ▸ rfl)
    have ht : t = -s := by linear_combination h0
    subst ht
    have : s * (a - b) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · subst h; simp
    · exact absurd (sub_eq_zero.1 h) hab

theorem dep {x y : Fin 2 → F} (h : LinearIndependent F ![x, y]) (s t : F)
    (h0 : s * x 0 + t * y 0 = 0) (h1 : s * x 1 + t * y 1 = 0) : s = 0 ∧ t = 0 := by
  rw [LinearIndependent.pair_iff] at h
  apply h
  ext k; fin_cases k <;> simpa

end W2_233844

theorem OMA.solution : type_of% @OMA.S_mo_233844_c2.main := by
  intro F _ _
  refine ⟨⟨W2_233844.vec, W2_233844.vec_ind⟩, ?_⟩
  intro ι _ v hv
  classical
  let φ : ι → Option F := fun i => if v i 0 = 0 then none else some (v i 1 / v i 0)
  have hφ : Function.Injective φ := by
    intro i j hij
    by_contra hne
    have hI := hv i j hne
    simp only [φ] at hij
    split_ifs at hij with hi hj hj
    · by_cases hi1 : v i 1 = 0
      · have := W2_233844.dep hI 1 0 (by simp [hi]) (by simp [hi1])
        simp at this
      · have := W2_233844.dep hI (v j 1) (-(v i 1)) (by simp [hi, hj]) (by ring)
        exact hi1 (neg_eq_zero.1 this.2)
    · have e := Option.some.inj hij
      have := W2_233844.dep hI (v j 0) (-(v i 0)) (by ring) (by
        field_simp at e; linear_combination e)
      exact hi (neg_eq_zero.1 this.2)
  have := Fintype.card_le_of_injective φ hφ
  simpa using this
