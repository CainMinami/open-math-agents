import OMAStatements.S_arxiv_2610_38287_c2

namespace Lane_arxiv_2610_38287_c2

open OMA.S_arxiv_2610_38287_c2

theorem rounded_even (b : Bool) {s : ℤ} (hs : s % 2 = 0) : roundedMidpoint b s = s / 2 := by
  simp only [roundedMidpoint]
  rw [if_pos (Or.inl hs)]


end Lane_arxiv_2610_38287_c2

open Lane_arxiv_2610_38287_c2 OMA.S_arxiv_2610_38287_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_38287_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    simp only [roundedMidpoint, decide_eq_true_eq, decide_eq_false_iff_not]
    split_ifs <;> omega
  · intro s
    simp only [roundedMidpoint, decide_eq_true_eq, decide_eq_false_iff_not]
    constructor <;> (split_ifs <;> omega)
  · rintro n f ⟨g, hUJ, hg⟩ x y hxy
    have hmid : ∀ b : Bool, (fun i => roundedMidpoint b (2 * x i + 2 * y i))
        = (fun i : Fin n => x i + y i) := by
      intro b
      funext i
      rw [rounded_even b (by omega)]
      omega
    have hstep := hUJ (fun i => 2 * x i) (fun i => 2 * y i)
    rw [hmid true, hmid false, hg x, hg y] at hstep
    have hpt : (fun i => 2 * ((x i + y i) / 2)) = (fun i : Fin n => x i + y i) := by
      funext i
      have : (2 : ℤ) ∣ (x i + y i) := Int.dvd_of_emod_eq_zero (hxy i)
      exact Int.mul_ediv_cancel' this
    have hf : f (fun i => (x i + y i) / 2) = g (fun i : Fin n => x i + y i) := by
      rw [← hg (fun i => (x i + y i) / 2), hpt]
    rw [hf]
    exact hstep

