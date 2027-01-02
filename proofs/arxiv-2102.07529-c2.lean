import OMAStatements.S_arxiv_2102_07529_c2

open OMA.S_arxiv_2102_07529_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_07529_c2.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [mul, ga]
  · funext i
    fin_cases i <;> norm_num [mul, gb, Pi.neg_apply]
  · funext i
    fin_cases i <;> norm_num [mul, ga, gb]
  · funext i j
    fin_cases i <;> fin_cases j <;> norm_num [split, tens, ga]
  · funext i j
    fin_cases i <;> fin_cases j <;> norm_num [split, tens, gb]
  · intro u v
    rfl
  · intro u
    refine ⟨(u 1 + u 0, -u 0), ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [ga, gb, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul] <;> ring
    · intro p hp
      have h0 := congrFun hp 0
      have h1 := congrFun hp 1
      simp [ga, gb, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul] at h0 h1
      apply Prod.ext
      · change p.1 = u 1 + u 0
        linarith
      · change p.2 = -u 0
        linarith
  · intro t
    constructor
    · intro ht
      have h0 := congrFun ht 0
      have h1 := congrFun ht 1
      simp [merge] at h0 h1
      refine ⟨-t 1 0, -t 0 1, ?_⟩
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [tens, ga, gb, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul] <;>
        first | assumption | linarith
    · rintro ⟨p, q, rfl⟩
      funext i
      fin_cases i <;>
        simp [merge, tens, ga, gb, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul] <;>
        ring
