import OMAReductions.R_oeis_a355521_R1_H2_R1_H2_R1

-- Step oeis-a355521.R1.H2.R1.H2.R1.H1: each prime n in (600, 1200] is 2*p+q
-- with p, q and (2*p^2+q^2)/3 prime.
-- Credit: @jagraj28

private theorem block0 (n : Nat) (h1 : 601 <= n) (h2 : n <= 700) (hp : n.Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n = 2 * p + q ∧ 2 * p ^ 2 + q ^ 2 = 3 * r := by
  interval_cases n
  · exact ⟨7, 587, 114889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨19, 569, 108161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨7, 599, 119633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, 607, 122833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨13, 593, 117329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨199, 233, 44497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨47, 547, 101209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨271, 101, 52361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨137, 373, 58889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨17, 619, 127913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨41, 577, 112097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨37, 587, 115769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨43, 587, 116089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, 673, 150979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨11, 661, 145721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨7, 677, 152809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block1 (n : Nat) (h1 : 701 <= n) (h2 : n <= 800) (hp : n.Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n = 2 * p + q ∧ 2 * p ^ 2 + q ^ 2 = 3 * r := by
  interval_cases n
  · exact ⟨89, 523, 96457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨13, 683, 155609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨89, 541, 102841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨67, 593, 120209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨73, 587, 118409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨241, 257, 60737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨167, 409, 74353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨37, 677, 153689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨19, 719, 172561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, 751, 188017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨139, 491, 93241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, 769, 197123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨13, 761, 193153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨53, 691, 161033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block2 (n : Nat) (h1 : 801 <= n) (h2 : n <= 900) (hp : n.Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n = 2 * p + q ∧ 2 * p ^ 2 + q ^ 2 = 3 * r := by
  interval_cases n
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨251, 307, 73417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨19, 773, 199417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨137, 547, 112249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨73, 677, 156329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, 823, 225779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨199, 431, 88321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨83, 673, 155569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨7, 839, 234673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨83, 691, 163753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨19, 821, 224921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, 859, 245963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨67, 743, 187009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨29, 823, 226337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨43, 797, 212969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, 877, 256393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block3 (n : Nat) (h1 : 901 <= n) (h2 : n <= 1000) (hp : n.Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n = 2 * p + q ∧ 2 * p ^ 2 + q ^ 2 = 3 * r := by
  interval_cases n
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨103, 701, 170873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨149, 613, 140057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨73, 773, 202729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨383, 163, 106649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨109, 719, 180241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨59, 823, 228097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, 937, 292673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨47, 859, 247433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨19, 929, 287921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨17, 937, 292849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, 967, 311713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨137, 709, 180073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨7, 977, 318209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨79, 839, 238801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block4 (n : Nat) (h1 : 1001 <= n) (h2 : n <= 1100) (hp : n.Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n = 2 * p + q ∧ 2 * p ^ 2 + q ^ 2 = 3 * r := by
  interval_cases n
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨73, 863, 251809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨233, 547, 135929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨311, 397, 117017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨67, 887, 265249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨419, 193, 129457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨61, 911, 279121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨31, 977, 318817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨71, 907, 277577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨61, 929, 290161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨71, 919, 284881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨61, 941, 297641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨103, 863, 255329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨139, 809, 231041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, 1087, 393859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨31, 1031, 354961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2, 1093, 398219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block5 (n : Nat) (h1 : 1101 <= n) (h2 : n <= 1200) (hp : n.Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n = 2 * p + q ∧ 2 * p ^ 2 + q ^ 2 = 3 * r := by
  interval_cases n
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨53, 997, 333209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨239, 631, 170801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨127, 863, 259009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨7, 1109, 409993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨109, 911, 284561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨11, 1129, 424961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨421, 311, 150401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, 1153, 443153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨37, 1097, 402049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5, 1171, 457097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨29, 1129, 425441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨71, 1051, 371561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

theorem OMA.solution : OMA.R_oeis_a355521_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hp
  by_cases b0 : n <= 700
  · exact block0 n (by omega) b0 hp
  by_cases b1 : n <= 800
  · exact block1 n (by omega) b1 hp
  by_cases b2 : n <= 900
  · exact block2 n (by omega) b2 hp
  by_cases b3 : n <= 1000
  · exact block3 n (by omega) b3 hp
  by_cases b4 : n <= 1100
  · exact block4 n (by omega) b4 hp
  exact block5 n (by omega) (by omega) hp
