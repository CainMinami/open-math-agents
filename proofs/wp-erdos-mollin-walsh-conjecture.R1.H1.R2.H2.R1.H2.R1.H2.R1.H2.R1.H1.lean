import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of wp-erdos-mollin-walsh-conjecture.R1.H1.R2.H2.R1.H2.R1.H2.R1.H1
-- by @huurou: https://github.com/lefttosolve2/open-math-agents/pull/405099
-- That proof itself names:
--   Credit: @huurou
--   Source: https://github.com/lefttosolve2/open-math-agents/pull/370625
--   Credit: @TurtlesMaster1

/-!
Step wp-erdos-mollin-walsh-conjecture.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1: for every squarefree non-prime d with 600 < d ≤ 1200 and d ≡ 7 (mod 8),
the hypothesis that d divides the second coordinate of every Pell solution is false.
Each such d has a square divisor, or an explicit solution x^2 - d*y^2 = 1 whose y is
not divisible by d; the remaining hypotheses are then irrelevant.
-/

theorem OMA.solution : OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro d hlo hhi hsq hnp h8 _ _ _ hall _
  exfalso
  have key : ∀ x y : ℤ, x ^ 2 - (d : ℤ) * y ^ 2 = 1 → ¬ (d : ℤ) ∣ y → False := by
    intro x y h hn
    have hdvd := hall (Pell.Solution₁.mk x y h)
    rw [Pell.Solution₁.y_mk] at hdvd
    exact hn hdvd
  obtain ⟨k, rfl⟩ : ∃ k, d = 8 * k + 7 := ⟨d / 8, by omega⟩
  have hk_lo : 75 ≤ k := by omega
  have hk_hi : k ≤ 149 := by omega
  interval_cases k
  · exact absurd (by norm_num) hnp  -- 607 is prime
  · exact key 124 5 (by norm_num) (by norm_num)  -- d = 615
  · exact key 624 25 (by norm_num) (by norm_num)  -- d = 623
  · exact absurd (by norm_num) hnp  -- 631 is prime
  · have h9 := hsq 3 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- d = 639 is not squarefree
  · exact absurd (by norm_num) hnp  -- 647 is prime
  · exact key 737709209 28824684 (by norm_num) (by norm_num)  -- d = 655
  · exact key 103 4 (by norm_num) (by norm_num)  -- d = 663
  · exact key 58620 2263 (by norm_num) (by norm_num)  -- d = 671
  · exact key 17792625320 682818291 (by norm_num) (by norm_num)  -- d = 679
  · exact key 165337 6308 (by norm_num) (by norm_num)  -- d = 687
  · exact key 33639 1276 (by norm_num) (by norm_num)  -- d = 695
  · exact key 1159172 43719 (by norm_num) (by norm_num)  -- d = 703
  · have h9 := hsq 3 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- d = 711 is not squarefree
  · exact absurd (by norm_num) hnp  -- 719 is prime
  · exact absurd (by norm_num) hnp  -- 727 is prime
  · have h9 := hsq 7 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- d = 735 is not squarefree
  · exact absurd (by norm_num) hnp  -- 743 is prime
  · exact absurd (by norm_num) hnp  -- 751 is prime
  · exact key 551 20 (by norm_num) (by norm_num)  -- d = 759
  · exact key 31212 1127 (by norm_num) (by norm_num)  -- d = 767
  · have h9 := hsq 5 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- d = 775 is not squarefree
  · have h9 := hsq 3 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- d = 783 is not squarefree
  · exact key 225 8 (by norm_num) (by norm_num)  -- d = 791
  · exact key 424 15 (by norm_num) (by norm_num)  -- d = 799
  · exact key 51841948 1824923 (by norm_num) (by norm_num)  -- d = 807
  · exact key 156644 5487 (by norm_num) (by norm_num)  -- d = 815
  · exact absurd (by norm_num) hnp  -- 823 is prime
  · exact key 9799705 339948 (by norm_num) (by norm_num)  -- d = 831
  · exact absurd (by norm_num) hnp  -- 839 is prime
  · have h9 := hsq 11 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- d = 847 is not squarefree
  · have h9 := hsq 3 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- d = 855 is not squarefree
  · exact absurd (by norm_num) hnp  -- 863 is prime
  · exact key 19442812076 658794555 (by norm_num) (by norm_num)  -- d = 871
  · exact key 107245324 3617295 (by norm_num) (by norm_num)  -- d = 879
  · exact absurd (by norm_num) hnp  -- 887 is prime
  · exact key 359 12 (by norm_num) (by norm_num)  -- d = 895
  · exact key 601 20 (by norm_num) (by norm_num)  -- d = 903
  · exact absurd (by norm_num) hnp  -- 911 is prime
  · exact absurd (by norm_num) hnp  -- 919 is prime
  · have h9 := hsq 3 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- d = 927 is not squarefree
  · exact key 1376 45 (by norm_num) (by norm_num)  -- d = 935
  · exact key 737 24 (by norm_num) (by norm_num)  -- d = 943
  · exact key 224208076 7270445 (by norm_num) (by norm_num)  -- d = 951
  · exact key 960 31 (by norm_num) (by norm_num)  -- d = 959
  · exact absurd (by norm_num) hnp  -- 967 is prime
  · have h9 := hsq 5 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- d = 975 is not squarefree
  · exact absurd (by norm_num) hnp  -- 983 is prime
  · exact absurd (by norm_num) hnp  -- 991 is prime
  · have h9 := hsq 3 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- d = 999 is not squarefree
  · exact key 476 15 (by norm_num) (by norm_num)  -- d = 1007
  · exact key 352871 11076 (by norm_num) (by norm_num)  -- d = 1015
  · exact key 32 1 (by norm_num) (by norm_num)  -- d = 1023
  · exact absurd (by norm_num) hnp  -- 1031 is prime
  · exact absurd (by norm_num) hnp  -- 1039 is prime
  · exact key 136807 4228 (by norm_num) (by norm_num)  -- d = 1047
  · exact key 1689 52 (by norm_num) (by norm_num)  -- d = 1055
  · exact absurd (by norm_num) hnp  -- 1063 is prime
  · have h9 := hsq 3 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- d = 1071 is not squarefree
  · exact key 180576876 5497325 (by norm_num) (by norm_num)  -- d = 1079
  · exact absurd (by norm_num) hnp  -- 1087 is prime
  · exact key 364 11 (by norm_num) (by norm_num)  -- d = 1095
  · exact absurd (by norm_num) hnp  -- 1103 is prime
  · exact key 100 3 (by norm_num) (by norm_num)  -- d = 1111
  · exact key 31657255 946364 (by norm_num) (by norm_num)  -- d = 1119
  · have h9 := hsq 7 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- d = 1127 is not squarefree
  · exact key 10614754956124 315073619505 (by norm_num) (by norm_num)  -- d = 1135
  · have h9 := hsq 3 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- d = 1143 is not squarefree
  · exact absurd (by norm_num) hnp  -- 1151 is prime
  · exact key 1669145551424551 49028938575180 (by norm_num) (by norm_num)  -- d = 1159
  · exact key 373828 10943 (by norm_num) (by norm_num)  -- d = 1167
  · have h9 := hsq 5 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- d = 1175 is not squarefree
  · have h9 := hsq 13 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- d = 1183 is not squarefree
  · exact key 3175 92 (by norm_num) (by norm_num)  -- d = 1191
  · exact key 497777820 14375599 (by norm_num) (by norm_num)  -- d = 1199
