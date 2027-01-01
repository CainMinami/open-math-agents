import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H1_R1_H2_R1_H2_R1

/-!
# Pell witnesses for 600 < d ≤ 1200

Writing `d = 8 * i + 7` leaves the indices from 75 through 149. Each row
either exhibits a nontrivial square factor of `d` or gives a Pell point
with `d ∤ Y`. In the latter case no multiple of `d` can be a divisor of `Y`.
-/

-- Credit: @Qwert-ly

namespace EmwPell600

private def Covers (lo hi : ℕ) : Prop :=
  ∀ i : ℕ, lo ≤ i → i < hi → Squarefree (8 * i + 7) →
    ∃ X Y : ℕ, 0 < Y ∧ X ^ 2 = 1 + (8 * i + 7) * Y ^ 2 ∧ Y % (8 * i + 7) ≠ 0

private theorem combineRanges {a b c : ℕ} (left : Covers a b) (right : Covers b c) :
    Covers a c := by
  intro i hlo hhi
  rcases lt_or_ge i b with h | h
  · exact left i hlo h
  · exact right i h hhi

private theorem pellRow (i X Y : ℕ)
    (h : 0 < Y ∧ X ^ 2 = 1 + (8 * i + 7) * Y ^ 2 ∧ Y % (8 * i + 7) ≠ 0) :
    Covers i (i + 1) := by
  intro j hlo hhi _
  have hj : j = i := by omega
  subst j
  exact ⟨X, Y, h⟩

private theorem squareRow (i p : ℕ) (h : p ≠ 1 ∧ p * p ∣ 8 * i + 7) :
    Covers i (i + 1) := by
  intro j hlo hhi hsf
  have hj : j = i := by omega
  subst j
  exact (h.1 (Nat.isUnit_iff.mp (hsf p h.2))).elim

private theorem block75 : Covers 75 84 :=
  combineRanges
    (combineRanges
      (combineRanges
        (pellRow 75 164076033968 6659640783 (by decide +kernel))
        (pellRow 76 124 5 (by decide +kernel)))
      (combineRanges
        (pellRow 77 624 25 (by decide +kernel))
        (pellRow 78 48961575312998650035560 1949129537575151036427 (by decide +kernel))))
    (combineRanges
      (combineRanges
        (squareRow 79 3 (by decide +kernel))
        (pellRow 80 120187368 4725053 (by decide +kernel)))
      (combineRanges
        (pellRow 81 737709209 28824684 (by decide +kernel))
        (combineRanges
          (pellRow 82 103 4 (by decide +kernel))
          (pellRow 83 58620 2263 (by decide +kernel)))))

private theorem block84 : Covers 84 93 :=
  combineRanges
    (combineRanges
      (combineRanges
        (pellRow 84 17792625320 682818291 (by decide +kernel))
        (pellRow 85 165337 6308 (by decide +kernel)))
      (combineRanges
        (pellRow 86 33639 1276 (by decide +kernel))
        (pellRow 87 1159172 43719 (by decide +kernel))))
    (combineRanges
      (combineRanges
        (squareRow 88 3 (by decide +kernel))
        (pellRow 89 403480310400 15047276489 (by decide +kernel)))
      (combineRanges
        (pellRow 90 728 27 (by decide +kernel))
        (combineRanges
          (squareRow 91 7 (by decide +kernel))
          (pellRow 92 714024 26195 (by decide +kernel)))))

private theorem block93 : Covers 93 103 :=
  combineRanges
    (combineRanges
      (combineRanges
        (pellRow 93 7293318466794882424418960 266136970677206024456793 (by decide +kernel))
        (pellRow 94 551 20 (by decide +kernel)))
      (combineRanges
        (pellRow 95 31212 1127 (by decide +kernel))
        (combineRanges
          (squareRow 96 5 (by decide +kernel))
          (squareRow 97 3 (by decide +kernel)))))
    (combineRanges
      (combineRanges
        (pellRow 98 225 8 (by decide +kernel))
        (pellRow 99 424 15 (by decide +kernel)))
      (combineRanges
        (pellRow 100 51841948 1824923 (by decide +kernel))
        (combineRanges
          (pellRow 101 156644 5487 (by decide +kernel))
          (pellRow 102 235170474903644006168 8197527430497636651 (by decide +kernel)))))

private theorem block103 : Covers 103 112 :=
  combineRanges
    (combineRanges
      (combineRanges
        (pellRow 103 9799705 339948 (by decide +kernel))
        (pellRow 104 840 29 (by decide +kernel)))
      (combineRanges
        (squareRow 105 11 (by decide +kernel))
        (squareRow 106 3 (by decide +kernel))))
    (combineRanges
      (combineRanges
        (pellRow 107 18524026608 630565199 (by decide +kernel))
        (pellRow 108 19442812076 658794555 (by decide +kernel)))
      (combineRanges
        (pellRow 109 107245324 3617295 (by decide +kernel))
        (combineRanges
          (pellRow 110 469224 15755 (by decide +kernel))
          (pellRow 111 359 12 (by decide +kernel)))))

private theorem block112 : Covers 112 121 :=
  combineRanges
    (combineRanges
      (combineRanges
        (pellRow 112 601 20 (by decide +kernel))
        (pellRow 113 371832584927520 12319363142953 (by decide +kernel)))
      (combineRanges
        (pellRow 114 4481603010937119451551263720 147834442396536759781499589 (by decide +kernel))
        (squareRow 115 3 (by decide +kernel))))
    (combineRanges
      (combineRanges
        (pellRow 116 1376 45 (by decide +kernel))
        (pellRow 117 737 24 (by decide +kernel)))
      (combineRanges
        (pellRow 118 224208076 7270445 (by decide +kernel))
        (combineRanges
          (pellRow 119 960 31 (by decide +kernel))
          (pellRow 120 4649532557817485528 149518887194649693 (by decide +kernel)))))

private theorem block121 : Covers 121 131 :=
  combineRanges
    (combineRanges
      (combineRanges
        (squareRow 121 5 (by decide +kernel))
        (pellRow 122 284088 9061 (by decide +kernel)))
      (combineRanges
        (pellRow 123 379516400906811930638014896080 12055735790331359447442538767 (by decide +kernel))
        (combineRanges
          (squareRow 124 3 (by decide +kernel))
          (pellRow 125 476 15 (by decide +kernel)))))
    (combineRanges
      (combineRanges
        (pellRow 126 352871 11076 (by decide +kernel))
        (pellRow 127 32 1 (by decide +kernel)))
      (combineRanges
        (pellRow 128 651737448664200 20297537082877 (by decide +kernel))
        (combineRanges
          (pellRow 129 493194634979076339348637520 15300674275156671864306921 (by decide +kernel))
          (pellRow 130 136807 4228 (by decide +kernel)))))

private theorem block131 : Covers 131 140 :=
  combineRanges
    (combineRanges
      (combineRanges
        (pellRow 131 1689 52 (by decide +kernel))
        (pellRow 132 1745324831097224 53531527412685 (by decide +kernel)))
      (combineRanges
        (squareRow 133 3 (by decide +kernel))
        (pellRow 134 180576876 5497325 (by decide +kernel))))
    (combineRanges
      (combineRanges
        (pellRow 135 1088 33 (by decide +kernel))
        (pellRow 136 364 11 (by decide +kernel)))
      (combineRanges
        (pellRow 137 2346242745024 70645611145 (by decide +kernel))
        (combineRanges
          (pellRow 138 100 3 (by decide +kernel))
          (pellRow 139 31657255 946364 (by decide +kernel)))))

private theorem block140 : Covers 140 150 :=
  combineRanges
    (combineRanges
      (combineRanges
        (squareRow 140 7 (by decide +kernel))
        (pellRow 141 10614754956124 315073619505 (by decide +kernel)))
      (combineRanges
        (squareRow 142 3 (by decide +kernel))
        (combineRanges
          (pellRow 143 65905671840 1942607807 (by decide +kernel))
          (pellRow 144 1669145551424551 49028938575180 (by decide +kernel)))))
    (combineRanges
      (combineRanges
        (pellRow 145 373828 10943 (by decide +kernel))
        (squareRow 146 5 (by decide +kernel)))
      (combineRanges
        (squareRow 147 13 (by decide +kernel))
        (combineRanges
          (pellRow 148 3175 92 (by decide +kernel))
          (pellRow 149 497777820 14375599 (by decide +kernel)))))

private theorem allRows : Covers 75 150 :=
  combineRanges
    (combineRanges
      (combineRanges
        block75
        block84)
      (combineRanges
        block93
        block103))
    (combineRanges
      (combineRanges
        block112
        block121)
      (combineRanges
        block131
        block140))

end EmwPell600

theorem OMA.solution : OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro d hlo hhi hsf hmod _ _
  have hd : 8 * (d / 8) + 7 = d := by omega
  have hw := EmwPell600.allRows (d / 8) (by omega) (by omega)
  rw [hd] at hw
  obtain ⟨X, Y, hy, he, hn⟩ := hw hsf
  refine ⟨X, Y, hy, he, ?_⟩
  intro s z _ hz _ _
  have hdiv : d ∣ Y := dvd_trans (Nat.dvd_mul_right d z) (Nat.mem_divisors.mp hz).1
  exact hn (Nat.mod_eq_zero_of_dvd hdiv)
