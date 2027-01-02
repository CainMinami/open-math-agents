import OMAReductions.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Totient factorizations and witnesses for all even inputs from 616 through 1228. -/

namespace EvenCototient

private def Good (n : ℕ) : Prop :=
  n ∉ (([10, 12, 24, 26, 34, 50, 60, 68, 128, 142, 186, 312] : List ℕ) ++
    [18, 66, 88, 120, 122, 140, 200, 204, 206, 264, 272, 294, 302,
    326, 394, 660, 666, 680, 866, 1062, 1322, 1622, 1748, 2222]) →
    ∃ v m : ℕ, Odd v ∧ v < n ∧ (n - v).Prime ∧
      (v - v.totient) + 1 + m * (m + 1) = n

private def Cover (a k : ℕ) : Prop :=
  ∀ i : ℕ, i < k → Good (a + 2*i)

private theorem single (n : ℕ) (hn : Good n) : Cover n 1 := by
  intro i hi
  rw [show i = 0 by omega, Nat.mul_zero, Nat.add_zero]
  exact hn

private theorem join (a k l : ℕ) (h₁ : Cover a k) (h₂ : Cover (a+2*k) l) :
    Cover a (k+l) := by
  intro i hi
  by_cases h : i < k
  · exact h₁ i h
  · rw [show a+2*i = a+2*k+2*(i-k) by omega]
    exact h₂ (i-k) (by omega)

private theorem factor (p a b : ℕ) (hp : p.Prime) (ha : a.totient = b) :
    (p*a).totient = (if p ∣ a then p else p-1) * b := by
  by_cases h : p ∣ a
  · rw [if_pos h, Nat.totient_mul_of_prime_of_dvd hp h, ha]
  · rw [if_neg h, Nat.totient_mul_of_prime_of_not_dvd hp h, ha]

private theorem hit (n v m t : ℕ) (ht : v.totient = t)
    (h : v % 2 = 1 ∧ v < n ∧ (n-v).Prime ∧ v-t+1 + m*(m+1) = n) : Good n := by
  intro _
  exact ⟨v, m, Nat.odd_iff.mpr h.1, h.2.1, h.2.2.1, by rw [ht]; exact h.2.2.2⟩

private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem t13 : Nat.totient 13 = 12 := Nat.totient_prime p13
private theorem t39 : Nat.totient 39 = 24 := factor 3 13 12 p3 t13
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem t11 : Nat.totient 11 = 10 := Nat.totient_prime p11
private theorem t77 : Nat.totient 77 = 60 := factor 7 11 10 p7 t11
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem t17 : Nat.totient 17 = 16 := Nat.totient_prime p17
private theorem t51 : Nat.totient 51 = 32 := factor 3 17 16 p3 t17
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem t5 : Nat.totient 5 = 4 := Nat.totient_prime p5
private theorem t15 : Nat.totient 15 = 8 := factor 3 5 4 p3 t5
private theorem t45 : Nat.totient 45 = 24 := factor 3 15 8 p3 t15
private theorem p113 : Nat.Prime 113 := by norm_num
private theorem t113 : Nat.totient 113 = 112 := Nat.totient_prime p113
private theorem t565 : Nat.totient 565 = 448 := factor 5 113 112 p5 t113
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem t23 : Nat.totient 23 = 22 := Nat.totient_prime p23
private theorem t69 : Nat.totient 69 = 44 := factor 3 23 22 p3 t23
private theorem t3 : Nat.totient 3 = 2 := Nat.totient_prime p3
private theorem t9 : Nat.totient 9 = 6 := factor 3 3 2 p3 t3
private theorem t27 : Nat.totient 27 = 18 := factor 3 9 6 p3 t9
private theorem t81 : Nat.totient 81 = 54 := factor 3 27 18 p3 t27
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem t19 : Nat.totient 19 = 18 := Nat.totient_prime p19
private theorem t209 : Nat.totient 209 = 180 := factor 11 19 18 p11 t19
private theorem t25 : Nat.totient 25 = 20 := factor 5 5 4 p5 t5
private theorem t125 : Nat.totient 125 = 100 := factor 5 25 20 p5 t25
private theorem t625 : Nat.totient 625 = 500 := factor 5 125 100 p5 t125
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem t31 : Nat.totient 31 = 30 := Nat.totient_prime p31
private theorem t93 : Nat.totient 93 = 60 := factor 3 31 30 p3 t31
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem t29 : Nat.totient 29 = 28 := Nat.totient_prime p29
private theorem t203 : Nat.totient 203 = 168 := factor 7 29 28 p7 t29
private theorem t217 : Nat.totient 217 = 180 := factor 7 31 30 p7 t31
private theorem t33 : Nat.totient 33 = 20 := factor 3 11 10 p3 t11
private theorem t99 : Nat.totient 99 = 60 := factor 3 33 20 p3 t33
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem t37 : Nat.totient 37 = 36 := Nat.totient_prime p37
private theorem t185 : Nat.totient 185 = 144 := factor 5 37 36 p5 t37
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem t41 : Nat.totient 41 = 40 := Nat.totient_prime p41
private theorem t123 : Nat.totient 123 = 80 := factor 3 41 40 p3 t41
private theorem p181 : Nat.Prime 181 := by norm_num
private theorem t181 : Nat.totient 181 = 180 := Nat.totient_prime p181
private theorem t543 : Nat.totient 543 = 360 := factor 3 181 180 p3 t181
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem t43 : Nat.totient 43 = 42 := Nat.totient_prime p43
private theorem t215 : Nat.totient 215 = 168 := factor 5 43 42 p5 t43
private theorem t7 : Nat.totient 7 = 6 := Nat.totient_prime p7
private theorem t49 : Nat.totient 49 = 42 := factor 7 7 6 p7 t7
private theorem t343 : Nat.totient 343 = 294 := factor 7 49 42 p7 t49
private theorem t473 : Nat.totient 473 = 420 := factor 11 43 42 p11 t43
private theorem t121 : Nat.totient 121 = 110 := factor 11 11 10 p11 t11
private theorem t289 : Nat.totient 289 = 272 := factor 17 17 16 p17 t17
private theorem t85 : Nat.totient 85 = 64 := factor 5 17 16 p5 t17
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem t71 : Nat.totient 71 = 70 := Nat.totient_prime p71
private theorem t213 : Nat.totient 213 = 140 := factor 3 71 70 p3 t71
private theorem t243 : Nat.totient 243 = 162 := factor 3 81 54 p3 t81
private theorem t253 : Nat.totient 253 = 220 := factor 11 23 22 p11 t23
private theorem p131 : Nat.Prime 131 := by norm_num
private theorem t131 : Nat.totient 131 = 130 := Nat.totient_prime p131
private theorem t393 : Nat.totient 393 = 260 := factor 3 131 130 p3 t131
private theorem t117 : Nat.totient 117 = 72 := factor 3 39 24 p3 t39
private theorem t351 : Nat.totient 351 = 216 := factor 3 117 72 p3 t117
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem t83 : Nat.totient 83 = 82 := Nat.totient_prime p83
private theorem t581 : Nat.totient 581 = 492 := factor 7 83 82 p7 t83
private theorem p137 : Nat.Prime 137 := by norm_num
private theorem t137 : Nat.totient 137 = 136 := Nat.totient_prime p137
private theorem t411 : Nat.totient 411 = 272 := factor 3 137 136 p3 t137
private theorem t205 : Nat.totient 205 = 160 := factor 5 41 40 p5 t41
private theorem t385 : Nat.totient 385 = 240 := factor 5 77 60 p5 t77
private theorem t279 : Nat.totient 279 = 180 := factor 3 93 60 p3 t93
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem t47 : Nat.totient 47 = 46 := Nat.totient_prime p47
private theorem t235 : Nat.totient 235 = 184 := factor 5 47 46 p5 t47
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem t53 : Nat.totient 53 = 52 := Nat.totient_prime p53
private theorem t159 : Nat.totient 159 = 104 := factor 3 53 52 p3 t53
private theorem t21 : Nat.totient 21 = 12 := factor 3 7 6 p3 t7
private theorem t169 : Nat.totient 169 = 156 := factor 13 13 12 p13 t13
private theorem t297 : Nat.totient 297 = 180 := factor 3 99 60 p3 t99
private theorem t91 : Nat.totient 91 = 72 := factor 7 13 12 p7 t13
private theorem t35 : Nat.totient 35 = 24 := factor 5 7 6 p5 t7
private theorem t105 : Nat.totient 105 = 48 := factor 3 35 24 p3 t35
private theorem t315 : Nat.totient 315 = 144 := factor 3 105 48 p3 t105
private theorem t529 : Nat.totient 529 = 506 := factor 23 23 22 p23 t23
private theorem p127 : Nat.Prime 127 := by norm_num
private theorem t127 : Nat.totient 127 = 126 := Nat.totient_prime p127
private theorem t381 : Nat.totient 381 = 252 := factor 3 127 126 p3 t127
private theorem t161 : Nat.totient 161 = 132 := factor 7 23 22 p7 t23
private theorem t87 : Nat.totient 87 = 56 := factor 3 29 28 p3 t29
private theorem t299 : Nat.totient 299 = 264 := factor 13 23 22 p13 t23
private theorem t377 : Nat.totient 377 = 336 := factor 13 29 28 p13 t29
private theorem t259 : Nat.totient 259 = 216 := factor 7 37 36 p7 t37
private theorem t287 : Nat.totient 287 = 240 := factor 7 41 40 p7 t41
private theorem p199 : Nat.Prime 199 := by norm_num
private theorem t199 : Nat.totient 199 = 198 := Nat.totient_prime p199
private theorem t597 : Nat.totient 597 = 396 := factor 3 199 198 p3 t199
private theorem t425 : Nat.totient 425 = 320 := factor 5 85 64 p5 t85
private theorem p107 : Nat.Prime 107 := by norm_num
private theorem t107 : Nat.totient 107 = 106 := Nat.totient_prime p107
private theorem t535 : Nat.totient 535 = 424 := factor 5 107 106 p5 t107
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem t59 : Nat.totient 59 = 58 := Nat.totient_prime p59
private theorem t177 : Nat.totient 177 = 116 := factor 3 59 58 p3 t59
private theorem t65 : Nat.totient 65 = 48 := factor 5 13 12 p5 t13
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem t73 : Nat.totient 73 = 72 := Nat.totient_prime p73
private theorem t511 : Nat.totient 511 = 432 := factor 7 73 72 p7 t73
private theorem t729 : Nat.totient 729 = 486 := factor 3 243 162 p3 t243
private theorem t129 : Nat.totient 129 = 84 := factor 3 43 42 p3 t43
private theorem t407 : Nat.totient 407 = 360 := factor 11 37 36 p11 t37
private theorem p103 : Nat.Prime 103 := by norm_num
private theorem t103 : Nat.totient 103 = 102 := Nat.totient_prime p103
private theorem t309 : Nat.totient 309 = 204 := factor 3 103 102 p3 t103
private theorem p109 : Nat.Prime 109 := by norm_num
private theorem t109 : Nat.totient 109 = 108 := Nat.totient_prime p109
private theorem t545 : Nat.totient 545 = 432 := factor 5 109 108 p5 t109
private theorem t147 : Nat.totient 147 = 84 := factor 3 49 42 p3 t49
private theorem t413 : Nat.totient 413 = 348 := factor 7 59 58 p7 t59
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem t61 : Nat.totient 61 = 60 := Nat.totient_prime p61
private theorem t427 : Nat.totient 427 = 360 := factor 7 61 60 p7 t61
private theorem p173 : Nat.Prime 173 := by norm_num
private theorem t173 : Nat.totient 173 = 172 := Nat.totient_prime p173
private theorem t519 : Nat.totient 519 = 344 := factor 3 173 172 p3 t173
private theorem t55 : Nat.totient 55 = 40 := factor 5 11 10 p5 t11
private theorem t219 : Nat.totient 219 = 144 := factor 3 73 72 p3 t73
private theorem t497 : Nat.totient 497 = 420 := factor 7 71 70 p7 t71
private theorem t187 : Nat.totient 187 = 160 := factor 11 17 16 p11 t17
private theorem t249 : Nat.totient 249 = 164 := factor 3 83 82 p3 t83
private theorem t145 : Nat.totient 145 = 112 := factor 5 29 28 p5 t29
private theorem t75 : Nat.totient 75 = 40 := factor 3 25 20 p3 t25
private theorem t837 : Nat.totient 837 = 540 := factor 3 279 180 p3 t279
private theorem t391 : Nat.totient 391 = 352 := factor 17 23 22 p17 t23
private theorem p251 : Nat.Prime 251 := by norm_num
private theorem t251 : Nat.totient 251 = 250 := Nat.totient_prime p251
private theorem t753 : Nat.totient 753 = 500 := factor 3 251 250 p3 t251
private theorem p101 : Nat.Prime 101 := by norm_num
private theorem t101 : Nat.totient 101 = 100 := Nat.totient_prime p101
private theorem t303 : Nat.totient 303 = 200 := factor 3 101 100 p3 t101
private theorem t245 : Nat.totient 245 = 168 := factor 5 49 42 p5 t49
private theorem t735 : Nat.totient 735 = 336 := factor 3 245 168 p3 t245
private theorem t515 : Nat.totient 515 = 408 := factor 5 103 102 p5 t103
private theorem t517 : Nat.totient 517 = 460 := factor 11 47 46 p11 t47
private theorem t539 : Nat.totient 539 = 420 := factor 7 77 60 p7 t77
private theorem p179 : Nat.Prime 179 := by norm_num
private theorem t179 : Nat.totient 179 = 178 := Nat.totient_prime p179
private theorem t537 : Nat.totient 537 = 356 := factor 3 179 178 p3 t179
private theorem t143 : Nat.totient 143 = 120 := factor 11 13 12 p11 t13
private theorem t841 : Nat.totient 841 = 812 := factor 29 29 28 p29 t29
private theorem p197 : Nat.Prime 197 := by norm_num
private theorem t197 : Nat.totient 197 = 196 := Nat.totient_prime p197
private theorem t591 : Nat.totient 591 = 392 := factor 3 197 196 p3 t197
private theorem t155 : Nat.totient 155 = 120 := factor 5 31 30 p5 t31
private theorem t435 : Nat.totient 435 = 224 := factor 3 145 112 p3 t145
private theorem t321 : Nat.totient 321 = 212 := factor 3 107 106 p3 t107
private theorem t175 : Nat.totient 175 = 120 := factor 5 35 24 p5 t35
private theorem t207 : Nat.totient 207 = 132 := factor 3 69 44 p3 t69
private theorem t621 : Nat.totient 621 = 396 := factor 3 207 132 p3 t207
private theorem t731 : Nat.totient 731 = 672 := factor 17 43 42 p17 t43
private theorem t95 : Nat.totient 95 = 72 := factor 5 19 18 p5 t19
private theorem p257 : Nat.Prime 257 := by norm_num
private theorem t257 : Nat.totient 257 = 256 := Nat.totient_prime p257
private theorem t771 : Nat.totient 771 = 512 := factor 3 257 256 p3 t257
private theorem p311 : Nat.Prime 311 := by norm_num
private theorem t311 : Nat.totient 311 = 310 := Nat.totient_prime p311
private theorem t933 : Nat.totient 933 = 620 := factor 3 311 310 p3 t311
private theorem t111 : Nat.totient 111 = 72 := factor 3 37 36 p3 t37
private theorem t403 : Nat.totient 403 = 360 := factor 13 31 30 p13 t31
private theorem t141 : Nat.totient 141 = 92 := factor 3 47 46 p3 t47
private theorem p223 : Nat.Prime 223 := by norm_num
private theorem t223 : Nat.totient 223 = 222 := Nat.totient_prime p223
private theorem t669 : Nat.totient 669 = 444 := factor 3 223 222 p3 t223
private theorem t371 : Nat.totient 371 = 312 := factor 7 53 52 p7 t53
private theorem p233 : Nat.Prime 233 := by norm_num
private theorem t233 : Nat.totient 233 = 232 := Nat.totient_prime p233
private theorem t699 : Nat.totient 699 = 464 := factor 3 233 232 p3 t233
private theorem t305 : Nat.totient 305 = 240 := factor 5 61 60 p5 t61
private theorem t635 : Nat.totient 635 = 504 := factor 5 127 126 p5 t127
private theorem p313 : Nat.Prime 313 := by norm_num
private theorem t313 : Nat.totient 313 = 312 := Nat.totient_prime p313
private theorem t939 : Nat.totient 939 = 624 := factor 3 313 312 p3 t313
private theorem t805 : Nat.totient 805 = 528 := factor 5 161 132 p5 t161
private theorem t225 : Nat.totient 225 = 120 := factor 3 75 40 p3 t75
private theorem p283 : Nat.Prime 283 := by norm_num
private theorem t283 : Nat.totient 283 = 282 := Nat.totient_prime p283
private theorem t849 : Nat.totient 849 = 564 := factor 3 283 282 p3 t283
private theorem t475 : Nat.totient 475 = 360 := factor 5 95 72 p5 t95
private theorem t697 : Nat.totient 697 = 640 := factor 17 41 40 p17 t41
private theorem p293 : Nat.Prime 293 := by norm_num
private theorem t293 : Nat.totient 293 = 292 := Nat.totient_prime p293
private theorem t879 : Nat.totient 879 = 584 := factor 3 293 292 p3 t293
private theorem t925 : Nat.totient 925 = 720 := factor 5 185 144 p5 t185
private theorem t63 : Nat.totient 63 = 36 := factor 3 21 12 p3 t21
private theorem t961 : Nat.totient 961 = 930 := factor 31 31 30 p31 t31
private theorem t341 : Nat.totient 341 = 300 := factor 11 31 30 p11 t31
private theorem t153 : Nat.totient 153 = 96 := factor 3 51 32 p3 t51
private theorem t459 : Nat.totient 459 = 288 := factor 3 153 96 p3 t153
private theorem t527 : Nat.totient 527 = 480 := factor 17 31 30 p17 t31
private theorem t339 : Nat.totient 339 = 224 := factor 3 113 112 p3 t113
private theorem t533 : Nat.totient 533 = 480 := factor 13 41 40 p13 t41
private theorem t779 : Nat.totient 779 = 720 := factor 19 41 40 p19 t41
private theorem t183 : Nat.totient 183 = 120 := factor 3 61 60 p3 t61
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem t67 : Nat.totient 67 = 66 := Nat.totient_prime p67
private theorem t469 : Nat.totient 469 = 396 := factor 7 67 66 p7 t67
private theorem t275 : Nat.totient 275 = 200 := factor 5 55 40 p5 t55
private theorem t255 : Nat.totient 255 = 128 := factor 3 85 64 p3 t85
private theorem t765 : Nat.totient 765 = 384 := factor 3 255 128 p3 t255
private theorem t57 : Nat.totient 57 = 36 := factor 3 19 18 p3 t19
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem t89 : Nat.totient 89 = 88 := Nat.totient_prime p89
private theorem t267 : Nat.totient 267 = 176 := factor 3 89 88 p3 t89
private theorem t909 : Nat.totient 909 = 600 := factor 3 303 200 p3 t303
private theorem t135 : Nat.totient 135 = 72 := factor 3 45 24 p3 t45
private theorem t335 : Nat.totient 335 = 264 := factor 5 67 66 p5 t67
private theorem t737 : Nat.totient 737 = 660 := factor 11 67 66 p11 t67
private theorem p151 : Nat.Prime 151 := by norm_num
private theorem t151 : Nat.totient 151 = 150 := Nat.totient_prime p151
private theorem t453 : Nat.totient 453 = 300 := factor 3 151 150 p3 t151
private theorem t115 : Nat.totient 115 = 88 := factor 5 23 22 p5 t23
private theorem p163 : Nat.Prime 163 := by norm_num
private theorem t163 : Nat.totient 163 = 162 := Nat.totient_prime p163
private theorem t489 : Nat.totient 489 = 324 := factor 3 163 162 p3 t163

private theorem block616 : Cover 616 8 :=
  join 616 4 4
    (join 616 2 2
      (join 616 1 1
        (single 616 (hit 616 39 24 24 t39 (by norm_num)))
        (single 618 (hit 618 77 24 60 t77 (by norm_num))))
      (join 620 1 1
        (single 620 (hit 620 51 24 32 t51 (by norm_num)))
        (single 622 (hit 622 45 24 24 t45 (by norm_num)))))
    (join 624 2 2
      (join 624 1 1
        (single 624 (hit 624 565 22 448 t565 (by norm_num)))
        (single 626 (hit 626 69 24 44 t69 (by norm_num))))
      (join 628 1 1
        (single 628 (hit 628 81 24 54 t81 (by norm_num)))
        (single 630 (hit 630 209 24 180 t209 (by norm_num)))))

private theorem block632 : Cover 632 8 :=
  join 632 4 4
    (join 632 2 2
      (join 632 1 1
        (single 632 (hit 632 625 22 500 t625 (by norm_num)))
        (single 634 (hit 634 93 24 60 t93 (by norm_num))))
      (join 636 1 1
        (single 636 (hit 636 203 24 168 t203 (by norm_num)))
        (single 638 (hit 638 217 24 180 t217 (by norm_num)))))
    (join 640 2 2
      (join 640 1 1
        (single 640 (hit 640 99 24 60 t99 (by norm_num)))
        (single 642 (hit 642 185 24 144 t185 (by norm_num))))
      (join 644 1 1
        (single 644 (hit 644 123 24 80 t123 (by norm_num)))
        (single 646 (hit 646 543 21 360 t543 (by norm_num)))))

private theorem block648 : Cover 648 8 :=
  join 648 4 4
    (join 648 2 2
      (join 648 1 1
        (single 648 (hit 648 215 24 168 t215 (by norm_num)))
        (single 650 (hit 650 343 24 294 t343 (by norm_num))))
      (join 652 1 1
        (single 652 (hit 652 5 25 4 t5 (by norm_num)))
        (single 654 (hit 654 473 24 420 t473 (by norm_num)))))
    (join 656 2 2
      (join 656 1 1
        (single 656 (hit 656 25 25 20 t25 (by norm_num)))
        (single 658 (hit 658 15 25 8 t15 (by norm_num))))
      (join 660 1 1
        (single 660 (by intro h; exact (h (by decide)).elim))
        (single 662 (hit 662 121 25 110 t121 (by norm_num)))))

private theorem block664 : Cover 664 8 :=
  join 664 4 4
    (join 664 2 2
      (join 664 1 1
        (single 664 (hit 664 33 25 20 t33 (by norm_num)))
        (single 666 (by intro h; exact (h (by decide)).elim)))
      (join 668 1 1
        (single 668 (hit 668 289 25 272 t289 (by norm_num)))
        (single 670 (hit 670 51 25 32 t51 (by norm_num)))))
    (join 672 2 2
      (join 672 1 1
        (single 672 (hit 672 85 25 64 t85 (by norm_num)))
        (single 674 (hit 674 213 24 140 t213 (by norm_num))))
      (join 676 1 1
        (single 676 (hit 676 69 25 44 t69 (by norm_num)))
        (single 678 (hit 678 625 23 500 t625 (by norm_num)))))

private theorem block680 : Cover 680 8 :=
  join 680 4 4
    (join 680 2 2
      (join 680 1 1
        (single 680 (by intro h; exact (h (by decide)).elim))
        (single 682 (hit 682 243 24 162 t243 (by norm_num))))
      (join 684 1 1
        (single 684 (hit 684 253 25 220 t253 (by norm_num)))
        (single 686 (hit 686 393 23 260 t393 (by norm_num)))))
    (join 688 2 2
      (join 688 1 1
        (single 688 (hit 688 351 23 216 t351 (by norm_num)))
        (single 690 (hit 690 581 24 492 t581 (by norm_num))))
      (join 692 1 1
        (single 692 (hit 692 411 23 272 t411 (by norm_num)))
        (single 694 (hit 694 123 25 80 t123 (by norm_num)))))

private theorem block696 : Cover 696 8 :=
  join 696 4 4
    (join 696 2 2
      (join 696 1 1
        (single 696 (hit 696 205 25 160 t205 (by norm_num)))
        (single 698 (hit 698 385 23 240 t385 (by norm_num))))
      (join 700 1 1
        (single 700 (hit 700 279 24 180 t279 (by norm_num)))
        (single 702 (hit 702 235 25 184 t235 (by norm_num)))))
    (join 704 2 2
      (join 704 1 1
        (single 704 (hit 704 3 26 2 t3 (by norm_num)))
        (single 706 (hit 706 159 25 104 t159 (by norm_num))))
      (join 708 1 1
        (single 708 (hit 708 25 26 20 t25 (by norm_num)))
        (single 710 (hit 710 49 26 42 t49 (by norm_num)))))

private theorem block712 : Cover 712 8 :=
  join 712 4 4
    (join 712 2 2
      (join 712 1 1
        (single 712 (hit 712 21 26 12 t21 (by norm_num)))
        (single 714 (hit 714 121 26 110 t121 (by norm_num))))
      (join 716 1 1
        (single 716 (hit 716 169 26 156 t169 (by norm_num)))
        (single 718 (hit 718 297 24 180 t297 (by norm_num)))))
    (join 720 2 2
      (join 720 1 1
        (single 720 (hit 720 289 26 272 t289 (by norm_num)))
        (single 722 (hit 722 91 26 72 t91 (by norm_num))))
      (join 724 1 1
        (single 724 (hit 724 315 23 144 t315 (by norm_num)))
        (single 726 (hit 726 529 26 506 t529 (by norm_num)))))

private theorem block728 : Cover 728 8 :=
  join 728 4 4
    (join 728 2 2
      (join 728 1 1
        (single 728 (hit 728 69 26 44 t69 (by norm_num)))
        (single 730 (hit 730 381 24 252 t381 (by norm_num))))
      (join 732 1 1
        (single 732 (hit 732 161 26 132 t161 (by norm_num)))
        (single 734 (hit 734 87 26 56 t87 (by norm_num)))))
    (join 736 2 2
      (join 736 1 1
        (single 736 (hit 736 93 26 60 t93 (by norm_num)))
        (single 738 (hit 738 299 26 264 t299 (by norm_num))))
      (join 740 1 1
        (single 740 (hit 740 217 26 180 t217 (by norm_num)))
        (single 742 (hit 742 99 26 60 t99 (by norm_num)))))

private theorem block744 : Cover 744 8 :=
  join 744 4 4
    (join 744 2 2
      (join 744 1 1
        (single 744 (hit 744 377 26 336 t377 (by norm_num)))
        (single 746 (hit 746 259 26 216 t259 (by norm_num))))
      (join 748 1 1
        (single 748 (hit 748 117 26 72 t117 (by norm_num)))
        (single 750 (hit 750 287 26 240 t287 (by norm_num)))))
    (join 752 2 2
      (join 752 1 1
        (single 752 (hit 752 343 26 294 t343 (by norm_num)))
        (single 754 (hit 754 597 23 396 t597 (by norm_num))))
      (join 756 1 1
        (single 756 (hit 756 425 25 320 t425 (by norm_num)))
        (single 758 (hit 758 7 27 6 t7 (by norm_num)))))

private theorem block760 : Cover 760 8 :=
  join 760 4 4
    (join 760 2 2
      (join 760 1 1
        (single 760 (hit 760 9 27 6 t9 (by norm_num)))
        (single 762 (hit 762 535 25 424 t535 (by norm_num))))
      (join 764 1 1
        (single 764 (hit 764 177 26 116 t177 (by norm_num)))
        (single 766 (hit 766 27 27 18 t27 (by norm_num)))))
    (join 768 2 2
      (join 768 1 1
        (single 768 (hit 768 121 27 110 t121 (by norm_num)))
        (single 770 (hit 770 169 27 156 t169 (by norm_num))))
      (join 772 1 1
        (single 772 (hit 772 39 27 24 t39 (by norm_num)))
        (single 774 (hit 774 65 27 48 t65 (by norm_num)))))

private theorem block776 : Cover 776 8 :=
  join 776 4 4
    (join 776 2 2
      (join 776 1 1
        (single 776 (hit 776 625 25 500 t625 (by norm_num)))
        (single 778 (hit 778 45 27 24 t45 (by norm_num))))
      (join 780 1 1
        (single 780 (hit 780 529 27 506 t529 (by norm_num)))
        (single 782 (hit 782 511 26 432 t511 (by norm_num)))))
    (join 784 2 2
      (join 784 1 1
        (single 784 (hit 784 243 26 162 t243 (by norm_num)))
        (single 786 (hit 786 209 27 180 t209 (by norm_num))))
      (join 788 1 1
        (single 788 (hit 788 87 27 56 t87 (by norm_num)))
        (single 790 (hit 790 411 25 272 t411 (by norm_num)))))

private theorem block792 : Cover 792 8 :=
  join 792 4 4
    (join 792 2 2
      (join 792 1 1
        (single 792 (hit 792 581 26 492 t581 (by norm_num)))
        (single 794 (hit 794 217 27 180 t217 (by norm_num))))
      (join 796 1 1
        (single 796 (hit 796 729 23 486 t729 (by norm_num)))
        (single 798 (hit 798 185 27 144 t185 (by norm_num)))))
    (join 800 2 2
      (join 800 1 1
        (single 800 (hit 800 123 27 80 t123 (by norm_num)))
        (single 802 (hit 802 129 27 84 t129 (by norm_num))))
      (join 804 1 1
        (single 804 (hit 804 407 27 360 t407 (by norm_num)))
        (single 806 (hit 806 343 27 294 t343 (by norm_num)))))

private theorem block808 : Cover 808 8 :=
  join 808 4 4
    (join 808 2 2
      (join 808 1 1
        (single 808 (hit 808 309 26 204 t309 (by norm_num)))
        (single 810 (hit 810 473 27 420 t473 (by norm_num))))
      (join 812 1 1
        (single 812 (hit 812 159 27 104 t159 (by norm_num)))
        (single 814 (hit 814 3 28 2 t3 (by norm_num)))))
    (join 816 2 2
      (join 816 1 1
        (single 816 (hit 816 545 26 432 t545 (by norm_num)))
        (single 818 (hit 818 177 27 116 t177 (by norm_num))))
      (join 820 1 1
        (single 820 (hit 820 147 27 84 t147 (by norm_num)))
        (single 822 (hit 822 413 27 348 t413 (by norm_num)))))

private theorem block824 : Cover 824 8 :=
  join 824 4 4
    (join 824 2 2
      (join 824 1 1
        (single 824 (hit 824 427 27 360 t427 (by norm_num)))
        (single 826 (hit 826 519 25 344 t519 (by norm_num))))
      (join 828 1 1
        (single 828 (hit 828 55 28 40 t55 (by norm_num)))
        (single 830 (hit 830 289 28 272 t289 (by norm_num)))))
    (join 832 2 2
      (join 832 1 1
        (single 832 (hit 832 219 27 144 t219 (by norm_num)))
        (single 834 (hit 834 497 27 420 t497 (by norm_num))))
      (join 836 1 1
        (single 836 (hit 836 529 28 506 t529 (by norm_num)))
        (single 838 (hit 838 69 28 44 t69 (by norm_num)))))

private theorem block840 : Cover 840 8 :=
  join 840 4 4
    (join 840 2 2
      (join 840 1 1
        (single 840 (hit 840 187 28 160 t187 (by norm_num)))
        (single 842 (hit 842 249 27 164 t249 (by norm_num))))
      (join 844 1 1
        (single 844 (hit 844 87 28 56 t87 (by norm_num)))
        (single 846 (hit 846 145 28 112 t145 (by norm_num)))))
    (join 848 2 2
      (join 848 1 1
        (single 848 (hit 848 75 28 40 t75 (by norm_num)))
        (single 850 (hit 850 837 23 540 t837 (by norm_num))))
      (join 852 1 1
        (single 852 (hit 852 391 28 352 t391 (by norm_num)))
        (single 854 (hit 854 753 24 500 t753 (by norm_num)))))

private theorem block856 : Cover 856 8 :=
  join 856 4 4
    (join 856 2 2
      (join 856 1 1
        (single 856 (hit 856 123 28 80 t123 (by norm_num)))
        (single 858 (hit 858 205 28 160 t205 (by norm_num))))
      (join 860 1 1
        (single 860 (hit 860 303 27 200 t303 (by norm_num)))
        (single 862 (hit 862 735 21 336 t735 (by norm_num)))))
    (join 864 2 2
      (join 864 1 1
        (single 864 (hit 864 515 27 408 t515 (by norm_num)))
        (single 866 (by intro h; exact (h (by decide)).elim)))
      (join 868 1 1
        (single 868 (hit 868 159 28 104 t159 (by norm_num)))
        (single 870 (hit 870 517 28 460 t517 (by norm_num)))))

private theorem block872 : Cover 872 8 :=
  join 872 4 4
    (join 872 2 2
      (join 872 1 1
        (single 872 (hit 872 13 29 12 t13 (by norm_num)))
        (single 874 (hit 874 297 27 180 t297 (by norm_num))))
      (join 876 1 1
        (single 876 (hit 876 539 27 420 t539 (by norm_num)))
        (single 878 (hit 878 49 29 42 t49 (by norm_num)))))
    (join 880 2 2
      (join 880 1 1
        (single 880 (hit 880 27 29 18 t27 (by norm_num)))
        (single 882 (hit 882 121 29 110 t121 (by norm_num))))
      (join 884 1 1
        (single 884 (hit 884 537 26 356 t537 (by norm_num)))
        (single 886 (hit 886 213 28 140 t213 (by norm_num)))))

private theorem block888 : Cover 888 8 :=
  join 888 4 4
    (join 888 2 2
      (join 888 1 1
        (single 888 (hit 888 289 29 272 t289 (by norm_num)))
        (single 890 (hit 890 51 29 32 t51 (by norm_num))))
      (join 892 1 1
        (single 892 (hit 892 351 27 216 t351 (by norm_num)))
        (single 894 (hit 894 143 29 120 t143 (by norm_num)))))
    (join 896 2 2
      (join 896 1 1
        (single 896 (hit 896 69 29 44 t69 (by norm_num)))
        (single 898 (hit 898 837 24 540 t837 (by norm_num))))
      (join 900 1 1
        (single 900 (hit 900 841 29 812 t841 (by norm_num)))
        (single 902 (hit 902 591 26 392 t591 (by norm_num)))))

private theorem block904 : Cover 904 8 :=
  join 904 4 4
    (join 904 2 2
      (join 904 1 1
        (single 904 (hit 904 93 29 60 t93 (by norm_num)))
        (single 906 (hit 906 155 29 120 t155 (by norm_num))))
      (join 908 1 1
        (single 908 (hit 908 217 29 180 t217 (by norm_num)))
        (single 910 (hit 910 99 29 60 t99 (by norm_num)))))
    (join 912 2 2
      (join 912 1 1
        (single 912 (hit 912 185 29 144 t185 (by norm_num)))
        (single 914 (hit 914 435 26 224 t435 (by norm_num))))
      (join 916 1 1
        (single 916 (hit 916 129 29 84 t129 (by norm_num)))
        (single 918 (hit 918 287 29 240 t287 (by norm_num)))))

private theorem block920 : Cover 920 8 :=
  join 920 4 4
    (join 920 2 2
      (join 920 1 1
        (single 920 (hit 920 343 29 294 t343 (by norm_num)))
        (single 922 (hit 922 321 28 212 t321 (by norm_num))))
      (join 924 1 1
        (single 924 (hit 924 535 28 424 t535 (by norm_num)))
        (single 926 (hit 926 175 29 120 t175 (by norm_num)))))
    (join 928 2 2
      (join 928 1 1
        (single 928 (hit 928 621 26 396 t621 (by norm_num)))
        (single 930 (hit 930 731 29 672 t731 (by norm_num))))
      (join 932 1 1
        (single 932 (hit 932 3 30 2 t3 (by norm_num)))
        (single 934 (hit 934 147 29 84 t147 (by norm_num)))))

private theorem block936 : Cover 936 8 :=
  join 936 4 4
    (join 936 2 2
      (join 936 1 1
        (single 936 (hit 936 25 30 20 t25 (by norm_num)))
        (single 938 (hit 938 625 28 500 t625 (by norm_num))))
      (join 940 1 1
        (single 940 (hit 940 21 30 12 t21 (by norm_num)))
        (single 942 (hit 942 121 30 110 t121 (by norm_num)))))
    (join 944 2 2
      (join 944 1 1
        (single 944 (hit 944 33 30 20 t33 (by norm_num)))
        (single 946 (hit 946 39 30 24 t39 (by norm_num))))
      (join 948 1 1
        (single 948 (hit 948 289 30 272 t289 (by norm_num)))
        (single 950 (hit 950 91 30 72 t91 (by norm_num)))))

private theorem block952 : Cover 952 8 :=
  join 952 4 4
    (join 952 2 2
      (join 952 1 1
        (single 952 (hit 952 243 29 162 t243 (by norm_num)))
        (single 954 (hit 954 95 30 72 t95 (by norm_num))))
      (join 956 1 1
        (single 956 (hit 956 69 30 44 t69 (by norm_num)))
        (single 958 (hit 958 81 30 54 t81 (by norm_num)))))
    (join 960 2 2
      (join 960 1 1
        (single 960 (hit 960 209 30 180 t209 (by norm_num)))
        (single 962 (hit 962 771 26 512 t771 (by norm_num))))
      (join 964 1 1
        (single 964 (hit 964 933 25 620 t933 (by norm_num)))
        (single 966 (hit 966 155 30 120 t155 (by norm_num)))))

private theorem block968 : Cover 968 8 :=
  join 968 4 4
    (join 968 2 2
      (join 968 1 1
        (single 968 (hit 968 217 30 180 t217 (by norm_num)))
        (single 970 (hit 970 111 30 72 t111 (by norm_num))))
      (join 972 1 1
        (single 972 (hit 972 185 30 144 t185 (by norm_num)))
        (single 974 (hit 974 403 30 360 t403 (by norm_num)))))
    (join 976 2 2
      (join 976 1 1
        (single 976 (hit 976 117 30 72 t117 (by norm_num)))
        (single 978 (hit 978 287 30 240 t287 (by norm_num))))
      (join 980 1 1
        (single 980 (hit 980 141 30 92 t141 (by norm_num)))
        (single 982 (hit 982 669 27 444 t669 (by norm_num)))))

private theorem block984 : Cover 984 8 :=
  join 984 4 4
    (join 984 2 2
      (join 984 1 1
        (single 984 (hit 984 545 29 432 t545 (by norm_num)))
        (single 986 (hit 986 159 30 104 t159 (by norm_num))))
      (join 988 1 1
        (single 988 (hit 988 297 29 180 t297 (by norm_num)))
        (single 990 (hit 990 371 30 312 t371 (by norm_num)))))
    (join 992 2 2
      (join 992 1 1
        (single 992 (hit 992 699 27 464 t699 (by norm_num)))
        (single 994 (hit 994 3 31 2 t3 (by norm_num))))
      (join 996 1 1
        (single 996 (hit 996 305 30 240 t305 (by norm_num)))
        (single 998 (hit 998 427 30 360 t427 (by norm_num)))))

private theorem block1000 : Cover 1000 8 :=
  join 1000 4 4
    (join 1000 2 2
      (join 1000 1 1
        (single 1000 (hit 1000 729 27 486 t729 (by norm_num)))
        (single 1002 (hit 1002 635 29 504 t635 (by norm_num))))
      (join 1004 1 1
        (single 1004 (hit 1004 121 31 110 t121 (by norm_num)))
        (single 1006 (hit 1006 219 30 144 t219 (by norm_num)))))
    (join 1008 2 2
      (join 1008 1 1
        (single 1008 (hit 1008 55 31 40 t55 (by norm_num)))
        (single 1010 (hit 1010 411 29 272 t411 (by norm_num))))
      (join 1012 1 1
        (single 1012 (hit 1012 243 30 162 t243 (by norm_num)))
        (single 1014 (hit 1014 85 31 64 t85 (by norm_num)))))

private theorem block1016 : Cover 1016 8 :=
  join 1016 4 4
    (join 1016 2 2
      (join 1016 1 1
        (single 1016 (hit 1016 529 31 506 t529 (by norm_num)))
        (single 1018 (hit 1018 939 26 624 t939 (by norm_num))))
      (join 1020 1 1
        (single 1020 (hit 1020 581 30 492 t581 (by norm_num)))
        (single 1022 (hit 1022 841 31 812 t841 (by norm_num)))))
    (join 1024 2 2
      (join 1024 1 1
        (single 1024 (hit 1024 87 31 56 t87 (by norm_num)))
        (single 1026 (hit 1026 145 31 112 t145 (by norm_num))))
      (join 1028 1 1
        (single 1028 (hit 1028 75 31 40 t75 (by norm_num)))
        (single 1030 (hit 1030 279 30 180 t279 (by norm_num)))))

private theorem block1032 : Cover 1032 8 :=
  join 1032 4 4
    (join 1032 2 2
      (join 1032 1 1
        (single 1032 (hit 1032 391 31 352 t391 (by norm_num)))
        (single 1034 (hit 1034 805 27 528 t805 (by norm_num))))
      (join 1036 1 1
        (single 1036 (hit 1036 225 30 120 t225 (by norm_num)))
        (single 1038 (hit 1038 515 30 408 t515 (by norm_num)))))
    (join 1040 2 2
      (join 1040 1 1
        (single 1040 (hit 1040 321 30 212 t321 (by norm_num)))
        (single 1042 (hit 1042 849 27 564 t849 (by norm_num))))
      (join 1044 1 1
        (single 1044 (hit 1044 235 31 184 t235 (by norm_num)))
        (single 1046 (hit 1046 475 30 360 t475 (by norm_num)))))

private theorem block1048 : Cover 1048 8 :=
  join 1048 4 4
    (join 1048 2 2
      (join 1048 1 1
        (single 1048 (hit 1048 297 30 180 t297 (by norm_num)))
        (single 1050 (hit 1050 697 31 640 t697 (by norm_num))))
      (join 1052 1 1
        (single 1052 (hit 1052 879 27 584 t879 (by norm_num)))
        (single 1054 (hit 1054 177 31 116 t177 (by norm_num)))))
    (join 1056 2 2
      (join 1056 1 1
        (single 1056 (hit 1056 625 30 500 t625 (by norm_num)))
        (single 1058 (hit 1058 7 32 6 t7 (by norm_num))))
      (join 1060 1 1
        (single 1060 (hit 1060 9 32 6 t9 (by norm_num)))
        (single 1062 (by intro h; exact (h (by decide)).elim))))

private theorem block1064 : Cover 1064 8 :=
  join 1064 4 4
    (join 1064 2 2
      (join 1064 1 1
        (single 1064 (hit 1064 15 32 8 t15 (by norm_num)))
        (single 1066 (hit 1066 27 32 18 t27 (by norm_num))))
      (join 1068 1 1
        (single 1068 (hit 1068 121 32 110 t121 (by norm_num)))
        (single 1070 (hit 1070 411 30 272 t411 (by norm_num)))))
    (join 1072 2 2
      (join 1072 1 1
        (single 1072 (hit 1072 39 32 24 t39 (by norm_num)))
        (single 1074 (hit 1074 65 32 48 t65 (by norm_num))))
      (join 1076 1 1
        (single 1076 (hit 1076 925 29 720 t925 (by norm_num)))
        (single 1078 (hit 1078 45 32 24 t45 (by norm_num)))))

private theorem block1080 : Cover 1080 8 :=
  join 1080 4 4
    (join 1080 2 2
      (join 1080 1 1
        (single 1080 (hit 1080 143 32 120 t143 (by norm_num)))
        (single 1082 (hit 1082 69 32 44 t69 (by norm_num))))
      (join 1084 1 1
        (single 1084 (hit 1084 63 32 36 t63 (by norm_num)))
        (single 1086 (hit 1086 209 32 180 t209 (by norm_num)))))
    (join 1088 2 2
      (join 1088 1 1
        (single 1088 (hit 1088 961 32 930 t961 (by norm_num)))
        (single 1090 (hit 1090 93 32 60 t93 (by norm_num))))
      (join 1092 1 1
        (single 1092 (hit 1092 155 32 120 t155 (by norm_num)))
        (single 1094 (hit 1094 217 32 180 t217 (by norm_num)))))

private theorem block1096 : Cover 1096 8 :=
  join 1096 4 4
    (join 1096 2 2
      (join 1096 1 1
        (single 1096 (hit 1096 99 32 60 t99 (by norm_num)))
        (single 1098 (hit 1098 341 32 300 t341 (by norm_num))))
      (join 1100 1 1
        (single 1100 (hit 1100 123 32 80 t123 (by norm_num)))
        (single 1102 (hit 1102 459 30 288 t459 (by norm_num)))))
    (join 1104 2 2
      (join 1104 1 1
        (single 1104 (hit 1104 527 32 480 t527 (by norm_num)))
        (single 1106 (hit 1106 519 30 344 t519 (by norm_num))))
      (join 1108 1 1
        (single 1108 (hit 1108 339 31 224 t339 (by norm_num)))
        (single 1110 (hit 1110 533 32 480 t533 (by norm_num)))))

private theorem block1112 : Cover 1112 8 :=
  join 1112 4 4
    (join 1112 2 2
      (join 1112 1 1
        (single 1112 (hit 1112 159 32 104 t159 (by norm_num)))
        (single 1114 (hit 1114 543 30 360 t543 (by norm_num))))
      (join 1116 1 1
        (single 1116 (hit 1116 779 32 720 t779 (by norm_num)))
        (single 1118 (hit 1118 177 32 116 t177 (by norm_num)))))
    (join 1120 2 2
      (join 1120 1 1
        (single 1120 (hit 1120 183 32 120 t183 (by norm_num)))
        (single 1122 (hit 1122 413 32 348 t413 (by norm_num))))
      (join 1124 1 1
        (single 1124 (hit 1124 7 33 6 t7 (by norm_num)))
        (single 1126 (hit 1126 9 33 6 t9 (by norm_num)))))

private theorem block1128 : Cover 1128 8 :=
  join 1128 4 4
    (join 1128 2 2
      (join 1128 1 1
        (single 1128 (hit 1128 25 33 20 t25 (by norm_num)))
        (single 1130 (hit 1130 469 32 396 t469 (by norm_num))))
      (join 1132 1 1
        (single 1132 (hit 1132 275 32 200 t275 (by norm_num)))
        (single 1134 (hit 1134 121 33 110 t121 (by norm_num)))))
    (join 1136 2 2
      (join 1136 1 1
        (single 1136 (hit 1136 169 33 156 t169 (by norm_num)))
        (single 1138 (hit 1138 765 27 384 t765 (by norm_num))))
      (join 1140 1 1
        (single 1140 (hit 1140 77 33 60 t77 (by norm_num)))
        (single 1142 (hit 1142 51 33 32 t51 (by norm_num)))))

private theorem block1144 : Cover 1144 8 :=
  join 1144 4 4
    (join 1144 2 2
      (join 1144 1 1
        (single 1144 (hit 1144 57 33 36 t57 (by norm_num)))
        (single 1146 (hit 1146 529 33 506 t529 (by norm_num))))
      (join 1148 1 1
        (single 1148 (hit 1148 267 32 176 t267 (by norm_num)))
        (single 1150 (hit 1150 81 33 54 t81 (by norm_num)))))
    (join 1152 2 2
      (join 1152 1 1
        (single 1152 (hit 1152 841 33 812 t841 (by norm_num)))
        (single 1154 (hit 1154 961 33 930 t961 (by norm_num))))
      (join 1156 1 1
        (single 1156 (hit 1156 93 33 60 t93 (by norm_num)))
        (single 1158 (hit 1158 299 33 264 t299 (by norm_num)))))

private theorem block1160 : Cover 1160 8 :=
  join 1160 4 4
    (join 1160 2 2
      (join 1160 1 1
        (single 1160 (hit 1160 303 32 200 t303 (by norm_num)))
        (single 1162 (hit 1162 99 33 60 t99 (by norm_num))))
      (join 1164 1 1
        (single 1164 (hit 1164 341 33 300 t341 (by norm_num)))
        (single 1166 (hit 1166 259 33 216 t259 (by norm_num)))))
    (join 1168 2 2
      (join 1168 1 1
        (single 1168 (hit 1168 117 33 72 t117 (by norm_num)))
        (single 1170 (hit 1170 287 33 240 t287 (by norm_num))))
      (join 1172 1 1
        (single 1172 (hit 1172 343 33 294 t343 (by norm_num)))
        (single 1174 (hit 1174 297 32 180 t297 (by norm_num)))))

private theorem block1176 : Cover 1176 8 :=
  join 1176 4 4
    (join 1176 2 2
      (join 1176 1 1
        (single 1176 (hit 1176 533 33 480 t533 (by norm_num)))
        (single 1178 (hit 1178 159 33 104 t159 (by norm_num))))
      (join 1180 1 1
        (single 1180 (hit 1180 909 29 600 t909 (by norm_num)))
        (single 1182 (hit 1182 625 32 500 t625 (by norm_num)))))
    (join 1184 2 2
      (join 1184 1 1
        (single 1184 (hit 1184 753 30 500 t753 (by norm_num)))
        (single 1186 (hit 1186 135 33 72 t135 (by norm_num))))
      (join 1188 1 1
        (single 1188 (hit 1188 305 33 240 t305 (by norm_num)))
        (single 1190 (hit 1190 393 32 260 t393 (by norm_num)))))

private theorem block1192 : Cover 1192 8 :=
  join 1192 4 4
    (join 1192 2 2
      (join 1192 1 1
        (single 1192 (hit 1192 5 34 4 t5 (by norm_num)))
        (single 1194 (hit 1194 335 33 264 t335 (by norm_num))))
      (join 1196 1 1
        (single 1196 (hit 1196 25 34 20 t25 (by norm_num)))
        (single 1198 (hit 1198 207 33 132 t207 (by norm_num)))))
    (join 1200 2 2
      (join 1200 1 1
        (single 1200 (hit 1200 737 33 660 t737 (by norm_num)))
        (single 1202 (hit 1202 511 33 432 t511 (by norm_num))))
      (join 1204 1 1
        (single 1204 (hit 1204 33 34 20 t33 (by norm_num)))
        (single 1206 (hit 1206 55 34 40 t55 (by norm_num)))))

private theorem block1208 : Cover 1208 8 :=
  join 1208 4 4
    (join 1208 2 2
      (join 1208 1 1
        (single 1208 (hit 1208 289 34 272 t289 (by norm_num)))
        (single 1210 (hit 1210 453 32 300 t453 (by norm_num))))
      (join 1212 1 1
        (single 1212 (hit 1212 581 33 492 t581 (by norm_num)))
        (single 1214 (hit 1214 267 33 176 t267 (by norm_num)))))
    (join 1216 2 2
      (join 1216 1 1
        (single 1216 (hit 1216 125 34 100 t125 (by norm_num)))
        (single 1218 (hit 1218 115 34 88 t115 (by norm_num))))
      (join 1220 1 1
        (single 1220 (hit 1220 841 34 812 t841 (by norm_num)))
        (single 1222 (hit 1222 489 32 324 t489 (by norm_num)))))

private theorem block1224 : Cover 1224 3 :=
  join 1224 1 2
    (single 1224 (hit 1224 253 34 220 t253 (by norm_num)))
    (join 1226 1 1
      (single 1226 (hit 1226 75 34 40 t75 (by norm_num)))
      (single 1228 (hit 1228 309 33 204 t309 (by norm_num))))

private theorem full : Cover 616 307 :=
  join 616 152 155
    (join 616 72 80
      (join 616 32 40
        (join 616 16 16
          (join 616 8 8
            (block616)
            (block632))
          (join 648 8 8
            (block648)
            (block664)))
        (join 680 16 24
          (join 680 8 8
            (block680)
            (block696))
          (join 712 8 16
            (block712)
            (join 728 8 8
              (block728)
              (block744)))))
      (join 760 40 40
        (join 760 16 24
          (join 760 8 8
            (block760)
            (block776))
          (join 792 8 16
            (block792)
            (join 808 8 8
              (block808)
              (block824))))
        (join 840 16 24
          (join 840 8 8
            (block840)
            (block856))
          (join 872 8 16
            (block872)
            (join 888 8 8
              (block888)
              (block904))))))
    (join 920 80 75
      (join 920 40 40
        (join 920 16 24
          (join 920 8 8
            (block920)
            (block936))
          (join 952 8 16
            (block952)
            (join 968 8 8
              (block968)
              (block984))))
        (join 1000 16 24
          (join 1000 8 8
            (block1000)
            (block1016))
          (join 1032 8 16
            (block1032)
            (join 1048 8 8
              (block1048)
              (block1064)))))
      (join 1080 40 35
        (join 1080 16 24
          (join 1080 8 8
            (block1080)
            (block1096))
          (join 1112 8 16
            (block1112)
            (join 1128 8 8
              (block1128)
              (block1144))))
        (join 1160 16 19
          (join 1160 8 8
            (block1160)
            (block1176))
          (join 1192 8 11
            (block1192)
            (join 1208 8 3
              (block1208)
              (block1224))))))

end EvenCototient

theorem OMA.solution : OMA.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi heven
  obtain ⟨k, hk⟩ := heven
  have h := EvenCototient.full (k - 308) (by omega)
  rw [show 616 + 2 * (k - 308) = n by omega] at h
  exact h
