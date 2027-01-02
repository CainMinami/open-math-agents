import OMAReductions.R_oeis_a308376_R3_H3_R1_H2_R1
import Mathlib

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2000 in
theorem OMA.solution : OMA.R_oeis_a308376_R3_H3_R1_H2_R1.H1 := by
  intro p hlo hhi hp h18
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(14 : ZMod 307), ?_, 8, ?_⟩
    · decide
    have hmul : (14 : ZMod 307) * (22 : ZMod 307) = 1 := by decide
    have hinv : ((14 : ZMod 307)⁻¹) = 22 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(48 : ZMod 311), ?_, 20, ?_⟩
    · decide
    have hmul : (48 : ZMod 311) * (162 : ZMod 311) = 1 := by decide
    have hinv : ((48 : ZMod 311)⁻¹) = 162 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · refine ⟨(16 : ZMod 313), ?_, 17, ?_⟩
    · decide
    have hmul : (16 : ZMod 313) * (137 : ZMod 313) = 1 := by decide
    have hinv : ((16 : ZMod 313)⁻¹) = 137 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(42 : ZMod 317), ?_, 23, ?_⟩
    · decide
    have hmul : (42 : ZMod 317) * (234 : ZMod 317) = 1 := by decide
    have hinv : ((42 : ZMod 317)⁻¹) = 234 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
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
  · refine ⟨(25 : ZMod 331), ?_, 12, ?_⟩
    · decide
    have hmul : (25 : ZMod 331) * (53 : ZMod 331) = 1 := by decide
    have hinv : ((25 : ZMod 331)⁻¹) = 53 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(2 : ZMod 337), ?_, 18, ?_⟩
    · decide
    have hmul : (2 : ZMod 337) * (169 : ZMod 337) = 1 := by decide
    have hinv : ((2 : ZMod 337)⁻¹) = 169 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(4 : ZMod 347), ?_, 13, ?_⟩
    · decide
    have hmul : (4 : ZMod 347) * (87 : ZMod 347) = 1 := by decide
    have hinv : ((4 : ZMod 347)⁻¹) = 87 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · refine ⟨(10 : ZMod 349), ?_, 9, ?_⟩
    · decide
    have hmul : (10 : ZMod 349) * (35 : ZMod 349) = 1 := by decide
    have hinv : ((10 : ZMod 349)⁻¹) = 35 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(48 : ZMod 353), ?_, 23, ?_⟩
    · decide
    have hmul : (48 : ZMod 353) * (228 : ZMod 353) = 1 := by decide
    have hinv : ((48 : ZMod 353)⁻¹) = 228 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(6 : ZMod 359), ?_, 11, ?_⟩
    · decide
    have hmul : (6 : ZMod 359) * (60 : ZMod 359) = 1 := by decide
    have hinv : ((6 : ZMod 359)⁻¹) = 60 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(18 : ZMod 367), ?_, 15, ?_⟩
    · decide
    have hmul : (18 : ZMod 367) * (102 : ZMod 367) = 1 := by decide
    have hinv : ((18 : ZMod 367)⁻¹) = 102 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(11 : ZMod 373), ?_, 9, ?_⟩
    · decide
    have hmul : (11 : ZMod 373) * (34 : ZMod 373) = 1 := by decide
    have hinv : ((11 : ZMod 373)⁻¹) = 34 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(31 : ZMod 379), ?_, 24, ?_⟩
    · decide
    have hmul : (31 : ZMod 379) * (269 : ZMod 379) = 1 := by decide
    have hinv : ((31 : ZMod 379)⁻¹) = 269 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(47 : ZMod 383), ?_, 20, ?_⟩
    · decide
    have hmul : (47 : ZMod 383) * (163 : ZMod 383) = 1 := by decide
    have hinv : ((47 : ZMod 383)⁻¹) = 163 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(14 : ZMod 389), ?_, 17, ?_⟩
    · decide
    have hmul : (14 : ZMod 389) * (139 : ZMod 389) = 1 := by decide
    have hinv : ((14 : ZMod 389)⁻¹) = 139 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(23 : ZMod 397), ?_, 26, ?_⟩
    · decide
    have hmul : (23 : ZMod 397) * (328 : ZMod 397) = 1 := by decide
    have hinv : ((23 : ZMod 397)⁻¹) = 328 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(58 : ZMod 401), ?_, 24, ?_⟩
    · decide
    have hmul : (58 : ZMod 401) * (242 : ZMod 401) = 1 := by decide
    have hinv : ((58 : ZMod 401)⁻¹) = 242 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(3 : ZMod 409), ?_, 23, ?_⟩
    · decide
    have hmul : (3 : ZMod 409) * (273 : ZMod 409) = 1 := by decide
    have hinv : ((3 : ZMod 409)⁻¹) = 273 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(17 : ZMod 419), ?_, 13, ?_⟩
    · decide
    have hmul : (17 : ZMod 419) * (74 : ZMod 419) = 1 := by decide
    have hinv : ((17 : ZMod 419)⁻¹) = 74 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · refine ⟨(27 : ZMod 421), ?_, 14, ?_⟩
    · decide
    have hmul : (27 : ZMod 421) * (78 : ZMod 421) = 1 := by decide
    have hinv : ((27 : ZMod 421)⁻¹) = 78 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(6 : ZMod 431), ?_, 12, ?_⟩
    · decide
    have hmul : (6 : ZMod 431) * (72 : ZMod 431) = 1 := by decide
    have hinv : ((6 : ZMod 431)⁻¹) = 72 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · refine ⟨(14 : ZMod 433), ?_, 9, ?_⟩
    · decide
    have hmul : (14 : ZMod 433) * (31 : ZMod 433) = 1 := by decide
    have hinv : ((14 : ZMod 433)⁻¹) = 31 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(9 : ZMod 439), ?_, 22, ?_⟩
    · decide
    have hmul : (9 : ZMod 439) * (244 : ZMod 439) = 1 := by decide
    have hinv : ((9 : ZMod 439)⁻¹) = 244 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(51 : ZMod 443), ?_, 19, ?_⟩
    · decide
    have hmul : (51 : ZMod 443) * (139 : ZMod 443) = 1 := by decide
    have hinv : ((51 : ZMod 443)⁻¹) = 139 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(3 : ZMod 449), ?_, 17, ?_⟩
    · decide
    have hmul : (3 : ZMod 449) * (150 : ZMod 449) = 1 := by decide
    have hinv : ((3 : ZMod 449)⁻¹) = 150 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(2 : ZMod 457), ?_, 21, ?_⟩
    · decide
    have hmul : (2 : ZMod 457) * (229 : ZMod 457) = 1 := by decide
    have hinv : ((2 : ZMod 457)⁻¹) = 229 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(18 : ZMod 461), ?_, 26, ?_⟩
    · decide
    have hmul : (18 : ZMod 461) * (333 : ZMod 461) = 1 := by decide
    have hinv : ((18 : ZMod 461)⁻¹) = 333 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · refine ⟨(4 : ZMod 463), ?_, 15, ?_⟩
    · decide
    have hmul : (4 : ZMod 463) * (116 : ZMod 463) = 1 := by decide
    have hinv : ((4 : ZMod 463)⁻¹) = 116 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(8 : ZMod 467), ?_, 24, ?_⟩
    · decide
    have hmul : (8 : ZMod 467) * (292 : ZMod 467) = 1 := by decide
    have hinv : ((8 : ZMod 467)⁻¹) = 292 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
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
  · refine ⟨(55 : ZMod 479), ?_, 25, ?_⟩
    · decide
    have hmul : (55 : ZMod 479) * (270 : ZMod 479) = 1 := by decide
    have hinv : ((55 : ZMod 479)⁻¹) = 270 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(10 : ZMod 487), ?_, 26, ?_⟩
    · decide
    have hmul : (10 : ZMod 487) * (341 : ZMod 487) = 1 := by decide
    have hinv : ((10 : ZMod 487)⁻¹) = 341 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(21 : ZMod 491), ?_, 25, ?_⟩
    · decide
    have hmul : (21 : ZMod 491) * (304 : ZMod 491) = 1 := by decide
    have hinv : ((21 : ZMod 491)⁻¹) = 304 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(5 : ZMod 499), ?_, 14, ?_⟩
    · decide
    have hmul : (5 : ZMod 499) * (100 : ZMod 499) = 1 := by decide
    have hinv : ((5 : ZMod 499)⁻¹) = 100 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(3 : ZMod 503), ?_, 18, ?_⟩
    · decide
    have hmul : (3 : ZMod 503) * (168 : ZMod 503) = 1 := by decide
    have hinv : ((3 : ZMod 503)⁻¹) = 168 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(6 : ZMod 509), ?_, 13, ?_⟩
    · decide
    have hmul : (6 : ZMod 509) * (85 : ZMod 509) = 1 := by decide
    have hinv : ((6 : ZMod 509)⁻¹) = 85 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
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
  · refine ⟨(23 : ZMod 521), ?_, 13, ?_⟩
    · decide
    have hmul : (23 : ZMod 521) * (68 : ZMod 521) = 1 := by decide
    have hinv : ((23 : ZMod 521)⁻¹) = 68 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · refine ⟨(40 : ZMod 523), ?_, 20, ?_⟩
    · decide
    have hmul : (40 : ZMod 523) * (170 : ZMod 523) = 1 := by decide
    have hinv : ((40 : ZMod 523)⁻¹) = 170 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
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
  · refine ⟨(35 : ZMod 541), ?_, 28, ?_⟩
    · decide
    have hmul : (35 : ZMod 541) * (371 : ZMod 541) = 1 := by decide
    have hinv : ((35 : ZMod 541)⁻¹) = 371 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(2 : ZMod 547), ?_, 23, ?_⟩
    · decide
    have hmul : (2 : ZMod 547) * (274 : ZMod 547) = 1 := by decide
    have hinv : ((2 : ZMod 547)⁻¹) = 274 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(24 : ZMod 557), ?_, 30, ?_⟩
    · decide
    have hmul : (24 : ZMod 557) * (441 : ZMod 557) = 1 := by decide
    have hinv : ((24 : ZMod 557)⁻¹) = 441 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(26 : ZMod 563), ?_, 13, ?_⟩
    · decide
    have hmul : (26 : ZMod 563) * (65 : ZMod 563) = 1 := by decide
    have hinv : ((26 : ZMod 563)⁻¹) = 65 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(14 : ZMod 569), ?_, 16, ?_⟩
    · decide
    have hmul : (14 : ZMod 569) * (122 : ZMod 569) = 1 := by decide
    have hinv : ((14 : ZMod 569)⁻¹) = 122 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · refine ⟨(9 : ZMod 571), ?_, 16, ?_⟩
    · decide
    have hmul : (9 : ZMod 571) * (127 : ZMod 571) = 1 := by decide
    have hinv : ((9 : ZMod 571)⁻¹) = 127 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(102 : ZMod 577), ?_, 24, ?_⟩
    · decide
    have hmul : (102 : ZMod 577) * (198 : ZMod 577) = 1 := by decide
    have hinv : ((102 : ZMod 577)⁻¹) = 198 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(7 : ZMod 587), ?_, 13, ?_⟩
    · decide
    have hmul : (7 : ZMod 587) * (84 : ZMod 587) = 1 := by decide
    have hinv : ((7 : ZMod 587)⁻¹) = 84 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(6 : ZMod 593), ?_, 14, ?_⟩
    · decide
    have hmul : (6 : ZMod 593) * (99 : ZMod 593) = 1 := by decide
    have hinv : ((6 : ZMod 593)⁻¹) = 99 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · refine ⟨(7 : ZMod 599), ?_, 29, ?_⟩
    · decide
    have hmul : (7 : ZMod 599) * (428 : ZMod 599) = 1 := by decide
    have hinv : ((7 : ZMod 599)⁻¹) = 428 := ZMod.inv_eq_of_mul_eq_one _ _ _ hmul
    rw [hinv]
    decide
  · exact absurd hp (by norm_num)
