import OMAReductions.R_oeis_a274334_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Pair the last two cubes using their sum and difference. All odd residues 2 mod 3 in the interval admit witnesses. -/

set_option maxHeartbeats 3000000 in
private lemma cubePairs (i : ℕ) (hi : i < 100) :
    ∃ a b t q g : ℕ, 0 < a ∧ 0 < b ∧ g < t ∧
      t ^ 2 + 3 * g ^ 2 = 4 * q ∧ (605 + 6 * i) ^ 3 = a ^ 3 + b ^ 3 + t * q := by
  interval_cases i
  · exact ⟨35, 35, 775, 285625, 425, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨33, 35, 951, 239769, 135, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨65, 72, 930, 251868, 218, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨5, 39, 987, 244929, 43, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨29, 41, 979, 254101, 139, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨36, 62, 951, 268941, 239, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨77, 96, 852, 307551, 410, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨33, 54, 998, 271189, 172, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨28, 53, 1022, 272284, 122, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨4, 11, 1046, 273604, 10, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨10, 50, 875, 335947, 439, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨6, 28, 1057, 285799, 93, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨13, 84, 826, 374932, 522, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨18, 26, 981, 324759, 335, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨20, 64, 1055, 309775, 205, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨9, 9, 971, 345727, 383, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨25, 53, 1091, 315589, 155, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨57, 59, 1071, 329601, 239, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨29, 70, 932, 388519, 478, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨18, 42, 1103, 336913, 209, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨23, 49, 1121, 339829, 185, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨38, 80, 1159, 336541, 31, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨89, 93, 963, 414129, 493, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨31, 50, 1136, 360931, 226, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨26, 37, 1040, 403963, 422, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨2, 38, 985, 436867, 509, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨32, 45, 972, 453279, 538, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨58, 63, 1006, 448084, 510, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨5, 26, 1066, 433276, 446, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨47, 78, 1236, 381999, 10, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨36, 56, 1107, 436779, 417, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨23, 36, 912, 542604, 668, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨6, 92, 1083, 466743, 481, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨13, 38, 1142, 453349, 412, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨23, 54, 1002, 528249, 608, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨5, 5, 1075, 503575, 535, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨29, 92, 1294, 427036, 106, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨59, 158, 1282, 437956, 190, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨17, 17, 1207, 478873, 391, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨23, 26, 1126, 524476, 526, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨3, 33, 1289, 468049, 265, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨3, 70, 1258, 489628, 354, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨27, 49, 1141, 551521, 549, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨39, 54, 1124, 571636, 584, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨37, 78, 1354, 484276, 186, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨3, 20, 1062, 630804, 682, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨66, 66, 1289, 530041, 391, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨26, 47, 1324, 526996, 344, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨20, 37, 1178, 604468, 586, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨77, 80, 1054, 688429, 740, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨42, 95, 1386, 534117, 268, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨18, 38, 1173, 644499, 633, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨16, 81, 1252, 615463, 546, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨14, 48, 1197, 656823, 631, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨80, 80, 1411, 567499, 305, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨44, 44, 1441, 567127, 253, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨26, 61, 1394, 597556, 386, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨100, 107, 1490, 568492, 134, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨4, 26, 1493, 579709, 173, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨15, 26, 1464, 602427, 298, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨5, 36, 1104, 813936, 824, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨6, 64, 1501, 609751, 249, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨39, 41, 1359, 686127, 547, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨2, 6, 1557, 610059, 73, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨21, 89, 1539, 628101, 219, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨11, 30, 1524, 646356, 296, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨40, 57, 1204, 832852, 792, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨34, 75, 1324, 770911, 666, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨29, 34, 1256, 827584, 760, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨74, 92, 1531, 690337, 373, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨14, 74, 1453, 740869, 533, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨54, 78, 1325, 826627, 719, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨2, 105, 1260, 884127, 806, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨15, 59, 1587, 714819, 337, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨105, 122, 1662, 692748, 54, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨20, 30, 1305, 899775, 795, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨32, 32, 1585, 753517, 409, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨38, 163, 1244, 972976, 884, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨44, 84, 1533, 805413, 539, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨14, 17, 1606, 782197, 428, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨5, 10, 1340, 953200, 820, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨26, 33, 1362, 953409, 808, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨23, 76, 1490, 885697, 664, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨32, 35, 1708, 785623, 274, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨14, 29, 1744, 782059, 170, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨22, 48, 1705, 812947, 339, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨47, 60, 1362, 1034049, 872, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨8, 8, 1789, 800131, 1, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨35, 39, 1629, 892767, 553, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨27, 104, 1278, 1155324, 998, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨16, 122, 1607, 932983, 619, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨20, 39, 1662, 917436, 550, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨57, 81, 1349, 1147591, 961, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨65, 97, 1691, 929539, 535, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨65, 66, 1842, 866964, 158, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨10, 50, 1805, 898675, 335, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨18, 80, 1713, 961293, 551, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨76, 99, 1408, 1186816, 960, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨51, 83, 1893, 896583, 31, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨16, 23, 1706, 1010356, 614, by decide, by decide, by decide, rfl, rfl⟩

theorem OMA.solution : OMA.R_oeis_a274334_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp _ hm _
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := ho
  have he : p = 605 + 6 * ((p - 605) / 6) := by omega
  rw [he]
  exact cubePairs ((p - 605) / 6) (by omega)
