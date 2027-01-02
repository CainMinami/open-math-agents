import OMAReductions.R_oeis_a057748_R2_H1_R1_H2_R1_H2_R1

-- Proof of oeis-a057748.R2.H1.R1.H2.R1.H2.R1.H1
-- Author / Research Credit: Richard Hall (minimumnz), AI-assisted

namespace W06S01_A057748_Proof

open OMA.S_oeis_a057748


/-- Apply descending sieve divisors `ds = [L_{k-1}-1, ..., L_0-1]` to index `i`. -/
def applyDivs (ds : List ℕ) (i : ℕ) : ℕ :=
  ds.foldl (fun x d => x + x / d) i

/-- Validity predicate for a descending odd-lucky divisor list of length `k`. -/
def ValidOddDivs : ℕ → List ℕ → Prop
  | 0, [] => True
  | k + 1, d :: ds => d = 2 * applyDivs ds (k + 1) ∧ ValidOddDivs k ds
  | _, _ => False

/-- Validity predicate for a descending even-lucky divisor list of length `k`. -/
def ValidEvenDivs : ℕ → List ℕ → Prop
  | 0, [] => True
  | k + 1, d :: ds => d = 2 * applyDivs ds (k + 1) + 1 ∧ ValidEvenDivs k ds
  | _, _ => False

/-- Decidable checker for `ValidOddDivs`. -/
def checkValidOdd : ℕ → List ℕ → Bool
  | 0, [] => true
  | k + 1, d :: ds => decide (d = 2 * applyDivs ds (k + 1)) && checkValidOdd k ds
  | _, _ => false

/-- Decidable checker for `ValidEvenDivs`. -/
def checkValidEven : ℕ → List ℕ → Bool
  | 0, [] => true
  | k + 1, d :: ds => decide (d = 2 * applyDivs ds (k + 1) + 1) && checkValidEven k ds
  | _, _ => false

theorem checkValidOdd_sound : ∀ k ds, checkValidOdd k ds = true → ValidOddDivs k ds
  | 0, [], _ => trivial
  | k + 1, d :: ds, h => by
      simp only [checkValidOdd, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, checkValidOdd_sound k ds h.2⟩
  | 0, _ :: _, h => by simp [checkValidOdd] at h
  | _ + 1, [], h => by simp [checkValidOdd] at h

theorem checkValidEven_sound : ∀ k ds, checkValidEven k ds = true → ValidEvenDivs k ds
  | 0, [], _ => trivial
  | k + 1, d :: ds, h => by
      simp only [checkValidEven, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, checkValidEven_sound k ds h.2⟩
  | 0, _ :: _, h => by simp [checkValidEven] at h
  | _ + 1, [], h => by simp [checkValidEven] at h

theorem luckyStage_eq_of_valid : ∀ {k ds}, ValidOddDivs k ds → ∀ i,
    luckyStage k i = 2 * applyDivs ds i + 1
  | 0, [], _, i => rfl
  | k + 1, d :: ds, ⟨hd, hrest⟩, i => by
      rw [luckyStage, luckyStage_eq_of_valid hrest (k + 1), luckyStage_eq_of_valid hrest]
      have hsub : 2 * applyDivs ds (k + 1) + 1 - 1 = d := by omega
      rw [hsub]
      rfl

theorem evenLuckyStage_eq_of_valid : ∀ {k ds}, ValidEvenDivs k ds → ∀ i,
    evenLuckyStage k i = 2 * applyDivs ds i + 2
  | 0, [], _, i => rfl
  | k + 1, d :: ds, ⟨hd, hrest⟩, i => by
      rw [evenLuckyStage, evenLuckyStage_eq_of_valid hrest (k + 1), evenLuckyStage_eq_of_valid hrest]
      have hsub : 2 * applyDivs ds (k + 1) + 2 - 1 = d := by omega
      rw [hsub]
      rfl

theorem validOddDivs_drop : ∀ {k ds}, ValidOddDivs k ds → ∀ m, m ≤ k →
    ValidOddDivs m (ds.drop (k - m)) := by
  intro k ds hv m hm
  induction k generalizing ds with
  | zero =>
      have hm0 : m = 0 := by omega
      subst hm0
      cases ds with
      | nil => exact trivial
      | cons _ _ => exact hv.elim
  | succ k ih =>
      cases ds with
      | nil => exact hv.elim
      | cons d ds' =>
          by_cases hmk : m = k + 1
          · subst hmk; simpa using hv
          · have hmle : m ≤ k := by omega
            have hsub : k + 1 - m = (k - m) + 1 := by omega
            rw [hsub, List.drop_succ_cons]
            exact ih hv.2 hmle

theorem validEvenDivs_drop : ∀ {k ds}, ValidEvenDivs k ds → ∀ m, m ≤ k →
    ValidEvenDivs m (ds.drop (k - m)) := by
  intro k ds hv m hm
  induction k generalizing ds with
  | zero =>
      have hm0 : m = 0 := by omega
      subst hm0
      cases ds with
      | nil => exact trivial
      | cons _ _ => exact hv.elim
  | succ k ih =>
      cases ds with
      | nil => exact hv.elim
      | cons d ds' =>
          by_cases hmk : m = k + 1
          · subst hmk; simpa using hv
          · have hmle : m ≤ k := by omega
            have hsub : k + 1 - m = (k - m) + 1 := by omega
            rw [hsub, List.drop_succ_cons]
            exact ih hv.2 hmle

theorem luckyStage_mono_i (k : ℕ) : Monotone (luckyStage k) := by
  induction k with
  | zero => intro a b h; simp [luckyStage]; omega
  | succ k ih =>
      intro a b h
      simp only [luckyStage]
      exact ih (Nat.add_le_add h (Nat.div_le_div_right h))

theorem luckyStage_le_succ (k i : ℕ) : luckyStage k i ≤ luckyStage (k + 1) i := by
  simp only [luckyStage]
  exact luckyStage_mono_i k (Nat.le_add_right i _)

theorem luckyStage_diag_mono {a b : ℕ} (h : a ≤ b) :
    luckyStage a (a + 1) ≤ luckyStage b (b + 1) := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; exact le_rfl
  | succ b ih =>
      by_cases hab : a = b + 1
      · subst hab; exact le_rfl
      · exact (ih (by omega)).trans
          ((luckyStage_mono_i b (by omega)).trans (luckyStage_le_succ b (b + 2)))

theorem luckyStage_stable (K : ℕ) {m i : ℕ} (hm : K ≤ m) (hi : i < luckyStage K (K + 1) - 1) :
    luckyStage m i = luckyStage K i := by
  induction m with
  | zero =>
      have hK : K = 0 := by omega
      subst hK; rfl
  | succ m ih =>
      by_cases hKm : K = m + 1
      · subst hKm; rfl
      · have hle : K ≤ m := by omega
        have hdiag : luckyStage K (K + 1) ≤ luckyStage m (m + 1) := luckyStage_diag_mono hle
        have hlt : i < luckyStage m (m + 1) - 1 := by omega
        rw [luckyStage, Nat.div_eq_of_lt hlt, Nat.add_zero]
        exact ih hle

theorem evenLuckyStage_mono_i (k : ℕ) : Monotone (evenLuckyStage k) := by
  induction k with
  | zero => intro a b h; simp [evenLuckyStage]; omega
  | succ k ih =>
      intro a b h
      simp only [evenLuckyStage]
      exact ih (Nat.add_le_add h (Nat.div_le_div_right h))

theorem evenLuckyStage_le_succ (k i : ℕ) : evenLuckyStage k i ≤ evenLuckyStage (k + 1) i := by
  simp only [evenLuckyStage]
  exact evenLuckyStage_mono_i k (Nat.le_add_right i _)

theorem evenLuckyStage_diag_mono {a b : ℕ} (h : a ≤ b) :
    evenLuckyStage a (a + 1) ≤ evenLuckyStage b (b + 1) := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; exact le_rfl
  | succ b ih =>
      by_cases hab : a = b + 1
      · subst hab; exact le_rfl
      · exact (ih (by omega)).trans
          ((evenLuckyStage_mono_i b (by omega)).trans (evenLuckyStage_le_succ b (b + 2)))

theorem evenLuckyStage_stable (K : ℕ) {m i : ℕ} (hm : K ≤ m) (hi : i < evenLuckyStage K (K + 1) - 1) :
    evenLuckyStage m i = evenLuckyStage K i := by
  induction m with
  | zero =>
      have hK : K = 0 := by omega
      subst hK; rfl
  | succ m ih =>
      by_cases hKm : K = m + 1
      · subst hKm; rfl
      · have hle : K ≤ m := by omega
        have hdiag : evenLuckyStage K (K + 1) ≤ evenLuckyStage m (m + 1) := evenLuckyStage_diag_mono hle
        have hlt : i < evenLuckyStage m (m + 1) - 1 := by omega
        rw [evenLuckyStage, Nat.div_eq_of_lt hlt, Nat.add_zero]
        exact ih hle

def K_odd : ℕ := 191
def K_even : ℕ := 197

def oddDivs : List ℕ := [
  1290, 1284, 1280, 1274, 1262, 1260, 1250, 1248, 1244, 1232, 1230, 1218, 1208, 1202, 1200, 1196,
  1188, 1182, 1178, 1166, 1154, 1146, 1122, 1116, 1106, 1104, 1100, 1094, 1092, 1086, 1056, 1052,
  1040, 1038, 1028, 1022, 1020, 1010, 1008, 996, 992, 990, 980, 978, 974, 960, 956, 936,
  932, 930, 926, 924, 902, 896, 894, 884, 882, 872, 866, 854, 840, 830, 822, 818,
  804, 800, 786, 780, 776, 768, 744, 740, 738, 734, 728, 726, 722, 716, 698, 692,
  684, 678, 672, 654, 650, 644, 642, 638, 630, 620, 618, 614, 612, 600, 590, 582,
  578, 576, 558, 552, 540, 536, 534, 528, 518, 516, 510, 494, 488, 486, 482, 476,
  474, 462, 450, 432, 428, 426, 420, 414, 408, 398, 392, 390, 384, 366, 360, 356,
  348, 338, 330, 326, 320, 318, 306, 302, 296, 288, 284, 282, 272, 266, 260, 258,
  240, 236, 234, 230, 222, 218, 210, 204, 200, 194, 192, 188, 170, 168, 162, 158,
  150, 140, 134, 132, 128, 126, 114, 110, 104, 98, 92, 86, 78, 74, 72, 68,
  66, 62, 50, 48, 42, 36, 32, 30, 24, 20, 14, 12, 8, 6, 2
]

def evenDivs : List ℕ := [
  1297, 1269, 1267, 1257, 1249, 1241, 1235, 1227, 1219, 1217, 1209, 1205, 1195, 1187, 1185, 1173,
  1161, 1155, 1141, 1137, 1125, 1113, 1107, 1093, 1091, 1089, 1077, 1073, 1067, 1057, 1049, 1043,
  1035, 1029, 1009, 1001, 997, 995, 993, 985, 981, 971, 965, 963, 961, 953, 945, 937,
  921, 915, 913, 905, 899, 885, 883, 881, 873, 869, 867, 851, 837, 825, 821, 817,
  803, 793, 789, 779, 777, 771, 753, 745, 741, 739, 737, 723, 715, 713, 709, 707,
  705, 689, 683, 673, 665, 659, 645, 643, 641, 629, 627, 613, 601, 597, 595, 587,
  585, 577, 569, 547, 545, 533, 531, 523, 521, 517, 515, 501, 497, 489, 481, 473,
  469, 457, 451, 441, 437, 435, 433, 425, 419, 417, 405, 393, 389, 387, 385, 373,
  371, 361, 357, 353, 345, 331, 325, 323, 313, 309, 307, 299, 297, 289, 281, 277,
  267, 261, 259, 245, 243, 233, 229, 227, 217, 213, 211, 197, 195, 185, 181, 177,
  171, 169, 163, 149, 147, 139, 137, 131, 129, 117, 115, 113, 107, 101, 99, 97,
  89, 83, 75, 69, 67, 57, 53, 51, 49, 43, 41, 35, 33, 25, 21, 19,
  17, 11, 9, 5, 3
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem oddDivs_valid : ValidOddDivs K_odd oddDivs :=
  checkValidOdd_sound K_odd oddDivs (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem evenDivs_valid : ValidEvenDivs K_even evenDivs :=
  checkValidEven_sound K_even evenDivs (by decide)

def evalOdd (n : ℕ) : ℕ :=
  2 * applyDivs (oddDivs.drop (K_odd - n)) n + 1

def evalEven (n : ℕ) : ℕ :=
  2 * applyDivs (evenDivs.drop (K_even - n)) n + 2

set_option maxRecDepth 200000 in
theorem luckyStage_K_odd_bound : luckyStage K_odd (K_odd + 1) = 1303 := by
  rw [luckyStage_eq_of_valid oddDivs_valid]
  decide

set_option maxRecDepth 200000 in
theorem evenLuckyStage_K_even_bound : evenLuckyStage K_even (K_even + 1) = 1300 := by
  rw [evenLuckyStage_eq_of_valid evenDivs_valid]
  decide

theorem luckyStage_eq_evalOdd {n : ℕ} (hn : n < 1302) :
    luckyStage n n = evalOdd n := by
  by_cases hle : n ≤ K_odd
  · exact luckyStage_eq_of_valid (validOddDivs_drop oddDivs_valid n hle) n
  · have hge : K_odd ≤ n := by omega
    have hsub : K_odd - n = 0 := by omega
    rw [luckyStage_stable K_odd hge (by rw [luckyStage_K_odd_bound]; omega)]
    rw [luckyStage_eq_of_valid oddDivs_valid]
    simp [evalOdd, hsub]

theorem evenLuckyStage_eq_evalEven {n : ℕ} (hn : n < 1299) :
    evenLuckyStage n n = evalEven n := by
  by_cases hle : n ≤ K_even
  · exact evenLuckyStage_eq_of_valid (validEvenDivs_drop evenDivs_valid n hle) n
  · have hge : K_even ≤ n := by omega
    have hsub : K_even - n = 0 := by omega
    rw [evenLuckyStage_stable K_even hge (by rw [evenLuckyStage_K_even_bound]; omega)]
    rw [evenLuckyStage_eq_of_valid evenDivs_valid]
    simp [evalEven, hsub]

def oddTwinPairs : List (ℕ × ℕ) := [
  (204, 1417), (282, 2065), (401, 3097), (435, 3409), (480, 3793), (514, 4105), (621, 5137), (633, 5233),
  (639, 5293), (647, 5377), (709, 5965), (780, 6661), (791, 6745), (854, 7357), (869, 7501), (908, 7897),
  (918, 7969), (921, 8005), (942, 8221), (957, 8365), (966, 8473), (1002, 8833), (1005, 8869), (1014, 8977),
  (1022, 9061), (1024, 9073), (1068, 9481), (1086, 9661), (1114, 9985), (1116, 9997), (1124, 10069), (1161, 10441),
  (1176, 10585), (1178, 10597), (1206, 10909), (1208, 10921), (1223, 11089), (1239, 11245), (1248, 11341), (1253, 11389),
  (1258, 11425), (1260, 11437), (1272, 11581), (1278, 11641), (1282, 11677), (1296, 11833), (1298, 11845)
]

def evenTwinPairs : List (ℕ × ℕ) := [
  (0, 2), (3, 10), (9, 34), (13, 50), (36, 170), (46, 228), (57, 298), (101, 586),
  (230, 1538), (253, 1706), (262, 1802), (301, 2114), (316, 2242), (333, 2378), (338, 2410), (369, 2676),
  (390, 2834), (430, 3202), (458, 3444), (460, 3458), (485, 3682), (491, 3732), (578, 4500), (583, 4546),
  (589, 4610), (592, 4618), (646, 5122), (656, 5186), (660, 5234), (666, 5290), (673, 5354), (698, 5556),
  (753, 6122), (755, 6130), (760, 6178), (782, 6338), (787, 6410), (793, 6468), (799, 6530), (805, 6578),
  (809, 6602), (814, 6660), (823, 6756), (832, 6852), (844, 6962), (860, 7092), (873, 7210), (877, 7236),
  (886, 7346), (905, 7538), (913, 7586), (918, 7658), (979, 8244), (1010, 8554), (1016, 8594), (1027, 8676),
  (1031, 8724), (1044, 8882), (1109, 9492), (1164, 10034), (1189, 10282), (1228, 10644), (1260, 10980), (1278, 11124),
  (1297, 11314)
]

def checkOddPair (e : ℕ × ℕ) : Bool :=
  decide (e.1 + 1 < 1302) &&
  decide (evalOdd e.1 = e.2) &&
  decide (evalOdd (e.1 + 1) = e.2 + 2)

def checkEvenPair (e : ℕ × ℕ) : Bool :=
  decide (e.1 + 1 < 1299) &&
  decide (evalEven e.1 = e.2) &&
  decide (evalEven (e.1 + 1) = e.2 + 2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem oddTwinPairs_ok : oddTwinPairs.all checkOddPair = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem evenTwinPairs_ok : evenTwinPairs.all checkEvenPair = true := by decide

theorem oddTwinPair_sound {i n v : ℕ} (h : oddTwinPairs[i]? = some (n, v)) :
    IsTwinLucky v ∧ IsTwinLucky (v + 2) := by
  have hmem : (n, v) ∈ oddTwinPairs := List.mem_of_getElem? h
  have hc := List.all_eq_true.mp oddTwinPairs_ok (n, v) hmem
  simp only [checkOddPair, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hlt, h1⟩, h2⟩ := hc
  have hl1 : IsLucky v := ⟨n, (luckyStage_eq_evalOdd (by omega)).trans h1⟩
  have hl2 : IsLucky (v + 2) := ⟨n + 1, (luckyStage_eq_evalOdd hlt).trans h2⟩
  refine ⟨⟨hl1, Or.inl hl2⟩, ⟨hl2, Or.inr ⟨by omega, ?_⟩⟩⟩
  simpa using hl1

theorem evenTwinPair_sound {i n v : ℕ} (h : evenTwinPairs[i]? = some (n, v)) :
    IsTwinEvenLucky v ∧ IsTwinEvenLucky (v + 2) := by
  have hmem : (n, v) ∈ evenTwinPairs := List.mem_of_getElem? h
  have hc := List.all_eq_true.mp evenTwinPairs_ok (n, v) hmem
  simp only [checkEvenPair, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hlt, h1⟩, h2⟩ := hc
  have hl1 : IsEvenLucky v := ⟨n, (evenLuckyStage_eq_evalEven (by omega)).trans h1⟩
  have hl2 : IsEvenLucky (v + 2) := ⟨n + 1, (evenLuckyStage_eq_evalEven hlt).trans h2⟩
  refine ⟨⟨hl1, Or.inl hl2⟩, ⟨hl2, Or.inr ⟨by omega, ?_⟩⟩⟩
  simpa using hl1

/-- Witness table for `k = 801 + j` (`0 ≤ j < 800`): `(ip, add2p, iq, add2q)`. -/
def cover800 : List (ℕ × Bool × ℕ × Bool) := [
  (14, false, 11, false), (2, false, 38, false), (6, false, 22, true), (26, false, 4, false), (27, false, 0, false),
  (27, true, 1, true), (6, true, 23, true), (27, true, 2, true), (27, false, 3, false), (1, false, 51, false),
  (13, false, 13, false), (14, true, 12, true), (18, false, 8, false), (13, true, 14, true), (26, true, 6, true),
  (8, false, 22, true), (17, false, 10, false), (3, false, 36, false), (27, false, 4, false), (8, true, 23, true),
  (2, false, 42, true), (11, true, 17, true), (14, false, 13, false), (27, false, 5, true), (8, false, 24, false),
  (14, true, 14, true), (18, false, 9, false), (3, false, 38, false), (2, false, 43, true), (27, true, 6, true),
  (4, true, 34, true), (28, false, 0, false), (28, true, 1, true), (29, true, 1, true), (28, true, 2, true),
  (28, false, 3, false), (29, false, 3, false), (2, false, 44, false), (30, false, 0, false), (30, true, 1, true),
  (0, false, 55, true), (30, true, 2, true), (30, false, 3, false), (4, false, 35, false), (15, true, 12, true),
  (28, false, 4, false), (29, false, 4, false), (14, false, 15, true), (13, false, 16, false), (4, false, 36, false),
  (28, false, 5, true), (29, false, 5, true), (30, false, 4, false), (27, true, 7, true), (4, false, 37, true),
  (20, false, 10, false), (28, true, 6, true), (30, false, 5, true), (15, true, 14, true), (6, false, 27, false),
  (18, false, 11, false), (16, false, 13, false), (7, true, 26, true), (30, true, 6, true), (16, true, 14, true),
  (11, false, 21, true), (22, false, 8, false), (17, true, 14, true), (6, true, 29, true), (31, false, 0, false),
  (31, true, 1, true), (18, true, 12, true), (31, true, 2, true), (31, false, 3, false), (3, false, 45, true),
  (5, false, 36, false), (8, false, 28, false), (21, false, 9, false), (4, false, 42, true), (13, true, 17, true),
  (28, true, 7, true), (32, false, 0, false), (32, true, 1, true), (31, false, 4, false), (32, true, 2, true),
  (32, false, 3, false), (33, false, 3, false), (30, true, 7, true), (31, false, 5, true), (17, false, 15, true),
  (6, false, 31, true), (14, true, 17, true), (20, true, 12, true), (15, false, 16, false), (31, true, 6, true),
  (32, false, 4, false), (33, false, 4, false), (25, false, 9, false), (7, false, 31, true), (13, false, 18, true),
  (32, false, 5, true), (33, false, 5, true), (17, false, 16, false), (20, false, 13, false), (24, false, 10, false),
  (25, false, 10, false), (32, true, 6, true), (33, true, 6, true), (34, false, 0, false), (34, true, 1, true),
  (35, true, 1, true), (34, true, 2, true), (34, false, 3, false), (35, false, 3, false), (22, false, 11, false),
  (3, false, 50, false), (4, true, 46, true), (26, false, 8, false), (31, true, 7, true), (13, true, 20, true),
  (18, false, 16, false), (3, false, 51, false), (34, false, 4, false), (35, false, 4, false), (36, true, 1, true),
  (22, true, 12, true), (36, true, 2, true), (34, false, 5, true), (35, false, 5, true), (11, false, 22, true),
  (32, true, 7, true), (33, true, 7, true), (27, false, 8, false), (34, true, 6, true), (35, true, 6, true),
  (14, false, 21, true), (37, false, 0, false), (37, true, 1, true), (11, false, 24, false), (37, true, 2, true),
  (37, false, 3, false), (20, false, 16, false), (36, false, 5, true), (4, false, 49, false), (38, false, 0, false),
  (38, true, 1, true), (27, false, 9, false), (38, true, 2, true), (38, false, 3, false), (39, true, 1, true),
  (37, false, 4, false), (40, false, 0, false), (40, true, 1, true), (41, true, 1, true), (40, true, 2, true),
  (37, false, 5, true), (41, false, 3, false), (34, true, 7, true), (38, false, 4, false), (28, false, 8, false),
  (29, false, 8, false), (37, true, 6, true), (39, false, 4, false), (38, false, 5, true), (42, false, 0, false),
  (42, true, 1, true), (30, false, 8, false), (42, true, 2, true), (42, false, 3, false), (38, true, 6, true),
  (40, false, 5, true), (41, false, 5, true), (44, false, 0, false), (28, false, 9, false), (29, false, 9, false),
  (44, true, 2, true), (40, true, 6, true), (41, true, 6, true), (42, false, 4, false), (8, false, 37, true),
  (30, false, 9, false), (28, false, 10, false), (29, false, 10, false), (42, false, 5, true), (8, false, 38, false),
  (37, true, 7, true), (45, true, 1, true), (46, true, 1, true), (45, true, 2, true), (42, true, 6, true),
  (46, false, 3, false), (27, true, 12, true), (20, false, 18, true), (38, true, 7, true), (43, true, 6, true),
  (18, false, 21, true), (13, false, 24, false), (31, false, 8, false), (6, false, 43, true), (45, false, 4, false),
  (40, true, 7, true), (41, true, 7, true), (27, false, 13, false), (14, true, 23, true), (45, false, 5, true),
  (27, true, 14, true), (7, false, 43, true), (28, false, 11, false), (29, false, 11, false), (32, false, 8, false),
  (45, true, 6, true), (31, false, 9, false), (26, false, 15, true), (42, true, 7, true), (30, false, 11, false),
  (7, false, 44, false), (20, false, 21, true), (11, false, 31, true), (28, true, 12, true), (29, true, 12, true),
  (8, false, 44, false), (44, true, 7, true), (25, true, 17, true), (32, false, 9, false), (33, false, 9, false),
  (30, true, 12, true), (7, false, 45, true), (27, false, 15, true), (6, true, 46, true), (28, false, 13, false),
  (29, false, 13, false), (32, false, 10, false), (28, true, 14, true), (29, true, 14, true), (45, true, 7, true),
  (46, true, 7, true), (34, false, 8, false), (35, false, 8, false), (16, false, 22, true), (30, true, 14, true),
  (27, false, 16, false), (17, false, 22, true), (16, true, 23, true), (8, false, 47, true), (13, false, 27, false),
  (31, false, 11, false), (21, false, 21, true), (16, false, 24, false), (13, false, 28, false), (22, false, 21, true),
  (34, false, 9, false), (35, false, 9, false), (8, false, 48, false), (13, true, 29, true), (28, false, 15, true),
  (29, false, 15, true), (31, true, 12, true), (32, false, 11, false), (33, false, 11, false), (18, false, 22, true),
  (14, false, 28, false), (30, false, 15, true), (25, true, 20, true), (18, true, 23, true), (37, false, 8, false),
  (36, false, 9, false), (25, false, 21, true), (31, false, 13, false), (32, true, 12, true), (33, true, 12, true),
  (31, true, 14, true), (27, true, 17, true), (38, false, 8, false), (36, false, 10, false), (30, false, 16, false),
  (13, false, 31, true), (39, false, 8, false), (26, false, 19, false), (37, false, 9, false), (40, false, 8, false),
  (41, false, 8, false), (5, false, 57, false), (32, true, 14, true), (33, true, 14, true), (34, false, 11, false),
  (35, false, 11, false), (38, false, 9, false), (14, false, 31, true), (11, false, 36, false), (20, false, 24, false),
  (39, false, 9, false), (27, false, 18, true), (42, false, 8, false), (40, false, 9, false), (41, false, 9, false),
  (34, true, 12, true), (35, true, 12, true), (43, false, 8, false), (28, true, 17, true), (29, true, 17, true),
  (44, false, 8, false), (40, false, 10, false), (17, false, 28, false), (15, false, 30, false), (32, false, 15, true),
  (30, true, 17, true), (42, false, 9, false), (17, true, 29, true), (10, false, 48, false), (34, true, 14, true),
  (35, true, 14, true), (43, false, 9, false), (37, false, 11, false), (45, false, 8, false), (44, false, 9, false),
  (27, false, 21, true), (18, false, 27, false), (11, false, 42, true), (28, false, 18, true), (29, false, 18, true),
  (38, false, 11, false), (36, false, 13, false), (13, false, 32, false), (37, true, 12, true), (36, true, 14, true),
  (30, false, 18, true), (16, false, 31, true), (45, false, 9, false), (46, false, 9, false), (17, false, 31, true),
  (18, false, 30, false), (38, true, 12, true), (35, false, 15, true), (24, true, 23, true), (14, false, 32, false),
  (39, true, 12, true), (31, true, 17, true), (37, true, 14, true), (40, true, 12, true), (41, true, 12, true),
  (42, false, 11, false), (20, false, 28, false), (28, false, 21, true), (29, false, 21, true), (34, false, 16, false),
  (38, true, 14, true), (36, false, 15, true), (18, false, 31, true), (32, true, 17, true), (30, false, 21, true),
  (41, false, 13, false), (42, true, 12, true), (40, true, 14, true), (41, true, 14, true), (6, false, 56, true),
  (11, true, 46, true), (31, false, 18, true), (11, false, 47, true), (14, false, 36, false), (44, true, 12, true),
  (13, false, 39, false), (45, false, 11, false), (46, false, 11, false), (14, false, 37, true), (26, false, 22, true),
  (42, true, 14, true), (11, false, 48, false), (38, false, 15, true), (32, false, 18, true), (33, false, 18, true),
  (44, false, 13, false), (39, false, 15, true), (45, true, 12, true), (44, true, 14, true), (40, false, 15, true),
  (34, true, 17, true), (35, true, 17, true), (17, true, 33, true), (16, true, 34, true), (27, false, 22, true),
  (31, false, 21, true), (17, true, 34, true), (11, false, 49, false), (27, true, 23, true), (46, false, 13, false),
  (15, false, 35, false), (45, true, 14, true), (46, true, 14, true), (27, false, 24, false), (33, true, 20, true),
  (36, true, 17, true), (25, false, 28, false), (32, false, 21, true), (33, false, 21, true), (18, false, 32, false),
  (34, false, 18, true), (35, false, 18, true), (16, false, 36, false), (21, false, 31, true), (18, true, 34, true),
  (17, false, 36, false), (25, false, 30, false), (16, false, 37, true), (37, true, 17, true), (14, false, 44, false),
  (17, false, 37, true), (28, false, 22, true), (29, false, 22, true), (45, false, 15, true), (46, false, 15, true),
  (28, true, 23, true), (38, true, 17, true), (18, false, 35, false), (30, false, 22, true), (17, false, 39, false),
  (28, false, 24, false), (29, false, 24, false), (30, true, 23, true), (40, true, 17, true), (34, false, 21, true),
  (35, false, 21, true), (26, false, 27, false), (30, false, 24, false), (37, false, 18, true), (13, false, 48, false),
  (26, false, 28, false), (16, false, 42, true), (14, false, 47, true), (15, false, 43, true), (17, false, 42, true),
  (26, true, 29, true), (42, true, 17, true), (18, false, 39, false), (20, false, 35, false), (36, false, 21, true),
  (39, false, 18, true), (27, false, 27, false), (17, false, 43, true), (40, false, 18, true), (44, true, 17, true),
  (27, false, 28, false), (11, false, 52, true), (4, false, 63, true), (16, false, 44, false), (31, false, 22, true),
  (27, true, 29, true), (17, false, 44, false), (37, false, 21, true), (31, true, 23, true), (20, false, 38, false),
  (27, false, 30, false), (42, false, 18, true), (45, true, 17, true), (31, false, 24, false), (16, false, 45, true),
  (38, false, 21, true), (32, false, 22, true), (33, false, 22, true), (15, true, 46, true), (44, false, 18, true),
  (32, true, 23, true), (33, true, 23, true), (40, false, 21, true), (41, false, 21, true), (29, false, 27, false),
  (32, false, 24, false), (33, false, 24, false), (28, false, 28, false), (29, false, 28, false), (17, false, 47, true),
  (30, false, 27, false), (42, true, 20, true), (28, true, 29, true), (29, true, 29, true), (30, false, 28, false),
  (42, false, 21, true), (20, false, 43, true), (28, false, 30, false), (29, false, 30, false), (30, true, 29, true),
  (43, false, 21, true), (11, false, 56, true), (22, false, 38, false), (34, false, 22, true), (35, false, 22, true),
  (20, false, 44, false), (22, false, 39, false), (34, true, 23, true), (35, true, 23, true), (25, false, 36, false),
  (21, false, 41, true), (16, false, 49, false), (34, false, 24, false), (35, false, 24, false), (17, false, 49, false),
  (16, false, 50, false), (45, false, 21, true), (46, false, 21, true), (36, false, 22, true), (26, false, 32, false),
  (26, true, 33, true), (31, false, 27, false), (36, true, 23, true), (25, false, 39, false), (26, true, 34, true),
  (31, false, 28, false), (20, true, 46, true), (36, false, 24, false), (20, false, 47, true), (22, false, 43, true),
  (31, true, 29, true), (37, false, 22, true), (18, false, 49, false), (32, false, 27, false), (33, false, 27, false),
  (37, true, 23, true), (18, false, 50, false), (32, false, 28, false), (33, false, 28, false), (38, false, 22, true),
  (37, false, 24, false), (37, true, 25, true), (32, true, 29, true), (38, true, 23, true), (19, false, 49, false),
  (24, false, 43, true), (40, false, 22, true), (41, false, 22, true), (38, false, 24, false), (22, false, 45, true),
  (40, true, 23, true), (41, true, 23, true), (39, false, 24, false), (20, false, 49, false), (24, false, 44, false),
  (40, false, 24, false), (41, false, 24, false), (20, false, 50, false), (27, false, 36, false), (42, false, 22, true),
  (34, false, 27, false), (35, false, 27, false), (29, false, 32, false), (42, true, 23, true), (34, false, 28, false),
  (35, false, 28, false), (28, true, 34, true), (44, false, 22, true), (42, false, 24, false), (34, true, 29, true),
  (35, true, 29, true), (44, true, 23, true), (26, false, 42, true), (30, true, 34, true), (34, false, 30, false),
  (36, false, 27, false), (44, false, 24, false), (24, false, 47, true), (25, false, 47, true), (36, false, 28, false),
  (45, false, 22, true), (46, false, 22, true), (7, false, 63, true), (21, false, 49, false), (45, true, 23, true),
  (28, false, 36, false), (29, false, 36, false), (27, false, 42, true), (37, false, 27, false), (45, false, 24, false),
  (46, false, 24, false), (29, false, 37, true), (37, false, 28, false), (21, false, 51, false), (9, false, 63, true),
  (27, false, 43, true), (38, false, 27, false), (37, true, 29, true), (40, true, 26, true), (31, false, 32, false),
  (38, false, 28, false), (28, false, 40, false), (37, false, 30, false), (40, false, 27, false), (27, false, 44, false),
  (38, true, 29, true), (30, false, 39, false), (40, false, 28, false), (41, false, 28, false), (39, true, 29, true),
  (38, false, 30, false), (32, false, 32, false), (40, true, 29, true), (41, true, 29, true), (28, false, 42, true),
  (29, false, 42, true), (42, false, 27, false), (33, true, 34, true), (41, false, 30, false), (37, false, 31, true),
  (42, false, 28, false), (30, false, 42, true), (28, false, 43, true), (31, false, 36, false), (44, false, 27, false),
  (42, true, 29, true), (17, false, 57, false), (27, false, 47, true), (44, false, 28, false), (30, false, 43, true),
  (42, false, 30, false), (28, false, 44, false), (29, false, 44, false), (44, true, 29, true), (40, false, 31, true),
  (32, false, 36, false), (33, false, 36, false), (45, false, 27, false), (30, false, 44, false), (35, false, 32, false),
  (32, false, 37, true), (45, false, 28, false), (46, false, 28, false), (34, true, 34, true), (35, true, 34, true),
  (32, false, 38, false), (45, true, 29, true), (46, true, 29, true), (20, false, 55, true), (32, false, 39, false),
  (33, false, 39, false), (45, false, 30, false), (31, false, 42, true), (36, false, 32, false), (28, false, 47, true),
  (29, false, 47, true), (27, false, 50, false), (35, false, 35, false), (36, true, 34, true), (30, true, 46, true),
  (31, false, 43, true), (30, false, 47, true), (34, false, 36, false), (35, false, 36, false), (32, false, 42, true),
  (33, false, 42, true), (37, false, 32, false), (34, false, 37, true), (35, false, 37, true), (31, false, 44, false),
  (30, false, 48, false), (37, true, 34, true), (32, false, 43, true), (33, false, 43, true), (38, false, 32, false),
  (38, true, 33, true), (34, false, 39, false), (36, false, 36, false), (39, false, 32, false), (38, true, 34, true),
  (29, false, 49, false), (32, false, 44, false), (33, false, 44, false), (39, true, 34, true), (29, false, 50, false),
  (22, false, 56, true), (40, true, 34, true), (41, true, 34, true), (25, true, 53, true), (28, false, 51, false),
  (37, false, 36, false), (34, false, 42, true), (35, false, 42, true), (33, false, 45, true), (42, false, 32, false),
  (37, false, 37, true), (30, false, 51, false), (24, false, 55, true), (38, false, 36, false), (42, true, 34, true),
  (35, false, 43, true), (31, false, 48, false), (39, false, 36, false), (38, false, 37, true), (32, false, 47, true),
  (40, false, 36, false), (41, false, 36, false), (44, true, 34, true), (34, false, 44, false), (35, false, 44, false),
  (40, false, 37, true), (41, false, 37, true), (38, false, 39, false), (32, false, 48, false), (36, false, 43, true),
  (45, false, 32, false), (46, false, 32, false), (31, false, 49, false), (42, false, 36, false), (37, false, 42, true),
  (45, true, 34, true), (46, true, 34, true), (26, true, 53, true), (36, false, 44, false), (12, true, 64, true),
  (26, false, 54, false), (44, false, 36, false), (38, false, 42, true), (43, false, 37, true), (32, false, 49, false),
  (33, false, 49, false), (34, false, 47, true), (35, false, 47, true), (32, false, 50, false), (40, false, 42, true),
  (41, false, 42, true), (37, false, 44, false), (43, false, 39, false), (28, false, 52, true), (45, false, 36, false),
  (46, false, 36, false), (35, false, 48, false), (40, false, 43, true), (41, false, 43, true), (38, false, 44, false),
  (46, false, 37, true), (36, false, 47, true), (42, false, 42, true), (39, false, 44, false), (45, false, 38, false),
  (46, false, 38, false), (40, false, 44, false), (41, false, 44, false), (45, false, 39, false), (46, false, 39, false),
  (44, false, 42, true), (34, false, 49, false), (35, false, 49, false), (23, false, 58, true), (37, false, 47, true),
  (34, false, 50, false), (35, false, 50, false), (40, false, 45, true), (44, false, 43, true), (42, false, 44, false),
  (38, true, 46, true), (34, false, 51, false), (38, false, 47, true), (45, false, 42, true), (46, false, 42, true),
  (16, false, 61, true), (39, false, 47, true), (44, false, 44, false), (41, true, 46, true), (40, false, 47, true),
  (41, false, 47, true), (45, false, 43, true), (46, false, 43, true), (28, false, 56, true), (29, false, 56, true),
  (39, false, 48, false), (36, false, 51, false), (20, true, 60, true), (40, false, 48, false), (37, false, 49, false),
  (45, false, 44, false), (46, false, 44, false), (42, false, 47, true), (37, false, 50, false), (33, false, 52, true),
  (43, true, 46, true), (28, false, 57, false), (38, false, 49, false), (44, true, 46, true), (37, false, 51, false),
  (44, false, 47, true), (39, false, 49, false), (46, false, 45, true), (30, false, 57, false), (40, false, 49, false),
  (41, false, 49, false), (43, false, 48, false), (38, false, 51, false), (40, false, 50, false), (41, false, 50, false),
  (31, false, 54, false), (45, true, 46, true), (46, true, 46, true), (45, false, 47, true), (46, false, 47, true),
  (41, false, 51, false), (25, false, 59, false), (42, false, 49, false), (17, false, 63, true), (32, true, 53, true),
  (34, false, 52, true), (42, false, 50, false), (45, false, 48, false), (46, false, 48, false), (18, false, 62, true)
]

def checkCoverList : ℕ → List (ℕ × Bool × ℕ × Bool) → Bool
  | _, [] => true
  | k, (ip, up, iq, uq) :: rest =>
      match oddTwinPairs[ip]?, evenTwinPairs[iq]? with
      | some (_, pv), some (_, qv) =>
          let p := pv + (if up then 2 else 0)
          let q := qv + (if uq then 2 else 0)
          decide (p + q = 12 * k + 3) && checkCoverList (k + 1) rest
      | _, _ => false

theorem checkCoverList_sound : ∀ (k0 : ℕ) (l : List (ℕ × Bool × ℕ × Bool)),
    checkCoverList k0 l = true →
    ∀ k : ℕ, k0 ≤ k → k < k0 + l.length →
      ∃ p q : ℕ, p + q = 12 * k + 3 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q
  | _, [], _, k, hlo, hhi => by simp at hhi; omega
  | k0, (ip, up, iq, uq) :: rest, hc, k, hlo, hhi => by
      simp only [checkCoverList] at hc
      cases hop : oddTwinPairs[ip]? with
      | none => simp [hop] at hc
      | some ep =>
          cases heq : evenTwinPairs[iq]? with
          | none => simp [hop, heq] at hc
          | some eq =>
              simp only [hop, heq, Bool.and_eq_true, decide_eq_true_eq] at hc
              by_cases hk : k = k0
              · subst hk
                refine ⟨ep.2 + (if up then 2 else 0), eq.2 + (if uq then 2 else 0), hc.1, ?_, ?_⟩
                · have hp := oddTwinPair_sound hop
                  cases up
                  · simpa using hp.1
                  · simpa using hp.2
                · have hq := evenTwinPair_sound heq
                  cases uq
                  · simpa using hq.1
                  · simpa using hq.2
              · have hrec := checkCoverList_sound (k0 + 1) rest hc.2 k (by omega)
                  (by simp only [List.length_cons] at hhi; omega)
                exact hrec

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem checkAll800_ok : checkCoverList 801 cover800 = true := by decide

set_option maxRecDepth 200000 in
theorem cover800_length : cover800.length = 800 := by decide

/-- Complete proof of `OMA.R_oeis_a057748_R2_H1_R1_H2_R1_H2_R1.H1`. -/
theorem solution : OMA.R_oeis_a057748_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi
  exact checkCoverList_sound 801 cover800 checkAll800_ok k (by omega) (by rw [cover800_length]; omega)

end W06S01_A057748_Proof

theorem OMA.solution : OMA.R_oeis_a057748_R2_H1_R1_H2_R1_H2_R1.H1 :=
  W06S01_A057748_Proof.solution
