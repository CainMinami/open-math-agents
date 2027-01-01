import OMAReductions.R_oeis_a237497_R1_H3_R1_H2_R1
import Mathlib

/-! Sort by k*(n-k) and pass both the product and its prime count
to the next block. This checks every interval just once.
Adapted from the prime counter in my proof for A238568 (#427885).
Credit: @sashaMSU. Statement by @azmiozgen. -/
namespace A237497Cert

private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | t+1 => if n < d*d then true else (n % d != 0) && trial n (d+1) t

private def prime (n : ℕ) : Bool :=
  if 173 < n ∧ n ≤ 173^2 then decide (n.Coprime (173).factorial)
  else decide (2 ≤ n) && trial n 2 n

private def count (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => count a t + if prime (a+t+1) then 1 else 0

private def check (z w a b : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => decide (a = z ∧ b = w)
  | (n,k,c)::xs =>
    decide (0 < k ∧ k < n ∧ a ≤ k*(n-k) ∧ b + count a (k*(n-k)-a) = c) &&
    (prime (2*k+1) && prime c) && check z w (k*(n-k)) c xs

private lemma trial_spec (n d t : ℕ) (ht : n.sqrt < d+t) :
    trial n d t = true ↔ ∀ m, d ≤ m → m ≤ n.sqrt → ¬ m ∣ n := by
  induction t generalizing d with
  | zero =>
    rw [trial]
    exact iff_of_true rfl (fun m h h' => by omega)
  | succ t ih =>
    rw [trial]
    split
    · have h : n.sqrt < d := lt_of_not_ge (fun he =>
        (show n < d*d by assumption).not_ge (Nat.le_sqrt.mp he))
      exact iff_of_true rfl (fun m h₁ h₂ => by omega)
    · have hd : d ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
      rw [Bool.and_eq_true, bne_iff_ne, ih _ (by omega), ne_eq, ← Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨h,h'⟩ m hm hm'
        rcases hm.eq_or_lt with rfl | lt
        · exact h
        exact h' m lt hm'
      · exact fun h => ⟨h d le_rfl hd, fun m hm => h m (by omega)⟩

private lemma prime_spec (n : ℕ) : prime n = true ↔ n.Prime := by
  unfold prime
  split
  · next h =>
      rw [decide_eq_true_eq]
      constructor
      · intro c
        refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun m hm hs hd => ?_⟩
        have le : m ≤ 173 := by nlinarith [Nat.le_sqrt.mp hs]
        have one := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) le)
        rw [c.gcd_eq_one] at one
        exact (by omega : m ≠ 1) (Nat.eq_one_of_dvd_one one)
      · intro hn
        rw [hn.coprime_iff_not_dvd, hn.dvd_factorial]
        omega
  · rw [Bool.and_eq_true, decide_eq_true_eq, trial_spec, Nat.prime_def_le_sqrt]
    have := Nat.sqrt_le_self n
    omega

private lemma extend (a t : ℕ) :
    a.primeCounting + count a t = (a+t).primeCounting := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    rw [count, ← add_assoc, ih, ← Nat.add_assoc]
    simp only [prime_spec]
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ (p := Nat.Prime) (a+t+1)]

private lemma sound {z w a b : ℕ} {xs : List (ℕ × ℕ × ℕ)}
    (hb : b = a.primeCounting) (hc : check z w a b xs = true)
    {n k c : ℕ} (hm : (n,k,c) ∈ xs) :
    0 < k ∧ k < n ∧ (2*k+1).Prime ∧ (k*(n-k)).primeCounting.Prime := by
  induction xs generalizing a b with
  | nil => simp at hm
  | cons row xs ih =>
    obtain ⟨r,j,l⟩ := row
    rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true, prime_spec, prime_spec] at hc
    obtain ⟨⟨⟨hj,hjr,haj,he⟩,hp⟩,hs⟩ := hc
    rw [hb,extend,Nat.add_sub_of_le haj] at he
    rcases List.mem_cons.mp hm with eq | tail
    · obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
      exact ⟨hj,hjr,hp.1,he.symm ▸ hp.2⟩
    exact ih he.symm hs tail

-- Record both endpoint counts so verification can run in small blocks.
private lemma join {a b r s z w : ℕ} {xs ys : List (ℕ × ℕ × ℕ)}
    (h : check r s a b xs = true) (g : check z w r s ys = true) :
    check z w a b (xs ++ ys) = true := by
  induction xs generalizing a b with
  | nil =>
    simp [check] at h
    obtain ⟨rfl,rfl⟩ := h
    exact g
  | cons row xs ih =>
    obtain ⟨n,k,c⟩ := row
    rw [check,Bool.and_eq_true] at h
    rw [List.cons_append,check,Bool.and_eq_true]
    exact ⟨h.1, ih h.2⟩

private def rows1 : List (ℕ × ℕ × ℕ) := [
  (332,1,67),(333,1,67),(334,1,67),(335,1,67),(336,1,67),(337,1,67),
  (354,1,71),(355,1,71),(356,1,71),(357,1,71),(358,1,71),(359,1,71),
  (368,1,73),(369,1,73),(370,1,73),(371,1,73),(372,1,73),(373,1,73),
  (402,1,79),(403,1,79),(404,1,79),(405,1,79),(406,1,79),(407,1,79),
  (408,1,79),(409,1,79),(432,1,83),(433,1,83),(462,1,89),(463,1,89),
  (510,1,97),(511,1,97),(512,1,97),(513,1,97),(514,1,97),(515,1,97),
  (516,1,97),(517,1,97),(518,1,97),(519,1,97),(520,1,97),(521,1,97),
  (548,1,101),(549,1,101),(550,1,101),(551,1,101),(552,1,101),(553,1,101),
  (554,1,101),(555,1,101),(556,1,101),(557,1,101),(564,1,103),(565,1,103),
  (566,1,103)]
set_option maxRecDepth 8192 in
private theorem block1 : check 565 103 0 0 rows1 = true := by decide +kernel

private def rows2 : List (ℕ × ℕ × ℕ) := [
  (567,1,103),(568,1,103),(569,1,103),(588,1,107),(589,1,107),(590,1,107),
  (591,1,107),(592,1,107),(593,1,107),(600,1,109),(601,1,109),(618,1,113),
  (311,2,113),(619,1,113),(360,2,127),(361,2,127),(389,2,137),(390,2,137),
  (391,2,137),(392,2,137),(393,2,137),(394,2,137),(395,2,137),(401,2,139),
  (441,2,151),(442,2,151),(464,2,157),(465,2,157),(312,3,157),(466,2,157),
  (486,2,163),(326,3,163),(487,2,163),(498,2,167),(499,2,167),(500,2,167),
  (347,3,173),(534,2,179),(535,2,179),(536,2,179),(546,2,181),(366,3,181),
  (547,2,181),(579,2,191),(388,3,191),(580,2,191),(581,2,191),(582,2,191),
  (583,2,191),(396,3,193),(603,2,197),(604,2,197),(605,2,197),(606,2,197),
  (607,2,197)]
set_option maxRecDepth 8192 in
private theorem block2 : check 1210 197 565 103 rows2 = true := by decide +kernel

private def rows3 : List (ℕ × ℕ × ℕ) := [
  (608,2,197),(611,2,199),(612,2,199),(410,3,199),(613,2,199),(436,3,211),
  (473,3,223),(474,3,223),(475,3,223),(476,3,223),(477,3,223),(481,3,227),
  (482,3,227),(494,3,233),(495,3,233),(496,3,233),(503,3,239),(504,3,239),
  (505,3,239),(506,3,239),(325,5,251),(544,3,257),(330,5,257),(545,3,257),
  (339,5,263),(560,3,263),(561,3,263),(340,5,263),(562,3,263),(341,5,263),
  (563,3,263),(342,5,263),(343,5,263),(350,5,269),(578,3,269),(351,5,269),
  (584,3,271),(585,3,271),(599,3,277),(314,6,283),(375,5,283),(620,3,283),
  (315,6,283),(376,5,283),(316,6,283),(377,5,283),(327,6,293),(344,6,307),
  (418,5,311)]
set_option maxRecDepth 8192 in
private theorem block3 : check 2065 311 1210 197 rows3 = true := by decide +kernel

private def rows4 : List (ℕ × ℕ × ℕ) := [
  (353,6,313),(425,5,317),(426,5,317),(427,5,317),(450,5,331),(451,5,331),
  (378,6,331),(452,5,331),(459,5,337),(397,6,347),(398,6,349),(489,5,359),
  (419,6,367),(318,8,367),(501,5,367),(420,6,367),(502,5,367),(319,8,367),
  (421,6,367),(320,8,367),(422,6,367),(423,6,367),(431,6,373),(527,5,379),
  (528,5,379),(448,6,383),(542,5,389),(348,8,397),(460,6,397),(349,8,397),
  (352,8,401),(321,9,409),(322,9,409),(331,9,419),(491,6,421)]
set_option maxRecDepth 8192 in
private theorem block4 : check 2910 421 2065 311 rows4 = true := by decide +kernel

private def rows5 : List (ℕ × ℕ × ℕ) := [
  (587,5,421),(492,6,421),(507,6,431),(384,8,431),(609,5,433),(525,6,443),
  (362,9,449),(412,8,457),(413,8,457),(414,8,457),(416,8,461),(313,11,467),
  (434,8,479),(574,6,479),(443,8,487),(586,6,487),(328,11,487),(444,8,487),
  (400,9,491),(453,8,499),(454,8,499),(338,11,503),(458,8,503),(424,9,521),
  (497,8,541)]
set_option maxRecDepth 8192 in
private theorem block5 : check 3912 541 2910 421 rows5 = true := by decide +kernel

private def rows6 : List (ℕ × ℕ × ℕ) := [
  (367,11,541),(457,9,557),(379,11,557),(383,11,563),(387,11,569),(484,9,587),
  (543,8,587),(324,14,593),(411,11,599),(558,8,599),(559,8,599),(417,11,607),
  (577,8,617),(435,11,631),(538,9,641)]
set_option maxRecDepth 8192 in
private theorem block6 : check 4761 641 3912 541 rows6 = true := by decide +kernel

private def rows7 : List (ℕ × ℕ × ℕ) := [
  (539,9,641),(445,11,641),(540,9,641),(541,9,643),(455,11,653),(363,14,653),
  (345,15,661),(461,11,661),(471,11,677),(572,9,677),(472,11,677),(573,9,677),
  (483,11,691),(385,14,691),(596,9,701),(597,9,701),(317,18,709),(374,15,709),
  (382,15,727),(523,11,739)]
set_option maxRecDepth 8192 in
private theorem block7 : check 5632 739 4761 641 rows7 = true := by decide +kernel

private def rows8 : List (ℕ × ℕ × ℕ) := [
  (530,11,751),(399,15,757),(365,18,811),(468,14,827),(616,11,857)]
set_option maxRecDepth 8192 in
private theorem block8 : check 6655 857 5632 739 rows8 = true := by decide +kernel

private def rows9 : List (ℕ × ℕ × ℕ) := [
  (490,14,859),(617,11,859),(346,21,877),(470,15,877),(323,23,887),(522,14,911),
  (380,20,919),(364,21,919),(386,21,971)]
set_option maxRecDepth 8192 in
private theorem block9 : check 7665 971 6655 857 rows9 = true := by decide +kernel

private def rows10 : List (ℕ × ℕ × ℕ) := [
  (526,15,971),(532,15,983),(456,18,997),(415,20,997),(469,18,1021),(594,14,1021),
  (381,23,1033),(439,20,1049),(440,20,1051),(575,15,1051),(614,14,1051),(485,18,1051),
  (615,14,1051),(576,15,1051),(446,20,1061)]
set_option maxRecDepth 8192 in
private theorem block10 : check 8520 1061 7665 971 rows10 = true := by decide +kernel

private def rows11 : List (ℕ × ℕ × ℕ) := [
  (430,21,1069),(610,15,1109),(524,18,1129),(438,23,1181)]
set_option maxRecDepth 8192 in
private theorem block11 : check 9545 1181 8520 1061 rows11 = true := by decide +kernel

private def rows12 : List (ℕ × ℕ × ℕ) := [
  (598,18,1277)]
set_option maxRecDepth 8192 in
private theorem block12 : check 10440 1277 9545 1181 rows12 = true := by decide +kernel

private def rows13 : List (ℕ × ℕ × ℕ) := [
  (428,26,1277),(479,23,1283),(467,26,1381)]
set_option maxRecDepth 8192 in
private theorem block13 : check 11466 1381 10440 1277 rows13 = true := by decide +kernel

private def rows14 : List (ℕ × ℕ × ℕ) := [
  (529,23,1399),(602,20,1399),(478,26,1409),(437,30,1459),(447,30,1493)]
set_option maxRecDepth 8192 in
private theorem block14 : check 12510 1493 11466 1381 rows14 = true := by decide +kernel

private def rows15 : List (ℕ × ℕ × ℕ) := [
  (571,26,1667)]
set_option maxRecDepth 8192 in
private theorem block15 : check 14170 1667 12510 1493 rows15 = true := by decide +kernel

private def rows16 : List (ℕ × ℕ × ℕ) := [
  (329,51,1669),(595,26,1733),(449,36,1741),(570,29,1831)]
set_option maxRecDepth 8192 in
private theorem block16 : check 15689 1831 14170 1667 rows16 = true := by decide +kernel

private def rows17 : List (ℕ × ℕ × ℕ) := [
  (509,33,1831),(488,35,1847),(480,36,1861),(493,36,1907),(533,41,2281)]
set_option maxRecDepth 8192 in
private theorem block17 : check 20172 2281 15689 1831 rows17 = true := by decide +kernel

private def rows18 : List (ℕ × ℕ × ℕ) := [
  (508,54,2719)]
set_option maxRecDepth 8192 in
private theorem block18 : check 24516 2719 20172 2281 rows18 = true := by decide +kernel

private def rows19 : List (ℕ × ℕ × ℕ) := [
  (537,51,2741),(531,63,3203)]
set_option maxRecDepth 8192 in
private theorem block19 : check 29484 3203 24516 2719 rows19 = true := by decide +kernel

private def rows20 : List (ℕ × ℕ × ℕ) := [
  (429,86,3203)]
set_option maxRecDepth 8192 in
private theorem block20 : check 29498 3203 29484 3203 rows20 = true := by decide +kernel

private def rows := rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20
private theorem verified : check 29498 3203 0 0 rows = true :=
  (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join block1 block2) block3) block4) block5) block6) block7) block8) block9) block10) block11) block12) block13) block14) block15) block16) block17) block18) block19) block20)

set_option maxRecDepth 4096 in
private lemma coverage : (List.range' 311 310).all (fun n => rows.any (fun r => r.1 == n)) = true := by
  decide +kernel

theorem solve : OMA.R_oeis_a237497_R1_H3_R1_H2_R1.H1 := by
  intro n hn hu
  have hm : n ∈ List.range' 311 310 :=
    List.mem_range'.mpr ⟨n-311,by omega,by omega⟩
  obtain ⟨⟨r,k,c⟩,hr,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp coverage n hm)
  change (r == n) = true at he
  have := eq_of_beq he
  subst r
  exact ⟨k,sound (by simp) verified hr⟩

end A237497Cert

theorem OMA.solution : OMA.R_oeis_a237497_R1_H3_R1_H2_R1.H1 := A237497Cert.solve


