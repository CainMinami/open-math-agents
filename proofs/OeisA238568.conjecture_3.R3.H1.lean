import OMAReductions.R_OeisA238568_conjecture_3_R3
import Mathlib

/-! A238568, third conjecture through 256. The rows (n,k,π(kn)) are
sorted by kn. Each row extends the previous prime count, so even the
largest prefix is scanned only once. -/
-- Credit: @sashaMSU
namespace A238568Cert

private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | t+1 => if n < d*d then true else (n % d != 0) && trial n (d+1) t

private def prime (n : ℕ) : Bool := decide (2 ≤ n) && trial n 2 n

private def count (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => count a t + if prime (a+t+1) then 1 else 0

private def check (z w a b : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => decide (a = z ∧ b = w)
  | (n,k,c)::xs =>
    decide (0 < k ∧ k < n ∧ a ≤ k*n ∧ b + count a (k*n-a) = c) &&
    prime (n^2+c-1) && check z w (k*n) c xs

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
  rw [prime, Bool.and_eq_true, decide_eq_true_eq, trial_spec, Nat.prime_def_le_sqrt]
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
    0 < k ∧ k < n ∧ Nat.Prime (n^2 + (k*n).primeCounting - 1) := by
  induction xs generalizing a b with
  | nil => simp at hm
  | cons row xs ih =>
    obtain ⟨r,j,l⟩ := row
    rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, prime_spec] at hc
    obtain ⟨⟨⟨hj,hjr,haj,he⟩,hp⟩,hs⟩ := hc
    rw [hb,extend,Nat.add_sub_of_le haj] at he
    rcases List.mem_cons.mp hm with eq | tail
    · obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
      exact ⟨hj,hjr,he.symm ▸ hp⟩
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
  (8,1,4),(10,1,4),(22,1,8),(9,3,9),(31,1,11),(11,3,11),(7,5,11),
  (41,1,13),(44,1,14),(46,1,14),(14,4,16),(15,4,17),(66,1,18),(67,1,19),
  (17,4,19),(23,3,19),(12,6,20),(16,5,22),(20,4,22),(40,2,22),(80,1,22),
  (83,1,23),(21,4,23),(85,1,23),(43,2,23),(29,3,23),(87,1,23),(18,5,24),
  (90,1,24),(24,4,24),(96,1,24),(97,1,25),(34,3,26),(102,1,26),(109,1,29),
  (30,4,30),(13,10,31),(134,1,32),(69,2,33),(70,2,34),(148,1,34),(25,6,35),
  (75,2,35),(156,1,36),(79,2,37),(82,2,38),(178,1,40),(191,1,43),(28,7,44),
  (196,1,44),(202,1,46),(52,4,46),(104,2,46),(71,3,47),(215,1,47),(227,1,49),
  (19,12,49),(58,4,50),(39,6,51),(35,7,53)]
set_option maxRecDepth 8192 in
private theorem block1 : check 245 53 0 0 rows1 = true := by decide +kernel

private def rows2 : List (ℕ × ℕ × ℕ) := [
  (245,1,53),(249,1,53),(84,3,54),(37,7,55),(38,7,56),(45,6,57),(136,2,58),
  (92,3,58),(139,2,59),(93,3,59),(143,2,61),(100,3,62),(26,12,64),(36,9,66),
  (162,2,66),(68,5,68),(114,3,68),(32,11,70),(51,7,71),(60,6,72),(185,2,73),
  (49,8,77),(106,4,82),(86,5,82),(27,16,83),(55,8,85),(222,2,86),(56,8,86),
  (224,2,86),(59,8,91),(119,4,91),(167,3,95),(72,7,96),(126,4,96),(168,3,96),
  (252,2,96),(33,16,99),(182,3,100),(137,4,101),(61,9,101),(183,3,101),(111,5,101),
  (47,12,103),(54,11,108),(154,4,112),(48,13,114)]
set_option maxRecDepth 8192 in
private theorem block2 : check 624 114 245 53 rows2 = true := by decide +kernel

private def rows3 : List (ℕ × ℕ × ℕ) := [
  (78,8,114),(42,15,114),(50,13,118),(219,3,119),(63,11,125),(77,9,125),(233,3,125),
  (234,3,126),(240,3,128),(81,9,129),(53,14,131),(198,4,138),(133,6,139),(89,9,139),
  (117,7,141),(165,5,143),(171,5,147),(123,7,149),(108,8,150),(177,5,153),(112,8,154),
  (226,4,154),(115,8,157),(62,15,158),(118,8,160),(120,8,162),(244,4,164),(164,6,166),
  (144,7,168),(101,10,169),(146,7,172),(256,4,172),(95,11,175),(180,6,180),(121,9,181),
  (65,17,185),(186,6,186),(188,6,188)]
set_option maxRecDepth 8192 in
private theorem block3 : check 1128 188 624 114 rows3 = true := by decide +kernel

private def rows4 : List (ℕ × ℕ × ℕ) := [
  (128,9,190),(231,5,191),(129,9,191),(74,16,194),(201,6,197),(176,7,202),(73,17,203),
  (207,6,203),(127,10,205),(142,9,206),(218,6,214),(94,14,214),(151,9,217),(57,24,219),
  (172,8,220),(199,7,221),(239,6,227),(211,7,233),(166,9,238),(64,24,242),(140,11,242),
  (194,8,244),(88,18,250),(124,13,254),(147,11,255),(125,13,257),(91,18,259),(205,8,259),
  (103,16,259),(209,8,263),(105,16,263),(153,11,263),(141,12,263)]
set_option maxRecDepth 8192 in
private theorem block4 : check 1692 263 1128 188 rows4 = true := by decide +kernel

private def rows5 : List (ℕ × ℕ × ℕ) := [
  (122,14,266),(157,11,269),(173,10,269),(76,23,272),(110,16,274),(160,11,274),(220,8,274),
  (150,12,278),(200,9,278),(204,9,282),(169,11,283),(98,19,284),(145,13,289),(210,9,290),
  (158,12,290),(190,10,290),(99,20,299),(155,13,305),(175,12,317),(192,11,318),(193,11,319),
  (237,9,321),(242,9,326)]
set_option maxRecDepth 8192 in
private theorem block5 : check 2178 326 1692 263 rows5 = true := by decide +kernel

private def rows6 : List (ℕ × ℕ × ℕ) := [
  (221,10,329),(247,9,331),(131,17,331),(203,11,331),(149,15,331),(113,20,335),(228,10,338),
  (116,20,344),(232,10,344),(170,14,352),(189,13,363),(132,19,368),(179,15,389),(135,20,393),
  (159,17,393),(214,13,404),(254,11,406),(161,18,419)]
set_option maxRecDepth 8192 in
private theorem block6 : check 2898 419 2178 326 rows6 = true := by decide +kernel

private def rows7 : List (ℕ × ℕ × ℕ) := [
  (223,13,419),(197,15,425),(250,12,430),(138,22,434),(235,13,437),(181,17,439),(230,15,482),
  (216,16,482),(107,33,493),(229,16,511),(184,20,514),(163,24,541)]
set_option maxRecDepth 8192 in
private theorem block7 : check 3912 541 2898 419 rows7 = true := by decide +kernel

private def rows8 : List (ℕ × ℕ × ℕ) := [
  (212,20,580),(217,20,593),(174,25,594),(241,19,619),(243,19,623),(213,24,683),(208,28,764),
  (187,33,803)]
set_option maxRecDepth 8192 in
private theorem block8 : check 6171 803 3912 541 rows8 = true := by decide +kernel

private def rows9 : List (ℕ × ℕ × ℕ) := [
  (130,49,830),(238,30,914),(255,29,939),(206,37,968),(246,31,968),(253,33,1045)]
set_option maxRecDepth 8192 in
private theorem block9 : check 8349 1045 6171 803 rows9 = true := by decide +kernel

private def rows10 : List (ℕ × ℕ × ℕ) := [
  (251,34,1063),(152,57,1078),(236,37,1088),(195,46,1115),(225,41,1143)]
set_option maxRecDepth 8192 in
private theorem block10 : check 9225 1143 8349 1045 rows10 = true := by decide +kernel

private def rows11 : List (ℕ × ℕ × ℕ) := [
  (248,48,1426)]
set_option maxRecDepth 8192 in
private theorem block11 : check 11904 1426 9225 1143 rows11 = true := by decide +kernel

private def rows := rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11
private theorem verified : check 11904 1426 0 0 rows = true :=
  (join (join (join (join (join (join (join (join (join (join block1 block2) block3) block4) block5) block6) block7) block8) block9) block10) block11)

set_option maxRecDepth 4096 in
private lemma coverage : (List.range' 7 250).all (fun n => rows.any (fun r => r.1 == n)) = true := by
  decide +kernel

theorem solve : OMA.R_OeisA238568_conjecture_3_R3.H1 := by
  intro n hn hu
  have hm : n ∈ List.range' 7 250 :=
    List.mem_range'.mpr ⟨n-7,by omega,by omega⟩
  obtain ⟨⟨r,k,c⟩,hr,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp coverage n hm)
  change (r == n) = true at he
  have := eq_of_beq he
  subst r
  exact ⟨k,sound (by simp) verified hr⟩

end A238568Cert

theorem OMA.solution : OMA.R_OeisA238568_conjecture_3_R3.H1 := A238568Cert.solve

