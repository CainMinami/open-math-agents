import OMAStatements.S_oeis_a172120_c2

namespace A172120Check
open OMA.S_oeis_a172120_c2

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p
def score (k a : ℕ) := rad a * rad (k - a) * rad k

def valid (k a : ℕ) : Bool :=
  decide (0 < a ∧ a < k - a ∧ Nat.gcd a (k - a) = 1)

-- 每行给出一个最大点和另一个最大点，唯一时重复同一个点。
def witnesses : List (ℕ × ℕ) :=
  [(0,0),(0,0),(0,0),(1,1),(1,1),(1,1),(1,1),(1,3),(1,1),(1,1),
   (1,1),(2,3),(1,1),(1,4),(1,1),(1,7),(1,1),(1,1),(1,1),(1,3),
   (1,1),(1,5),(1,1),(7,7),(1,1),(1,9),(1,1),(2,2),(1,1),(2,2),
   (1,1),(4,4),(5,5),(1,1),(9,9),(3,8),(1,1),(1,1),(11,11),(7,7),
   (1,13),(9,9),(1,1),(16,16),(1,1),(1,1),(1,1),(2,20),(1,1),(1,1),
   (1,1),(1,1),(25,25),(4,4),(5,5),(1,1),(1,1),(25,25),(9,9),(27,27),
   (1,1),(1,25),(1,1),(1,31),(1,1),(1,1),(1,1),(3,3),(1,1),(5,5),
   (1,1),(7,7),(1,1),(1,9),(25,25),(11,11),(1,1),(13,13),(1,1),(4,25),
   (1,1),(1,1),(1,1),(2,2),(1,1),(4,4),(5,5),(23,23),(7,7),(8,8),
   (1,1),(27,27),(11,11),(1,1),(13,13),(14,32),(1,1),(1,16),(17,17),(1,1),
   (1,1),(1,1),(1,1),(3,3),(23,23),(1,1),(25,25),(27,32),(1,1),(1,1),
   (29,29),(47,47),(31,31),(32,32),(1,1),(3,7),(35,35),(1,1),(1,1),(11,11),
   (1,1),(1,40),(1,1),(2,2),(3,3),(4,4),(1,1),(2,2),(3,3),(1,1),
   (49,49),(3,3),(7,7),(5,8),(9,9),(7,7),(1,1),(9,9),(13,13),(11,11),
   (1,1),(16,16),(17,17),(8,18),(19,19),(1,64),(25,25),(19,19),(1,1),(5,24),
   (1,1),(1,16),(27,27),(25,25),(1,1),(27,27),(1,31),(32,32),(1,1),(31,31),
   (1,1),(1,1),(1,1),(1,1),(1,1),(37,37),(1,45),(5,32),(1,1),(9,25),
   (1,1),(2,2),(3,3),(4,4),(49,49),(54,54),(1,1),(49,49),(9,9),(54,54),
   (11,11),(1,81),(1,1),(8,8),(9,49),(64,64),(1,1),(25,27),(63,63),(64,64),
   (1,1),(2,63),(1,1),(1,1),(25,25),(67,67),(27,27),(1,1),(1,1),(64,64),
   (1,1),(1,1),(81,81),(3,75),(1,1),(9,16),(81,81),(7,32),(1,1),(81,81),
   (1,1),(49,64),(1,1),(1,1),(25,25),(8,23),(1,1),(1,1),(49,49),(50,50),
   (1,1),(5,96),(1,1),(7,27),(99,99),(1,1),(1,1),(2,27),(1,1),(4,4),
   (1,1),(103,103),(7,7),(64,64),(1,1),(1,27),(11,11),(112,112),(13,13),(64,64),
   (1,1),(1,81),(117,117),(1,1),(1,1),(2,2),(1,1),(4,4),(5,5),(121,121),
   (7,7),(8,8),(1,1),(125,125),(11,11),(1,127),(13,13),(1,1),(1,1),(3,16),
   (17,17),(5,5),(19,19),(7,7),(1,1),(9,9),(23,23),(11,11),(25,25),(13,13),
   (1,1),(1,15),(29,29),(1,17),(31,31),(32,32),(1,1),(27,27),(35,35),(23,23),
   (1,1),(25,25),(1,1),(27,27),(41,41),(29,29),(43,43),(125,125),(1,1),(1,1),
   (1,1),(2,2),(49,49),(5,50),(125,125),(1,7),(7,7),(128,128),(1,1),(56,56),
   (11,11),(1,45),(5,27),(128,128),(61,61),(49,49),(1,1),(64,64),(65,65),(64,64),
   (67,67),(68,68),(1,1),(25,25),(25,25),(59,59),(27,27),(125,125),(1,1),(63,63),
   (77,77),(1,1),(25,25),(3,80),(1,1),(1,1),(1,1),(7,7),(3,3),(5,9),
   (1,1),(75,81),(89,89),(8,125),(1,1),(11,11),(1,1),(81,81),(49,49),(1,1),
   (97,97),(125,125),(1,1),(100,100),(1,1),(2,2),(3,3),(4,4),(5,5),(25,25),
   (107,107),(8,8),(9,9),(1,1),(11,11),(12,112),(13,13),(5,5),(15,15),(16,16),
   (17,17),(1,1),(1,1),(2,2),(1,121)]

def checkRow (k : ℕ) : Bool :=
  let a := witnesses[k]!.1
  let b := witnesses[k]!.2
  valid k a && valid k b && decide (1 < score k a) &&
    decide (score k a = score k b) &&
    decide ((a ≠ b) ↔ k ∈ published) &&
    (List.range ((k + 1) / 2)).all fun x =>
      !valid k x || (decide (score k a ≤ score k x) &&
        decide (score k x = score k a → a = b → x = a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem table : (List.range 365).all (fun k => decide (k < 3) || checkRow k) = true := by
  decide +kernel


theorem valid_iff {k a : ℕ} : valid k a = true ↔ Admissible k a := by
  unfold valid Admissible
  rw [decide_eq_true_eq]
  by_cases h : a < k - a
  · have hd : Nat.gcd a (k - a) ∣ k := by
      simpa [show a + (k - a) = k by omega] using
        dvd_add (Nat.gcd_dvd_left a (k - a)) (Nat.gcd_dvd_right a (k - a))
    rw [Nat.gcd_eq_left hd]
  · simp [h]

theorem rad_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hc : m.Coprime n) :
    rad (m * n) = rad m * rad n := by
  unfold rad
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union hc.disjoint_primeFactors]

theorem split_kernel {k a : ℕ} (ha : Admissible k a) : kernel k a = score k a := by
  have hv := valid_iff.mpr ha
  unfold valid at hv
  obtain ⟨hp, hl, hc⟩ := of_decide_eq_true hv
  have h : a.Coprime (k - a) := hc
  have h₁ : a.Coprime k := by
    have e := Nat.coprime_add_self_right.mpr h
    rwa [show k - a + a = k by omega] at e
  have h₂ : (k - a).Coprime k := by
    have e := Nat.coprime_add_self_right.mpr h.symm
    rwa [show a + (k - a) = k by omega] at e
  change rad (a * (k - a) * k) = _
  rw [rad_mul (Nat.mul_ne_zero (by omega) (by omega)) (by omega) (h₁.mul_left h₂),
    rad_mul (by omega) (by omega) h]
  rfl

theorem cmp {k x y : ℕ} (hx : Admissible k x) (hy : Admissible k y)
    (px : 1 < score k x) (py : 1 < score k y) :
    quality k x ≤ quality k y ↔ score k y ≤ score k x := by
  have hk : 1 < k := by obtain ⟨_, _, _⟩ := hx; omega
  have pk : 1 < (k : ℝ) := by exact_mod_cast hk
  have rx : 1 < (score k x : ℝ) := by exact_mod_cast px
  have ry : 1 < (score k y : ℝ) := by exact_mod_cast py
  unfold quality
  rw [split_kernel hx, split_kernel hy, div_le_div_iff_of_pos_left (Real.log_pos pk)
    (Real.log_pos rx) (Real.log_pos ry), Real.log_le_log_iff (by linarith) (by linarith)]
  norm_cast

theorem row {k : ℕ} (hk : 3 ≤ k) (hb : k ≤ 364) :
    (∃ a b, a ≠ b ∧ Maximizes k a ∧ Maximizes k b) ↔ k ∈ published := by
  have ht := List.all_eq_true.mp table k (List.mem_range.mpr (by omega))
  have hr : checkRow k = true := by simpa [Nat.not_lt.mpr hk] using ht
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hr
  obtain ⟨⟨⟨⟨⟨va, vb⟩, pa⟩, eq⟩, mem⟩, hall⟩ := hr
  let a := witnesses[k]!.1
  let b := witnesses[k]!.2
  have ha := valid_iff.mp va
  have hb' := valid_iff.mp vb
  have bound (x) (hx : Admissible k x) :
      score k a ≤ score k x ∧ (score k x = score k a → a = b → x = a) := by
    have lt := hx.2.1
    exact (hall x (by omega)).resolve_left (by simp [valid_iff.mpr hx])
  have ma : Maximizes k a := by
    refine ⟨ha, fun x hx => ?_⟩
    have h := (bound x hx).1
    exact (cmp hx ha (lt_of_lt_of_le pa h) pa).mpr h
  constructor
  · rintro ⟨x, y, ne, mx, my⟩
    apply mem.mp
    intro e
    have unique (z) (mz : Maximizes k z) : z = a := by
      obtain ⟨lo, hu⟩ := bound z mz.1
      exact hu (le_antisymm ((cmp ha mz.1 pa (lt_of_lt_of_le pa lo)).mp
        (mz.2 a ha)) lo) e
    exact ne ((unique x mx).trans (unique y my).symm)
  · intro h
    refine ⟨a, b, mem.mpr h, ma, hb', fun x hx => ?_⟩
    have lo := (bound x hx).1
    exact (cmp hx hb' (lt_of_lt_of_le pa lo) (eq ▸ pa)).mpr (eq ▸ lo)

theorem seven (a : ℕ) : Maximizes 7 a ↔ a = 1 ∨ a = 3 := by
  have h1 : Admissible 7 1 := by apply valid_iff.mp; decide
  have h2 : Admissible 7 2 := by apply valid_iff.mp; decide
  have h3 : Admissible 7 3 := by apply valid_iff.mp; decide
  have p1 : 1 < score 7 1 := by decide +kernel
  have p2 : 1 < score 7 2 := by decide +kernel
  have p3 : 1 < score 7 3 := by decide +kernel
  have cases7 (x) (h : Admissible 7 x) : x = 1 ∨ x = 2 ∨ x = 3 := by
    obtain ⟨_, _, _⟩ := h
    omega
  constructor
  · intro m
    rcases cases7 a m.1 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim ((by decide +kernel : ¬score 7 2 ≤ score 7 1)
        ((cmp h1 h2 p1 p2).mp (m.2 1 h1)))
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨h1, fun x hx => ?_⟩
      rcases cases7 x hx with rfl | rfl | rfl
      · exact le_rfl
      · exact (cmp h2 h1 p2 p1).mpr (by decide +kernel)
      · exact (cmp h3 h1 p3 p1).mpr (by decide +kernel)
    · refine ⟨h3, fun x hx => ?_⟩
      rcases cases7 x hx with rfl | rfl | rfl
      · exact (cmp h1 h3 p1 p3).mpr (by decide +kernel)
      · exact (cmp h2 h3 p2 p3).mpr (by decide +kernel)
      · exact le_rfl

end A172120Check

open A172120Check OMA.S_oeis_a172120_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a172120_c2.main := by
  refine ⟨?_, seven, ?_, ?_⟩
  · intro k hk
    by_cases h : 3 ≤ k
    · exact row h hk
    · have hn : k ∉ published := by
        have hsmall : k ≤ 2 := by omega
        interval_cases k <;> decide
      rw [iff_false_intro hn, iff_false]
      rintro ⟨a, b, _, ⟨⟨hp, hl, _⟩, _⟩, _⟩
      omega
  · unfold quality
    rw [show kernel 7 1 = 42 by decide +kernel]
    norm_num
  · unfold quality
    rw [show kernel 7 3 = 42 by decide +kernel]
    norm_num
