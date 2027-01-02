import OMAStatements.S_oeis_a248354

-- Reduction oeis-a248354.R1 of A248354: Least positive integer m such that m + n divides prime(m^2) + prime(n^2).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a248354_R1

/- For each power of two L starting at 4, use the four consecutive blocks
   [bL,(b+1)L), 4 ≤ b < 8. C is the budget at the left endpoint.

   H1 bounds the aggregate number W of empty prefixes through C. Each row
   contributes the number of failed trials before the first hit, capped at C.
   This bound alone allows one entirely empty row in each block.

   H2 bounds the total number E of hits in the short rectangle m ≤ L.
   Multiple hits in one row count separately. Both estimates are upper bounds.

   In W + L E every row costs at least L, while a missing row costs C.
   The two estimates together leave no room for a missing row. -/

def H1 : Prop :=
  ∀ k b : ℕ, 2 ≤ k → 4 ≤ b → b < 8 →
    let L := 2^k
    let A := b*L
    let C := A * (A-1) / 2
    8 * (∑ i ∈ Finset.Ico A (A+L), ((Finset.Icc 1 C).filter
      (fun t => (Finset.Icc 1 t).filter
        (fun m => m + i ∣ Nat.nth Nat.Prime (m^2-1) + Nat.nth Nat.Prime (i^2-1)) = ∅)).card)
      < 8*C + L^2

def H2 : Prop :=
  ∀ k b : ℕ, 2 ≤ k → 4 ≤ b → b < 8 →
    let L := 2^k
    let A := b*L
    8 * (∑ i ∈ Finset.Ico A (A+L), ((Finset.Icc 1 L).filter
      (fun m => m + i ∣ Nat.nth Nat.Prime (m^2-1) + Nat.nth Nat.Prime (i^2-1))).card)
      + 8 ≤ 7*L

open Finset

lemma force_row (R : ℕ → ℕ → Prop) [∀ i, DecidablePred (R i)]
    {A L C : ℕ} (hb : L ≤ C)
    (hwait : 8 * (∑ i ∈ Ico A (A+L),
      ((Icc 1 C).filter (fun t => (Icc 1 t).filter (R i) = ∅)).card) < 8*C + L^2)
    (hearly : 8 * (∑ i ∈ Ico A (A+L), ((Icc 1 L).filter (R i)).card) + 8 ≤ 7*L)
    {n : ℕ} (hn : n ∈ Ico A (A+L)) :
    ∃ m ∈ Icc 1 C, R n m := by
  let w (i : ℕ) := ((Icc 1 C).filter (fun t => (Icc 1 t).filter (R i) = ∅)).card
  let e (i : ℕ) := ((Icc 1 L).filter (R i)).card
  let I := Ico A (A+L)
  change 8 * (∑ i ∈ I, w i) < 8*C + L^2 at hwait
  change 8 * (∑ i ∈ I, e i) + 8 ≤ 7*L at hearly
  by_contra! h
  have hw : w n = C := by
    have hp : ∀ t ∈ Icc 1 C, (Icc 1 t).filter (R n) = ∅ := by
      intro t ht
      apply filter_false_of_mem
      intro m hm
      apply h
      exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans (mem_Icc.mp ht).2⟩
    dsimp [w]
    rw [filter_true_of_mem hp, Nat.card_Icc]
    omega
  have single (i : ℕ) : L + (if i = n then C-L else 0) ≤ w i + L * e i := by
    by_cases hi : i = n
    · subst i
      rw [if_pos rfl, hw]
      omega
    rw [if_neg hi, add_zero]
    by_cases he : ∃ m ∈ Icc 1 L, R i m
    · obtain ⟨m, hm, hR⟩ := he
      have hp : 0 < e i := card_pos.mpr ⟨m, mem_filter.mpr ⟨hm, hR⟩⟩
      exact le_add_left (Nat.le_mul_of_pos_right _ hp)
    · push Not at he
      have hs : Icc 1 L ⊆ (Icc 1 C).filter (fun t => (Icc 1 t).filter (R i) = ∅) := by
        intro t ht
        obtain ⟨ht1, htL⟩ := mem_Icc.mp ht
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨ht1,htL.trans hb⟩, ?_⟩
        apply filter_false_of_mem
        intro m hm
        exact he m (mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans htL⟩)
      have hw' : (Icc 1 L).card ≤ w i := card_le_card hs
      rw [Nat.card_Icc] at hw'
      omega
  have hcard : I.card = L := by simp [I, Nat.card_Ico]
  have hs := sum_le_sum (s := I) (fun i _ => single i)
  rw [sum_add_distrib, sum_const, hcard, smul_eq_mul, sum_ite_eq', if_pos hn,
      sum_add_distrib, ← mul_sum] at hs
  have hu := Nat.mul_le_mul_left L hearly
  have hc := Nat.sub_add_cancel hb
  nlinarith

lemma blocks {n : ℕ} (hn : 16 ≤ n) :
    ∃ k b : ℕ, 2 ≤ k ∧ 4 ≤ b ∧ b < 8 ∧ n ∈ Ico (b*2^k) (b*2^k+2^k) := by
  let k := Nat.log 2 n - 2
  have hlog : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by norm_num; exact hn)
  have hk : Nat.log 2 n = k + 2 := by unfold k; omega
  have h₁ := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [hk, pow_add] at h₁
  rw [hk, show (k + 2).succ = k + 3 from rfl, pow_add] at h₂
  have hp : 0 < (2:ℕ)^k := by positivity
  refine ⟨k, n / 2^k, by omega, (Nat.le_div_iff_mul_le hp).mpr (by omega),
    (Nat.div_lt_iff_lt_mul hp).mpr (by omega), mem_Ico.mpr ⟨Nat.div_mul_le_self _ _, ?_⟩⟩
  have he := Nat.mod_add_div n (2^k)
  rw [mul_comm] at he
  have := Nat.mod_lt n hp
  omega

lemma all_large (h₁ : H1) (h₂ : H2) {n : ℕ} (hn : 16 ≤ n) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n * (n - 1) / 2 ∧
      m+n ∣ Nat.nth Nat.Prime (m^2-1) + Nat.nth Nat.Prime (n^2-1) := by
  obtain ⟨k, b, hk, hb, hb', hmem⟩ := blocks hn
  let L := 2^k
  let A := b * L
  have hpos : 0 < L := by unfold L; positivity
  have hbase : 4*L ≤ A := Nat.mul_le_mul_right L hb
  have hle : A ≤ n := (mem_Ico.mp hmem).1
  have hbudget : L ≤ A*(A-1)/2 := by
    have hs : A*1 ≤ A*(A-1) := Nat.mul_le_mul_left _ (by omega)
    omega
  let R (i m : ℕ) := m+i ∣ Nat.nth Nat.Prime (m^2-1) + Nat.nth Nat.Prime (i^2-1)
  let _ : ∀ i, DecidablePred (R i) := fun i m => by unfold R; infer_instance
  obtain ⟨m, hm, hd⟩ := force_row R hbudget (h₁ k b hk hb hb') (h₂ k b hk hb hb') hmem
  have hu : A*(A-1)/2 ≤ n*(n-1)/2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hle (Nat.sub_le_sub_right hle 1))
  obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
  exact ⟨m, hm1, hm2.trans hu, hd⟩

/- The case n = 10 needs m = 45. To check the prime of index 2025,
   count in short intervals. Between 132 and 133² primality agrees with
   being coprime to 132 factorial. Nat.rec counts the survivors. -/
lemma at_index {n p : ℕ} (hp : Nat.Prime p) (hc : Nat.count Nat.Prime p = n^2 - 1) :
    Nat.nth Nat.Prime (n^2 - 1) = p := by
  rw [← hc, Nat.nth_count hp]

lemma screen {p : ℕ} (h₁ : 132 < p) (h₂ : p < 133 ^ 2) :
    Nat.Prime p ↔ p.gcd (Nat.factorial 132) = 1 := by
  constructor
  · exact fun h => h.coprime_factorial_of_lt h₁
  · intro hg
    by_contra h
    have hs := Nat.minFac_sq_le_self (show p > 0 by omega) h
    have hl : 132 < p.minFac := (Nat.coprime_factorial_iff (m := p) (n := 132) (by omega)).mp hg
    nlinarith

lemma shift (a k : ℕ) (ha : 132 < a) (hb : a+k ≤ 133^2) :
    Nat.count Nat.Prime (a+k) = Nat.count Nat.Prime a +
      Nat.rec (motive := fun _ => ℕ) 0
        (fun j c => c + if (a+j).gcd (Nat.factorial 132) = 1 then 1 else 0) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega),
      if_congr (screen (p := a+k) (by omega) (by omega)) rfl rfl, Nat.add_assoc]

lemma p1 : Nat.nth Nat.Prime (1^2 - 1) = 2 := at_index (by norm_num) (by decide +kernel)
lemma p2 : Nat.nth Nat.Prime (2^2 - 1) = 7 := at_index (by norm_num) (by decide +kernel)
lemma p3 : Nat.nth Nat.Prime (3^2 - 1) = 23 := at_index (by norm_num) (by decide +kernel)
lemma p4 : Nat.nth Nat.Prime (4^2 - 1) = 53 := at_index (by norm_num) (by decide +kernel)
lemma p5 : Nat.nth Nat.Prime (5^2 - 1) = 97 := at_index (by norm_num) (by decide +kernel)
lemma p6 : Nat.nth Nat.Prime (6^2 - 1) = 151 := at_index (by norm_num) (by decide +kernel)


lemma advance {a u : ℕ} (hc : Nat.count Nat.Prime a = u) (k v : ℕ)
    (ha : 132 < a) (hb : a + k ≤ 133^2)
    (hs : u + Nat.rec (motive := fun _ => ℕ) 0
        (fun j c => c + if (a+j).gcd (Nat.factorial 132) = 1 then 1 else 0) k = v) :
    Nat.count Nat.Prime (a+k) = v := by
  rw [shift _ _ ha hb, hc, hs]

lemma c6 : Nat.count Nat.Prime 151 = 35 := by decide +kernel
set_option maxRecDepth 4096 in
lemma c7 : Nat.count Nat.Prime 227 = 48 :=
  advance c6 76 48 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c8 : Nat.count Nat.Prime 311 = 63 :=
  advance c7 84 63 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c9 : Nat.count Nat.Prime 419 = 80 :=
  advance c8 108 80 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c10 : Nat.count Nat.Prime 541 = 99 :=
  advance c9 122 99 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c11 : Nat.count Nat.Prime 661 = 120 :=
  advance c10 120 120 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c12 : Nat.count Nat.Prime 827 = 143 :=
  advance c11 166 143 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c13 : Nat.count Nat.Prime 1009 = 168 :=
  advance c12 182 168 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c14 : Nat.count Nat.Prime 1193 = 195 :=
  advance c13 184 195 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c15 : Nat.count Nat.Prime 1427 = 224 :=
  advance c14 234 224 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c21 : Nat.count Nat.Prime 3083 = 440 :=
  advance c15 1656 440 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c25 : Nat.count Nat.Prime 4637 = 624 :=
  advance c21 1554 624 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c28 : Nat.count Nat.Prime 6007 = 783 :=
  advance c25 1370 783 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c31 : Nat.count Nat.Prime 7573 = 960 :=
  advance c28 1566 960 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c34 : Nat.count Nat.Prime 9341 = 1155 :=
  advance c31 1768 1155 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c36 : Nat.count Nat.Prime 10627 = 1295 :=
  advance c34 1286 1295 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c38 : Nat.count Nat.Prime 12049 = 1443 :=
  advance c36 1422 1443 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c40 : Nat.count Nat.Prime 13499 = 1599 :=
  advance c38 1450 1599 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c42 : Nat.count Nat.Prime 15101 = 1763 :=
  advance c40 1602 1763 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c44 : Nat.count Nat.Prime 16747 = 1935 :=
  advance c42 1646 1935 (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 4096 in
lemma c45 : Nat.count Nat.Prime 17609 = 2024 :=
  advance c44 862 2024 (by decide) (by decide) (by decide +kernel)

lemma p7 : Nat.nth Nat.Prime (7^2 - 1) = 227 := at_index (by norm_num) c7
lemma p8 : Nat.nth Nat.Prime (8^2 - 1) = 311 := at_index (by norm_num) c8
lemma p9 : Nat.nth Nat.Prime (9^2 - 1) = 419 := at_index (by norm_num) c9
lemma p10 : Nat.nth Nat.Prime (10^2 - 1) = 541 := at_index (by norm_num) c10
lemma p11 : Nat.nth Nat.Prime (11^2 - 1) = 661 := at_index (by norm_num) c11
lemma p12 : Nat.nth Nat.Prime (12^2 - 1) = 827 := at_index (by norm_num) c12
lemma p13 : Nat.nth Nat.Prime (13^2 - 1) = 1009 := at_index (by norm_num) c13
lemma p14 : Nat.nth Nat.Prime (14^2 - 1) = 1193 := at_index (by norm_num) c14
lemma p15 : Nat.nth Nat.Prime (15^2 - 1) = 1427 := at_index (by norm_num) c15
lemma p45 : Nat.nth Nat.Prime (45^2 - 1) = 17609 := at_index (by norm_num) c45

lemma initial (n : ℕ) (h : 1 < n) (hle : n ≤ 15) : ∃ m : ℕ, 0 < m ∧ m ≤ n * (n - 1) / 2 ∧
      m+n ∣ Nat.nth Nat.Prime (m^2-1) + Nat.nth Nat.Prime (n^2-1) := by
  interval_cases n
  · exact ⟨1, by decide, by decide, by rw [p1, p2]; decide⟩
  · exact ⟨2, by decide, by decide, by rw [p2, p3]; decide⟩
  · exact ⟨1, by decide, by decide, by rw [p1, p4]; decide⟩
  · exact ⟨3, by decide, by decide, by rw [p3, p5]; decide⟩
  · exact ⟨8, by decide, by decide, by rw [p8, p6]; decide⟩
  · exact ⟨2, by decide, by decide, by rw [p2, p7]; decide⟩
  · exact ⟨6, by decide, by decide, by rw [p6, p8]; decide⟩
  · exact ⟨6, by decide, by decide, by rw [p6, p9]; decide⟩
  · exact ⟨45, by decide, by decide, by rw [p45, p10]; decide⟩
  · exact ⟨9, by decide, by decide, by rw [p9, p11]; decide⟩
  · exact ⟨4, by decide, by decide, by rw [p4, p12]; decide⟩
  · exact ⟨15, by decide, by decide, by rw [p15, p13]; decide⟩
  · exact ⟨2, by decide, by decide, by rw [p2, p14]; decide⟩
  · exact ⟨13, by decide, by decide, by rw [p13, p15]; decide⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248354.main := by
  intro h₁ h₂
  have bounded : ∀ n : ℕ, 1 < n → ∃ m : ℕ, 0 < m ∧ m ≤ n * (n-1) / 2 ∧
      m+n ∣ Nat.nth Nat.Prime (m^2-1) + Nat.nth Nat.Prime (n^2-1) := by
    intro n hn
    by_cases hs : n ≤ 15
    · exact initial n hn hs
    exact all_large h₁ h₂ (by omega)
  refine ⟨?_, bounded⟩
  intro n hn
  by_cases h : n = 1
  · subst n
    exact ⟨1, by decide, by norm_num [Nat.nth_prime_zero_eq_two]⟩
  obtain ⟨m, hm, _, hd⟩ := bounded n (by omega)
  exact ⟨m, hm, hd⟩

end OMA.R_oeis_a248354_R1
