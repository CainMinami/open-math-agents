import OMAStatements.S_oeis_a324248_c2
import Mathlib

open OMA.S_oeis_a324248_c2

namespace V2B1_oeis_a324248_c2

private lemma oddPart_two_mul (k : ℕ) (hk : 0 < k) : oddPart (2 * k) = oddPart k := by
  rw [oddPart]
  have h : 0 < 2 * k ∧ (2 * k) % 2 = 0 := by omega
  rw [dif_pos h]
  have hdiv : 2 * k / 2 = k := by omega
  rw [hdiv]

private lemma oddPart_odd (k : ℕ) (hk : k % 2 = 1) : oddPart k = k := by
  rw [oddPart]
  have h : ¬ (0 < k ∧ k % 2 = 0) := by omega
  rw [dif_neg h]

private lemma oddPart_le (k : ℕ) : oddPart k ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [oddPart]
    split_ifs with h
    · have hlt : k / 2 < k := by omega
      exact le_trans (ih (k / 2) hlt) (by omega)
    · exact le_rfl

private def strip2 : ℕ → ℕ → ℕ × ℕ
  | m, 0 => (m, 0)
  | m, e + 1 => if m % 2 = 0 then strip2 (m / 2) e else (m, e + 1)

private lemma strip2_sound : ∀ (e m a q : ℕ), 0 < m →
    let res := strip2 m e
    (0 < res.2 → oddPart (a * 2 ^ e * q + m) = a * 2 ^ res.2 * q + res.1) ∧
    (res.2 = 0 → oddPart (a * 2 ^ e * q + m) ≤ a * q + res.1) ∧
    0 < res.1 := by
  intro e
  induction e with
  | zero =>
    intro m a q hm
    simp only [strip2, pow_zero, mul_one]
    refine ⟨fun h => absurd h (by omega), fun _ => oddPart_le _, hm⟩
  | succ e ih =>
    intro m a q hm
    simp only [strip2]
    by_cases hmod : m % 2 = 0
    · rw [if_pos hmod]
      have hm2 : 0 < m / 2 := by omega
      have hfactor : a * 2 ^ (e + 1) * q + m = 2 * (a * 2 ^ e * q + m / 2) := by
        have h1 : a * 2 ^ (e + 1) * q = 2 * (a * 2 ^ e * q) := by rw [pow_succ]; ring
        omega
      have hpos : 0 < a * 2 ^ e * q + m / 2 := by omega
      rw [hfactor, oddPart_two_mul _ hpos]
      exact ih (m / 2) a q hm2
    · rw [if_neg hmod]
      refine ⟨fun _ => ?_, fun h => absurd h (by omega), hm⟩
      have hodd : (a * 2 ^ (e + 1) * q + m) % 2 = 1 := by
        have h1 : a * 2 ^ (e + 1) * q = 2 * (a * 2 ^ e * q) := by rw [pow_succ]; ring
        omega
      exact oddPart_odd _ hodd

private def simStep (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (a, b, e) := s
  let (b', e') := strip2 (3 * b + 1) e
  (3 * a, b', e')

private lemma simStep_iter_exact : ∀ (j r a b e q : ℕ),
    (∀ i < j, 0 < (simStep^[i] (1, r, 8)).2.2) →
    simStep^[j] (1, r, 8) = (a, b, e) →
    (0 < e → step^[j] (256 * q + r) = a * 2 ^ e * q + b) ∧
    (e = 0 → step^[j] (256 * q + r) ≤ a * q + b) := by
  intro j
  induction j with
  | zero =>
    intro r a b e q _ h
    simp only [Function.iterate_zero, id_eq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp only [Function.iterate_zero, id_eq]
    exact ⟨fun _ => by ring, fun h => absurd h (by omega)⟩
  | succ j ih =>
    intro r a b e q hall h
    rw [Function.iterate_succ_apply'] at h
    rcases hprev : simStep^[j] (1, r, 8) with ⟨a₀, b₀, e₀⟩
    rw [hprev] at h
    have he₀ : 0 < e₀ := by
      have := hall j (Nat.lt_succ_self j)
      rwa [hprev] at this
    have ih_prev := ih r a₀ b₀ e₀ q (fun i hi => hall i (Nat.lt_trans hi (Nat.lt_succ_self j))) hprev
    have hstep_j : step^[j] (256 * q + r) = a₀ * 2 ^ e₀ * q + b₀ := ih_prev.1 he₀
    rw [Function.iterate_succ_apply', hstep_j]
    unfold step
    have hmul : 3 * (a₀ * 2 ^ e₀ * q + b₀) + 1 = (3 * a₀) * 2 ^ e₀ * q + (3 * b₀ + 1) := by ring
    rw [hmul]
    have hstrip := strip2_sound e₀ (3 * b₀ + 1) (3 * a₀) q (by omega)
    dsimp [simStep] at h
    rcases hsp : strip2 (3 * b₀ + 1) e₀ with ⟨b', e'⟩
    rw [hsp] at h hstrip
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨hstrip.1, hstrip.2.1⟩

private def checkInRes (r : ℕ) : Bool :=
  (List.range 6).all fun j =>
    let s := simStep^[j] (1, r, 8)
    decide (0 < s.2.2) && decide (256 ≤ s.1 * 2 ^ s.2.2) && decide (r ≤ s.2.1)

private def checkDrop (r : ℕ) : Bool :=
  (List.range 6).any fun j =>
    let s := simStep^[j] (1, r, 8)
    ((List.range j).all fun i => decide (0 < (simStep^[i] (1, r, 8)).2.2)) &&
    decide (s.1 * 2 ^ s.2.2 < 256) &&
    decide (r = 1 ∨ s.2.1 < r) &&
    decide (s.1 * 2 ^ s.2.2 + s.2.1 < 256 + r)

private def checkOne (r : ℕ) : Bool :=
  if r % 2 = 1 then
    if r ∈ residues then checkInRes r else checkDrop r
  else true

private def checkBlock (base : ℕ) : Bool :=
  (List.range 32).all fun d => checkOne (base + d)

private lemma checkBlock_0 : checkBlock 0 = true := by decide
private lemma checkBlock_32 : checkBlock 32 = true := by decide
private lemma checkBlock_64 : checkBlock 64 = true := by decide
private lemma checkBlock_96 : checkBlock 96 = true := by decide
private lemma checkBlock_128 : checkBlock 128 = true := by decide
private lemma checkBlock_160 : checkBlock 160 = true := by decide
private lemma checkBlock_192 : checkBlock 192 = true := by decide
private lemma checkBlock_224 : checkBlock 224 = true := by decide

private lemma checkOne_true (r : ℕ) (hr : r < 256) : checkOne r = true := by
  have hblk : ∀ base, checkBlock base = true → ∀ d < 32, checkOne (base + d) = true := by
    intro base hb d hd
    exact List.all_eq_true.mp hb d (List.mem_range.mpr hd)
  by_cases h1 : r < 32
  · simpa using hblk 0 checkBlock_0 r h1
  · by_cases h2 : r < 64
    · simpa [show 32 + (r - 32) = r by omega] using hblk 32 checkBlock_32 (r - 32) (by omega)
    · by_cases h3 : r < 96
      · simpa [show 64 + (r - 64) = r by omega] using hblk 64 checkBlock_64 (r - 64) (by omega)
      · by_cases h4 : r < 128
        · simpa [show 96 + (r - 96) = r by omega] using hblk 96 checkBlock_96 (r - 96) (by omega)
        · by_cases h5 : r < 160
          · simpa [show 128 + (r - 128) = r by omega] using hblk 128 checkBlock_128 (r - 128) (by omega)
          · by_cases h6 : r < 192
            · simpa [show 160 + (r - 160) = r by omega] using hblk 160 checkBlock_160 (r - 160) (by omega)
            · by_cases h7 : r < 224
              · simpa [show 192 + (r - 192) = r by omega] using hblk 192 checkBlock_192 (r - 192) (by omega)
              · simpa [show 224 + (r - 224) = r by omega] using hblk 224 checkBlock_224 (r - 224) (by omega)

private lemma in_res_ok (r : ℕ) (hr_lt : r < 256) (hr_odd : r % 2 = 1) (hmem : r ∈ residues) :
    ∀ j ≤ 5,
      0 < (simStep^[j] (1, r, 8)).2.2 ∧
      256 ≤ (simStep^[j] (1, r, 8)).1 * 2 ^ (simStep^[j] (1, r, 8)).2.2 ∧
      r ≤ (simStep^[j] (1, r, 8)).2.1 := by
  have hall := checkOne_true r hr_lt
  simp only [checkOne, hr_odd, ↓reduceIte, hmem] at hall
  intro j hj
  have hj' := List.all_eq_true.mp hall j (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'
  exact ⟨hj'.1.1, hj'.1.2, hj'.2⟩

private lemma not_in_res_drop (r : ℕ) (hr_lt : r < 256) (hr_odd : r % 2 = 1) (hnot : r ∉ residues) :
    ∃ j ≤ 5,
      (∀ i < j, 0 < (simStep^[i] (1, r, 8)).2.2) ∧
      let s := simStep^[j] (1, r, 8)
      s.1 * 2 ^ s.2.2 < 256 ∧
      (r = 1 ∨ s.2.1 < r) ∧
      s.1 * 2 ^ s.2.2 + s.2.1 < 256 + r := by
  have hall := checkOne_true r hr_lt
  simp only [checkOne, hr_odd, ↓reduceIte, hnot] at hall
  obtain ⟨j, hj_mem, hj_ok⟩ := List.any_eq_true.mp hall
  have hj_le : j ≤ 5 := by have := List.mem_range.mp hj_mem; omega
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj_ok
  refine ⟨j, hj_le, ?_, hj_ok.1.1.2, hj_ok.1.2, hj_ok.2⟩
  intro i hi
  have hi' := List.all_eq_true.mp hj_ok.1.1.1 i (List.mem_range.mpr hi)
  exact decide_eq_true_eq.mp hi'

private lemma part1 (n : ℕ) (hn : 1 < n) (hodd : n % 2 = 1) :
    (∀ j : ℕ, j ≤ 5 → n ≤ step^[j] n) ↔ n % 256 ∈ residues := by
  set q := n / 256
  set r := n % 256
  have hr_lt : r < 256 := Nat.mod_lt n (by decide)
  have hr_odd : r % 2 = 1 := by omega
  have hn_eq : n = 256 * q + r := by omega
  constructor
  · intro hge
    by_contra hnot
    obtain ⟨j, hj_le, hall, hcoeff, hbr, hq1⟩ := not_in_res_drop r hr_lt hr_odd hnot
    rcases hs : simStep^[j] (1, r, 8) with ⟨a, b, e⟩
    rw [hs] at hcoeff hbr hq1
    dsimp only at hcoeff hbr hq1
    have hex := simStep_iter_exact j r a b e q hall hs
    have hstep_le : step^[j] n ≤ a * 2 ^ e * q + b := by
      rw [hn_eq]
      by_cases he : e = 0
      · have := hex.2 he
        simpa [he] using this
      · exact le_of_eq (hex.1 (Nat.pos_of_ne_zero he))
    have hlt : a * 2 ^ e * q + b < n := by
      by_cases hq0 : q = 0
      · have hnr : n = r := by omega
        rw [hq0, mul_zero, zero_add, hnr]
        rcases hbr with hr1 | hbr
        · omega
        · exact hbr
      · obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        rw [hn_eq, hq']
        have h1 : a * 2 ^ e * (q' + 1) + b = a * 2 ^ e * q' + (a * 2 ^ e + b) := by ring
        have h2 : 256 * (q' + 1) + r = 256 * q' + (256 + r) := by ring
        rw [h1, h2]
        have hle' : a * 2 ^ e * q' ≤ 256 * q' := Nat.mul_le_mul_right q' (Nat.le_of_lt hcoeff)
        omega
    have hge_j := hge j hj_le
    omega
  · intro hmem j hj
    have hok := in_res_ok r hr_lt hr_odd hmem
    rcases hs : simStep^[j] (1, r, 8) with ⟨a, b, e⟩
    have hok_j := hok j hj
    rw [hs] at hok_j
    dsimp only at hok_j
    have hall : ∀ i < j, 0 < (simStep^[i] (1, r, 8)).2.2 := fun i hi =>
      (hok i (by omega)).1
    have hex := simStep_iter_exact j r a b e q hall hs
    rw [hn_eq, hex.1 hok_j.1]
    have h1 : 256 * q ≤ a * 2 ^ e * q := Nat.mul_le_mul_right q hok_j.2.1
    omega

end V2B1_oeis_a324248_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a324248_c2.main := by
  intro n hn hodd
  have hp1 := V2B1_oeis_a324248_c2.part1 n hn hodd
  refine ⟨hp1, ?_⟩
  intro hcol
  rw [← hp1]
  constructor
  · rintro ⟨k, hk5, _, hmin⟩ j hj
    exact hmin j (by omega)
  · intro hall
    classical
    obtain ⟨k0, hk0⟩ := hcol n hodd
    have hex : ∃ k : ℕ, step^[k] n < n := ⟨k0, by omega⟩
    let k := Nat.find hex
    have hk_lt : step^[k] n < n := Nat.find_spec hex
    have hk_min : ∀ j < k, n ≤ step^[j] n := fun j hj =>
      Nat.le_of_not_lt (Nat.find_min hex hj)
    have hk5 : 5 < k := by
      by_contra hle
      have := hall k (by omega)
      omega
    exact ⟨k, hk5, hk_lt, hk_min⟩
