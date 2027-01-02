import OMAStatements.S_oeis_a262147_c2

open OMA.S_oeis_a262147_c2
namespace SpiralProof

/-- 每两层的尺度满足 7^(2k) = 1 + 48 v(k)。 -/
def v : ℕ → ℕ
  | 0 => 0
  | k+1 => 49 * v k + 1

lemma evenStart (k : ℕ) : start (2*k) = 3 + 1008*v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, start, start, ih, v]
    simp [show (2*k+1)%2 = 1 by omega]
    ring

lemma oddStart (k : ℕ) : start (2*k+1) = 115 + 7056*v k := by
  rw [start, evenStart]
  simp
  ring

lemma power (k : ℕ) : (7:ℚ)^(2*k) = 1 + 48*(v k : ℚ) := by
  induction k with
  | zero => norm_num [v]
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, ih, v]
    push_cast
    ring

def raw (i d : ℕ) : ℚ := ((start i + d : ℕ) : ℚ) / (8 * 7^(i+1))

lemma cutE (k d : ℕ) : raw (2*k) d < 3/8 ↔ d < 18 := by
  unfold raw
  rw [evenStart, pow_succ, power, div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  rw [← Nat.cast_lt (α := ℚ) (m := d) (n := 18)]
  push_cast
  constructor <;> intro h <;> linarith

lemma cutO (k d : ℕ) : raw (2*k+1) d < 3/8 ↔ d < 32 := by
  unfold raw
  rw [oddStart, pow_succ, pow_succ, power, div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  rw [← Nat.cast_lt (α := ℚ) (m := d) (n := 32)]
  push_cast
  constructor <;> intro h <;> linarith

def row (k : ℕ) : Fin 6 → ℚ :=
  ![raw (2*k) 0, raw (2*k) 10, raw (2*k+1) 0, raw (2*k+1) 10,
    raw (2*k+1) 18, raw (2*k+1) 26]

def seq (n : ℕ) := row (n/6) ⟨n%6, by omega⟩

lemma atIdx (k : ℕ) (i : Fin 6) : seq (6*k+i.val) = row k i := by
  unfold seq
  have h : (6*k+i.val)/6 = k := by omega
  simp only [h]
  congr 1
  ext
  simp


lemma splitIdx (n : ℕ) : ∃ k : ℕ, ∃ i : Fin 6, n = 6*k+i.val :=
  ⟨n/6, ⟨n%6, by omega⟩, by simp; omega⟩

lemma image_eq : Set.range seq = spiral := by
  ext x
  constructor
  · rintro ⟨n,rfl⟩
    obtain ⟨k,i,rfl⟩ := splitIdx n
    rw [atIdx]
    fin_cases i
    · exact ⟨(cutE k 0).2 (by decide), 2*k, 0, by simp [offsets], rfl⟩
    · exact ⟨(cutE k 10).2 (by decide), 2*k, 10, by simp [offsets], rfl⟩
    · exact ⟨(cutO k 0).2 (by decide), 2*k+1, 0, by simp [offsets, show (2*k+1)%2 = 1 by omega], rfl⟩
    · exact ⟨(cutO k 10).2 (by decide), 2*k+1, 10, by simp [offsets, show (2*k+1)%2 = 1 by omega], rfl⟩
    · exact ⟨(cutO k 18).2 (by decide), 2*k+1, 18, by simp [offsets, show (2*k+1)%2 = 1 by omega], rfl⟩
    · exact ⟨(cutO k 26).2 (by decide), 2*k+1, 26, by simp [offsets, show (2*k+1)%2 = 1 by omega], rfl⟩
  · rintro ⟨h,i,d,hd,rfl⟩
    change raw i d < 3/8 at h
    obtain ⟨k, hk⟩ : ∃ k, i = 2*k ∨ i = 2*k+1 := ⟨i/2, by omega⟩
    rcases hk with rfl | rfl
    · rw [cutE] at h
      simp [offsets] at hd
      have hd' : d = 0 ∨ d = 10 := by omega
      rcases hd' with rfl | rfl
      · exact ⟨_, atIdx k 0⟩
      · exact ⟨_, atIdx k 1⟩
    · rw [cutO] at h
      simp [offsets, show (2*k+1)%2 = 1 by omega] at hd
      have hd' : d = 0 ∨ d = 10 ∨ d = 18 ∨ d = 26 := by omega
      rcases hd' with rfl | rfl | rfl | rfl
      · exact ⟨_, atIdx k 2⟩
      · exact ⟨_, atIdx k 3⟩
      · exact ⟨_, atIdx k 4⟩
      · exact ⟨_, atIdx k 5⟩

lemma increasing : StrictMono seq := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨k,i,rfl⟩ := splitIdx n
  rw [atIdx]
  fin_cases i
  · change row k 0 < seq (6*k+0+1)
    rw [show 6*k+0+1 = 6*k+(1 : Fin 6).val by norm_num, atIdx]
    change raw (2*k) 0 < raw (2*k) 10
    unfold raw
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    simp only [evenStart]
    simp only [pow_add, power]
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) (v k)]
  · change row k 1 < seq (6*k+1+1)
    rw [show 6*k+1+1 = 6*k+(2 : Fin 6).val by norm_num, atIdx]
    change raw (2*k) 10 < raw (2*k+1) 0
    unfold raw
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    simp only [evenStart, oddStart]
    simp only [pow_add, power]
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) (v k)]
  · change row k 2 < seq (6*k+2+1)
    rw [show 6*k+2+1 = 6*k+(3 : Fin 6).val by norm_num, atIdx]
    change raw (2*k+1) 0 < raw (2*k+1) 10
    unfold raw
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    simp only [oddStart]
    simp only [pow_add, power]
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) (v k)]
  · change row k 3 < seq (6*k+3+1)
    rw [show 6*k+3+1 = 6*k+(4 : Fin 6).val by norm_num, atIdx]
    change raw (2*k+1) 10 < raw (2*k+1) 18
    unfold raw
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    simp only [oddStart]
    simp only [pow_add, power]
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) (v k)]
  · change row k 4 < seq (6*k+4+1)
    rw [show 6*k+4+1 = 6*k+(5 : Fin 6).val by norm_num, atIdx]
    change raw (2*k+1) 18 < raw (2*k+1) 26
    unfold raw
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    simp only [oddStart]
    simp only [pow_add, power]
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) (v k)]
  · change row k 5 < seq (6*k+5+1)
    rw [show 6*k+5+1 = 6*(k+1)+(0 : Fin 6).val by norm_num; omega, atIdx]
    change raw (2*k+1) 26 < raw (2*(k+1)) 0
    unfold raw
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    simp only [evenStart, oddStart]
    simp only [Nat.mul_succ, pow_add, power, v]
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) (v k)]

lemma reduced (a e : ℕ) (h8 : a.Coprime 8) (h7 : a.Coprime 7) :
    ((a : ℚ) / (8*7^e)).num = (a : ℤ) := by
  have hc : a.Coprime (8*7^e) := Nat.coprime_mul_iff_right.mpr ⟨h8,h7.pow_right e⟩
  simpa using Rat.num_div_eq_of_coprime (a := (a : ℤ)) (b := ((8*7^e : ℕ) : ℤ))
    (by positivity) (by simpa only [Int.natAbs_natCast] using hc)

/-- 约分后的分子。偏移 18 的候选分数需约去因子 7。 -/
def nums (k : ℕ) : Fin 6 → ℕ :=
  ![3 + 1008*v k, 13 + 1008*v k, 115 + 7056*v k, 125 + 7056*v k, 19 + 1008*v k, 141 + 7056*v k]

lemma numerator (k : ℕ) (i : Fin 6) : (row k i).num = (nums k i : ℤ) := by
  fin_cases i
  · change (raw (2*k) 0).num = ((3 + 1008*v k : ℕ) : ℤ)
    have he : raw (2*k) 0 = ((3 + 1008*v k : ℕ) : ℚ) / (8*7^(2*k+1)) := by
      unfold raw
      rw [evenStart]
      push_cast
      ring
    rw [he]
    apply reduced
    · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec,
        show (3 + 1008*v k) % 8 = 3 by omega]
      decide
    · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec,
        show (3 + 1008*v k) % 7 = 3 by omega]
      decide
  · change (raw (2*k) 10).num = ((13 + 1008*v k : ℕ) : ℤ)
    have he : raw (2*k) 10 = ((13 + 1008*v k : ℕ) : ℚ) / (8*7^(2*k+1)) := by
      unfold raw
      rw [evenStart]
      push_cast
      ring
    rw [he]
    apply reduced
    · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec,
        show (13 + 1008*v k) % 8 = 5 by omega]
      decide
    · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec,
        show (13 + 1008*v k) % 7 = 6 by omega]
      decide
  · change (raw (2*k+1) 0).num = ((115 + 7056*v k : ℕ) : ℤ)
    have he : raw (2*k+1) 0 = ((115 + 7056*v k : ℕ) : ℚ) / (8*7^(2*k+1+1)) := by
      unfold raw
      rw [oddStart]
      push_cast
      ring
    rw [he]
    apply reduced
    · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec,
        show (115 + 7056*v k) % 8 = 3 by omega]
      decide
    · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec,
        show (115 + 7056*v k) % 7 = 3 by omega]
      decide
  · change (raw (2*k+1) 10).num = ((125 + 7056*v k : ℕ) : ℤ)
    have he : raw (2*k+1) 10 = ((125 + 7056*v k : ℕ) : ℚ) / (8*7^(2*k+1+1)) := by
      unfold raw
      rw [oddStart]
      push_cast
      ring
    rw [he]
    apply reduced
    · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec,
        show (125 + 7056*v k) % 8 = 5 by omega]
      decide
    · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec,
        show (125 + 7056*v k) % 7 = 6 by omega]
      decide
  · change (raw (2*k+1) 18).num = ((19 + 1008*v k : ℕ) : ℤ)
    have he : raw (2*k+1) 18 = ((19 + 1008*v k : ℕ) : ℚ) / (8*7^(2*k+1)) := by
      unfold raw
      rw [oddStart, pow_succ (7:ℚ) (2*k+1)]
      push_cast
      ring
    rw [he]
    apply reduced
    · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec,
        show (19 + 1008*v k) % 8 = 3 by omega]
      decide
    · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec,
        show (19 + 1008*v k) % 7 = 5 by omega]
      decide
  · change (raw (2*k+1) 26).num = ((141 + 7056*v k : ℕ) : ℤ)
    have he : raw (2*k+1) 26 = ((141 + 7056*v k : ℕ) : ℚ) / (8*7^(2*k+1+1)) := by
      unfold raw
      rw [oddStart]
      push_cast
      ring
    rw [he]
    apply reduced
    · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec,
        show (141 + 7056*v k) % 8 = 5 by omega]
      decide
    · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec,
        show (141 + 7056*v k) % 7 = 1 by omega]
      decide

lemma affine (a b k : ℕ) :
    ((a + b*v (k+1+1) : ℕ) : ℤ) =
      50 * ((a + b*v (k+1) : ℕ) : ℤ) - 49 * ((a + b*v k : ℕ) : ℤ) := by
  simp only [v]
  push_cast
  ring

lemma recurrence (n : ℕ) :
    (seq (n+12)).num = 50 * (seq (n+6)).num - 49 * (seq n).num := by
  obtain ⟨k,i,rfl⟩ := splitIdx n
  rw [show 6*k+i.val+12 = 6*(k+1+1)+i.val by omega,
      show 6*k+i.val+6 = 6*(k+1)+i.val by omega, atIdx, atIdx, atIdx,
      numerator, numerator, numerator]
  fin_cases i
  · exact affine 3 1008 k
  · exact affine 13 1008 k
  · exact affine 115 7056 k
  · exact affine 125 7056 k
  · exact affine 19 1008 k
  · exact affine 141 7056 k

end SpiralProof

open SpiralProof

theorem OMA.solution : type_of% @OMA.S_oeis_a262147_c2.main := by
  refine ⟨seq, increasing, image_eq, recurrence, ?_⟩
  intro i
  simp only [seq, numerator]
  fin_cases i <;> decide

