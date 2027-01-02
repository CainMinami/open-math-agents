import OMAStatements.S_oeis_a008687_c2

open OMA.S_oeis_a008687_c2

namespace OMA.A008687C2

private theorem value_cons (b : Bool) (t : List Bool) (ht : t ≠ []) :
    twosValue (b :: t) = (if b then 1 else 0) + 2 * twosValue t := by
  cases t with
  | nil => contradiction
  | cons c u => rfl

private theorem low_word {n : ℕ} (hn : 2 ≤ n) {w : List Bool}
    (hw : twosValue w = -(n : ℤ)) :
    ∃ t, t ≠ [] ∧ w = decide (n % 2 = 1) :: t ∧
      twosValue t = -(((n % 2) + n / 2 : ℕ) : ℤ) := by
  cases w with
  | nil =>
    change (0 : ℤ) = -(n : ℤ) at hw
    omega
  | cons b t =>
    have ht : t ≠ [] := by
      intro h
      subst t
      cases b <;> simp [twosValue] at hw <;> omega
    rw [value_cons b t ht] at hw
    cases b
    · simp only [Bool.false_eq_true, if_false, zero_add] at hw
      have hp : n % 2 ≠ 1 := by omega
      exact ⟨t, ht, by simp [hp], by omega⟩
    · simp only [if_true] at hw
      have hp : n % 2 = 1 := by omega
      exact ⟨t, ht, by simp [hp], by omega⟩

private theorem append_low {n : ℕ} {b : Bool}
    (hb : b = decide (n % 2 = 1)) {t : List Bool}
    (ht : t ≠ []) (hv : twosValue t = -(((n % 2) + n / 2 : ℕ) : ℤ)) :
    twosValue (b :: t) = -(n : ℤ) := by
  rw [value_cons b t ht, hv]
  by_cases hp : n % 2 = 1 <;> simp [hb, hp] <;> omega

private theorem words (n : ℕ) :
    (∃ w, IsShortestRep (-(n : ℤ)) w) ∧
    ∀ w, IsShortestRep (-(n : ℤ)) w → w.count true = a008687 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      have hs : IsShortestRep (-(0 : ℤ)) [] := ⟨by simp [twosValue], by simp⟩
      refine ⟨⟨[], hs⟩, fun w hw => ?_⟩
      have hl : w.length ≤ 0 := hw.2 [] hs.1
      have he : w = [] := List.length_eq_zero_iff.mp (by omega)
      simp [he, a008687]
    | 1 =>
      have hs : IsShortestRep (-(1 : ℤ)) [true] := by
        refine ⟨rfl, fun v hv => ?_⟩
        cases v with
        | nil => simp [twosValue] at hv
        | cons b t => simp
      refine ⟨⟨[true], hs⟩, fun w hw => ?_⟩
      have hl : w.length ≤ 1 := hw.2 [true] hs.1
      cases w with
      | nil => have h := hw.1; simp [twosValue] at h
      | cons b t =>
        have he : t = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
        subst t
        cases b
        · have h := hw.1; simp [twosValue] at h
        · simp [a008687]
    | k + 2 =>
      let n := k + 2
      let m := n % 2 + n / 2
      have hn : 2 ≤ n := by omega
      have hm : m < n := by dsimp [m]; omega
      have hm0 : 0 < m := by dsimp [m]; omega
      obtain ⟨⟨t, ht⟩, hc⟩ := ih m hm
      have ht0 : t ≠ [] := by
        intro h
        have hv := ht.1
        rw [h, twosValue] at hv
        omega
      let b : Bool := decide (n % 2 = 1)
      have hb : b = decide (n % 2 = 1) := rfl
      have huv := append_low (n := n) hb ht0 ht.1
      have hu : IsShortestRep (-(n : ℤ)) (b :: t) := by
        refine ⟨huv, fun v hv => ?_⟩
        obtain ⟨s, _, rfl, hs⟩ := low_word hn hv
        have hl := ht.2 s hs
        simpa using hl
      refine ⟨⟨b :: t, hu⟩, fun w hw => ?_⟩
      obtain ⟨s, _, rfl, hs⟩ := low_word hn hw.1
      have hshort : IsShortestRep (-(m : ℤ)) s := by
        refine ⟨hs, fun v hv => ?_⟩
        have hl := hw.2 (b :: t) huv
        have hst : s.length ≤ t.length := by simpa using hl
        exact hst.trans (ht.2 v hv)
      have hcount := hc s hshort
      have he : a008687 n = n % 2 + a008687 m := by
        change a008687 (k + 2) = _
        rw [a008687]
      change (b :: s).count true = a008687 n
      rw [he]
      by_cases hp : n % 2 = 1
      · simp [b, hp, hcount, Nat.add_comm]
      · have hz : n % 2 = 0 := by omega
        simp [b, hz, hcount]

end OMA.A008687C2

namespace OMA.S_oeis_a008687_c2

/-- Number of `0`-bits in the binary representation of a positive integer `m ≥ 1`. -/
private def zeroBits : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => (if (n + 2) % 2 = 0 then 1 else 0) + zeroBits ((n + 2) / 2)
termination_by n => n

private lemma zeroBits_two_mul (k : ℕ) (hk : 1 ≤ k) :
    zeroBits (2 * k) = 1 + zeroBits k := by
  obtain ⟨j, hj⟩ : ∃ j, 2 * k = j + 2 := ⟨2 * k - 2, by omega⟩
  rw [hj, zeroBits]
  have hmod : (j + 2) % 2 = 0 := by omega
  have hdiv : (j + 2) / 2 = k := by omega
  simp [hmod, hdiv]

private lemma zeroBits_two_mul_add_one (k : ℕ) (hk : 1 ≤ k) :
    zeroBits (2 * k + 1) = zeroBits k := by
  obtain ⟨j, hj⟩ : ∃ j, 2 * k + 1 = j + 2 := ⟨2 * k - 1, by omega⟩
  rw [hj, zeroBits]
  have hmod : (j + 2) % 2 = 1 := by omega
  have hdiv : (j + 2) / 2 = k := by omega
  simp [hmod, hdiv]

/-- `a008687 (m + 1) = zeroBits m + 1` for all `m ≥ 1`. -/
private lemma a008687_succ_eq (m : ℕ) (hm : 1 ≤ m) :
    a008687 (m + 1) = zeroBits m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp [a008687, zeroBits]
    have hm2 : 2 ≤ m := by omega
    obtain ⟨j, hj⟩ : ∃ j, m + 1 = j + 2 := ⟨m - 1, by omega⟩
    rw [hj, a008687]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk1 : 1 ≤ k := by omega
      have hmod : (j + 2) % 2 = 1 := by omega
      have hdiv : 1 + (j + 2) / 2 = k + 1 := by omega
      rw [hmod, hdiv, ih k (by omega) hk1]
      have h2k : m = 2 * k := by omega
      rw [h2k, zeroBits_two_mul k hk1]; omega
    · have hk1 : 1 ≤ k := by omega
      have hmod : (j + 2) % 2 = 0 := by omega
      have hdiv : 0 + (j + 2) / 2 = k + 1 := by omega
      rw [hmod, hdiv, ih k (by omega) hk1]
      rw [hk, zeroBits_two_mul_add_one k hk1]; omega

/-- Adding `1` to `p / q` (`(p, q) ↦ (p + q, q)`) does not change the Hirzebruch CF length. -/
private lemma hirzLen_add_self (p q : ℕ) (hq : 1 ≤ q) :
    hirzLen (p + q) q = hirzLen p q := by
  have hq0 : q ≠ 0 := by omega
  conv_lhs => rw [hirzLen]
  conv_rhs => rw [hirzLen]
  simp only [hq0, ↓reduceDIte]
  have hdvd : q ∣ p + q ↔ q ∣ p := Nat.dvd_add_self_right
  by_cases h : q ∣ p
  · rw [if_pos (hdvd.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hdvd.mp h')), if_neg h]
    have hdiv : (p + q) / q = p / q + 1 := Nat.add_div_right p (by omega)
    rw [hdiv]
    congr 2
    have h1 : (p / q + 1) * q ≥ p := by
      have := Nat.div_add_mod p q
      have := Nat.mod_lt p (by omega : 0 < q)
      nlinarith
    have h2 : (p / q + 1 + 1) * q = (p / q + 1) * q + q := by ring
    omega

/-- Mapping `x ↦ x / (x + 1)` (`(p, q) ↦ (p, p + q)`) increases the Hirzebruch CF length by `1`. -/
private lemma hirzLen_div_add_one (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    hirzLen p (p + q) = 1 + hirzLen p q := by
  have hpq0 : p + q ≠ 0 := by omega
  have hndvd : ¬ (p + q ∣ p) := by
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  rw [hirzLen]
  simp only [hpq0, ↓reduceDIte, hndvd, ↓reduceIte]
  have hdiv : p / (p + q) = 0 := Nat.div_eq_of_lt (by omega)
  rw [hdiv, zero_add, one_mul, Nat.add_sub_cancel_left, hirzLen_add_self p q hq]

/-- Action of a list of binary steps (`false` = `L`, `true` = `R`) on a pair `(p, q)` from the right,
matching the Stern-Brocot tree `sbInterval`.
Specifically, we maintain a `2×2` matrix `((a, b), (c, d))` representing `[[a, c], [b, d]]`,
and left-multiplying by `M_L = [[1, 1], [0, 1]]` or `M_R = [[1, 0], [1, 1]]` transforms the mediant
`(a + c, b + d)` by `(p, q) ↦ (p + q, q)` or `(p, q) ↦ (p, p + q)` respectively! -/
private def matMulL (M : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let ((a, b), (c, d)) := M
  ((a, b), (a + c, b + d))

private def matMulR (M : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let ((a, b), (c, d)) := M
  ((a + c, b + d), (c, d))

/-- Apply a bit list (LSB first = bottom of tree first, or MSB first) to an initial matrix `M`:
`applyPath M bits` applies `matMulL` for `false` and `matMulR` for `true` in order. -/
private def applyPath : (ℕ × ℕ) × (ℕ × ℕ) → List Bool → (ℕ × ℕ) × (ℕ × ℕ)
  | M, [] => M
  | M, false :: bs => applyPath (matMulL M) bs
  | M, true :: bs => applyPath (matMulR M) bs

/-- Extract the binary path (MSB first, excluding leading 1) of `m ≥ 1`. -/
private def binPath : ℕ → List Bool
  | 0 => []
  | 1 => []
  | n + 2 => binPath ((n + 2) / 2) ++ [decide ((n + 2) % 2 = 1)]
termination_by n => n

private lemma applyPath_append (M : (ℕ × ℕ) × (ℕ × ℕ)) (bs₁ bs₂ : List Bool) :
    applyPath M (bs₁ ++ bs₂) = applyPath (applyPath M bs₁) bs₂ := by
  induction bs₁ generalizing M with
  | nil => rfl
  | cons b bs ih =>
      cases b <;> simp [applyPath, ih]

private lemma sbInterval_eq_applyPath (m : ℕ) (hm : 1 ≤ m) :
    sbInterval m = applyPath ((0, 1), (1, 1)) (binPath m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp [sbInterval, binPath, applyPath]
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    rw [sbInterval, binPath, applyPath_append, ← ih ((j + 2) / 2) (by omega) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one (j + 2) with hmod | hmod
    · simp [hmod, applyPath, matMulL]
    · simp [hmod, applyPath, matMulR]

/-- `zeroBits m` equals the number of `false` entries in `binPath m`. -/
private lemma zeroBits_eq_count_false (m : ℕ) (hm : 1 ≤ m) :
    zeroBits m = (binPath m).count false := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp [zeroBits, binPath]
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    rw [zeroBits, binPath, List.count_append, ih ((j + 2) / 2) (by omega) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one (j + 2) with hmod | hmod
    · simp [hmod]; omega
    · simp [hmod]

/-- Left-multiplication by `[[1, 0], [1, 1]]` (`(x, y) ↦ (x, x + y)` on both columns) commutes with
`matMulL` and `matMulR`! -/
private def leftR (M : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let ((a, b), (c, d)) := M
  ((a, a + b), (c, c + d))

/-- Left-multiplication by `[[1, 1], [0, 1]]` (`(x, y) ↦ (x + y, y)` on both columns) commutes with
`matMulL` and `matMulR`! -/
private def leftL (M : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let ((a, b), (c, d)) := M
  ((a + b, b), (c + d, d))

private lemma leftR_applyPath (M : (ℕ × ℕ) × (ℕ × ℕ)) (bs : List Bool) :
    applyPath (leftR M) bs = leftR (applyPath M bs) := by
  induction bs generalizing M with
  | nil => rfl
  | cons b bs ih =>
      rcases M with ⟨⟨a, b'⟩, ⟨c, d⟩⟩
      cases b
      · simp only [applyPath]
        have h : matMulL (leftR ((a, b'), (c, d))) = leftR (matMulL ((a, b'), (c, d))) := by
          simp only [leftR, matMulL]; congr 2; omega
        rw [h, ih]
      · simp only [applyPath]
        have h : matMulR (leftR ((a, b'), (c, d))) = leftR (matMulR ((a, b'), (c, d))) := by
          simp only [leftR, matMulR]; congr 2; omega
        rw [h, ih]

private lemma leftL_applyPath (M : (ℕ × ℕ) × (ℕ × ℕ)) (bs : List Bool) :
    applyPath (leftL M) bs = leftL (applyPath M bs) := by
  induction bs generalizing M with
  | nil => rfl
  | cons b bs ih =>
      rcases M with ⟨⟨a, b'⟩, ⟨c, d⟩⟩
      cases b
      · simp only [applyPath]
        have h : matMulL (leftL ((a, b'), (c, d))) = leftL (matMulL ((a, b'), (c, d))) := by
          simp only [leftL, matMulL]; congr 2; omega
        rw [h, ih]
      · simp only [applyPath]
        have h : matMulR (leftL ((a, b'), (c, d))) = leftL (matMulR ((a, b'), (c, d))) := by
          simp only [leftL, matMulR]; congr 2; omega
        rw [h, ih]

/-- For the `(0, ∞)` root `I₀ = ((0, 1), (1, 0))`, the mediant of `applyPath I₀ bs` has
both coordinates `≥ 1` and Hirzebruch CF length `1 + bs.count false`! -/
private lemma hirzLen_applyPath_pos (bs : List Bool) :
    let ((a, b), (c, d)) := applyPath ((0, 1), (1, 0)) bs
    1 ≤ a + c ∧ 1 ≤ b + d ∧ hirzLen (a + c) (b + d) = 1 + bs.count false := by
  induction bs with
  | nil =>
      refine ⟨by norm_num, by norm_num, ?_⟩
      rw [hirzLen]; simp
  | cons b bs ih =>
      rcases hM : applyPath ((0, 1), (1, 0)) bs with ⟨⟨a, b'⟩, ⟨c, d⟩⟩
      rw [hM] at ih
      obtain ⟨hac, hbd, hlen⟩ := ih
      cases b
      · -- `false`: `matMulL ((0, 1), (1, 0)) = ((0, 1), (1, 1)) = leftR ((0, 1), (1, 0))`!
        have hstep : applyPath ((0, 1), (1, 0)) (false :: bs) = leftR (applyPath ((0, 1), (1, 0)) bs) := by
          simp only [applyPath, matMulL]
          exact leftR_applyPath ((0, 1), (1, 0)) bs
        rw [hstep, hM, leftR]
        refine ⟨by omega, by omega, ?_⟩
        rw [show a + b' + (c + d) = (a + c) + (b' + d) by omega,
            hirzLen_div_add_one (a + c) (b' + d) hac hbd, hlen]
        simp; omega
      · -- `true`: `matMulR ((0, 1), (1, 0)) = ((1, 1), (1, 0)) = leftL ((0, 1), (1, 0))`!
        have hstep : applyPath ((0, 1), (1, 0)) (true :: bs) = leftL (applyPath ((0, 1), (1, 0)) bs) := by
          simp only [applyPath, matMulR]
          exact leftL_applyPath ((0, 1), (1, 0)) bs
        rw [hstep, hM, leftL]
        refine ⟨by omega, by omega, ?_⟩
        rw [show a + b' + (c + d) = (a + c) + (b' + d) by omega,
            hirzLen_add_self (a + c) (b' + d) hbd, hlen]
        simp

theorem main_proof :
    ∀ n : ℕ, 2 ≤ n → hirzLen (sbFrac n).1 (sbFrac n).2 = a008687 n + 1 := by
  intro n hn
  have hm : 1 ≤ n - 1 := by omega
  have h1 : sbInterval (n - 1) = leftR (applyPath ((0, 1), (1, 0)) (binPath (n - 1))) := by
    rw [sbInterval_eq_applyPath (n - 1) hm]
    exact leftR_applyPath ((0, 1), (1, 0)) (binPath (n - 1))
  have hpos := hirzLen_applyPath_pos (binPath (n - 1))
  rcases hM : applyPath ((0, 1), (1, 0)) (binPath (n - 1)) with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rw [hM] at hpos h1
  obtain ⟨hac, hbd, hlen⟩ := hpos
  simp only [sbFrac, h1, leftR]
  rw [show a + b + (c + d) = (a + c) + (b + d) by omega,
      hirzLen_div_add_one (a + c) (b + d) hac hbd, hlen,
      ← zeroBits_eq_count_false (n - 1) hm]
  have ha := a008687_succ_eq (n - 1) hm
  rw [show n - 1 + 1 = n by omega] at ha
  omega

end OMA.S_oeis_a008687_c2

private theorem old_result : ∀ n : ℕ, 2 ≤ n → hirzLen (sbFrac n).1 (sbFrac n).2 = a008687 n + 1 :=
  OMA.S_oeis_a008687_c2.main_proof


theorem OMA.solution : type_of% @OMA.S_oeis_a008687_c2.main :=
  ⟨fun n => (OMA.A008687C2.words n).1, fun n => (OMA.A008687C2.words n).2, old_result⟩
