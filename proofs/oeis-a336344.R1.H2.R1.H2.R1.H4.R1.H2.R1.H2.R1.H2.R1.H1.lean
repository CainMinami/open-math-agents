import OMAReductions.R_oeis_a336344_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

-- Credit: @huurou
-- Credit: @mikkolaaks0 (exactSteps, steps_sound, and the finite check method)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/416103
-- Source: https://oeis.org/A336344

open OMA.S_oeis_a336344

-- 互除法の指定回数目で初めて分母が0になることを確かめる。
private def exactSteps : ℕ → ℕ → ℕ → Bool
  | 0, _, b => decide (b = 0)
  | j+1, a, b => decide (b ≠ 0) && exactSteps j b (a % b)

private lemma steps_sound (j a b : ℕ) (h : exactSteps j a b = true) :
    cfLen a b = j := by
  induction j generalizing a b with
  | zero =>
    rw [exactSteps, decide_eq_true_eq] at h
    have hb : b = 0 := h
    rw [hb, cfLen]
  | succ j ih =>
    cases b with
    | zero => simp [exactSteps] at h
    | succ b =>
      rw [exactSteps, Bool.and_eq_true] at h
      rw [cfLen, ih (b+1) (a % (b+1)) h.2]

-- 31個のnに共通の候補表。各組は分母kと平方する前の長さを表す。
private def candidates : List (ℕ × ℕ) :=
  [(3,2), (27,4), (9,3), (15,3), (17,4), (15,4), (19,3), (31,4),
   (5,2), (5,3), (23,4), (31,3), (35,3), (39,5), (77,4)]

private def hit (n : ℕ) : Bool :=
  candidates.any fun x =>
    decide (1 ≤ x.1 ∧ x.1 ≤ 77 ∧ Nat.gcd n x.1 = 1) &&
      (exactSteps x.2 n x.1 && exactSteps (2 * x.2) (n ^ 2) (x.1 ^ 2))

private lemma checked :
    (List.range 46).all (fun i =>
      let n := 32 * (i + 46) + 30
      if n % 3 = 0 then true else hit n) = true := by
  decide +kernel

-- 他の剰余条件を外しても、分母77以下で十分である。
private lemma covered (n : ℕ) (lo : 1484 < n) (hi : n ≤ 2968)
    (mod32 : n % 32 = 30) (hmod : n % 3 ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 77 ∧ Nat.gcd n k = 1 ∧
      cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have h := List.all_eq_true.mp checked (n / 32 - 46) (List.mem_range.mpr (by omega))
  change (let n := 32 * (n / 32 - 46 + 46) + 30; if n % 3 = 0 then true else hit n) = true at h
  rw [show 32 * (n / 32 - 46 + 46) + 30 = n by omega] at h
  have found : hit n = true := by simpa only [if_neg hmod] using h
  unfold hit at found
  obtain ⟨⟨k,j⟩,_,ok⟩ := List.any_eq_true.mp found
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨lk,uk,hg⟩,e,f⟩ := ok
  exact ⟨k,lk,uk,hg,by rw [steps_sound j n k e, steps_sound (2*j) (n^2) (k^2) f]⟩

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi mod32 hmod
  obtain ⟨k,lk,uk,hg,eq⟩ := covered n lo hi mod32 hmod
  have kn : k ≤ n := by omega
  intros
  exact ⟨k,lk,kn,hg,eq⟩
