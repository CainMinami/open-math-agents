import OMAReductions.R_Andrica_andrica_conjecture_R1_H2_R3_H2_R1_H2_R1

-- Credit: @Qwert-ly

section
open Classical

namespace AndricaOddSieve

private def Span (P : ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ x : ℕ, a ≤ x → x < b → P x

private theorem combineSpans {P : ℕ → Prop} {a b c : ℕ}
    (left : Span P a b) (right : Span P b c) : Span P a c := by
  intro x hlo hhi
  by_contra h
  have hge : b ≤ x := Nat.le_of_not_gt (fun hlt => h (left x hlo hlt))
  exact h (right x hge hhi)

-- Each possible divisor divides this common multiple. Only this property
-- matters, so we can certify it directly by taking remainders.
private def common : ℕ :=
  17425820906635494645919179823937207483165155523592427338562421653918516216613626329956392484660000377749946099168754129843898763566660797894290393054364771547883289127797394237830082711977853569203945847430315874755587796891750582857887036137514331641743338258345441198967997497542605431360000

private def covers (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => decide (common % (a + n) = 0) && covers a n

private theorem coverBlock (a n : ℕ) (h : covers a n = true) :
    Span (fun q => q ∣ common) a (a + n) := by
  induction n with
  | zero =>
    intro q hlo hhi
    omega
  | succ n ih =>
    intro q hlo hhi
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases heq : q = a + n
    · subst q
      exact Nat.dvd_of_mod_eq_zero h.1
    · exact ih h.2 q hlo (by omega)

private theorem divides1 : Span (fun q => q ∣ common) 1 33 :=
  coverBlock 1 32 rfl

private theorem divides33 : Span (fun q => q ∣ common) 33 65 :=
  coverBlock 33 32 rfl

private theorem divides65 : Span (fun q => q ∣ common) 65 97 :=
  coverBlock 65 32 rfl

private theorem divides97 : Span (fun q => q ∣ common) 97 129 :=
  coverBlock 97 32 rfl

private theorem divides129 : Span (fun q => q ∣ common) 129 161 :=
  coverBlock 129 32 rfl

private theorem divides161 : Span (fun q => q ∣ common) 161 193 :=
  coverBlock 161 32 rfl

private theorem divides193 : Span (fun q => q ∣ common) 193 225 :=
  coverBlock 193 32 rfl

private theorem divides225 : Span (fun q => q ∣ common) 225 257 :=
  coverBlock 225 32 rfl

private theorem divides257 : Span (fun q => q ∣ common) 257 289 :=
  coverBlock 257 32 rfl

private theorem divides289 : Span (fun q => q ∣ common) 289 321 :=
  coverBlock 289 32 rfl

private theorem divides321 : Span (fun q => q ∣ common) 321 353 :=
  coverBlock 321 32 rfl

private theorem divides353 : Span (fun q => q ∣ common) 353 385 :=
  coverBlock 353 32 rfl

private theorem divides385 : Span (fun q => q ∣ common) 385 417 :=
  coverBlock 385 32 rfl

private theorem divides417 : Span (fun q => q ∣ common) 417 449 :=
  coverBlock 417 32 rfl

private theorem divides449 : Span (fun q => q ∣ common) 449 481 :=
  coverBlock 449 32 rfl

private theorem divides481 : Span (fun q => q ∣ common) 481 513 :=
  coverBlock 481 32 rfl

private theorem divides513 : Span (fun q => q ∣ common) 513 545 :=
  coverBlock 513 32 rfl

private theorem divides545 : Span (fun q => q ∣ common) 545 577 :=
  coverBlock 545 32 rfl

private theorem divides577 : Span (fun q => q ∣ common) 577 609 :=
  coverBlock 577 32 rfl

private theorem divides609 : Span (fun q => q ∣ common) 609 641 :=
  coverBlock 609 32 rfl

private theorem divides641 : Span (fun q => q ∣ common) 641 667 :=
  coverBlock 641 26 rfl

private theorem dividesAll : Span (fun q => q ∣ common) 1 667 :=
  combineSpans
    (combineSpans
      (combineSpans
        (combineSpans
          (combineSpans divides1 divides33)
          divides65)
        (combineSpans
          (combineSpans divides97 divides129)
          divides161))
      (combineSpans
        (combineSpans
          (combineSpans divides193 divides225)
          divides257)
        (combineSpans divides289 divides321)))
    (combineSpans
      (combineSpans
        (combineSpans
          (combineSpans divides353 divides385)
          divides417)
        (combineSpans divides449 divides481))
      (combineSpans
        (combineSpans
          (combineSpans divides513 divides545)
          divides577)
        (combineSpans divides609 divides641)))

-- A row stores the positive offset from the square. The two bounds,
-- residue and single gcd are all checked on the resulting integer.
private def checkRow (x y : ℕ) : Bool :=
  decide (x ^ 2 < y ∧ y < x * (x + 1) ∧
    (y % 6 = 1 ∨ y % 6 = 5) ∧ Nat.gcd y common = 1)

private def rows (a : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => checkRow a (a ^ 2 + d) && rows (a + 2) ds

private def HasRow (x : ℕ) : Prop :=
  x % 2 = 1 → ∃ y : ℕ, checkRow x y = true

private theorem rowBlock (a : ℕ) (ds : List ℕ) (ha : a % 2 = 1)
    (h : rows a ds = true) : Span HasRow a (a + 2 * ds.length) := by
  induction ds generalizing a with
  | nil =>
    intro x hlo hhi
    simp only [List.length_nil] at hhi
    omega
  | cons d ds ih =>
    intro x hlo hhi hx
    simp only [List.length_cons] at hhi
    simp only [rows, Bool.and_eq_true] at h
    by_cases heq : x = a
    · subst x
      exact ⟨a ^ 2 + d, h.1⟩
    · exact ih (a + 2) (by omega) h.2 x (by omega) (by omega) hx

private theorem checked335 : Span HasRow 335 351 :=
  rowBlock 335 [12, 22, 20, 12, 10, 2, 4, 42] rfl rfl

private theorem checked351 : Span HasRow 351 367 :=
  rowBlock 351 [2, 24, 6, 4, 22, 16, 2, 16] rfl rfl

private theorem checked367 : Span HasRow 367 383 :=
  rowBlock 367 [10, 2, 12, 4, 2, 22, 10, 16] rfl rfl

private theorem checked383 : Span HasRow 383 399 :=
  rowBlock 383 [12, 4, 2, 16, 16, 10, 16, 18] rfl rfl

private theorem checked399 : Span HasRow 399 415 :=
  rowBlock 399 [8, 6, 4, 14, 4, 28, 16, 10] rfl rfl

private theorem checked415 : Span HasRow 415 431 :=
  rowBlock 415 [18, 2, 12, 16, 2, 4, 4, 2] rfl rfl

private theorem checked431 : Span HasRow 431 447 :=
  rowBlock 431 [6, 18, 4, 10, 16, 2, 22, 6] rfl rfl

private theorem checked447 : Span HasRow 447 463 :=
  rowBlock 447 [2, 10, 16, 2, 4, 28, 28, 36] rfl rfl

private theorem checked463 : Span HasRow 463 479 :=
  rowBlock 463 [4, 8, 18, 10, 8, 18, 4, 2] rfl rfl

private theorem checked479 : Span HasRow 479 495 :=
  rowBlock 479 [18, 6, 4, 6, 4, 16, 12, 24] rfl rfl

private theorem checked495 : Span HasRow 495 511 :=
  rowBlock 495 [4, 22, 16, 2, 4, 18, 4, 18] rfl rfl

private theorem checked511 : Span HasRow 511 527 :=
  rowBlock 511 [6, 2, 6, 10, 16, 10, 22, 16] rfl rfl

private theorem checked527 : Span HasRow 527 543 :=
  rowBlock 527 [12, 6, 10, 4, 18, 14, 6, 12] rfl rfl

private theorem checked543 : Span HasRow 543 559 :=
  rowBlock 543 [10, 24, 4, 2, 12, 12, 2, 24] rfl rfl

private theorem checked559 : Span HasRow 559 575 :=
  rowBlock 559 [28, 2, 22, 12, 20, 6, 16, 2] rfl rfl

private theorem checked575 : Span HasRow 575 591 :=
  rowBlock 575 [16, 4, 8, 22, 18, 8, 18, 12] rfl rfl

private theorem checked591 : Span HasRow 591 607 :=
  rowBlock 591 [10, 4, 6, 32, 10, 10, 2, 4] rfl rfl

private theorem checked607 : Span HasRow 607 623 :=
  rowBlock 607 [4, 2, 6, 4, 4, 18, 10, 16] rfl rfl

private theorem checked623 : Span HasRow 623 639 :=
  rowBlock 623 [4, 22, 8, 16, 10, 14, 16, 12] rfl rfl

private theorem checked639 : Span HasRow 639 655 :=
  rowBlock 639 [16, 18, 12, 46, 22, 6, 2, 12] rfl rfl

private theorem checked655 : Span HasRow 655 667 :=
  rowBlock 655 [18, 8, 12, 36, 4, 4] rfl rfl

private theorem checkedAll : Span HasRow 335 667 :=
  combineSpans
    (combineSpans
      (combineSpans
        (combineSpans
          (combineSpans checked335 checked351)
          checked367)
        (combineSpans
          (combineSpans checked383 checked399)
          checked415))
      (combineSpans
        (combineSpans
          (combineSpans checked431 checked447)
          checked463)
        (combineSpans checked479 checked495)))
    (combineSpans
      (combineSpans
        (combineSpans
          (combineSpans checked511 checked527)
          checked543)
        (combineSpans checked559 checked575))
      (combineSpans
        (combineSpans
          (combineSpans checked591 checked607)
          checked623)
        (combineSpans checked639 checked655)))

end AndricaOddSieve
end

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro x hlo hhi hodd
  obtain ⟨y, hy⟩ := AndricaOddSieve.checkedAll x (by omega) (by omega) hodd
  unfold AndricaOddSieve.checkRow at hy
  obtain ⟨hleft, hright, hres, hgcd⟩ := of_decide_eq_true hy
  refine ⟨y, Finset.mem_Ioo.mpr ⟨hleft, hright⟩, hres, ?_⟩
  intro q _ hq hqx hdvd
  have hcommon := AndricaOddSieve.dividesAll q (by omega) (by omega)
  have hdiv := Nat.dvd_gcd hdvd hcommon
  rw [hgcd] at hdiv
  have hle := Nat.le_of_dvd Nat.zero_lt_one hdiv
  exact (by decide : ¬ (5 : ℕ) ≤ 1) (Nat.le_trans hq hle)
