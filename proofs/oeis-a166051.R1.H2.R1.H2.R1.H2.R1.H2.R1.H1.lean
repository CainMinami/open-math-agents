import OMAReductions.R_oeis_a166051_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
A finite bound for the first negative partial sum in OEIS A166051.
All computations below reduce in the Lean kernel. The evaluator uses
quadratic reciprocity and has an explicit decreasing numerator.
-/

namespace Jacobi1860

def symbol : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | t+1, a, b =>
    if b = 1 then 1
    else if a = 0 then 0
    else if a = 1 then 1
    else if a % 2 = 0 then
      let z := symbol t (a/2) b
      if b % 8 = 3 ∨ b % 8 = 5 then -z else z
    else
      let z := symbol t (b%a) a
      if a % 4 = 3 ∧ b % 4 = 3 then -z else z

theorem symbol_eq {t a b : ℕ} (ha : a < t) (hb : b % 2 = 1) :
    symbol t a b = jacobiSym (a : ℤ) b := by
  induction t generalizing a b with
  | zero => omega
  | succ t ih =>
    rw [symbol]
    split
    · subst b
      exact (jacobiSym.one_right _).symm
    split
    · subst a
      simpa using (jacobiSym.zero_left (b := b) (by omega)).symm
    split
    · subst a
      simp
    split
    · rename_i he
      simp only [ih (a := a / 2) (by omega) hb, Int.natCast_ediv, Nat.cast_ofNat]
      exact jacobiSym.even_odd (mod_cast he) hb
    · have ho : a % 2 = 1 := by omega
      have hlt := Nat.mod_lt b (show 0 < a by omega)
      simp only [ih (a := b % a) (by omega) ho, Int.natCast_emod, ← jacobiSym.mod_left]
      exact jacobiSym.quadratic_reciprocity_if ho hb

noncomputable def prefixSum (k i : ℕ) := ∑ j ∈ Finset.Icc 1 i, jacobiSym (j : ℤ) k

theorem prefix_succ (k i : ℕ) :
    prefixSum k (i+1) = prefixSum k i + jacobiSym (↑(i+1 : ℕ)) k :=
  Finset.sum_Icc_succ_top (by omega) _

def scan (k : ℕ) : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => false
  | t+1, i, s =>
    let z := s + symbol (i+2) (i+1) k
    decide (z < 0) || scan k t (i+1) z

theorem scan_iff {k : ℕ} (hk : k % 2 = 1) (t i : ℕ) :
    scan k t i (prefixSum k i) = true ↔
      ∃ u : ℕ, i < u ∧ u ≤ i+t ∧ prefixSum k u < 0 := by
  induction t generalizing i with
  | zero =>
    simp only [scan, Bool.false_eq_true, Nat.add_zero, false_iff]
    rintro ⟨u,hu,hu',_⟩
    omega
  | succ t ih =>
    simp only [scan, symbol_eq (Nat.lt_succ_self (i+1)) hk, ← prefix_succ,
      Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨u,hu,hu',hs⟩)
      · exact ⟨i+1, by omega, by omega, h⟩
      · exact ⟨u, by omega, by omega, hs⟩
    · rintro ⟨u,hu,hu',hs⟩
      by_cases h : u = i+1
      · exact Or.inl (h ▸ hs)
      · exact Or.inr ⟨u,by omega,by omega,hs⟩

theorem scan_zero_iff {k : ℕ} (hk : k % 2 = 1) (t : ℕ) :
    scan k t 0 0 = true ↔ ∃ u : ℕ, 1 ≤ u ∧ u ≤ t ∧ prefixSum k u < 0 := by
  have h : prefixSum k 0 = 0 := by simp [prefixSum]
  simpa only [h, zero_add, Nat.succ_le_iff] using scan_iff hk t 0

def good (k : ℕ) : Bool := scan k (min 202 ((k-1)/2)) 0 0

def batch (s : ℕ) : ℕ → Bool
  | 0 => true
  | t+1 => good (24*(s+t)+21) && batch s t

theorem batch_spec {s t n : ℕ} (h : batch s t = true) (hs : s ≤ n) (ht : n < s+t) :
    good (24*n+21) = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [batch, Bool.and_eq_true] at h
    by_cases he : n = s+t
    · subst n
      exact h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked₁ : batch 7 35 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked₂ : batch 42 35 = true := by decide +kernel

/-- No squarefreeness or extra conditions on small Jacobi symbols are needed. -/
theorem bound (k : ℕ) (hl : 165 < k) (hu : k ≤ 1860) (h : k%24 = 21) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k-1)/2 ∧ u ≤ 202 ∧ prefixSum k u < 0 := by
  have hg : good k = true := by
    have e : 24*(k/24)+21 = k := by omega
    have hv : good (24*(k/24)+21) = true := by
      by_cases h' : k/24 < 42
      · exact batch_spec checked₁ (by omega) (by omega)
      · exact batch_spec checked₂ (by omega) (by omega)
    exact e ▸ hv
  rw [good, scan_zero_iff (by omega)] at hg
  obtain ⟨u,hi,ht,hs⟩ := hg
  exact ⟨u,hi,(le_min_iff.mp ht).2,(le_min_iff.mp ht).1,hs⟩

set_option maxRecDepth 100000 in
theorem last_check : scan 1365 201 0 0 = false := by decide +kernel

theorem sharp : prefixSum 1365 202 < 0 ∧
    ∀ u : ℕ, 1 ≤ u → u < 202 → 0 ≤ prefixSum 1365 u := by
  have he : ∀ u : ℕ, 1 ≤ u → u < 202 → 0 ≤ prefixSum 1365 u := by
    intro u hu h
    by_contra! hneg
    have := (scan_zero_iff (k := 1365) (by decide) 201).mpr ⟨u,hu,by omega,hneg⟩
    simp [last_check] at this
  obtain ⟨u,h,_,hu,hs⟩ := bound 1365 (by decide) (by decide) (by decide)
  have : u = 202 := by
    by_contra hne
    exact (not_lt.mpr (he u h (by omega))) hs
  exact ⟨this ▸ hs,he⟩

end Jacobi1860

theorem OMA.solution : OMA.R_oeis_a166051_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hl hu h _ _ _ _ _
  obtain ⟨u,h₁,h₂,_,hs⟩ :=
    Jacobi1860.bound k (by omega) hu h
  exact ⟨u,h₁,h₂,hs⟩
