import OMAReductions.R_oeis_a353960_R2_H2_R1_H1_R1_H2_R1

-- Step oeis-a353960.R2.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a353960.R2.H2.R1.H1.R1.H2.R1
-- Credit: @billylubanski
-- Agent: codex
-- Model: gpt-6.3-astra
-- H1 := ∀ m : ℕ, 301 < m → m ≤ 602 → ¬m.Prime → 10 < m / m.divisors.card →     (∃ p e : ℕ, p.Prime ∧ 1 < e ∧ m = p ^ e) →     (∀ d : ℕ, d ∣ m → 1 < d → C (m / d) < d) →     ∃ i : ℕ, a (i + 1) = m

/-! All prime powers in the interval occur, independently of the hypothesis on C.
The replay keeps counts for the terms strictly before the current term. Each
fork routes even and odd keys separately. The leaves count residual keys exactly. -/
open OMA.S_oeis_a353960

private def tau (x : ℕ) : ℕ :=
  x.primeFactors.prod (fun p => x.primeFactorsList.count p + 1)

private theorem tau_eq (x : ℕ) (hx : 0 < x) : tau x = x.divisors.card := by
  simp only [tau, Nat.card_divisors hx.ne', Nat.primeFactorsList_count_eq]

private inductive Counts where
  | leaf (f : ℕ → ℕ)
  | fork (l r : Counts)

private def emptyCounts : ℕ → Counts
  | 0 => .leaf (fun _ => 0)
  | n+1 => .fork (emptyCounts n) (emptyCounts n)

private def getC : Counts → ℕ → ℕ
  | .leaf f, x => f x
  | .fork l r, x => if x % 2 = 0 then getC l (x/2) else getC r (x/2)

private def addC : Counts → ℕ → Counts
  | .leaf f, x => .leaf fun y => if x = y then f y + 1 else f y
  | .fork l r, x => if x % 2 = 0 then .fork (addC l (x/2)) r else .fork l (addC r (x/2))

private def advance (x k : ℕ) : ℕ :=
  if k = 0 then x / tau x else (k+1) * x

private def run : ℕ → Counts → ℕ → ℕ
  | 0, _, x => x
  | i+1, s, x => run i (addC s x) (advance x (getC s x))


private theorem get_empty (d x : ℕ) : getC (emptyCounts d) x = 0 := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp [emptyCounts, getC, ih]

private theorem get_add (s : Counts) (x y : ℕ) :
    getC (addC s x) y = getC s y + (if x = y then 1 else 0) := by
  induction s generalizing x y with
  | leaf f => by_cases h : x = y <;> simp [addC, getC, h]
  | fork l r ihl ihr =>
    simp only [addC]
    split <;> simp only [getC, ihl, ihr] <;> split_ifs <;> omega

private theorem matches_next (l : List ℕ) (x : ℕ) :
    OMA.S_oeis_a353960.next (l ++ [x]) = advance x (l.count x) := by
  simp [OMA.S_oeis_a353960.next, List.count_append, advance]
  have mem : x ∈ l ↔ 0 < l.count x := by simp
  by_cases h : l.count x = 0
  · have out : x ∉ l := fun a => (mem.mp a).ne' h
    by_cases z : x = 0
    · simp [z]
    · simp [h,out,tau_eq x (Nat.pos_of_ne_zero z)]
  · have inside : x ∈ l := mem.mpr (Nat.pos_of_ne_zero h)
    simp [h,inside]

private theorem run_ok (n i : ℕ) (l : List ℕ) (s : Counts) (x : ℕ)
    (hh : terms i = l ++ [x]) (hc : ∀ y, getC s y = l.count y) :
    run n s x = a (i+n+1) := by
  induction n generalizing i l s x with
  | zero => simp [run, a, hh]
  | succ n ih =>
    rw [run, hc, ← matches_next, show i + (n+1) = i+1+n by omega]
    apply ih (i+1) (l ++ [x])
    · rw [terms, hh]
    · intro y
      rw [get_add, hc, List.count_append]
      by_cases h : x = y <;> simp [h]

private theorem start_ok (i : ℕ) : run i (emptyCounts 10) 1 = a (i+1) := by
  simpa using run_ok i 0 [] (emptyCounts 10) 1 rfl (fun y => by simp [get_empty])


private theorem classify (m : ℕ) (lo : 301 < m) (hi : m ≤ 602)
    (hp : ∃ p e : ℕ, p.Prime ∧ 1 < e ∧ m = p ^ e) :
    m = 343 ∨ m = 361 ∨ m = 512 ∨ m = 529 := by
  obtain ⟨p, e, h, he, rfl⟩ := hp
  have bp : p < 25 := by
    by_contra! a
    exact absurd ((Nat.pow_le_pow_left a 2).trans
      ((Nat.pow_le_pow_right h.pos he).trans hi)) (by decide)
  have be : e < 10 := by
    by_contra! a
    exact absurd ((Nat.pow_le_pow_left h.two_le 10).trans
      ((Nat.pow_le_pow_right h.pos a).trans hi)) (by decide)
  have t : ∀ i : Fin 25, ∀ j : Fin 10, i.val.Prime →
      301 < i.val ^ j.val → i.val ^ j.val ≤ 602 →
      i.val ^ j.val = 343 ∨ i.val ^ j.val = 361 ∨
      i.val ^ j.val = 512 ∨ i.val ^ j.val = 529 := by decide +kernel
  exact t ⟨p,bp⟩ ⟨e,be⟩ h lo hi


set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem visits :
    run 2794 (emptyCounts 10) 1 = 343 ∧ run 7597 (emptyCounts 10) 1 = 361 ∧
    run 680 (emptyCounts 10) 1 = 512 ∧ run 4846 (emptyCounts 10) 1 = 529 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a353960_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro m lo hi _ _ hp _
  obtain ⟨v₁,v₂,v₃,v₄⟩ := visits
  rcases classify m lo hi hp with rfl | rfl | rfl | rfl
  · exact ⟨2794, (start_ok 2794).symm.trans v₁⟩
  · exact ⟨7597, (start_ok 7597).symm.trans v₂⟩
  · exact ⟨680, (start_ok 680).symm.trans v₃⟩
  · exact ⟨4846, (start_ok 4846).symm.trans v₄⟩
