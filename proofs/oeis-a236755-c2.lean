import OMAStatements.S_oeis_a236755_c2
open OMA.S_oeis_a236755_c2
namespace Spiral

lemma step (a : ℕ) (l : List ℕ) (x : ℝ) :
    walk (a :: l) x = walk l (2*a - x) := by
  simp [walk, arc, show (a : ℝ) + (a - x) = 2*a - x by ring]

lemma drift (l : List ℕ) (h : l.length % 2 = 0) :
    ∃ d : ℤ, d % 2 = (l.sum : ℤ) % 2 ∧ ∀ x : ℝ, walk l x = x + 2*d := by
  match l with
  | [] => exact ⟨0, by simp, by simp [walk]⟩
  | [a] => simp at h
  | a :: b :: t =>
    simp only [List.length_cons] at h
    obtain ⟨d, hd, w⟩ := drift t (by omega)
    refine ⟨d + b - a, ?_, ?_⟩
    · simp only [List.sum_cons, Nat.cast_add]
      omega
    · intro x
      rw [step, step, w]
      push_cast
      ring

lemma affine (l : List ℕ) (x y : ℝ) :
    walk l x - walk l y = x-y ∨ walk l x - walk l y = y-x := by
  induction l generalizing x y with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    rw [step, step]
    rcases ih (2*a-x) (2*a-y) with h|h
    · right; linarith
    · left; linarith

lemma laps {l : List ℕ} {d : ℝ} (w : ∀ x, walk l x = x+d) (k : ℕ) :
    lap l k = (l.headD 0 : ℝ) - 1 + k*d := by
  unfold lap
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', w, ih]
    push_cast
    ring

lemma grows {l : List ℕ} {d : ℝ} (w : ∀ x, walk l x = x+d) (hd : d ≠ 0) :
    Expanded l := by
  intro i B
  let p := l.take i.val
  obtain ⟨K,hK⟩ := exists_nat_gt ((B + |walk p 0 - l[i]| + |(l.headD 0 : ℝ)-1|) / |d|)
  refine ⟨K, fun k hk => ?_⟩
  have big := (div_lt_iff₀ (abs_pos.mpr hd)).mp
    (lt_of_lt_of_le hK (show (K : ℝ) ≤ k by exact_mod_cast hk))
  rw [← Nat.abs_cast (R := ℝ) k, ← abs_mul] at big
  simp only [curve, arc, Real.sin_pi_div_two, mul_one, laps w]
  change B < |walk p _ - l[i]|
  rcases affine p ((l.headD 0 : ℝ)-1+k*d) 0 with h|h <;>
    cases le_total 0 ((k : ℝ)*d) with
    | inl hp =>
      rw [abs_of_nonneg hp] at big
      linarith [le_abs_self (walk p 0 - l[i]), neg_le_abs (walk p 0 - l[i]),
        le_abs_self ((l.headD 0 : ℝ)-1), neg_le_abs ((l.headD 0 : ℝ)-1),
        le_abs_self (walk p ((l.headD 0 : ℝ)-1+k*d) - l[i]),
        neg_le_abs (walk p ((l.headD 0 : ℝ)-1+k*d) - l[i])]
    | inr hp =>
      rw [abs_of_nonpos hp] at big
      linarith [le_abs_self (walk p 0 - l[i]), neg_le_abs (walk p 0 - l[i]),
        le_abs_self ((l.headD 0 : ℝ)-1), neg_le_abs ((l.headD 0 : ℝ)-1),
        le_abs_self (walk p ((l.headD 0 : ℝ)-1+k*d) - l[i]),
        neg_le_abs (walk p ((l.headD 0 : ℝ)-1+k*d) - l[i])]

lemma closed {l : List ℕ} (hl : 0 < l.length) (w : ∀ x, walk l x = x) :
    Loop l ∧ ¬ Expanded l := by
  have same (k : ℕ) : lap l k = lap l 0 := by
    simp [laps (d := 0) (l := l) (by simp [w])]
  constructor
  · intro k i t _
    unfold curve
    rw [same (k+1), same k]
  · intro e
    let i : Fin l.length := ⟨0,hl⟩
    obtain ⟨K,h⟩ := e i |(curve l 0 i (Real.pi/2)).2|
    specialize h K le_rfl
    unfold curve at h
    rw [same K] at h
    exact lt_irrefl _ h

lemma parity (m : ℕ) : (List.range (4*m+2)).sum % 2 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 4*(m+1)+2 = 4*m+2+1+1+1+1 by omega]
    rw [List.range_succ, List.range_succ, List.range_succ, List.range_succ]
    simp only [List.sum_append, List.sum_singleton]
    omega

lemma blocks (m : ℕ) :
    (∃ l, List.Perm l (List.range (4*m)) ∧ ∀ x, walk l x = x) ∧
    (∀ x, walk (List.range (4*m)) x = x + 4*(m : ℝ)) := by
  induction m with
  | zero => exact ⟨⟨[], by simp, fun _ => rfl⟩, by simp [walk]⟩
  | succ m ih =>
    obtain ⟨⟨l,pl,wl⟩,wr⟩ := ih
    let n := 4*m
    have app (s t : List ℕ) (x : ℝ) : walk (s ++ t) x = walk t (walk s x) := by
      simp [walk]
    rw [show 4*(m+1) = n+1+1+1+1 by omega, List.range_succ, List.range_succ,
      List.range_succ, List.range_succ]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    constructor
    · refine ⟨l ++ [n,n+1,n+3,n+2], pl.append ?_, ?_⟩
      · exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ []))
      · intro x
        rw [app, wl, step, step, step, step]
        simp [walk]
        ring
    · intro x
      rw [app, show walk (List.range n) x = _ from wr x, step, step, step, step]
      simp [walk]
      ring

end Spiral
open Spiral

theorem OMA.solution : type_of% @OMA.S_oeis_a236755_c2.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have allE (l : List ℕ) (p : l.Perm (List.range n)) : Expanded l := by
      have len := p.length_eq
      rw [List.length_range] at len
      obtain ⟨d,h,w⟩ := drift l (by omega)
      rw [p.sum_eq] at h
      have odd := parity (n/4)
      rw [show 4*(n/4)+2 = n by omega] at odd
      have dn : d ≠ 0 := by omega
      exact grows w (mul_ne_zero (by norm_num) (by exact_mod_cast dn))
    refine ⟨allE, ?_⟩
    unfold expandedCount
    rw [List.filter_eq_self.mpr, List.length_permutations, List.length_range]
    intro l h
    exact decide_eq_true (allE l (List.mem_permutations.mp h))
  · intro n hn h
    obtain ⟨m,rfl⟩ : ∃ m, n = 4*m := ⟨n/4, by omega⟩
    obtain ⟨⟨l,p,w⟩,wr⟩ := blocks m
    have hm : 0 < m := by omega
    exact ⟨⟨l,p,closed (by rwa [p.length_eq,List.length_range]) w⟩,
      ⟨_,List.Perm.refl _,grows wr (by positivity)⟩⟩
  · intro n hn hu he l p
    have len := p.length_eq
    rw [List.length_range] at len
    obtain ⟨d,_,w⟩ := drift l (by omega)
    unfold programTest
    rw [laps w, len]
    push_cast
    by_cases hd : d = 0
    · subst d
      have ne := (closed (l := l) (by omega) (by simpa using w)).2
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [show (l.headD 0 : ℝ) - 1 + 100 * (2 * ((0 : ℤ) : ℝ)) - l.headD 0 = -1 by push_cast; ring]
      simp [ne]
      <;> linarith
    · have e := grows w (mul_ne_zero (by norm_num) (by exact_mod_cast hd))
      have hu' : (n : ℝ) ≤ 9 := by exact_mod_cast hu
      refine ⟨fun _ => e, fun _ => ?_⟩
      rcases show d ≤ -1 ∨ 1 ≤ d by omega with h|h
      · have hh : (d : ℝ) ≤ -1 := by exact_mod_cast h
        exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
      · have hh : (1 : ℝ) ≤ d := by exact_mod_cast h
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
