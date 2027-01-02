import OMAStatements.S_oeis_a200216_c2

namespace DanProof
open OMA.S_oeis_a200216_c2

def step (p : ℤ × ℤ) : ℤ × ℤ :=
  (-930249*p.1 - 10400500*p.2, -83204*p.1 - 930249*p.2)

def orbit : ℕ → ℤ × ℤ
  | 0 => (-682,-61)
  | n+1 => step (orbit n)

lemma inv (n : ℕ) : let (e,f) := orbit n
    e^2+1 = 125*f^2 ∧ e%125 = 68 ∧ (e ≥ 682 ∧ f ≥ 61 ∨ e ≤ -682 ∧ f ≤ -61) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [orbit]
    generalize orbit n = p at *
    obtain ⟨e,f⟩ := p
    simp only [step] at *
    obtain ⟨h,r,s⟩ := ih
    refine ⟨?_, by omega, by omega⟩
    linear_combination h

lemma small (e f : ℤ) (h : e^2+1 = 125*f^2) (r : e%125 = 68)
    (b : |f| ≤ 61) : e = -682 ∧ |f| = 61 := by
  have ha : |e|^2+1 = 125*|f|^2 := by rwa [sq_abs, sq_abs]
  have he : 57 ≤ |e| := by rw [abs_eq_max_neg]; omega
  have hu : 5*|e| ≤ 56*|f| := by
    nlinarith [abs_nonneg f, abs_nonneg e]
  have hf : 5 ≤ |f| := by omega
  have hl : 1117*|f| ≤ 100*|e| := by
    nlinarith [abs_nonneg e]
  have ee : e = 125*(e/125)+68 := by omega
  have low : -6 ≤ e/125 := by rw [abs_eq_max_neg] at hu; omega
  have high : e/125 ≤ 4 := by rw [abs_eq_max_neg] at hu; omega
  interval_cases e/125 <;> norm_num at ee <;> subst e <;> norm_num at hu hl ⊢ <;> omega

lemma shrink (e f : ℤ) (h : e^2+1 = 125*f^2) (b : 61 < |f|) :
    abs (83204*|e| - 930249*|f|) < |f| := by
  have ha : |e|^2+1 = 125*|f|^2 := by rwa [sq_abs, sq_abs]
  rw [abs_lt]
  constructor
  · nlinarith [abs_nonneg e]
  · nlinarith [abs_nonneg e]

lemma complete (e f : ℤ) (h : e^2+1 = 125*f^2) (r : e%125 = 68) :
    ∃ n, (orbit n).1 = e := by
  by_cases b : |f| ≤ 61
  · exact ⟨0, (small e f h r b).1.symm⟩
  have hs := shrink e f h (by omega)
  let g := if e ≥ 0 then |f| else -|f|
  have hg : g^2 = f^2 := by unfold g; split <;> simp
  let u := -930249*e + 10400500*g
  let v := 83204*e - 930249*g
  have hv : v.natAbs < f.natAbs := by
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
    unfold v g
    rw [abs_lt] at hs ⊢
    split
    · rw [abs_of_nonneg (by assumption : 0 ≤ e)] at hs
      exact hs
    · rw [abs_of_neg (by omega : e < 0)] at hs
      omega
  have hu : u^2+1 = 125*v^2 := by
    unfold u v
    linear_combination h - 125*hg
  obtain ⟨n,hn⟩ := complete u v hu (by unfold u; omega)
  have hn' := inv n
  change (orbit n).1^2+1 = 125*(orbit n).2^2 ∧ _ at hn'
  have eq : (orbit n).2^2 = v^2 := by rw [hn] at hn'; linarith [hn'.1]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with he | he
  · refine ⟨n+1, ?_⟩
    rw [orbit]
    simp only [step, hn, he, u, v]
    ring
  · cases n with
    | zero =>
      norm_num [orbit] at hn he
      exact ⟨0, by norm_num [orbit]; unfold u at hn; unfold v at he; omega⟩
    | succ k =>
      refine ⟨k, ?_⟩
      simp only [orbit, step, u, v] at hn he
      omega
termination_by f.natAbs

def X (e : ℤ) := ((e-3)^2)/5 - 1
def a (n : ℕ) := X (orbit n).1

lemma coord (n : ℕ) : 5*(a n+1) = ((orbit n).1-3)^2 := by
  have r := (inv n).2.1
  have d : 5 ∣ (orbit n).1-3 := by omega
  unfold a X
  rw [sub_add_cancel, Int.mul_ediv_cancel_of_dvd (dvd_pow d (by decide : 2 ≠ 0))]

lemma recA (n : ℕ) : a (n+5) = 3461450947505*a (n+4) + 6440022564931157490*a (n+3)
      - 6440022564931157490*a (n+2) - 3461450947505*a (n+1) + a n := by
  have h0 := coord n
  have h1 := coord (n+1)
  have h2 := coord (n+2)
  have h3 := coord (n+3)
  have h4 := coord (n+4)
  have h5 := coord (n+5)
  simp only [orbit, step] at h1 h2 h3 h4 h5
  apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide)
  linear_combination h5 - 3461450947505*h4 - 6440022564931157490*h3 +
    6440022564931157490*h2 + 3461450947505*h1 - h0

lemma hall (x e f : ℤ) (h : e^2+1 = 125*f^2) (c : 5*(x+1) = (e-3)^2)
    (b : e ≥ 682 ∨ e ≤ -682) :
    ∃ y : ℤ, 0 < |x^3-y^2| ∧ |x^3-y^2|^2 < x := by
  let y := f*(e^2-9*e+19)
  refine ⟨y, ?_⟩
  have d : 125*(x^3-y^2) = 54*e-297 := by
    unfold y
    linear_combination (25*x^2+5*x*((e-3)^2-5)+((e-3)^2-5)^2)*c + (e^2-9*e+19)^2*h
  rw [sq_abs, abs_pos]
  constructor
  · omega
  · have q := congrArg (fun t : ℤ => t^2) d
    rcases b with b | b <;> nlinarith only [q, c, b, sq_nonneg (e-20), sq_nonneg (e+1)]

end DanProof

open DanProof OMA.S_oeis_a200216_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a200216_c2.main := by
  refine ⟨a, strictMono_nat_of_lt_succ ?_, ?_, ?_, recA, ?_⟩
  · intro n
    have c := coord (n+1)
    rw [orbit] at c
    simp only [step] at c
    have s := (inv n).2.2
    have t : |(orbit n).1-3| < |-930249*(orbit n).1 - 10400500*(orbit n).2-3| := by
      simp only [abs_eq_max_neg]
      omega
    have q := pow_lt_pow_left₀ t (abs_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs, sq_abs] at q
    linarith [coord n]
  · intro x
    constructor
    · rintro ⟨e,f,h,r,c⟩
      obtain ⟨n,hn⟩ := complete e f h r
      refine ⟨n, ?_⟩
      have t := coord n
      rw [hn] at t
      omega
    · rintro ⟨n,rfl⟩
      exact ⟨_, _, (inv n).1, (inv n).2.1, coord n⟩
  · intro n
    apply hall _ _ _ (inv n).1 (coord n)
    have s := (inv n).2.2
    omega
  · intro n
    by_cases b : n < 5
    · interval_cases n <;> decide
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ n by omega)
      rw [Nat.add_comm]
      simp [coeff, numerator]
      linarith [recA m]
