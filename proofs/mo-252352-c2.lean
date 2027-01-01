import OMAStatements.S_mo_252352_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-252352-c2.lean (declaration OMA.S_mo_252352_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof (the induction sketched in review issue #288328). Induction on n ≥ 0. For n = 0, p is a
-- nonzero constant c and q = √|c|. For n + 1, p has a real root a; by evenness b = |a| ≥ 0 is a
-- root, p = (X - b) s, and s(-b) = 0 (for b ≠ 0 evaluate p at -b; for b = 0 cancel X in the
-- evenness identity and evaluate at 0). So p = (X - b)(X + b) t with t even, of degree 2n, with
-- all roots real. The induction hypothesis gives t = ± q₁(x) q₁(-x); q = (X - b) q₁ works since
-- (X - b)(-X - b) = -(X - b)(X + b) (the sign flips), and the roots of q are b and those of q₁.

namespace W60mo252352

open Polynomial

theorem key (n : ℕ) : ∀ p : ℝ[X], p ≠ 0 → p.natDegree = 2 * n → p.comp (-X) = p →
    p.roots.card = p.natDegree →
      ∃ q : ℝ[X], q.natDegree = n ∧ (∀ x ∈ q.roots, 0 ≤ x) ∧
        (p = q * q.comp (-X) ∨ p = -(q * q.comp (-X))) := by
  induction n with
  | zero =>
    intro p hp0 hd _ _
    have hpc : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (by simpa using hd)
    set c := p.coeff 0 with hc
    refine ⟨C (Real.sqrt |c|), natDegree_C _, by simp, ?_⟩
    have hsq : C (Real.sqrt |c|) * (C (Real.sqrt |c|)).comp (-X) = C |c| := by
      rw [C_comp, ← C_mul, Real.mul_self_sqrt (abs_nonneg c)]
    rw [hsq]
    rcases le_or_gt 0 c with h | h
    · left; rw [abs_of_nonneg h]; exact hpc
    · right; rw [abs_of_neg h, C_neg, neg_neg]; exact hpc
  | succ n ih =>
    intro p hp0 hd hc hr
    have hpos : 0 < p.roots.card := by rw [hr, hd]; omega
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    have hra : p.IsRoot a := (mem_roots hp0).mp ha
    have hev : ∀ x : ℝ, p.eval (-x) = p.eval x := by
      intro x
      conv_rhs => rw [← hc]
      simp [eval_comp]
    set b := |a| with hb
    have hb0 : 0 ≤ b := abs_nonneg a
    have hrb : p.IsRoot b := by
      rcases abs_choice a with h | h
      · rw [hb, h]; exact hra
      · rw [hb, h]; simpa [IsRoot, hev] using hra
    set s := p /ₘ (X - C b) with hs
    have hps : (X - C b) * s = p := (mul_divByMonic_eq_iff_isRoot).mpr hrb
    have hsb : s.IsRoot (-b) := by
      by_cases hbz : b = 0
      · have h1 : (-X) * s.comp (-X) = X * s := by
          have := congrArg (fun r => r.comp (-X)) hps
          simp only [mul_comp, sub_comp, X_comp, C_comp, hc] at this
          rw [hbz, C_0, sub_zero] at this
          rw [this, ← hps, hbz, C_0, sub_zero]
        have h2 : -(s.comp (-X)) = s := by
          have hX : (X : ℝ[X]) ≠ 0 := X_ne_zero
          apply mul_left_cancel₀ hX
          rw [← h1]; ring
        have h3 := congrArg (eval 0) h2
        simp [eval_comp] at h3
        rw [hbz, IsRoot, neg_zero]
        linarith
      · have h1 := congrArg (eval (-b)) hps
        rw [hev, hrb.eq_zero, eval_mul] at h1
        simp only [eval_sub, eval_X, eval_C] at h1
        have h2 : (-b - b) ≠ 0 := by intro h; apply hbz; linarith
        exact (mul_eq_zero.mp h1).resolve_left h2
    set t := s /ₘ (X - C (-b)) with ht
    have hst : (X - C (-b)) * t = s := (mul_divByMonic_eq_iff_isRoot).mpr hsb
    set f : ℝ[X] := (X - C b) * (X - C (-b)) with hf
    have hpf : p = f * t := by rw [hf, mul_assoc, hst, hps]
    have hf0 : f ≠ 0 := mul_ne_zero (X_sub_C_ne_zero b) (X_sub_C_ne_zero (-b))
    have ht0 : t ≠ 0 := by
      intro h; apply hp0; rw [hpf, h, mul_zero]
    have hfc : f.comp (-X) = f := by
      simp only [hf, C_neg, mul_comp, sub_comp, neg_comp, X_comp, C_comp]; ring
    have htc : t.comp (-X) = t := by
      apply mul_left_cancel₀ hf0
      have := congrArg (fun r => r.comp (-X)) hpf
      simp only [mul_comp, hfc] at this
      rw [← this, hc, hpf]
    have hfd : f.natDegree = 2 := by
      rw [hf, natDegree_mul (X_sub_C_ne_zero b) (X_sub_C_ne_zero (-b)), natDegree_X_sub_C,
        natDegree_X_sub_C]
    have htd : t.natDegree = 2 * n := by
      have := hd
      rw [hpf, natDegree_mul hf0 ht0, hfd] at this
      omega
    have htr : t.roots.card = t.natDegree := by
      have h1 := hr
      rw [hpf, roots_mul (mul_ne_zero hf0 ht0), natDegree_mul hf0 ht0, hfd, Multiset.card_add,
        hf, roots_mul (mul_ne_zero (X_sub_C_ne_zero b) (X_sub_C_ne_zero (-b))), roots_X_sub_C,
        roots_X_sub_C] at h1
      simp at h1
      omega
    obtain ⟨q₁, hq₁d, hq₁r, hq₁⟩ := ih t ht0 htd htc htr
    have hq₁0 : q₁ ≠ 0 := by
      rintro rfl; apply ht0
      rcases hq₁ with h | h <;> simpa using h
    refine ⟨(X - C b) * q₁, ?_, ?_, ?_⟩
    · rw [natDegree_mul (X_sub_C_ne_zero b) hq₁0, natDegree_X_sub_C, hq₁d]; ring
    · intro x hx
      rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero b) hq₁0), roots_X_sub_C,
        Multiset.mem_add, Multiset.mem_singleton] at hx
      rcases hx with rfl | hx
      · exact hb0
      · exact hq₁r x hx
    · have hqc : ((X - C b) * q₁).comp (-X) = (-X - C b) * q₁.comp (-X) := by
        simp only [mul_comp, sub_comp, X_comp, C_comp]
      rw [hqc, hpf, hf, C_neg]
      rcases hq₁ with h | h
      · right; rw [h]; ring
      · left; rw [h]; ring

end W60mo252352

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_252352_c2.main := by
  intro n p hn hd hc hr
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hd
    omega
  exact W60mo252352.key n p hp0 hd hc hr
