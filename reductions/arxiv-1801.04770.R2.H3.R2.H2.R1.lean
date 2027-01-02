import OMAReductions.R_arxiv_1801_04770_R2_H3_R2

/-!
Source: https://arxiv.org/abs/1801.04770, Conjecture 32.
Credit: @djinyus. The power tests are from @MonMothma1ABY in
https://github.com/lefttosolve2/open-math-agents/pull/386407

Use the fundamental unit (u,v) for d = AB itself. The norm is -8F.
As long as ux > dvy, applying the inverse unit preserves positivity
and reduces x. At the stopping point dy² ≤ 8Fu², giving finitely many
seeds for fixed p,A,B,F. Conversely the original point occurs on one
of the forward orbits. For example d = 2, F = 1 gives seed (8,6)
and the first forward point (48,34) using the unit (3,2).

H1 tests only the bounded seeds. H2 tests the positive recurrence
indices. Each pair fixes both root candidates, so the latter test
has just the index unbounded for fixed parameters. Both power
exclusions remain open.
-/

namespace OMA.R_arxiv_1801_04770_R2_H3_R2_H2_R1

theorem descend {d c : ℤ} (hd : 0 < d) (hc : 0 < c)
    (a : Pell.Solution₁ d) (ha : Pell.IsFundamental a)
    (x y : ℤ) (hx : 0 < x) (hy : 0 < y) (eq : x^2 + c = d*y^2) :
    ∃ b t : ℤ, 0 < b ∧ 0 < t ∧ b^2 + c = d*t^2 ∧
      d*t^2 ≤ c*a.x^2 ∧ ∃ n : ℕ,
      (fun z : ℤ × ℤ => (a.x*z.1 + d*a.y*z.2, a.y*z.1 + a.x*z.2))^[n] (b,t) =
        (x,y) := by
  have hu := ha.1
  have hv := ha.2.1
  have he := a.prop
  generalize hn : x.toNat = k
  induction k using Nat.strong_induction_on generalizing x y with
  | h k ih =>
    by_cases small : a.x*x ≤ d*a.y*y
    · refine ⟨x, y, hx, hy, eq, ?_, 0, rfl⟩
      have hh := pow_le_pow_left₀ (by positivity) small 2
      linear_combination hh - a.x^2 * eq - d*y^2 * he
    let x' := a.x*x - d*a.y*y
    let y' := a.x*y - a.y*x
    have px : 0 < x' := sub_pos.mpr (lt_of_not_ge small)
    have py : 0 < y' := by
      apply sub_pos.mpr
      by_contra! h
      have hh := pow_le_pow_left₀ (by positivity) h 2
      have hpos : 0 < y^2 + a.y^2*c := by positivity
      have hneg : y^2 + a.y^2*c ≤ 0 := by
        linear_combination hh + a.y^2 * eq - y^2 * he
      exact hpos.not_ge hneg
    have ex : a.x*x' + d*a.y*y' = x := by
      unfold x' y'
      linear_combination x * he
    have ey : a.y*x' + a.x*y' = y := by
      unfold x' y'
      linear_combination y * he
    have lt : x' < x := by
      have up : x' < a.x*x' := by nlinarith
      have pos : 0 < d*a.y*y' := by positivity
      omega
    have en : x'^2 + c = d*y'^2 := by
      unfold x' y'
      linear_combination eq + (x^2-d*y^2) * he
    obtain ⟨b,t,pb,pt,eb,bd,n,h⟩ := ih x'.toNat (by omega) x' y' px py en rfl
    refine ⟨b,t,pb,pt,eb,bd,n+1,?_⟩
    rw [Function.iterate_succ_apply', h]
    exact Prod.ext ex ey

def H1 : Prop :=
  ∀ p A B : ℕ, Nat.Prime p → 7 ≤ p → 0 < A → A < B →
    let K := (B^p-A^p)/4
    let M := A^p+2*K
    let U := (A*B)^((p-1)/2)
    let d : ℤ := ↑(A*B)
    A^p+4*K=B^p → Even K →
    ∀ F ∈ (K^2).divisors, ∀ a : Pell.Solution₁ d, Pell.IsFundamental a →
    ∀ b t : ℤ, 0 < b → 0 < t → b^2 + 8*(F : ℤ) = d*t^2 →
    d*t^2 ≤ 8*(F : ℤ)*a.x^2 →
    let z := (b,t)
    let X := z.1.toNat
    let s := Nat.nthRoot p (z.2.toNat/U)
    let S := s^p
    let R := (M*S-X)/(2*F)
    let r := Nat.nthRoot p R
    z.2.toNat = U*S → 0 < s →
    A^p*S < X → X+2*F*R = M*S → Nat.gcd X S ∣ 4 → 4 < X*R → S ∣ X*R-4 →
    0 < r → Nat.Coprime r s → 2 < r*s*A →
    ((Odd (r*s) ∧ Nat.Coprime A B) ∨ Nat.gcd A B=2) →
    r^p ≠ R

def H2 : Prop :=
  ∀ p A B : ℕ, Nat.Prime p → 7 ≤ p → 0 < A → A < B →
    let K := (B^p-A^p)/4
    let M := A^p+2*K
    let U := (A*B)^((p-1)/2)
    let d : ℤ := ↑(A*B)
    A^p+4*K=B^p → Even K →
    ∀ F ∈ (K^2).divisors, ∀ a : Pell.Solution₁ d, Pell.IsFundamental a →
    ∀ b t : ℤ, 0 < b → 0 < t → b^2 + 8*(F : ℤ) = d*t^2 →
    d*t^2 ≤ 8*(F : ℤ)*a.x^2 →
    ∀ n : ℕ, 0 < n →
    let z := (fun w : ℤ × ℤ =>
      (a.x*w.1 + d*a.y*w.2, a.y*w.1 + a.x*w.2))^[n] (b,t)
    let X := z.1.toNat
    let s := Nat.nthRoot p (z.2.toNat/U)
    let S := s^p
    let R := (M*S-X)/(2*F)
    let r := Nat.nthRoot p R
    z.2.toNat = U*S → 0 < s →
    A^p*S < X → X+2*F*R = M*S → Nat.gcd X S ∣ 4 → 4 < X*R → S ∣ X*R-4 →
    0 < r → Nat.Coprime r s → 2 < r*s*A →
    ((Odd (r*s) ∧ Nat.Coprime A B) ∨ Nat.gcd A B=2) →
    r^p ≠ R

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2_H3_R2.H2 := by
  intro h₁ h₂ p A B pr hp hA hab ns K M hk ev F hf s X hs hx S hnorm R r
    low lin gcd four dv hr cop big parity
  have hd : 0 < A*B := Nat.mul_pos hA (by omega)
  have pd : 0 < (↑(A*B) : ℤ) := by exact_mod_cast hd
  have nd : ¬IsSquare (↑(A*B) : ℤ) := by
    rw [Int.isSquare_natCast_iff]
    rintro ⟨w, hw⟩
    exact ns ⟨w, by simpa [sq] using hw⟩
  obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare pd nd
  let U := (A*B)^((p-1)/2)
  have hu : 0 < U := pow_pos hd _
  have py : 0 < U*S := Nat.mul_pos hu (pow_pos hs _)
  have pf := Nat.pos_of_mem_divisors hf
  have en : (X : ℤ)^2 + 8*(F : ℤ) = (↑(A*B) : ℤ)*(↑(U*S) : ℤ)^2 := by
    exact_mod_cast hnorm
  obtain ⟨b,t,pb,pt,eb,bd,n,hn⟩ :=
    descend pd (by positivity) a ha X (↑(U*S)) (by omega) (by omega) en
  have rt : Nat.nthRoot p (U*S/U) = s := by
    rw [Nat.mul_div_cancel_left _ hu]
    exact Nat.nthRoot_pow pr.ne_zero s
  cases n with
  | zero =>
    change (b,t) = ((X : ℤ), (↑(U*S) : ℤ)) at hn
    have test := h₁ p A B pr hp hA hab hk ev F hf a ha b t pb pt eb bd
    rw [hn] at test
    simp only [Int.toNat_natCast, show (A*B)^((p-1)/2) = U from rfl, rt] at test
    exact test rfl hs low lin gcd four dv hr cop big parity
  | succ n =>
    have test := h₂ p A B pr hp hA hab hk ev F hf a ha b t pb pt eb bd (n+1)
      (Nat.succ_pos n)
    rw [hn] at test
    simp only [Int.toNat_natCast, show (A*B)^((p-1)/2) = U from rfl, rt] at test
    exact test rfl hs low lin gcd four dv hr cop big parity

end OMA.R_arxiv_1801_04770_R2_H3_R2_H2_R1
