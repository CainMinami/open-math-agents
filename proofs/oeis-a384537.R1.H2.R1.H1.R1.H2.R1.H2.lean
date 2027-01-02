import OMAReductions.R_oeis_a384537_R1_H2_R1_H1_R1_H2_R1
import Mathlib



private lemma sieve3 {a b q : ℕ} (ha : Even a) (hq : q.Prime) (hq3 : 3 < q)
    (h : 2^a * q^2 = 2*b^4 + a*b^3 + q*b + 2) : 3 ∣ a+q := by
  have hu : (q : ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := hq.eq_one_or_self_of_dvd 3 hd
    omega
  have ht : (2 : ZMod 3)^a = 1 := by
    obtain ⟨k, rfl⟩ := ha
    rw [← two_mul, pow_mul, show (2 : ZMod 3)^2 = 1 by decide, one_pow]
  have he := congrArg (fun x : ℕ => (x : ZMod 3)) h
  push_cast at he
  rw [ht, one_mul] at he
  have test : ∀ x y z : ZMod 3, z ≠ 0 → z^2 = 2*y^4+x*y^3+z*y+2 → x+z=0 := by decide
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
  exact test _ _ _ hu he

theorem OMA.solution : OMA.R_oeis_a384537_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro a q b c ha hp hq hb hc
  refine ⟨sieve3 ha hp (by omega) hb, ?_⟩
  have hu : (q : ZMod 5) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := hp.eq_one_or_self_of_dvd 5 hd
    omega
  have ea : (a : ZMod 5) = ((a%20 : ℕ) : ZMod 5) := by
    calc
      _ = ((a%20 + 20*(a/20) : ℕ) : ZMod 5) := congrArg _ (Nat.mod_add_div a 20).symm
      _ = _ := by push_cast; rw [show (20 : ZMod 5) = 0 by decide, zero_mul, add_zero]
  have et : (2 : ZMod 5)^a = 2^(a%20) := by
    calc
      _ = (2 : ZMod 5)^(a%20+20*(a/20)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, show (2 : ZMod 5)^20 = 1 by decide, one_pow, mul_one]
  have b5 := congrArg (fun x : ℕ => (x : ZMod 5)) hb
  have c5 := congrArg (fun x : ℕ => (x : ZMod 5)) hc
  push_cast at b5 c5
  rw [et, ea] at b5 c5
  have test : ∀ r ∈ ([2,4] : List ℕ), ∀ x y z : ZMod 5, z ≠ 0 →
      2^r*z^2 = 2*x^4+(r:ZMod 5)*x^3+z*x+2 →
      2^r*z^2 = 2*y^3+(r:ZMod 5)*y^2+z*y+2 → False := by decide +kernel
  have h := fun hr => test (a%20) hr _ _ _ hu b5 c5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  exact ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
