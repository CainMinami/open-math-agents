import OMAReductions.R_AmicableNumbers_relatively_prime_amicable_R1_H2_R1
import Mathlib

/-! One odd index for both parity cases of coprime amicability.
For m ≡ 1 mod 4 put d = σ(m) - m. The parity of d chooses a single
candidate partner: d if odd, m+3d if even. In the second branch both
m and m+3d must be squares. The key restriction is that 4 cannot
divide either member of a coprime amicable pair. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/53018864d0ed10054f77331e3279e1a90d72e46e/reductions/AmicableNumbers.relatively_prime_amicable.R1.H2.R1.lean
-- Credit: @kumagi

namespace OMA.R_AmicableNumbers_relatively_prime_amicable_R1_H2_R1_H2_R1
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Exact pointwise test for lifts of the odd core m. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 4 = 1 →
    let d := σ 1 m - m
    ((∃ b, IsAmicable m b ∧ m.Coprime b ∧ Odd b) ∨
      (∃ b, IsAmicable (2*m) b ∧ (2*m).Coprime b)) ↔
    m.Coprime d ∧
      (if Odd d then d ≠ m ∧ σ 1 d = m+d
       else ¬3 ∣ m ∧ IsSquare m ∧ IsSquare (m+3*d) ∧ σ 1 (m+3*d) = 3*(m+d))

/-- One free odd index and no free choice of parity or partner. -/
def H2 : Prop :=
  ∃ m : ℕ, m % 4 = 1 ∧
    let d := σ 1 m - m
    m.Coprime d ∧
      (if Odd d then d ≠ m ∧ σ 1 d = m+d
       else ¬3 ∣ m ∧ IsSquare m ∧ IsSquare (m+3*d) ∧ σ 1 (m+3*d) = 3*(m+d))

-- Related parity result: Pavel Pleskov, proofs/DescartesNumber.descartes_number_unique.R1.H1.lean,
-- odd_sigma_square. Here we work directly with the prime factorization product.
/-- Every prime-power term of the divisor sum is odd, hence every
prime in this odd number has even exponent. -/
lemma square {m : ℕ} (hm : Odd m) (hs : Odd (σ 1 m)) : IsSquare m := by
  have h0 : m ≠ 0 := by have := Nat.odd_iff.mp hm; omega
  rw [isMultiplicative_sigma.multiplicative_factorization _ h0] at hs
  rw [Nat.prod_primeFactors_pow_factorization h0]
  apply Finset.isSquare_prod
  intro p hp
  have ho : Odd p := Nat.coprime_two_left.mp
    ((Nat.coprime_two_left.mpr hm).of_dvd_right (Nat.dvd_of_mem_primeFactors hp))
  have hd : σ 1 (p ^ m.factorization p) ∣
      ∏ q ∈ m.primeFactors, σ 1 (q ^ m.factorization q) :=
    dvd_prod_of_mem (fun q => σ 1 (q ^ m.factorization q)) hp
  have ht := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr hs).of_dvd_right hd)
  rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp),
    Finset.odd_sum_iff_odd_card_odd] at ht
  simp [fun i => ho.pow (n := i), Nat.odd_iff] at ht
  exact ⟨p ^ (m.factorization p / 2), by rw [← pow_add]; congr 1; omega⟩

lemma geometric (e : ℕ) : σ 1 (2^e) + 1 = 2^(e+1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [sum_range_succ, pow_succ 2 (e+1)]
    omega
/-- A divisor congruent to 7 mod 8 cannot divide x² + 2b if b is
a square and coprime to the divisor. -/
lemma obstruction {M x b : ℕ} (hm : M % 8 = 7) (hb : IsSquare b)
    (hc : b.Coprime M) (hd : M ∣ x*x + 2*b) : False := by
  have ho : Odd M := Nat.odd_iff.mpr (by omega)
  have hn : jacobiSym (-2) M = -1 := by
    rw [jacobiSym.mod_right (-2) ho]
    change jacobiSym (-2) (M % 8) = -1
    rw [hm]
    norm_num
  have hj : jacobiSym (b : ℤ) M = 1 := by
    obtain ⟨y,rfl⟩ := hb
    have hy := hc.of_dvd_left (dvd_mul_right y y)
    rw [Nat.cast_mul, ← sq]
    apply jacobiSym.sq_one'
    rw [Int.gcd_natCast_natCast]
    exact hy
  have hmod : (-2 : ℤ)*b ≡ (x : ℤ)^2 [ZMOD (M : ℤ)] := by
    rw [Int.modEq_iff_dvd, show (x : ℤ)^2 - -2*b = ((↑(x*x + 2*b)) : ℤ) by push_cast; ring]
    exact Int.ofNat_dvd.mpr hd
  have h : jacobiSym ((-2 : ℤ)*b) M = jacobiSym ((x : ℤ)^2) M :=
    jacobiSym.mod_left' hmod
  rw [jacobiSym.mul_left, hn, hj, jacobiSym.pow_left] at h
  nlinarith [sq_nonneg (jacobiSym (x : ℤ) M)]
/-- In a coprime mixed pair, the even member is twice an odd square.
For a = 2^e x², M = σ(2^e) divides a+b. Then M divides x²+2b.
For e ≥ 2 this contradicts the Jacobi symbol at M. -/
theorem mixed {a b : ℕ} (h : IsAmicable a b) (hc : a.Coprime b) (ha : 2 ∣ a) :
    ∃ m : ℕ, a = 2*m ∧ Odd m ∧ IsSquare m ∧ IsSquare b := by
  have hb : Odd b := Nat.coprime_two_left.mp (hc.of_dvd_left ha)
  have hs : Odd (a+b) := Nat.odd_iff.mpr (by
    have := Nat.odd_iff.mp hb
    omega)
  have hsb : IsSquare b := square hb (by rwa [h.right])
  have h0 : a ≠ 0 := by
    intro e
    have l := h.left
    rw [e] at l
    simp at l
    exact h.ne (e.trans l)
  obtain ⟨e,m,hm,em⟩ := Nat.exists_eq_two_pow_mul_odd h0
  let M := σ 1 (2^e)
  have prod : M * σ 1 m = a+b := by
    rw [← h.left, em, isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_two_left.mpr hm).pow_left e)]
  have hsm : IsSquare m := square hm (Nat.odd_mul.mp (prod.symm ▸ hs : Odd (M * σ 1 m))).2
  have he : e ≠ 0 := by
    intro hz
    rw [hz, pow_zero, one_mul] at em
    exact Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr (em ▸ ha))
  suffices e = 1 by
    exact ⟨m,by simpa [this] using em,hm,hsm,hsb⟩
  by_contra ne
  have hge : 2 ≤ e := by omega
  have hg : M + 1 = 2^(e+1) := geometric e
  have h8 : 8 ∣ 2^(e+1) := pow_dvd_pow 2 (by omega : 3 ≤ e+1)
  have hmod : M % 8 = 7 := by omega
  have hd : M ∣ a+b := ⟨_,prod.symm⟩
  have hco : b.Coprime M := (Nat.coprime_add_self_right.mpr hc.symm).of_dvd_right hd
  obtain ⟨x,hx⟩ := hsm
  apply obstruction (x := x) hmod hsb hco
  have eq : M*m + (x*x + 2*b) = 2*(a+b) := by
    rw [← hx, em, show M*m + (m + 2*b) = (M+1)*m + 2*b by ring, hg, pow_succ]
    ring
  exact (Nat.dvd_add_right (dvd_mul_right M m)).mp
    (by rw [eq]; exact dvd_mul_of_dvd_right hd 2)
/-- Complementary divisors have opposite residues modulo four. -/
lemma sigma_four {n : ℕ} (hn : n % 4 = 3) : 4 ∣ σ 1 n := by
  have residues (d : ℕ) (hd : d ∈ n.divisors) :
      (d + n/d) % 4 = 0 ∧ n/d ≠ d := by
    have h : (n/d % 4 * (d % 4)) % 4 = 3 := by
      rw [← Nat.mul_mod, Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1, hn]
    rw [Nat.add_mod]
    have a := Nat.mod_lt (n/d) (by decide : 0 < 4)
    have b := Nat.mod_lt d (by decide : 0 < 4)
    generalize he : n/d % 4 = i at *
    generalize hf : d % 4 = j at *
    interval_cases i <;> interval_cases j <;> norm_num at * <;> omega
  rw [← ZMod.natCast_eq_zero_iff, sigma_one_apply, Nat.cast_sum]
  refine Finset.sum_involution (fun d _ => n/d) ?_ ?_ ?_ ?_
  · intro d hd
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero (residues d hd).1
  · exact fun d hd _ => (residues d hd).2
  · intro d hd
    obtain ⟨h,h0⟩ := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd h,h0⟩
  · intro d hd
    exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega)

lemma odd_square_mod {m : ℕ} (hm : Odd m) (hs : IsSquare m) : m % 4 = 1 := by
  obtain ⟨x,rfl⟩ := hs
  obtain ⟨k,rfl⟩ := (Nat.odd_mul.mp hm).1
  rw [show (2*k+1)*(2*k+1) = 4*(k*k+k)+1 by ring]
  omega
lemma double_sigma {m : ℕ} (hm : Odd m) : σ 1 (2*m) = 3 * σ 1 m := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_two_left.mpr hm)]
  rw [show σ 1 2 = 3 by decide]

theorem core_test : H1 := by
  intro m hm d
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have he : σ 1 m = m+d := by
    have := OMA.R_AmicableNumbers_relatively_prime_amicable_R1.sigma_ge m (by omega)
    unfold d
    omega
  have he' : σ 1 (2*m) = 2*m + (m+3*d) := by rw [double_sigma ho, he]; ring
  have hc3 : m.Coprime (m+3*d) ↔ ¬3 ∣ m ∧ m.Coprime d := by
    rw [Nat.coprime_self_add_right,Nat.coprime_mul_iff_right,
      Nat.coprime_comm (n := m) (m := 3),Nat.prime_three.coprime_iff_not_dvd]
  constructor
  · rintro (⟨b,h,hc,hb⟩|⟨b,h,hc⟩)
    · have e := Nat.add_left_cancel (h.left.symm.trans he)
      subst b
      rw [if_pos hb]
      exact ⟨hc,h.ne.symm,h.right⟩
    · have e := Nat.add_left_cancel (h.left.symm.trans he')
      subst b
      obtain ⟨r,er,_,hr,hs⟩ := mixed h hc (dvd_mul_right _ _)
      have eq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) er
      have hb := Nat.coprime_two_left.mp (hc.of_dvd_left (dvd_mul_right 2 m))
      have hd : ¬ Odd d := by
        rw [Nat.odd_iff] at hb ho ⊢
        omega
      obtain ⟨h3,hco⟩ := hc3.mp (hc.of_dvd_left (dvd_mul_left m 2))
      rw [if_neg hd]
      exact ⟨hco,h3,eq.symm ▸ hr,hs,h.right.trans (by ring)⟩
  · rintro ⟨hc,h⟩
    split at h
    · next hd => exact Or.inl ⟨d,⟨he,h.2,h.1.symm⟩,hc,hd⟩
    · next hd =>
      have hb : Odd (m+3*d) := by
        rw [Nat.odd_iff] at hd ho ⊢
        omega
      have hc' := (Nat.coprime_two_left.mpr hb).mul_left (hc3.mpr ⟨h.1,hc⟩)
      refine Or.inr ⟨m+3*d,⟨he',h.2.2.2.trans (by ring),?_⟩,hc'⟩
      rw [Nat.odd_iff] at hb
      omega
theorem main : H1 → H2 → OMA.R_AmicableNumbers_relatively_prime_amicable_R1_H2_R1.H2 := by
  rintro h1 ⟨m,hm,t⟩
  apply OMA.R_AmicableNumbers_relatively_prime_amicable_R1_H2_R1.converse
  apply OMA.R_AmicableNumbers_relatively_prime_amicable_R1.necessary
  rcases (h1 m hm).mpr t with ⟨b,h,hc,_⟩|⟨b,h,hc⟩
  · exact ⟨m,b,h,h.ne,hc⟩
  · exact ⟨2*m,b,h,h.ne,hc⟩

lemma even_case {a b : ℕ} (h : IsAmicable a b) (hc : a.Coprime b)
    (ha : 2 ∣ a) : H2 := by
  obtain ⟨m,em,ho,hs,_⟩ := mixed h hc ha
  subst a
  have h4 := odd_square_mod ho hs
  exact ⟨m,h4,(core_test m h4).mp (Or.inr ⟨b,h,hc⟩)⟩

theorem necessary (t : OMA.R_AmicableNumbers_relatively_prime_amicable_R1_H2_R1.H2) : H2 := by
  have p := OMA.R_AmicableNumbers_relatively_prime_amicable_R1_H2_R1.equivalence.mpr t
  obtain ⟨a,b,h,_,hc⟩ := OMA.R_AmicableNumbers_relatively_prime_amicable_R1.main
    OMA.R_AmicableNumbers_relatively_prime_amicable_R1.affine p
  have h' := AmicableNumbers.IsAmicable.symm h
  by_cases ha : 2 ∣ a
  · exact even_case h hc ha
  by_cases hb : 2 ∣ b
  · exact even_case h' hc.symm hb
  have oa : Odd a := Nat.odd_iff.mpr (by omega)
  have ob : Odd b := Nat.odd_iff.mpr (by omega)
  by_cases ea : a % 4 = 1
  · exact ⟨a,ea,(core_test a ea).mp (Or.inl ⟨b,h,hc,ob⟩)⟩
  have es := sigma_four (n := a) (by omega)
  rw [h.left] at es
  have eb : b % 4 = 1 := by omega
  exact ⟨b,eb,(core_test b eb).mp (Or.inl ⟨a,h',hc.symm,oa⟩)⟩

theorem criterion : OMA.R_AmicableNumbers_relatively_prime_amicable_R1_H2_R1.H2 ↔ H2 :=
  ⟨necessary, main core_test⟩
end OMA.R_AmicableNumbers_relatively_prime_amicable_R1_H2_R1_H2_R1

