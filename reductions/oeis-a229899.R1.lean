import OMAStatements.S_oeis_a229899

-- Credit: @djinyus
-- Source: https://oeis.org/A229899 (Zhi-Wei Sun)
-- Source: Cohen, Oliveira e Silva and Trudgian, https://arxiv.org/pdf/1410.6210#page=2, Theorem 1.
-- The order criterion adapts our work for https://oeis.org/A241476 and https://oeis.org/A331506.
/-
The seven exceptions are verified directly. For safe primes p > 73,
scale the three squares 1,25,49 by a nonsquare t with 24t = ±1.
No scaled term can be -1. All three are therefore primitive roots.
The remaining tasks ask for triples passing the odd prime divisor tests
among consecutive nonsquares in each of the two remaining cases.
-/
namespace OMA.R_oeis_a229899_R1
open Finset

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 73 < p → p % 4 = 1 →
    ∃ x : ZMod p, ∀ y ∈ ({x-1, x, x+1} : Finset (ZMod p)),
      ¬ IsSquare y ∧ ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p-1 → y^((p-1)/q) ≠ 1

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 73 < p → p % 4 = 3 → ¬ ((p-1)/2).Prime →
    ∃ x : ZMod p, ∀ y ∈ ({x-1, x, x+1} : Finset (ZMod p)),
      ¬ IsSquare y ∧ ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p-1 → y^((p-1)/q) ≠ 1

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem small : ∀ p ∈ range 74,
    (p.Prime ∧ ¬ ∃ g ∈ range p, 0 < g ∧
      ∀ a ∈ ({g-1, g, g+1} : Finset ℕ),
        a^(p-1) % p = 1 ∧ ∀ j ∈ range (p-1), 0 < j → a^j % p ≠ 1) ↔
      p ∈ ({2,3,5,7,13,29,61} : Finset ℕ) := by
  decide +kernel

theorem test {p : ℕ} (hp : p.Prime) (a : ℕ) :
    IsPrimitiveRoot (a : ZMod p) (p-1) ↔
      a^(p-1) % p = 1 ∧ ∀ j ∈ range (p-1), 0 < j → a^j % p ≠ 1 := by
  have pow (j : ℕ) : (a : ZMod p)^j = 1 ↔ a^j % p = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt hp.one_lt]
  constructor
  · intro h
    exact ⟨(pow _).mp h.pow_eq_one, fun j hj hj0 e =>
      h.pow_ne_one_of_pos_of_lt hj0.ne' (mem_range.mp hj) ((pow _).mpr e)⟩
  · rintro ⟨h, h'⟩
    exact IsPrimitiveRoot.mk_of_lt _ (Nat.sub_pos_of_lt hp.one_lt) ((pow _).mpr h)
      fun j hj hjp e => h' j (mem_range.mpr hjp) hj ((pow _).mp e)

theorem criterion {p : ℕ} [Fact p.Prime] (large : 3 < p) {x : ZMod p}
    (ns : ¬ IsSquare x)
    (odd : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p-1 → x^((p-1)/q) ≠ 1) :
    IsPrimitiveRoot x (p-1) := by
  have hp : p.Prime := Fact.out
  have nz : x ≠ 0 := by rintro rfl; exact ns ⟨0, by simp⟩
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one nz)
  intro q hq hdiv
  by_cases e : q = 2
  · subst q
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    rw [show (p-1)/2 = p/2 by omega]
    exact mt (ZMod.euler_criterion p nz).mpr ns
  · exact odd q hq e hdiv

theorem half {p : ℕ} [Fact p.Prime] (large : 3 < p) (prime : ((p-1)/2).Prime)
    {x : ZMod p} (ns : ¬ IsSquare x) (ne : x ≠ -1) :
    IsPrimitiveRoot x (p-1) := by
  apply criterion large ns
  intro q hq nq hd
  have hp : p.Prime := Fact.out
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have eq : p-1 = 2 * ((p-1)/2) := by omega
  have dq : q ∣ 2 * ((p-1)/2) := eq ▸ hd
  have qq : q = (p-1)/2 := by
    rcases hq.dvd_mul.mp dq with d|d
    · exact False.elim (nq ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d))
    · exact (Nat.prime_dvd_prime_iff_eq hq prime).mp d
  have div : (p-1)/q = 2 := by
    have v : p-1 = 2*q := by omega
    rw [v, Nat.mul_div_cancel _ hq.pos]
  rw [div]
  intro e
  rcases sq_eq_one_iff.mp e with a | a
  · exact ns (a.symm ▸ IsSquare.one)
  · exact ne a

theorem safe {p : ℕ} [Fact p.Prime] (large : 73 < p) (mod4 : p%4 = 3)
    (prime : ((p-1)/2).Prime) :
    ∃ x : ZMod p, ∀ y ∈ ({x-1, x, x+1} : Finset (ZMod p)), IsPrimitiveRoot y (p-1) := by
  have smallNZ (k : ℕ) (hk : 0 < k) (lt : k < p) : (k : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff k p).mp (Nat.not_dvd_of_pos_of_lt hk lt)
  have nz : (24 : ZMod p) ≠ 0 := by simpa using smallNZ 24 (by decide) (by omega)
  obtain ⟨t, ns, step⟩ : ∃ t : ZMod p, ¬ IsSquare t ∧ (24*t = 1 ∨ 24*t = -1) := by
    by_cases h : IsSquare (24 : ZMod p)⁻¹
    · refine ⟨-(24 : ZMod p)⁻¹, ?_, Or.inr (by rw [mul_neg, mul_inv_cancel₀ nz])⟩
      intro hs
      have hh := hs.div h
      rw [neg_div, div_self (inv_ne_zero nz)] at hh
      exact ZMod.exists_sq_eq_neg_one_iff.mp hh mod4
    · exact ⟨_, h, Or.inl (mul_inv_cancel₀ nz)⟩
  have good (k : ℕ) (pos : 0 < k) (lt : k+24 < p) (neq : k ≠ 24) (sq : IsSquare k) :
      IsPrimitiveRoot ((k : ZMod p)*t) (p-1) := by
    have kn := smallNZ k pos (by omega)
    have ks : IsSquare (k : ZMod p) := sq.map (Nat.castRingHom (ZMod p))
    apply half (by omega) prime
    · intro h
      have he := h.div ks
      rw [mul_comm, mul_div_cancel_right₀ _ kn] at he
      exact ns he
    · intro hm
      have tn : t ≠ 0 := by rintro rfl; exact ns ⟨0, by simp⟩
      rcases step with a | a
      · apply smallNZ (k+24) (by omega) lt
        apply mul_right_cancel₀ tn
        push_cast
        rw [add_mul, hm, a, neg_add_cancel, zero_mul]
      · have e : (k : ZMod p) = (24 : ℕ) := by
          apply mul_right_cancel₀ tn
          push_cast
          rw [hm, a]
        exact neq (by simpa [Nat.mod_eq_of_lt (show k < p by omega),
          Nat.mod_eq_of_lt (show 24 < p by omega)] using (ZMod.natCast_eq_natCast_iff' _ _ _).mp e)
  have u := good 1 (by decide) (by omega) (by decide) ⟨1, rfl⟩
  have v := good 25 (by decide) (by omega) (by decide) ⟨5, rfl⟩
  have w := good 49 (by decide) (by omega) (by decide) ⟨7, rfl⟩
  push_cast at u v w
  refine ⟨25*t, ?_⟩
  simp only [mem_insert, mem_singleton]
  rintro y (rfl | rfl | rfl)
  · rcases step with h | h
    · rwa [show 25*t-1 = 1*t by linear_combination h]
    · rwa [show 25*t-1 = 49*t by linear_combination -h]
  · exact v
  · rcases step with h | h
    · rwa [show 25*t+1 = 49*t by linear_combination -h]
    · rwa [show 25*t+1 = 1*t by linear_combination h]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229899.main := by
  intro one three
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hp : p.Prime
  · by_cases size : p ≤ 73
    · have h := small p (mem_range.mpr (by omega))
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
        mem_range, hp, true_and] at h
      have swap (g : ℕ) (Q : Prop) : (g < p ∧ 0 < g ∧ Q) ↔ (0 < g ∧ g < p ∧ Q) :=
        and_left_comm
      simpa only [hp, true_and, test hp, mem_range, and_assoc, swap] using h
    · have large : 73 < p := by omega
      let _ : Fact p.Prime := ⟨hp⟩
      have triple : ∃ x : ZMod p, ∀ y ∈ ({x-1, x, x+1} : Finset (ZMod p)),
          IsPrimitiveRoot y (p-1) := by
        by_cases mod4 : p%4 = 1
        · obtain ⟨x, h⟩ := one p hp large mod4
          exact ⟨x, fun y hy => criterion (by omega) (h y hy).1 (h y hy).2⟩
        obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
        have eq : p%4 = 3 := by omega
        by_cases prime : ((p-1)/2).Prime
        · exact safe large eq prime
        obtain ⟨x, h⟩ := three p hp large eq prime
        exact ⟨x, fun y hy => criterion (by omega) (h y hy).1 (h y hy).2⟩
      obtain ⟨x, hx⟩ := triple
      have pos : 0 < x.val := ZMod.val_pos.mpr ((hx x (by simp)).ne_zero (by omega))
      constructor
      · rintro ⟨_, no⟩
        apply False.elim
        apply no
        refine ⟨x.val, pos, x.val_lt, ?_⟩
        rw [Nat.cast_sub pos, Nat.cast_one, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        exact ⟨hx _ (by simp), hx _ (by simp), hx _ (by simp)⟩
      · omega
  · simp only [hp, false_and, false_iff]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact hp (by decide)

end OMA.R_oeis_a229899_R1
