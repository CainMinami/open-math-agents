import OMAReductions.R_oeis_a373610_R1_H2_R3

-- Credit: @djinyus
-- Source: https://oeis.org/A373610, Somu and Tran
-- Uses PracticalOctagonal and @MBimrose's A373610PrimeVertex.window in R1.H2.R3.

/- Choose the scale 2*3^a just below the size limit dictated by n,
rather than fixing a list of prime-specific seeds. The resulting
quartic bound holds for every prime p ≥ 11. In a remaining exception,
3n+1 can have at most two squared prime factors ≥ 5, with repetitions
counted, and the smaller such prime is at least 41. -/

namespace OMA.R_oeis_a373610_R1_H2_R3_H2_R1
open OMA.S_oeis_a373610 PracticalOctagonal

/-- Uniform in the prime and independent of all residue exclusions. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → ∀ n ∈ S, p^2 ∣ 3*n+1 → n < 7*p^4

/-- No squared prime factor away from 2 and 3. -/
def H2 : Prop :=
  ∀ n ∈ S, n % 5 ≠ 0 → n % 5 ≠ 1 →
    (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p^2 ∣ 3*n+1) → n ≤ 4005819

/-- Remove the least such square. The remaining cofactor is small and
cannot contain another pair of squared factors of size at least p². -/
def H3 : Prop :=
  ∀ n ∈ S, n % 5 ≠ 0 → n % 5 ≠ 1 →
    ∀ p m : ℕ, p.Prime → 41 ≤ p → 3*n+1 = p^2*m → m < 21*p^2 →
      (∀ q : ℕ, q.Prime → 5 ≤ q → q < p → ¬ q^2 ∣ m) →
      (∀ q r : ℕ, p ≤ q → p ≤ r → ¬ q^2*r^2 ∣ m) → n ≤ 4005819

theorem vertex {p n : ℕ} (hp : 11 ≤ p) (dv : p^2 ∣ 3*n+1) :
    ∃ k : ℕ, (3*k)%p = 1 ∧ n % p^2 = (k*(3*k-2)) % p^2 := by
  let k := p^2*(n+1)-n
  have large : n ≤ p^2*(n+1) := by
    exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have dk : p^2 ∣ k+n := ⟨n+1,Nat.sub_add_cancel large⟩
  have hx : (k : ZMod (p^2)) + n = 0 := by
    rw [← Nat.cast_add,ZMod.natCast_eq_zero_iff]
    exact dk
  have hy : (3 : ZMod (p^2))*n+1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    push_cast at this
    exact this
  have h : (3 : ZMod (p^2))*k = 1 := by
    linear_combination 3*hx - hy
  have congr : 3*k ≡ 1 [MOD p^2] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    exact h
  refine ⟨k,?_,?_⟩
  · have eq : (3*k)%p = 1%p := congr.of_dvd (by exact dvd_pow_self p (by decide))
    rwa [Nat.mod_eq_of_lt (by omega : 1 < p)] at eq
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [cast_index,h]
    linear_combination hx

theorem scale (n p : ℕ) (hp : 11 ≤ p) (big : 7*p^4 ≤ n) :
    ∃ a : ℕ, 1 ≤ a ∧ 3*(p*(2*3^a))^2 ≤ n ∧ n < 27*(p*(2*3^a))^2 := by
  have ex : ∃ b : ℕ, n < 3*(p*(2*3^b))^2 := by
    let b := n
    have hb : n < 3^b := Nat.lt_pow_self (by decide : 1 < (3:ℕ))
    have l : 3^b ≤ p*(2*3^b) :=
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_mul_of_pos_left _ (by omega))
    exact ⟨b,hb.trans_le (l.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by decide))))⟩
  have hmin : 1 < Nat.find ex := by
    by_contra! h
    have bound := Nat.pow_le_pow_right (by decide : 0 < 3) h
    have left := Nat.pow_le_pow_left (Nat.mul_le_mul_left p (Nat.mul_le_mul_left 2 bound)) 2
    have h2 : 121 ≤ p^2 := by nlinarith
    nlinarith only [Nat.find_spec ex,big,left,Nat.mul_le_mul_right (p^2) h2]
  let a := Nat.find ex - 1
  have e : Nat.find ex = a+1 := by unfold a; omega
  have lower := Nat.find_min ex (show a < Nat.find ex by omega)
  have upper := Nat.find_spec ex
  rw [e,pow_succ 3 a] at upper
  exact ⟨a,by omega,le_of_not_gt lower,by nlinarith only [upper]⟩

theorem quartic : H1 := by
  intro p prime hp n hn dv
  by_contra! big
  let _ : Fact p.Prime := ⟨prime⟩
  obtain ⟨k,hk,res⟩ := vertex hp dv
  obtain ⟨a,ha,low,hi⟩ := scale n p hp big
  let s := 2*3^a
  have sp : 0 < s := by unfold s; positivity
  have six : 6 ∣ s :=
    Nat.mul_dvd_mul (dvd_refl 2) (dvd_pow_self 3 (by omega : a ≠ 0))
  have small : p ≤ 2*s := by
    by_contra! bad
    have z := Nat.pow_le_pow_left bad.le 2
    change n < 27*(p*s)^2 at hi
    nlinarith only [big,hi,Nat.mul_le_mul_left (p^2) z]
  have ok : p ≤ (∑ d ∈ s.divisors, d) + 1 :=
    (small.trans (abundant_base s sp six)).trans (Nat.le_succ _)
  have pos : 0 < p^2*s := by positivity
  have sigma : p^2*s ≤ ∑ d ∈ (p^2*s).divisors, d :=
    Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ pos.ne')
  have upper : n ≤ p^2*s * (∑ d ∈ (p^2*s).divisors, d) := by
    apply le_trans _ (Nat.mul_le_mul_left _ sigma)
    have z : 27 ≤ p^2 := by nlinarith
    change n < 27*(p*s)^2 at hi
    nlinarith only [hi,Nat.mul_le_mul_right ((p*s)^2) z]
  exact A373610PrimeVertex.window p hp a k ok hk n res low upper hn

theorem excluded {p n M v : ℕ} (dv : p^2 ∣ 3*n+1) (ne : n % M ≠ v)
    (e : p^2 = M) (g : Nat.gcd M 3 = 1) (r : M = 3*v+1) : False := by
  rw [e] at dv
  have h : 3*n+1 ≡ 3*v+1 [MOD M] := by
    rw [← r]
    exact dv.modEq_zero_nat.trans (dvd_refl M).zero_modEq_nat
  have t : n % M = v % M := Nat.ModEq.cancel_left_of_coprime g
    (Nat.ModEq.add_right_cancel' 1 h)
  rw [Nat.mod_eq_of_lt (by omega : v < M)] at t
  exact ne t

theorem main : H1 → H2 → H3 → OMA.R_oeis_a373610_R1_H2_R3.H2 := by
  classical
  intro bound flat ramified n hn r5 r7 r11 r13 r17 r19 r23 r29 r31 r37 a b
  let P := fun p : ℕ => p.Prime ∧ 5 ≤ p ∧ p^2 ∣ 3*n+1
  by_cases ex : ∃ p, P p
  · let p := Nat.find ex
    obtain ⟨prime,h5,dv⟩ := (show P p from Nat.find_spec ex)
    have hp : 41 ≤ p := by
      by_contra! small
      have list : ∀ i ∈ List.range 41, Nat.Prime i → 5 ≤ i →
          i=5 ∨ i=7 ∨ i=11 ∨ i=13 ∨ i=17 ∨ i=19 ∨ i=23 ∨ i=29 ∨ i=31 ∨ i=37 := by
        decide
      rcases list p (List.mem_range.mpr small) prime h5 with
        e|e|e|e|e|e|e|e|e|e <;> rw [e] at dv
      · exact excluded dv r5 rfl (by decide) rfl
      · exact excluded dv r7 rfl (by decide) rfl
      · exact excluded dv r11 rfl (by decide) rfl
      · exact excluded dv r13 rfl (by decide) rfl
      · exact excluded dv r17 rfl (by decide) rfl
      · exact excluded dv r19 rfl (by decide) rfl
      · exact excluded dv r23 rfl (by decide) rfl
      · exact excluded dv r29 rfl (by decide) rfl
      · exact excluded dv r31 rfl (by decide) rfl
      · exact excluded dv r37 rfl (by decide) rfl
    have h := bound p prime (by omega) n hn dv
    obtain ⟨m,eq⟩ := dv
    have mp : 0 < m := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at eq; omega)
    have size : m < 21*p^2 := by
      by_contra! bad
      nlinarith only [Nat.succ_le_of_lt h,eq,Nat.mul_le_mul_left (p^2) bad]
    refine ramified n hn a b p m prime hp eq size ?_ ?_
    · intro q hq q5 lt div
      exact Nat.find_min ex lt ⟨hq,q5,eq.symm ▸ (div.trans (dvd_mul_left m (p^2)))⟩
    · intro q r hq hr div
      have h21 : 21 ≤ p^2 := by nlinarith
      exact size.not_ge ((Nat.mul_le_mul h21 le_rfl).trans
        ((Nat.mul_le_mul (Nat.pow_le_pow_left hq 2) (Nat.pow_le_pow_left hr 2)).trans
          (Nat.le_of_dvd mp div)))
  · exact flat n hn a b fun p hp ge dv => ex ⟨p,hp,ge,dv⟩

end OMA.R_oeis_a373610_R1_H2_R3_H2_R1
