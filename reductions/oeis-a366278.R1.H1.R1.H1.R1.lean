import OMAReductions.R_oeis_a366278_R1_H1_R1

/-!
Remove the leading set bit of the sparse mask. Its index a satisfies
4k=a+5, so the new right hand side is 17 times a power of two.
Modulo 17 the lower mask has only five possible residues. When it has
just two set bits, two further moduli restrict both free exponents.
-/

namespace OMA.R_oeis_a366278_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k x : ℕ, 1 ≤ k → 5 * 2^k < 6*x → 7*x < 6 * 2^k →
    ∀ S : Finset ℕ, 0 ∈ S →
    (∀ i ∈ S, ∀ j ∈ S, i < j → i+4 ≤ j) →
    x^4 + 15 * (∑ i ∈ S, 2^i) = 2^(4*k) →
    ∃ a ∈ S, a+5=4*k ∧ (∀ i ∈ S, i ≤ a)

def H2 : Prop :=
  ∀ x w a : ℕ, a%4=3 → x^4 + 15*w = 17*2^a →
    w%17 ∈ [0,2,8,9,15] ∧ (∀ b : ℕ, w = 1 + 2^b → a%24=3 ∧ b%24=3)

def H3 : Prop :=
  ∀ a b x : ℕ, 27 ≤ b → b+24 ≤ a → a%24=3 → b%24=3 →
    x^4 + 15*(1+2^b) ≠ 17*2^a

def H4 : Prop :=
  ∀ (a : ℕ) (S : Finset ℕ), a%4=3 → 3 ≤ S.card → 0 ∈ S →
    (∀ i ∈ S, i+4 ≤ a) → (∀ i ∈ S, ∀ j ∈ S, i < j → i+4 ≤ j) →
    (∑ i ∈ S, 2^i)%17 ∈ [0,2,8,9,15] →
    ∀ x : ℕ, x^4 + 15 * (∑ i ∈ S, 2^i) ≠ 17*2^a

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a366278_R1_H1_R1.H1 := by
  intro top residue two many k hk T _ _ _
  let A := {y : ℕ | Odd y ∧ 2^k < 2*y ∧ y < 2^k ∧
      2^(k+2) ∣ y^4 + 15 * (∑ i ∈ T, 2^i)}
  let x := sInf A
  change (5*2^k < 6*x ∧ 7*x < 6*2^k) → 15 ∣ 2^(4*k)-x^4 → _
  rintro ⟨hl,hu⟩ hd
  let z := (2^(4*k)-x^4)/15
  change ∃ i ∈ z.bitIndices, ∃ j ∈ z.bitIndices, i < j ∧ j < i+4
  have ne : A.Nonempty := by
    by_contra h
    have he : x = 0 := by rw [show x = sInf A from rfl,Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty]
    omega
  have hx : Odd x := (Nat.sInf_mem ne).1
  have lt : x^4 ≤ 2^(4*k) := by
    rw [mul_comm 4 k,pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have eq : x^4 + 15*z = 2^(4*k) := by
    unfold z
    rw [Nat.mul_div_cancel' hd]
    omega
  let U := z.bitIndices.toFinset
  have uz : (∑ i ∈ U, 2^i) = z := by simp [U]
  have zero : 0 ∈ U := by
    have p : 2 ∣ 2^(4*k) := dvd_pow_self _ (by omega)
    have ho := Nat.odd_iff.mp (show Odd (x^4) from hx.pow)
    exact List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr (by rw [Nat.testBit_zero]; exact decide_eq_true (by omega)))
  by_contra! miss
  have sep (i : ℕ) (hi : i ∈ U) (j : ℕ) (hj : j ∈ U) (hij : i < j) : i+4 ≤ j :=
    miss i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj) hij
  obtain ⟨a,ha,ae,hi⟩ := top k x hk hl hu U zero sep (by rwa [uz])
  let S := U.erase a
  have hs : 0 ∈ S := mem_erase.mpr ⟨by omega,zero⟩
  have sb (i : ℕ) (h : i ∈ S) : i+4 ≤ a := by
    obtain ⟨ne,mem⟩ := mem_erase.mp h
    exact sep i mem a ha (lt_of_le_of_ne (hi i mem) ne)
  have ss (i : ℕ) (h : i ∈ S) (j : ℕ) (g : j ∈ S) :=
    sep i (mem_of_mem_erase h) j (mem_of_mem_erase g)
  have useq : (∑ i ∈ S, 2^i) + 2^a = z := (sum_erase_add _ (fun i => 2^i) ha).trans uz
  have red : x^4 + 15 * (∑ i ∈ S, 2^i) = 17*2^a := by
    rw [← ae,pow_add] at eq
    linarith
  obtain ⟨hr,narrow⟩ := residue x _ a (by omega) red
  by_cases card : 3 ≤ S.card
  · exact many a S (by omega) card hs sb ss hr x red
  have hu₀ : (S.erase 0).Nonempty := by
    by_contra h
    have emp := Finset.not_nonempty_iff_eq_empty.mp h
    have he : S = {0} := by rw [← insert_erase hs,emp]; rfl
    rw [he] at hr
    norm_num at hr
  have one : (S.erase 0).card = 1 := by
    have := card_pos.mpr hu₀
    rw [card_erase_of_mem hs] at this ⊢
    omega
  obtain ⟨b,hb⟩ := card_eq_one.mp one
  have hb' : b ∈ S.erase 0 := by simp [hb]
  obtain ⟨bn,bS⟩ := mem_erase.mp hb'
  have first := ss 0 hs b bS (by omega)
  have last := sb b bS
  have ew : (∑ i ∈ S, 2^i) = 1+2^b := by
    rw [← sum_erase_add S _ hs,hb,sum_singleton,pow_zero,add_comm]
  rw [ew] at red
  obtain ⟨h₁,h₂⟩ := narrow b ew
  exact two a b x (by omega) (by omega) h₁ h₂ red

end OMA.R_oeis_a366278_R1_H1_R1_H1_R1
