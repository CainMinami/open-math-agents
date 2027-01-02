import OMAReductions.R_oeis_a234504_R1_H2_R1_H2_R1

/-! Seven exponents suffice. Use Lucas certificates for the larger primes,
then verify a nine-bit witness for each n against the totient definition. -/
namespace SevenExponents

private def residue (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel+1, e =>
    if e = 0 then 1 else
    let x := residue a p fuel (e/2)
    (x*x*a^(e%2)) % p

private lemma residue_eq {a p : ℕ} (hp : 1 < p) (fuel e : ℕ) (he : e < 2^fuel) :
    residue a p fuel e = a^e % p := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by simp at he; omega
    rw [this,residue,pow_zero,Nat.mod_eq_of_lt hp]
  | succ f ih =>
    rw [residue]
    split
    · subst e
      rw [pow_zero,Nat.mod_eq_of_lt hp]
    · rw [pow_succ] at he
      have hh := ih (e/2) (by omega)
      dsimp only
      rw [hh]
      calc
        _ = (a^(e/2)*a^(e/2)*a^(e%2)) % p := by
          rw [Nat.mul_mod _ _ p, Nat.mul_mod (a^(e/2)*a^(e/2)) _ p,
            ← Nat.mul_mod (a^(e/2)) (a^(e/2))]
        _ = _ := by rw [← pow_add,← pow_add,show e/2+e/2+e%2=e by omega]

private lemma factor {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (pr : ∀ x ∈ L, Nat.Prime x) (dv : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.ne_one (Nat.dvd_one.mp dv)).elim
  | cons a L ih =>
    rw [List.prod_cons, hq.dvd_mul] at dv
    rcases dv with d | d
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (pr a (by simp))).mp d))
    · exact List.mem_cons.mpr (.inr (ih (fun x h => pr x (by simp [h])) d))

private lemma lucas (p a : ℕ) (L : List ℕ) (pr : ∀ x ∈ L, Nat.Prime x)
    (h : 2 < p ∧ p-1 = L.prod ∧ p-1 < 2^56 ∧ residue a p 56 (p-1) = 1 ∧
      L.all (fun q => residue a p 56 ((p-1)/q) != 1) = true) : p.Prime := by
  obtain ⟨hp,eq,size,one,others⟩ := h
  have hp' : 1 < p := by omega
  have spec (e : ℕ) (he : e ≤ p-1) :
      (a : ZMod p)^e = 1 ↔ residue a p 56 e = 1 := by
    rw [residue_eq hp' _ _ (he.trans_lt size),← Nat.cast_pow,← Nat.cast_one (R := ZMod p),
      ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hp']
  apply lucas_primality p (a : ZMod p) ((spec _ le_rfl).mpr one)
  intro q hq hdiv he
  have mem := factor hq L pr (eq ▸ hdiv)
  exact (bne_iff_ne.mp (List.all_eq_true.mp others q mem))
    ((spec _ (Nat.div_le_self _ _)).mp he)

private def test (x : ℕ) : Bool :=
  if x ≤ 256 then decide x.Prime else x.gcd (Nat.factorial 256) == 1

private lemma correct {x : ℕ} (h : x < 65536) : test x = true ↔ x.Prime := by
  unfold test
  split
  · simp
  rw [beq_iff_eq]
  constructor
  · intro eq
    by_contra bad
    have le := Nat.minFac_sq_le_self (by omega : 0 < x) bad
    have b : x.minFac ≤ 256 := by
      by_contra! big
      exact (not_lt_of_ge (Nat.pow_le_pow_left big.le 2)) (le.trans_lt h)
    have pr := Nat.minFac_prime (by omega : x ≠ 1)
    have dv := Nat.dvd_gcd (Nat.minFac_dvd x) (pr.dvd_factorial.mpr b)
    rw [eq] at dv
    exact pr.ne_one (Nat.dvd_one.mp dv)
  · intro pr
    exact pr.coprime_iff_not_dvd.mpr (fun d => by have := pr.dvd_factorial.mp d; omega)

private lemma small {x : ℕ} (h : x < 65536 ∧ test x = true) : x.Prime :=
  (correct h.1).mp h.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private lemma prime65537 : Nat.Prime 65537 := by
  apply lucas _ 3 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
    repeat' first | exact small (by decide +kernel) | constructor
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private lemma prime70051 : Nat.Prime 70051 := by
  apply lucas _ 7 [2,3,5,5,467]
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
    repeat' first | exact small (by decide +kernel) | constructor
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private lemma prime22605091 : Nat.Prime 22605091 := by
  apply lucas _ 11 [2,3,5,23,181,181]
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
    repeat' first | exact small (by decide +kernel) | constructor
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private lemma prime665789 : Nat.Prime 665789 := by
  apply lucas _ 2 [2,2,17,9791]
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
    repeat' first | exact small (by decide +kernel) | constructor
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private lemma large : Nat.Prime 6871947673 := by
  apply lucas _ 5 [2,2,2,3,17,257,65537]
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,prime65537]
    repeat' first | exact small (by decide +kernel) | constructor
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private lemma good (e : ℕ) (h : e ∈ [12,18,20,26,32,36,56]) : Nat.Prime (2^e-5) := by
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact small (by decide +kernel)
  · apply lucas _ 2 [2,53,2473]
    · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
      repeat' first | exact small (by decide +kernel) | constructor
    · decide +kernel
  · apply lucas _ 2 [2,5,23,47,97]
    · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
      repeat' first | exact small (by decide +kernel) | constructor
    · decide +kernel
  · apply lucas _ 2 [2,479,70051]
    · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,prime70051]
      repeat' first | exact small (by decide +kernel) | constructor
    · decide +kernel
  · apply lucas _ 2 [2,5,19,22605091]
    · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,prime22605091]
      repeat' first | exact small (by decide +kernel) | constructor
    · decide +kernel
  · apply lucas _ 2 [2,5,6871947673]
    · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,large]
      repeat' first | exact small (by decide +kernel) | constructor
    · decide +kernel
  · apply lucas _ 6 [2,5,1871,2207,2621,665789]
    · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,prime665789]
      repeat' first | exact small (by decide +kernel) | constructor
    · decide +kernel

private def pick (i : ℕ) := (0x823f21108874121d0e7e421b0db7e3f208ff82411e1007b3d9f8f07e3f1d4f6783e9e0ea783d1e0f0783c1dcee75381d4ea6c399c8dc72391a4dc69381bcde69341b0d46c34990d26633198c86634198cc663317cbe6032980c36030d80c06030168be5729564b45b2d15cb6572b95cae4b2b954a8552a154aa50271389950261409c5028120964824120994b2612c9642241248c422311082412111088 >>> (9*i)) % 512

private def row (i : ℕ) : Bool :=
  let m := pick i
  decide (5 ≤ m ∧ m < 141+i ∧ 4 ∣ m.totient ∧
    (141+i-m).totient + m.totient / 4 ∈ [12,18,20,26,32,36,56])

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private lemma cert : ∀ i : Fin 140, row i.val = true := by decide +kernel

end SevenExponents

open SevenExponents

theorem OMA.solution : OMA.R_oeis_a234504_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  have h := cert ⟨n-141,by omega⟩
  simp only [row,show 141+(n-141)=n by omega,decide_eq_true_eq] at h
  exact ⟨_,h.1,h.2.1,h.2.2.1,good _ h.2.2.2⟩

