import OMAReductions.R_oeis_a280801_R1_H2_R1_H2_R1

/-!
For each even n in [304,604], find k, b and an odd prime p satisfying
(2n)^k = 2^b (p-1). Then 2^(b+1) p has the prescribed totient.
Even the largest p (40 decimal digits) has a short Lucas certificate:
all prime divisors of p-1 divide 2n, whose prime factors are easy to list.
-/

namespace TotientPowers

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

private lemma lucas {n p k b a : ℕ} (hn : 0 < n) (hp : 2 < p)
    (eq : (2*n)^k = 2^b * (p-1)) (size : p-1 < 2^132)
    (one : residue a p 132 (p-1) = 1)
    (others : (2*n).primeFactorsList.all
      (fun q => residue a p 132 ((p-1)/q) != 1) = true) : p.Prime := by
  have hp' : 1 < p := by omega
  have spec (e : ℕ) (he : e ≤ p-1) :
      (a : ZMod p)^e = 1 ↔ residue a p 132 e = 1 := by
    rw [residue_eq hp' _ _ (he.trans_lt size),← Nat.cast_pow,← Nat.cast_one (R := ZMod p),
      ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hp']
  apply lucas_primality p (a : ZMod p) ((spec _ le_rfl).mpr one)
  intro q hq hdiv he
  have dv : q ∣ (2*n)^k := by rw [eq]; exact dvd_mul_of_dvd_right hdiv _
  have mem := (Nat.mem_primeFactorsList (by omega : 2*n ≠ 0)).mpr
    ⟨hq,hq.dvd_of_dvd_pow dv⟩
  exact (bne_iff_ne.mp (List.all_eq_true.mp others q mem))
    ((spec _ (Nat.div_le_self _ _)).mp he)

-- Each 16-bit record stores k in four bits, b in six and a Lucas witness in six.
private def table : ℕ := 0xc130d6f18311c110c01083208311c012c12081108212c540c530c02086108a60c020c110c110c230c2108111c41080108110801083158530c0108110c31148818210853082118010c53080108410c441421081108310c0214010c080891280108110c010c31141118211c110c6208430c5208110c010c110c130c860c5134111c2108320c4208011401081108410c1108110c86182114530821441208510c230c2108110c013c110c2208a618311c110c01080108310c23082108110841080108420801143108220c010832083108010c21085308211c02081108010c7114114c21081108620c4408110c02144118110c440d2b08211c1108210801145108010811081108211c540c4208010c410c4414210c110831080108210c0208611402081108220c3144110c01141108d3

private def valid (n k b a : ℕ) : Prop :=
  let p := (2*n)^k / 2^b + 1
  0 < k ∧ 2 < p ∧ (2*n)^k = 2^b*(p-1) ∧ p-1 < 2^132 ∧
  residue a p 132 (p-1) = 1 ∧
  (2*n).primeFactorsList.all (fun q => residue a p 132 ((p-1)/q) != 1) = true

private instance (n k b a : ℕ) : Decidable (valid n k b a) := by
  unfold valid
  dsimp only
  infer_instance

private def row (i : ℕ) :=
  let t := table >>> (16*i)
  decide (valid (304+2*i) (t%16) ((t/16)%64) ((t/1024)%64))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem checked : ∀ i : Fin 151, row i.val = true := by decide +kernel

private theorem realize {n k b a : ℕ} (hn : 0 < n) (h : valid n k b a) :
    ∃ k m : ℕ, 0 < k ∧ Nat.totient m = (2*n)^k := by
  let p := (2*n)^k / 2^b + 1
  obtain ⟨hk,hp,eq,size,one,others⟩ := h
  have pr : p.Prime := lucas hn hp eq size one others
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two pr).mpr hp.ne
  refine ⟨k,2^(b+1)*p,hk,?_⟩
  rw [Nat.totient_mul (cop.pow_left _),Nat.totient_prime pr,
    Nat.totient_prime_pow Nat.prime_two (by omega),Nat.add_sub_cancel,eq]
  simp [p]

theorem solve (n : ℕ) (lo : 302 < n) (hi : n ≤ 604) (even : n % 2 = 0) :
    ∃ k m : ℕ, 0 < k ∧ Nat.totient m = (2*n)^k := by
  let i : Fin 151 := ⟨(n-304)/2,by omega⟩
  have en : 304+2*i.val = n := by dsimp [i]; omega
  have h := checked i
  unfold row at h
  dsimp only at h
  rw [en,decide_eq_true_eq] at h
  exact realize (by omega) h

end TotientPowers

theorem OMA.solution : OMA.R_oeis_a280801_R1_H2_R1_H2_R1.H1 := TotientPowers.solve

