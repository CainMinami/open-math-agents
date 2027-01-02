import OMAReductions.R_oeis_a343973_R2

-- Reduction oeis-a343973.R2.H1.R2 of step oeis-a343973.R2.H1
-- Credit: @Rahpaka

namespace OMA.R_oeis_a343973_R2_H1_R2

private theorem fermat (j : ℕ) (hp : (3 * 2^j + 1).Prime) :
    2^(3 * 2^j) ≡ 1 [MOD 3 * 2^j + 1] := by
  have hc : Nat.Coprime 2 (3 * 2^j + 1) :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide)
      (by have := Nat.one_le_two_pow (n := j); omega))).symm
  have h := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hp, Nat.add_sub_cancel] at h
  exact h

private theorem chain_prime (j : ℕ) (hj : 0 < j) (hp : (3 * 2^j + 1).Prime) :
    Nat.rec (motive := fun _ => ℕ) 8 (fun _ v => v^2 % (3 * 2^j + 1)) j = 1 := by
  let m := 3 * 2^j + 1
  let f : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 8 (fun _ v => v^2 % m)
  have hf (k : ℕ) : f k ≡ 2^(3 * 2^k) [MOD m] := by
    induction k with
    | zero => change 8 ≡ 2^(3 * 2^0) [MOD m]; norm_num; rfl
    | succ k ih =>
      change (f k)^2 % m ≡ 2^(3 * 2^(k+1)) [MOD m]
      rw [pow_succ 2 k, ← mul_assoc 3, pow_mul]
      exact (Nat.mod_modEq _ _).trans (ih.pow 2)
  have hred (k : ℕ) (hk : 0 < k) : f k % m = f k := by
    cases k with
    | zero => omega
    | succ k => exact Nat.mod_mod _ _
  exact (hred j hj).symm.trans (Nat.mod_eq_of_modEq ((hf j).trans (fermat j hp)) hp.one_lt)

private theorem no_gcd (w p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) :
    ¬ (1 < Nat.gcd w (p*q) ∧ Nat.gcd w (p*q) < p) := by
  rintro ⟨h1,h2⟩
  let g := Nat.gcd w (p*q)
  have hd := Nat.minFac_prime (show g ≠ 1 from ne_of_gt h1)
  have hl := hd.one_lt
  have hu := Nat.minFac_le (show 0 < g by exact lt_trans Nat.zero_lt_one h1)
  have hdvd : g.minFac ∣ p*q := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
  change g < p at h2
  rcases hd.dvd_mul.mp hdvd with h|h
  · rcases hp.eq_one_or_self_of_dvd _ h with he|he <;> omega
  · rcases hq.eq_one_or_self_of_dvd _ h with he|he <;> omega

-- A batch gcd rules out most exponents. The remaining Fermat tests use
-- exactly j (respectively j+1) modular squarings, starting at 2^3.
set_option maxRecDepth 65000 in
set_option maxHeartbeats 9000000 in
private theorem finite_pairs (j : ℕ) (hj : 60 ≤ j) (hu : j < 10020)
    (hr : j % 60 ∈ ([5, 8, 20, 29, 32, 41, 44, 53] : List ℕ))
    (hp : (3 * 2^j + 1).Prime) (hq : (3 * 2^(j+1) + 1).Prime) : False := by
  let W : ℕ := 2003527150484549312327874749364663445331143940293240838628681917034743592036591155825473503761186523329028513409572252819522097929710864433755667234801852901753199642610017855829455618391830254878807546348507659134056380111754572002693194092157375923041926895224665225699638069608973436275421545117084149482740534014588579640887817412588476752690727364223723977255191252112259395193776127572088463205299774284564948590413591650714768622672142164872394656044046555366335175133746921751499594396990660900906163861403914807815932744620096760540207784149667099338902671187362772487125636774037263116786256795557015863070297789714466706697046198863910609816601496424592525220064046584187716207262395075340424767031821519665186366494017082807848363234764254452889137552995465201592232161480516944584572201088422651597610911270429924735180330870538017598818588034714760702614939407277271026594675367698900011740404223159834647449076903366282053391306964843981612229574496938482725642050245733920913363585653
  let chain : ℕ → ℕ → ℕ := fun m => Nat.rec (motive := fun _ => ℕ) 8 (fun _ v => v^2 % m)
  let test : ℕ → Bool := fun j : ℕ =>
    let p : ℕ := 3*2^j+1
    let q : ℕ := 3*2^(j+1)+1
    let g := Nat.gcd W (p*q)
    decide (j%60 ∉ ([5,8,20,29,32,41,44,53] : List ℕ)) || decide (1 < g ∧ g < p) ||
      (!(chain p j == (1 : ℕ))) || (!(chain q (j+1) == (1 : ℕ)))
  let scan := fun a : ℕ => (Nat.rec (motive := fun _ => Bool) true (fun i ok => ok && test (a+i)) : ℕ → Bool)
  have cert : ∀ i : Fin 20, scan (60 + 498*i.val) 498 = true := by
    unfold scan test W chain
    decide +kernel

  have get (a i n : ℕ) (hi : i < n) (hs : scan a n = true) : test (a+i) = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      change (scan a n && test (a+n)) = true at hs
      rw [Bool.and_eq_true] at hs
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|he
      · subst i; exact hs.2
      · exact ih he hs.1
  have ht := get (60 + 498*((j-60)/498)) ((j-60)%498) 498 (by omega)
    (cert ⟨(j-60)/498, by omega⟩)
  rw [show 60 + 498*((j-60)/498) + (j-60)%498 = j by omega] at ht
  have h1 : chain (3*2^j+1) j = 1 := chain_prime j (by omega) hp
  have h2 : chain (3*2^(j+1)+1) (j+1) = 1 := chain_prime (j+1) (by omega) hq
  have hg := no_gcd W _ _ hp hq (by rw [pow_succ 2 j]; omega)
  simp only [test, hr, hg, h1, h2, not_true_eq_false, decide_false,
    beq_self_eq_true, Bool.not_true, Bool.or_self] at ht
  contradiction

private theorem residue (k t m : ℕ) (h : 2^t ≡ 1 [MOD m]) :
    (3 * 2^k + 1) % m = (3 * 2^(k%t) + 1) % m := by
  have h2 : 2^k ≡ 2^(k%t) [MOD m] := by
    calc
      _ = 2^(k%t) * (2^t)^(k/t) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 2^(k%t) * 1^(k/t) [MOD m] := (h.pow (k/t)).mul_left _
      _ = _ := by simp
  exact (h2.mul_left 3).add_right 1

private theorem nonresidue (p b r : ℕ) (hp : p.Prime) (h4 : p%4 = 1)
    [Fact (Nat.Prime b)] (hb : b ≠ 2) (hr : p%b = r)
    (hn : ¬ IsSquare (r : ZMod b)) : p ∣ b^(p/2) + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hs : legendreSym p b = -1 := by
    rw [← legendreSym.quadratic_reciprocity_one_mod_four h4 hb, legendreSym.mod]
    rw [← Int.natCast_emod, hr]
    exact (legendreSym.eq_neg_one_iff' b).mpr hn
  have he := legendreSym.eq_pow p b
  rw [hs] at he
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast at he ⊢
  rw [← he, neg_add_cancel]

private theorem test5 (k : ℕ) (hk : 2 ≤ k) (h : k%4 = 1 ∨ k%4 = 2)
    (hp : (3*2^k+1).Prime) : (3*2^k+1) ∣ 5^((3*2^k+1)/2) + 1 := by
  have h4 : (3*2^k+1)%4 = 1 := by
    have he : 4 ∣ 2^k := pow_dvd_pow 2 hk
    simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right he 3)]
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have he := residue k 4 5 (by decide)
  rcases h with h|h
  · rw [h] at he
    apply nonresidue _ 5 2 hp h4 (by decide) he
    change ¬ ∃ y : ZMod 5, (2 : ZMod 5) = y * y
    decide
  · rw [h] at he
    apply nonresidue _ 5 3 hp h4 (by decide) he
    change ¬ ∃ y : ZMod 5, (3 : ZMod 5) = y * y
    decide

private theorem test7 (k : ℕ) (hk : 2 ≤ k) (h : k%3 = 2)
    (hp : (3*2^k+1).Prime) : (3*2^k+1) ∣ 7^((3*2^k+1)/2) + 1 := by
  have h4 : (3*2^k+1)%4 = 1 := by
    have he : 4 ∣ 2^k := pow_dvd_pow 2 hk
    simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right he 3)]
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have he := residue k 3 7 (by decide)
  rw [h] at he
  apply nonresidue _ 7 6 hp h4 (by decide) he
  change ¬ ∃ y : ZMod 7, (6 : ZMod 7) = y * y
  decide

-- On these eight residue classes the second prime sees 5 as a nonsquare.
-- The first sees either 5 or 7 as a nonsquare. Split the second test
-- according to the two factors of X^3 + 1 for X = 5^(2^j).
def H1 : Prop := ∀ j : ℕ, 10020 ≤ j → j % 60 ∈ ([5, 8, 20, 29, 32, 41, 44, 53] : List ℕ) →
  let p := 3 * 2^j + 1
  let q := 3 * 2^(j+1) + 1
  let b : ℕ := if j % 4 = 1 then 5 else 7
  p ∣ b^(p/2) + 1 → ¬ q ∣ 5^(2^j) + 1

def H2 : Prop := ∀ j : ℕ, 10020 ≤ j → j % 60 ∈ ([5, 8, 20, 29, 32, 41, 44, 53] : List ℕ) →
  let p := 3 * 2^j + 1
  let q := 3 * 2^(j+1) + 1
  let b : ℕ := if j % 4 = 1 then 5 else 7
  let X : ℕ := 5^(2^j)
  p ∣ b^(p/2) + 1 → ¬ q ∣ X^2 - X + 1

theorem main : H1 → H2 → OMA.R_oeis_a343973_R2.H1 := by
  intro h1 h2 j hj hr hp hq
  by_cases hu : j < 10020
  · exact finite_pairs j hj hu hr hp hq
  have hl := le_of_not_gt hu
  have hres : j % 4 = 1 ∨ (j % 4 = 0 ∧ j % 3 = 2) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  have hfirst : (3*2^j+1) ∣ (if j%4 = 1 then (5:ℕ) else 7)^((3*2^j+1)/2) + 1 := by
    split
    · exact test5 _ (by omega) (Or.inl (by omega)) hp
    · exact test7 _ (by omega) (by omega) hp
  have hsecond := test5 (j+1) (by omega) (by omega) hq
  let X : ℕ := 5^(2^j)
  have he : (3*2^(j+1)+1)/2 = 2^j * 3 := by rw [pow_succ]; omega
  rw [he, pow_mul] at hsecond
  have hc : X^3 + 1 = (X+1) * (X^2-X+1) := by
    have hx : 1 ≤ X := by change 0 < 5^(2^j); positivity
    have hle : X ≤ X^2 := by nlinarith
    have aux : X^2-X+X = X^2 := Nat.sub_add_cancel hle
    nlinarith [congrArg (fun t => (X+1)*t) aux]
  change (3*2^(j+1)+1) ∣ X^3 + 1 at hsecond
  rw [hc] at hsecond
  rcases hq.dvd_mul.mp hsecond with h|h
  · exact h1 j hl hr hfirst h
  · exact h2 j hl hr hfirst h

end OMA.R_oeis_a343973_R2_H1_R2
