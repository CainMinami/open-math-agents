import OMAReductions.R_oeis_a087665_R1_H4_R1_H2_R1

open OMA.S_oeis_a087665 OMA.R_oeis_a087665_R1

/-!
Band H2 of the A087665 reduction at depth 10: every listed residue mod 1048576
is 11 mod 16 (checked over the literal list).  For n = 11 mod 16, after one
recurrence step the numerator over 4 has the form 6 + 2 d (with d > 0), and the
standard descent (each failed step halves the power of two in d, or 4 divides
the numerator immediately) settles.
-/

-- b_step and reach_of_iter restated in terms of the public numerator map
-- N * (N / 4).
private lemma b_step' (n k N : Nat) (h : b n k = (N : Rat) / 4) :
    b n (k + 1) = (((N * (N / 4)) : Nat) : Rat) / 4 := by
  rw [b, h, OMA.R_oeis_a087665_R1.floor_fourth]
  simp only [Int.cast_natCast]
  push_cast
  ring

private lemma reach_of_iter' (n : Nat) : ∀ i k N : Nat,
    b n k = (N : Rat) / 4 → 4 ∣ (fun x : Nat => x * (x / 4))^[i] N →
    ∃ k' : Nat, (b n k').den = 1 := by
  intro i
  induction i with
  | zero =>
    intro k N hb hd
    obtain ⟨c, hc⟩ := hd
    refine ⟨k, ?_⟩
    simp only [Function.iterate_zero, id] at hc
    rw [hb, hc]
    have e : ((4 * c : Nat) : Rat) / 4 = ((c : Nat) : Rat) := by push_cast; ring
    rw [e]
    exact Rat.den_natCast c
  | succ i ih =>
    intro k N hb hd
    rw [Function.iterate_succ_apply] at hd
    exact ih (k + 1) (N * (N / 4)) (b_step' n k N hb) hd

-- Same descent as for the even-numerator family: b = (6 + 2*d*c)/4 with c odd;
-- if d is even, one step reduces d to d/2 with an odd multiplier; if d is odd,
-- the numerator is already divisible by 4.
private lemma reach_even (d : Nat) : ∀ c n k : Nat, 0 < d → Odd c →
    b n k = ((6 + 2 * d * c : Nat) : Rat) / 4 →
    ∃ i : Nat, (b n i).den = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro c n k hd hc hb
    by_cases he : d % 2 = 0
    · let q := d / 2
      have hdq : d = 2 * q := by dsimp [q]; omega
      let u := q * c
      have hnum : 6 + 2 * d * c = 6 + 4 * u := by rw [hdq]; dsimp [u]; ring
      rw [hnum] at hb
      have hs := b_step' n k (6 + 4 * u) hb
      change b n (k + 1) = (((6 + 4 * u) * ((6 + 4 * u) / 4) : Nat) : Rat) / 4 at hs
      have hdiv : (6 + 4 * u) / 4 = 1 + u := by omega
      have hprod : (6 + 4 * u) * (1 + u) = 6 + 2 * q * (c * (5 + 2 * u)) := by
        dsimp [u]; ring
      rw [hdiv, hprod] at hs
      exact ih q (by omega) (c * (5 + 2 * u)) n (k + 1) (by omega)
        (hc.mul ⟨u + 2, by omega⟩) hs
    · apply reach_of_iter' n 0 k _ hb
      change 4 ∣ 6 + 2 * d * c
      obtain ⟨j, hj⟩ := hc
      refine ⟨2 + d / 2 + d * j, ?_⟩
      rw [hj]
      have hodd : d = 2 * (d / 2) + 1 := by omega
      nlinarith only [hodd]

private lemma b_one (n : Nat) :
    b n 1 = (((n * (n / 4)) : Nat) : Rat) / 4 := by
  simpa using b_step' n 0 n rfl

set_option maxRecDepth 100000 in
private lemma all_residues_mod16 :
    ∀ r ∈ ([22859,285003,547147,809291,88395,350539,612683,874827,153931,416075,678219,940363,219467,481611,743755,1005899,39243,301387,563531,825675,104779,366923,629067,891211,170315,432459,694603,956747,235851,497995,760139,1022283,55627,317771,579915,842059,121163,383307,645451,907595,186699,448843,710987,973131,252235,514379,776523,1038667,10571,272715,534859,797003,76107,338251,600395,862539,141643,403787,665931,928075,207179,469323,731467,993611,26955,289099,551243,813387,92491,354635,616779,878923,158027,420171,682315,944459,223563,485707,747851,1009995,43339,305483,567627,829771,108875,371019,633163,895307,174411,436555,698699,960843,239947,502091,764235,1026379,59723,321867,584011,846155,125259,387403,649547,911691,190795,452939,715083,977227,256331,518475,780619,1042763,14667,276811,538955,801099,80203,342347,604491,866635,145739,407883,670027,932171,211275,473419,735563,997707,31051,293195,555339,817483,96587,358731,620875,883019,162123,424267,686411,948555,227659,489803,751947,1014091,47435,309579,571723,833867,112971,375115,637259,899403,178507,440651,702795,964939,244043,506187,768331,1030475,63819,325963,588107,850251,129355,391499,653643,915787,194891,457035,719179,981323,260427,522571,784715,1046859] : List Nat),
      r % 16 = 11 := by
  decide

theorem OMA.solution :
    OMA.R_oeis_a087665_R1_H4_R1_H2_R1.H2 := by
  intro n hn hmem
  have hmem16 : (n % 1048576) % 16 = 11 := by
    exact all_residues_mod16 (n % 1048576) hmem
  have h16 : n % 16 = 11 := by
    have h := hmem16
    rw [Nat.mod_mod_of_dvd n (by decide : (16 : Nat) ∣ 1048576)] at h
    exact h
  let q := n / 16
  have hnq : n = 16 * q + 11 := by
    have h := Nat.mod_add_div n 16
    dsimp [q]
    omega
  let d := 32 * q * q + 38 * q + 8
  have hd : 0 < d := by dsimp [d]; positivity
  have hprod : n * (n / 4) = 6 + 2 * d * 1 := by
    have hdiv : n / 4 = 4 * q + 2 := by omega
    calc
      n * (n / 4) = n * (4 * q + 2) := by rw [hdiv]
      _ = (16 * q + 11) * (4 * q + 2) := by rw [hnq]
      _ = 6 + 2 * d * 1 := by dsimp [d]; ring
  have hb : b n 1 = ((6 + 2 * d * 1 : Nat) : Rat) / 4 := by
    rw [b_one, hprod]
  exact reach_even d 1 n 1 hd (by decide) hb
