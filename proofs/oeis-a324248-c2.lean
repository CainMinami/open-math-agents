import OMAStatements.S_oeis_a324248_c2

open OMA.S_oeis_a324248_c2

private lemma halve (x : ℕ) : oddPart (2*x) = oddPart x := by
  by_cases h : x = 0
  · subst x; rfl
  rw [oddPart, dif_pos (by omega), show 2*x/2 = x by omega]

private lemma stopOdd (x : ℕ) (h : x % 2 = 1) : oddPart x = x := by
  rw [oddPart, dif_neg (by omega)]

private lemma bound (x : ℕ) : oddPart x ≤ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [oddPart]
    split
    · exact le_trans (ih (x/2) (by omega)) (by omega)
    · exact le_rfl

private def stays (n : ℕ) : Prop :=
  n ≤ step n ∧ n ≤ step (step n) ∧ n ≤ step (step (step n)) ∧
  n ≤ step (step (step (step n))) ∧ n ≤ step (step (step (step (step n))))

private lemma paritySplit (P : ℕ → Prop) (a : ∀ q, P (2*q)) (b : ∀ q, P (2*q+1)) :
    ∀ q, P q := by
  intro q
  rcases show q = 2*(q/2) ∨ q = 2*(q/2)+1 by omega with h|h
  · exact h.symm ▸ a (q/2)
  · exact h.symm ▸ b (q/2)

private lemma stripPow (k x : ℕ) : oddPart (2^k*x) = oddPart x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, halve, ih]

private lemma calcStep (x y k : ℕ) (h : 3*x+1 = 2^k*y) (hy : y%2 = 1) :
    step x = y := by
  rw [step, h, stripPow, stopOdd y hy]

private lemma smallStep (x y k : ℕ) (h : 3*x+1 = 2^k*y) :
    step x ≤ y := by
  rw [step, h, stripPow]
  exact bound y

private def good (n : ℕ) := stays n ↔ n % 256 ∈ residues

private lemma case256_3 (q : ℕ) : good (256*q+3) := by
  unfold good stays
  rw [show (256*q+3) % 256 = 3 by omega]
  rw [calcStep (256*q+3) (384*q+5) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (384*q+5) (144*q+2) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_131 (q : ℕ) : good (256*q+131) := by
  unfold good stays
  rw [show (256*q+131) % 256 = 131 by omega]
  rw [calcStep (256*q+131) (384*q+197) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (384*q+197) (144*q+74) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_3 : ∀ q : ℕ, good (128*q+3) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+3 = 256*q+3 by omega]
    exact case256_3 q
  · intro q
    rw [show 128*(2*q+1)+3 = 256*q+131 by omega]
    exact case256_131 q

private lemma case256_67 (q : ℕ) : good (256*q+67) := by
  unfold good stays
  rw [show (256*q+67) % 256 = 67 by omega]
  rw [calcStep (256*q+67) (384*q+101) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (384*q+101) (144*q+38) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_195 (q : ℕ) : good (256*q+195) := by
  unfold good stays
  rw [show (256*q+195) % 256 = 195 by omega]
  rw [calcStep (256*q+195) (384*q+293) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (384*q+293) (144*q+110) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_67 : ∀ q : ℕ, good (128*q+67) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+67 = 256*q+67 by omega]
    exact case256_67 q
  · intro q
    rw [show 128*(2*q+1)+67 = 256*q+195 by omega]
    exact case256_195 q

private lemma case64_3 : ∀ q : ℕ, good (64*q+3) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+3 = 128*q+3 by omega]
    exact case128_3 q
  · intro q
    rw [show 64*(2*q+1)+3 = 128*q+67 by omega]
    exact case128_67 q

private lemma case256_35 (q : ℕ) : good (256*q+35) := by
  unfold good stays
  rw [show (256*q+35) % 256 = 35 by omega]
  rw [calcStep (256*q+35) (384*q+53) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (384*q+53) (144*q+20) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_163 (q : ℕ) : good (256*q+163) := by
  unfold good stays
  rw [show (256*q+163) % 256 = 163 by omega]
  rw [calcStep (256*q+163) (384*q+245) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (384*q+245) (144*q+92) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_35 : ∀ q : ℕ, good (128*q+35) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+35 = 256*q+35 by omega]
    exact case256_35 q
  · intro q
    rw [show 128*(2*q+1)+35 = 256*q+163 by omega]
    exact case256_163 q

private lemma case256_99 (q : ℕ) : good (256*q+99) := by
  unfold good stays
  rw [show (256*q+99) % 256 = 99 by omega]
  rw [calcStep (256*q+99) (384*q+149) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (384*q+149) (144*q+56) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_227 (q : ℕ) : good (256*q+227) := by
  unfold good stays
  rw [show (256*q+227) % 256 = 227 by omega]
  rw [calcStep (256*q+227) (384*q+341) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (384*q+341) (144*q+128) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_99 : ∀ q : ℕ, good (128*q+99) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+99 = 256*q+99 by omega]
    exact case256_99 q
  · intro q
    rw [show 128*(2*q+1)+99 = 256*q+227 by omega]
    exact case256_227 q

private lemma case64_35 : ∀ q : ℕ, good (64*q+35) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+35 = 128*q+35 by omega]
    exact case128_35 q
  · intro q
    rw [show 64*(2*q+1)+35 = 128*q+99 by omega]
    exact case128_99 q

private lemma case32_3 : ∀ q : ℕ, good (32*q+3) := by
  apply paritySplit
  · intro q
    rw [show 32*(2*q)+3 = 64*q+3 by omega]
    exact case64_3 q
  · intro q
    rw [show 32*(2*q+1)+3 = 64*q+35 by omega]
    exact case64_35 q

private lemma case256_19 (q : ℕ) : good (256*q+19) := by
  unfold good stays
  rw [show (256*q+19) % 256 = 19 by omega]
  rw [calcStep (256*q+19) (384*q+29) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (384*q+29) (144*q+11) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_147 (q : ℕ) : good (256*q+147) := by
  unfold good stays
  rw [show (256*q+147) % 256 = 147 by omega]
  rw [calcStep (256*q+147) (384*q+221) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (384*q+221) (144*q+83) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_19 : ∀ q : ℕ, good (128*q+19) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+19 = 256*q+19 by omega]
    exact case256_19 q
  · intro q
    rw [show 128*(2*q+1)+19 = 256*q+147 by omega]
    exact case256_147 q

private lemma case256_83 (q : ℕ) : good (256*q+83) := by
  unfold good stays
  rw [show (256*q+83) % 256 = 83 by omega]
  rw [calcStep (256*q+83) (384*q+125) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (384*q+125) (144*q+47) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_211 (q : ℕ) : good (256*q+211) := by
  unfold good stays
  rw [show (256*q+211) % 256 = 211 by omega]
  rw [calcStep (256*q+211) (384*q+317) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (384*q+317) (144*q+119) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_83 : ∀ q : ℕ, good (128*q+83) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+83 = 256*q+83 by omega]
    exact case256_83 q
  · intro q
    rw [show 128*(2*q+1)+83 = 256*q+211 by omega]
    exact case256_211 q

private lemma case64_19 : ∀ q : ℕ, good (64*q+19) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+19 = 128*q+19 by omega]
    exact case128_19 q
  · intro q
    rw [show 64*(2*q+1)+19 = 128*q+83 by omega]
    exact case128_83 q

private lemma case256_51 (q : ℕ) : good (256*q+51) := by
  unfold good stays
  rw [show (256*q+51) % 256 = 51 by omega]
  rw [calcStep (256*q+51) (384*q+77) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (384*q+77) (144*q+29) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_179 (q : ℕ) : good (256*q+179) := by
  unfold good stays
  rw [show (256*q+179) % 256 = 179 by omega]
  rw [calcStep (256*q+179) (384*q+269) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (384*q+269) (144*q+101) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_51 : ∀ q : ℕ, good (128*q+51) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+51 = 256*q+51 by omega]
    exact case256_51 q
  · intro q
    rw [show 128*(2*q+1)+51 = 256*q+179 by omega]
    exact case256_179 q

private lemma case256_115 (q : ℕ) : good (256*q+115) := by
  unfold good stays
  rw [show (256*q+115) % 256 = 115 by omega]
  rw [calcStep (256*q+115) (384*q+173) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (384*q+173) (144*q+65) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_243 (q : ℕ) : good (256*q+243) := by
  unfold good stays
  rw [show (256*q+243) % 256 = 243 by omega]
  rw [calcStep (256*q+243) (384*q+365) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (384*q+365) (144*q+137) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_115 : ∀ q : ℕ, good (128*q+115) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+115 = 256*q+115 by omega]
    exact case256_115 q
  · intro q
    rw [show 128*(2*q+1)+115 = 256*q+243 by omega]
    exact case256_243 q

private lemma case64_51 : ∀ q : ℕ, good (64*q+51) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+51 = 128*q+51 by omega]
    exact case128_51 q
  · intro q
    rw [show 64*(2*q+1)+51 = 128*q+115 by omega]
    exact case128_115 q

private lemma case32_19 : ∀ q : ℕ, good (32*q+19) := by
  apply paritySplit
  · intro q
    rw [show 32*(2*q)+19 = 64*q+19 by omega]
    exact case64_19 q
  · intro q
    rw [show 32*(2*q+1)+19 = 64*q+51 by omega]
    exact case64_51 q

private lemma case16_3 : ∀ q : ℕ, good (16*q+3) := by
  apply paritySplit
  · intro q
    rw [show 16*(2*q)+3 = 32*q+3 by omega]
    exact case32_3 q
  · intro q
    rw [show 16*(2*q+1)+3 = 32*q+19 by omega]
    exact case32_19 q

private lemma case256_11 (q : ℕ) : good (256*q+11) := by
  unfold good stays
  rw [show (256*q+11) % 256 = 11 by omega]
  rw [calcStep (256*q+11) (384*q+17) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+17) (288*q+13) 2 (by norm_num; omega) (by omega)]
  have h := smallStep (288*q+13) (216*q+10) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_139 (q : ℕ) : good (256*q+139) := by
  unfold good stays
  rw [show (256*q+139) % 256 = 139 by omega]
  rw [calcStep (256*q+139) (384*q+209) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+209) (288*q+157) 2 (by norm_num; omega) (by omega)]
  have h := smallStep (288*q+157) (216*q+118) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_11 : ∀ q : ℕ, good (128*q+11) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+11 = 256*q+11 by omega]
    exact case256_11 q
  · intro q
    rw [show 128*(2*q+1)+11 = 256*q+139 by omega]
    exact case256_139 q

private lemma case256_75 (q : ℕ) : good (256*q+75) := by
  unfold good stays
  rw [show (256*q+75) % 256 = 75 by omega]
  rw [calcStep (256*q+75) (384*q+113) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+113) (288*q+85) 2 (by norm_num; omega) (by omega)]
  have h := smallStep (288*q+85) (216*q+64) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_203 (q : ℕ) : good (256*q+203) := by
  unfold good stays
  rw [show (256*q+203) % 256 = 203 by omega]
  rw [calcStep (256*q+203) (384*q+305) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+305) (288*q+229) 2 (by norm_num; omega) (by omega)]
  have h := smallStep (288*q+229) (216*q+172) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_75 : ∀ q : ℕ, good (128*q+75) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+75 = 256*q+75 by omega]
    exact case256_75 q
  · intro q
    rw [show 128*(2*q+1)+75 = 256*q+203 by omega]
    exact case256_203 q

private lemma case64_11 : ∀ q : ℕ, good (64*q+11) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+11 = 128*q+11 by omega]
    exact case128_11 q
  · intro q
    rw [show 64*(2*q+1)+11 = 128*q+75 by omega]
    exact case128_75 q

private lemma case256_43 (q : ℕ) : good (256*q+43) := by
  unfold good stays
  rw [show (256*q+43) % 256 = 43 by omega]
  rw [calcStep (256*q+43) (384*q+65) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+65) (288*q+49) 2 (by norm_num; omega) (by omega)]
  have h := smallStep (288*q+49) (216*q+37) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_171 (q : ℕ) : good (256*q+171) := by
  unfold good stays
  rw [show (256*q+171) % 256 = 171 by omega]
  rw [calcStep (256*q+171) (384*q+257) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+257) (288*q+193) 2 (by norm_num; omega) (by omega)]
  have h := smallStep (288*q+193) (216*q+145) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_43 : ∀ q : ℕ, good (128*q+43) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+43 = 256*q+43 by omega]
    exact case256_43 q
  · intro q
    rw [show 128*(2*q+1)+43 = 256*q+171 by omega]
    exact case256_171 q

private lemma case256_107 (q : ℕ) : good (256*q+107) := by
  unfold good stays
  rw [show (256*q+107) % 256 = 107 by omega]
  rw [calcStep (256*q+107) (384*q+161) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+161) (288*q+121) 2 (by norm_num; omega) (by omega)]
  have h := smallStep (288*q+121) (216*q+91) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_235 (q : ℕ) : good (256*q+235) := by
  unfold good stays
  rw [show (256*q+235) % 256 = 235 by omega]
  rw [calcStep (256*q+235) (384*q+353) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+353) (288*q+265) 2 (by norm_num; omega) (by omega)]
  have h := smallStep (288*q+265) (216*q+199) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_107 : ∀ q : ℕ, good (128*q+107) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+107 = 256*q+107 by omega]
    exact case256_107 q
  · intro q
    rw [show 128*(2*q+1)+107 = 256*q+235 by omega]
    exact case256_235 q

private lemma case64_43 : ∀ q : ℕ, good (64*q+43) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+43 = 128*q+43 by omega]
    exact case128_43 q
  · intro q
    rw [show 64*(2*q+1)+43 = 128*q+107 by omega]
    exact case128_107 q

private lemma case32_11 : ∀ q : ℕ, good (32*q+11) := by
  apply paritySplit
  · intro q
    rw [show 32*(2*q)+11 = 64*q+11 by omega]
    exact case64_11 q
  · intro q
    rw [show 32*(2*q+1)+11 = 64*q+43 by omega]
    exact case64_43 q

private lemma case256_27 (q : ℕ) : good (256*q+27) := by
  unfold good stays
  rw [show (256*q+27) % 256 = 27 by omega]
  rw [calcStep (256*q+27) (384*q+41) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+41) (288*q+31) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (288*q+31) (432*q+47) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (432*q+47) (648*q+71) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (648*q+71) (972*q+107) 1 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case256_155 (q : ℕ) : good (256*q+155) := by
  unfold good stays
  rw [show (256*q+155) % 256 = 155 by omega]
  rw [calcStep (256*q+155) (384*q+233) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+233) (288*q+175) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (288*q+175) (432*q+263) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (432*q+263) (648*q+395) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (648*q+395) (972*q+593) 1 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case128_27 : ∀ q : ℕ, good (128*q+27) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+27 = 256*q+27 by omega]
    exact case256_27 q
  · intro q
    rw [show 128*(2*q+1)+27 = 256*q+155 by omega]
    exact case256_155 q

private lemma case256_91 (q : ℕ) : good (256*q+91) := by
  unfold good stays
  rw [show (256*q+91) % 256 = 91 by omega]
  rw [calcStep (256*q+91) (384*q+137) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+137) (288*q+103) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (288*q+103) (432*q+155) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (432*q+155) (648*q+233) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (648*q+233) (486*q+175) 2 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case256_219 (q : ℕ) : good (256*q+219) := by
  unfold good stays
  rw [show (256*q+219) % 256 = 219 by omega]
  rw [calcStep (256*q+219) (384*q+329) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+329) (288*q+247) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (288*q+247) (432*q+371) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (432*q+371) (648*q+557) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (648*q+557) (243*q+209) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_91 : ∀ q : ℕ, good (128*q+91) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+91 = 256*q+91 by omega]
    exact case256_91 q
  · intro q
    rw [show 128*(2*q+1)+91 = 256*q+219 by omega]
    exact case256_219 q

private lemma case64_27 : ∀ q : ℕ, good (64*q+27) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+27 = 128*q+27 by omega]
    exact case128_27 q
  · intro q
    rw [show 64*(2*q+1)+27 = 128*q+91 by omega]
    exact case128_91 q

private lemma case256_59 (q : ℕ) : good (256*q+59) := by
  unfold good stays
  rw [show (256*q+59) % 256 = 59 by omega]
  rw [calcStep (256*q+59) (384*q+89) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+89) (288*q+67) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (288*q+67) (432*q+101) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (432*q+101) (162*q+38) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_187 (q : ℕ) : good (256*q+187) := by
  unfold good stays
  rw [show (256*q+187) % 256 = 187 by omega]
  rw [calcStep (256*q+187) (384*q+281) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+281) (288*q+211) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (288*q+211) (432*q+317) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (432*q+317) (162*q+119) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_59 : ∀ q : ℕ, good (128*q+59) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+59 = 256*q+59 by omega]
    exact case256_59 q
  · intro q
    rw [show 128*(2*q+1)+59 = 256*q+187 by omega]
    exact case256_187 q

private lemma case256_123 (q : ℕ) : good (256*q+123) := by
  unfold good stays
  rw [show (256*q+123) % 256 = 123 by omega]
  rw [calcStep (256*q+123) (384*q+185) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+185) (288*q+139) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (288*q+139) (432*q+209) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (432*q+209) (324*q+157) 2 (by norm_num; omega) (by omega)]
  have h := smallStep (324*q+157) (243*q+118) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_251 (q : ℕ) : good (256*q+251) := by
  unfold good stays
  rw [show (256*q+251) % 256 = 251 by omega]
  rw [calcStep (256*q+251) (384*q+377) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+377) (288*q+283) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (288*q+283) (432*q+425) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (432*q+425) (324*q+319) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (324*q+319) (486*q+479) 1 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case128_123 : ∀ q : ℕ, good (128*q+123) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+123 = 256*q+123 by omega]
    exact case256_123 q
  · intro q
    rw [show 128*(2*q+1)+123 = 256*q+251 by omega]
    exact case256_251 q

private lemma case64_59 : ∀ q : ℕ, good (64*q+59) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+59 = 128*q+59 by omega]
    exact case128_59 q
  · intro q
    rw [show 64*(2*q+1)+59 = 128*q+123 by omega]
    exact case128_123 q

private lemma case32_27 : ∀ q : ℕ, good (32*q+27) := by
  apply paritySplit
  · intro q
    rw [show 32*(2*q)+27 = 64*q+27 by omega]
    exact case64_27 q
  · intro q
    rw [show 32*(2*q+1)+27 = 64*q+59 by omega]
    exact case64_59 q

private lemma case16_11 : ∀ q : ℕ, good (16*q+11) := by
  apply paritySplit
  · intro q
    rw [show 16*(2*q)+11 = 32*q+11 by omega]
    exact case32_11 q
  · intro q
    rw [show 16*(2*q+1)+11 = 32*q+27 by omega]
    exact case32_27 q

private lemma case8_3 : ∀ q : ℕ, good (8*q+3) := by
  apply paritySplit
  · intro q
    rw [show 8*(2*q)+3 = 16*q+3 by omega]
    exact case16_3 q
  · intro q
    rw [show 8*(2*q+1)+3 = 16*q+11 by omega]
    exact case16_11 q

private lemma case256_7 (q : ℕ) : good (256*q+7) := by
  unfold good stays
  rw [show (256*q+7) % 256 = 7 by omega]
  rw [calcStep (256*q+7) (384*q+11) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+11) (576*q+17) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+17) (432*q+13) 2 (by norm_num; omega) (by omega)]
  have h := smallStep (432*q+13) (162*q+5) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_135 (q : ℕ) : good (256*q+135) := by
  unfold good stays
  rw [show (256*q+135) % 256 = 135 by omega]
  rw [calcStep (256*q+135) (384*q+203) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+203) (576*q+305) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+305) (432*q+229) 2 (by norm_num; omega) (by omega)]
  have h := smallStep (432*q+229) (162*q+86) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_7 : ∀ q : ℕ, good (128*q+7) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+7 = 256*q+7 by omega]
    exact case256_7 q
  · intro q
    rw [show 128*(2*q+1)+7 = 256*q+135 by omega]
    exact case256_135 q

private lemma case256_71 (q : ℕ) : good (256*q+71) := by
  unfold good stays
  rw [show (256*q+71) % 256 = 71 by omega]
  rw [calcStep (256*q+71) (384*q+107) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+107) (576*q+161) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+161) (432*q+121) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (432*q+121) (324*q+91) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (324*q+91) (486*q+137) 1 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case256_199 (q : ℕ) : good (256*q+199) := by
  unfold good stays
  rw [show (256*q+199) % 256 = 199 by omega]
  rw [calcStep (256*q+199) (384*q+299) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+299) (576*q+449) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+449) (432*q+337) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (432*q+337) (324*q+253) 2 (by norm_num; omega) (by omega)]
  have h := smallStep (324*q+253) (243*q+190) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_71 : ∀ q : ℕ, good (128*q+71) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+71 = 256*q+71 by omega]
    exact case256_71 q
  · intro q
    rw [show 128*(2*q+1)+71 = 256*q+199 by omega]
    exact case256_199 q

private lemma case64_7 : ∀ q : ℕ, good (64*q+7) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+7 = 128*q+7 by omega]
    exact case128_7 q
  · intro q
    rw [show 64*(2*q+1)+7 = 128*q+71 by omega]
    exact case128_71 q

private lemma case256_39 (q : ℕ) : good (256*q+39) := by
  unfold good stays
  rw [show (256*q+39) % 256 = 39 by omega]
  rw [calcStep (256*q+39) (384*q+59) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+59) (576*q+89) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+89) (432*q+67) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (432*q+67) (648*q+101) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (648*q+101) (243*q+38) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_167 (q : ℕ) : good (256*q+167) := by
  unfold good stays
  rw [show (256*q+167) % 256 = 167 by omega]
  rw [calcStep (256*q+167) (384*q+251) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+251) (576*q+377) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+377) (432*q+283) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (432*q+283) (648*q+425) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (648*q+425) (486*q+319) 2 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case128_39 : ∀ q : ℕ, good (128*q+39) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+39 = 256*q+39 by omega]
    exact case256_39 q
  · intro q
    rw [show 128*(2*q+1)+39 = 256*q+167 by omega]
    exact case256_167 q

private lemma case256_103 (q : ℕ) : good (256*q+103) := by
  unfold good stays
  rw [show (256*q+103) % 256 = 103 by omega]
  rw [calcStep (256*q+103) (384*q+155) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+155) (576*q+233) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+233) (432*q+175) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (432*q+175) (648*q+263) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (648*q+263) (972*q+395) 1 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case256_231 (q : ℕ) : good (256*q+231) := by
  unfold good stays
  rw [show (256*q+231) % 256 = 231 by omega]
  rw [calcStep (256*q+231) (384*q+347) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+347) (576*q+521) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+521) (432*q+391) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (432*q+391) (648*q+587) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (648*q+587) (972*q+881) 1 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case128_103 : ∀ q : ℕ, good (128*q+103) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+103 = 256*q+103 by omega]
    exact case256_103 q
  · intro q
    rw [show 128*(2*q+1)+103 = 256*q+231 by omega]
    exact case256_231 q

private lemma case64_39 : ∀ q : ℕ, good (64*q+39) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+39 = 128*q+39 by omega]
    exact case128_39 q
  · intro q
    rw [show 64*(2*q+1)+39 = 128*q+103 by omega]
    exact case128_103 q

private lemma case32_7 : ∀ q : ℕ, good (32*q+7) := by
  apply paritySplit
  · intro q
    rw [show 32*(2*q)+7 = 64*q+7 by omega]
    exact case64_7 q
  · intro q
    rw [show 32*(2*q+1)+7 = 64*q+39 by omega]
    exact case64_39 q

private lemma case256_23 (q : ℕ) : good (256*q+23) := by
  unfold good stays
  rw [show (256*q+23) % 256 = 23 by omega]
  rw [calcStep (256*q+23) (384*q+35) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+35) (576*q+53) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (576*q+53) (216*q+20) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_151 (q : ℕ) : good (256*q+151) := by
  unfold good stays
  rw [show (256*q+151) % 256 = 151 by omega]
  rw [calcStep (256*q+151) (384*q+227) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+227) (576*q+341) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (576*q+341) (216*q+128) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_23 : ∀ q : ℕ, good (128*q+23) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+23 = 256*q+23 by omega]
    exact case256_23 q
  · intro q
    rw [show 128*(2*q+1)+23 = 256*q+151 by omega]
    exact case256_151 q

private lemma case256_87 (q : ℕ) : good (256*q+87) := by
  unfold good stays
  rw [show (256*q+87) % 256 = 87 by omega]
  rw [calcStep (256*q+87) (384*q+131) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+131) (576*q+197) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (576*q+197) (216*q+74) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_215 (q : ℕ) : good (256*q+215) := by
  unfold good stays
  rw [show (256*q+215) % 256 = 215 by omega]
  rw [calcStep (256*q+215) (384*q+323) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+323) (576*q+485) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (576*q+485) (216*q+182) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_87 : ∀ q : ℕ, good (128*q+87) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+87 = 256*q+87 by omega]
    exact case256_87 q
  · intro q
    rw [show 128*(2*q+1)+87 = 256*q+215 by omega]
    exact case256_215 q

private lemma case64_23 : ∀ q : ℕ, good (64*q+23) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+23 = 128*q+23 by omega]
    exact case128_23 q
  · intro q
    rw [show 64*(2*q+1)+23 = 128*q+87 by omega]
    exact case128_87 q

private lemma case256_55 (q : ℕ) : good (256*q+55) := by
  unfold good stays
  rw [show (256*q+55) % 256 = 55 by omega]
  rw [calcStep (256*q+55) (384*q+83) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+83) (576*q+125) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (576*q+125) (216*q+47) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_183 (q : ℕ) : good (256*q+183) := by
  unfold good stays
  rw [show (256*q+183) % 256 = 183 by omega]
  rw [calcStep (256*q+183) (384*q+275) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+275) (576*q+413) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (576*q+413) (216*q+155) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_55 : ∀ q : ℕ, good (128*q+55) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+55 = 256*q+55 by omega]
    exact case256_55 q
  · intro q
    rw [show 128*(2*q+1)+55 = 256*q+183 by omega]
    exact case256_183 q

private lemma case256_119 (q : ℕ) : good (256*q+119) := by
  unfold good stays
  rw [show (256*q+119) % 256 = 119 by omega]
  rw [calcStep (256*q+119) (384*q+179) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+179) (576*q+269) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (576*q+269) (216*q+101) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_247 (q : ℕ) : good (256*q+247) := by
  unfold good stays
  rw [show (256*q+247) % 256 = 247 by omega]
  rw [calcStep (256*q+247) (384*q+371) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+371) (576*q+557) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (576*q+557) (216*q+209) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_119 : ∀ q : ℕ, good (128*q+119) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+119 = 256*q+119 by omega]
    exact case256_119 q
  · intro q
    rw [show 128*(2*q+1)+119 = 256*q+247 by omega]
    exact case256_247 q

private lemma case64_55 : ∀ q : ℕ, good (64*q+55) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+55 = 128*q+55 by omega]
    exact case128_55 q
  · intro q
    rw [show 64*(2*q+1)+55 = 128*q+119 by omega]
    exact case128_119 q

private lemma case32_23 : ∀ q : ℕ, good (32*q+23) := by
  apply paritySplit
  · intro q
    rw [show 32*(2*q)+23 = 64*q+23 by omega]
    exact case64_23 q
  · intro q
    rw [show 32*(2*q+1)+23 = 64*q+55 by omega]
    exact case64_55 q

private lemma case16_7 : ∀ q : ℕ, good (16*q+7) := by
  apply paritySplit
  · intro q
    rw [show 16*(2*q)+7 = 32*q+7 by omega]
    exact case32_7 q
  · intro q
    rw [show 16*(2*q+1)+7 = 32*q+23 by omega]
    exact case32_23 q

private lemma case256_15 (q : ℕ) : good (256*q+15) := by
  unfold good stays
  rw [show (256*q+15) % 256 = 15 by omega]
  rw [calcStep (256*q+15) (384*q+23) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+23) (576*q+35) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+35) (864*q+53) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (864*q+53) (162*q+10) 4 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_143 (q : ℕ) : good (256*q+143) := by
  unfold good stays
  rw [show (256*q+143) % 256 = 143 by omega]
  rw [calcStep (256*q+143) (384*q+215) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+215) (576*q+323) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+323) (864*q+485) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (864*q+485) (162*q+91) 4 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_15 : ∀ q : ℕ, good (128*q+15) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+15 = 256*q+15 by omega]
    exact case256_15 q
  · intro q
    rw [show 128*(2*q+1)+15 = 256*q+143 by omega]
    exact case256_143 q

private lemma case256_79 (q : ℕ) : good (256*q+79) := by
  unfold good stays
  rw [show (256*q+79) % 256 = 79 by omega]
  rw [calcStep (256*q+79) (384*q+119) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+119) (576*q+179) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+179) (864*q+269) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (864*q+269) (324*q+101) 3 (by norm_num; omega) (by omega)]
  have h := smallStep (324*q+101) (243*q+76) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_207 (q : ℕ) : good (256*q+207) := by
  unfold good stays
  rw [show (256*q+207) % 256 = 207 by omega]
  rw [calcStep (256*q+207) (384*q+311) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+311) (576*q+467) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+467) (864*q+701) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (864*q+701) (324*q+263) 3 (by norm_num; omega) (by omega)]
  rw [calcStep (324*q+263) (486*q+395) 1 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case128_79 : ∀ q : ℕ, good (128*q+79) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+79 = 256*q+79 by omega]
    exact case256_79 q
  · intro q
    rw [show 128*(2*q+1)+79 = 256*q+207 by omega]
    exact case256_207 q

private lemma case64_15 : ∀ q : ℕ, good (64*q+15) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+15 = 128*q+15 by omega]
    exact case128_15 q
  · intro q
    rw [show 64*(2*q+1)+15 = 128*q+79 by omega]
    exact case128_79 q

private lemma case256_47 (q : ℕ) : good (256*q+47) := by
  unfold good stays
  rw [show (256*q+47) % 256 = 47 by omega]
  rw [calcStep (256*q+47) (384*q+71) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+71) (576*q+107) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+107) (864*q+161) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (864*q+161) (648*q+121) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (648*q+121) (486*q+91) 2 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case256_175 (q : ℕ) : good (256*q+175) := by
  unfold good stays
  rw [show (256*q+175) % 256 = 175 by omega]
  rw [calcStep (256*q+175) (384*q+263) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+263) (576*q+395) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+395) (864*q+593) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (864*q+593) (648*q+445) 2 (by norm_num; omega) (by omega)]
  have h := smallStep (648*q+445) (243*q+167) 3 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_47 : ∀ q : ℕ, good (128*q+47) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+47 = 256*q+47 by omega]
    exact case256_47 q
  · intro q
    rw [show 128*(2*q+1)+47 = 256*q+175 by omega]
    exact case256_175 q

private lemma case256_111 (q : ℕ) : good (256*q+111) := by
  unfold good stays
  rw [show (256*q+111) % 256 = 111 by omega]
  rw [calcStep (256*q+111) (384*q+167) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+167) (576*q+251) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+251) (864*q+377) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (864*q+377) (648*q+283) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (648*q+283) (972*q+425) 1 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case256_239 (q : ℕ) : good (256*q+239) := by
  unfold good stays
  rw [show (256*q+239) % 256 = 239 by omega]
  rw [calcStep (256*q+239) (384*q+359) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+359) (576*q+539) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+539) (864*q+809) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (864*q+809) (648*q+607) 2 (by norm_num; omega) (by omega)]
  rw [calcStep (648*q+607) (972*q+911) 1 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case128_111 : ∀ q : ℕ, good (128*q+111) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+111 = 256*q+111 by omega]
    exact case256_111 q
  · intro q
    rw [show 128*(2*q+1)+111 = 256*q+239 by omega]
    exact case256_239 q

private lemma case64_47 : ∀ q : ℕ, good (64*q+47) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+47 = 128*q+47 by omega]
    exact case128_47 q
  · intro q
    rw [show 64*(2*q+1)+47 = 128*q+111 by omega]
    exact case128_111 q

private lemma case32_15 : ∀ q : ℕ, good (32*q+15) := by
  apply paritySplit
  · intro q
    rw [show 32*(2*q)+15 = 64*q+15 by omega]
    exact case64_15 q
  · intro q
    rw [show 32*(2*q+1)+15 = 64*q+47 by omega]
    exact case64_47 q

private lemma case256_31 (q : ℕ) : good (256*q+31) := by
  unfold good stays
  rw [show (256*q+31) % 256 = 31 by omega]
  rw [calcStep (256*q+31) (384*q+47) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+47) (576*q+71) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+71) (864*q+107) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (864*q+107) (1296*q+161) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (1296*q+161) (972*q+121) 2 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case256_159 (q : ℕ) : good (256*q+159) := by
  unfold good stays
  rw [show (256*q+159) % 256 = 159 by omega]
  rw [calcStep (256*q+159) (384*q+239) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+239) (576*q+359) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+359) (864*q+539) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (864*q+539) (1296*q+809) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (1296*q+809) (972*q+607) 2 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case128_31 : ∀ q : ℕ, good (128*q+31) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+31 = 256*q+31 by omega]
    exact case256_31 q
  · intro q
    rw [show 128*(2*q+1)+31 = 256*q+159 by omega]
    exact case256_159 q

private lemma case256_95 (q : ℕ) : good (256*q+95) := by
  unfold good stays
  rw [show (256*q+95) % 256 = 95 by omega]
  rw [calcStep (256*q+95) (384*q+143) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+143) (576*q+215) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+215) (864*q+323) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (864*q+323) (1296*q+485) 1 (by norm_num; omega) (by omega)]
  have h := smallStep (1296*q+485) (243*q+91) 4 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_223 (q : ℕ) : good (256*q+223) := by
  unfold good stays
  rw [show (256*q+223) % 256 = 223 by omega]
  rw [calcStep (256*q+223) (384*q+335) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+335) (576*q+503) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+503) (864*q+755) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (864*q+755) (1296*q+1133) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (1296*q+1133) (486*q+425) 3 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case128_95 : ∀ q : ℕ, good (128*q+95) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+95 = 256*q+95 by omega]
    exact case256_95 q
  · intro q
    rw [show 128*(2*q+1)+95 = 256*q+223 by omega]
    exact case256_223 q

private lemma case64_31 : ∀ q : ℕ, good (64*q+31) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+31 = 128*q+31 by omega]
    exact case128_31 q
  · intro q
    rw [show 64*(2*q+1)+31 = 128*q+95 by omega]
    exact case128_95 q

private lemma case256_63 (q : ℕ) : good (256*q+63) := by
  unfold good stays
  rw [show (256*q+63) % 256 = 63 by omega]
  rw [calcStep (256*q+63) (384*q+95) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+95) (576*q+143) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+143) (864*q+215) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (864*q+215) (1296*q+323) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (1296*q+323) (1944*q+485) 1 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case256_191 (q : ℕ) : good (256*q+191) := by
  unfold good stays
  rw [show (256*q+191) % 256 = 191 by omega]
  rw [calcStep (256*q+191) (384*q+287) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+287) (576*q+431) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+431) (864*q+647) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (864*q+647) (1296*q+971) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (1296*q+971) (1944*q+1457) 1 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case128_63 : ∀ q : ℕ, good (128*q+63) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+63 = 256*q+63 by omega]
    exact case256_63 q
  · intro q
    rw [show 128*(2*q+1)+63 = 256*q+191 by omega]
    exact case256_191 q

private lemma case256_127 (q : ℕ) : good (256*q+127) := by
  unfold good stays
  rw [show (256*q+127) % 256 = 127 by omega]
  rw [calcStep (256*q+127) (384*q+191) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+191) (576*q+287) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+287) (864*q+431) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (864*q+431) (1296*q+647) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (1296*q+647) (1944*q+971) 1 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case256_255 (q : ℕ) : good (256*q+255) := by
  unfold good stays
  rw [show (256*q+255) % 256 = 255 by omega]
  rw [calcStep (256*q+255) (384*q+383) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (384*q+383) (576*q+575) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (576*q+575) (864*q+863) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (864*q+863) (1296*q+1295) 1 (by norm_num; omega) (by omega)]
  rw [calcStep (1296*q+1295) (1944*q+1943) 1 (by norm_num; omega) (by omega)]
  exact iff_of_true (by omega) (by decide)

private lemma case128_127 : ∀ q : ℕ, good (128*q+127) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+127 = 256*q+127 by omega]
    exact case256_127 q
  · intro q
    rw [show 128*(2*q+1)+127 = 256*q+255 by omega]
    exact case256_255 q

private lemma case64_63 : ∀ q : ℕ, good (64*q+63) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+63 = 128*q+63 by omega]
    exact case128_63 q
  · intro q
    rw [show 64*(2*q+1)+63 = 128*q+127 by omega]
    exact case128_127 q

private lemma case32_31 : ∀ q : ℕ, good (32*q+31) := by
  apply paritySplit
  · intro q
    rw [show 32*(2*q)+31 = 64*q+31 by omega]
    exact case64_31 q
  · intro q
    rw [show 32*(2*q+1)+31 = 64*q+63 by omega]
    exact case64_63 q

private lemma case16_15 : ∀ q : ℕ, good (16*q+15) := by
  apply paritySplit
  · intro q
    rw [show 16*(2*q)+15 = 32*q+15 by omega]
    exact case32_15 q
  · intro q
    rw [show 16*(2*q+1)+15 = 32*q+31 by omega]
    exact case32_31 q

private lemma case8_7 : ∀ q : ℕ, good (8*q+7) := by
  apply paritySplit
  · intro q
    rw [show 8*(2*q)+7 = 16*q+7 by omega]
    exact case16_7 q
  · intro q
    rw [show 8*(2*q+1)+7 = 16*q+15 by omega]
    exact case16_15 q

private lemma case4_3 : ∀ q : ℕ, good (4*q+3) := by
  apply paritySplit
  · intro q
    rw [show 4*(2*q)+3 = 8*q+3 by omega]
    exact case8_3 q
  · intro q
    rw [show 4*(2*q+1)+3 = 8*q+7 by omega]
    exact case8_7 q

private lemma case256_5 (q : ℕ) : good (256*q+5) := by
  unfold good stays
  rw [show (256*q+5) % 256 = 5 by omega]
  have h := smallStep (256*q+5) (192*q+4) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_133 (q : ℕ) : good (256*q+133) := by
  unfold good stays
  rw [show (256*q+133) % 256 = 133 by omega]
  have h := smallStep (256*q+133) (192*q+100) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_5 : ∀ q : ℕ, good (128*q+5) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+5 = 256*q+5 by omega]
    exact case256_5 q
  · intro q
    rw [show 128*(2*q+1)+5 = 256*q+133 by omega]
    exact case256_133 q

private lemma case256_69 (q : ℕ) : good (256*q+69) := by
  unfold good stays
  rw [show (256*q+69) % 256 = 69 by omega]
  have h := smallStep (256*q+69) (192*q+52) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_197 (q : ℕ) : good (256*q+197) := by
  unfold good stays
  rw [show (256*q+197) % 256 = 197 by omega]
  have h := smallStep (256*q+197) (192*q+148) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_69 : ∀ q : ℕ, good (128*q+69) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+69 = 256*q+69 by omega]
    exact case256_69 q
  · intro q
    rw [show 128*(2*q+1)+69 = 256*q+197 by omega]
    exact case256_197 q

private lemma case64_5 : ∀ q : ℕ, good (64*q+5) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+5 = 128*q+5 by omega]
    exact case128_5 q
  · intro q
    rw [show 64*(2*q+1)+5 = 128*q+69 by omega]
    exact case128_69 q

private lemma case256_37 (q : ℕ) : good (256*q+37) := by
  unfold good stays
  rw [show (256*q+37) % 256 = 37 by omega]
  have h := smallStep (256*q+37) (192*q+28) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_165 (q : ℕ) : good (256*q+165) := by
  unfold good stays
  rw [show (256*q+165) % 256 = 165 by omega]
  have h := smallStep (256*q+165) (192*q+124) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_37 : ∀ q : ℕ, good (128*q+37) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+37 = 256*q+37 by omega]
    exact case256_37 q
  · intro q
    rw [show 128*(2*q+1)+37 = 256*q+165 by omega]
    exact case256_165 q

private lemma case256_101 (q : ℕ) : good (256*q+101) := by
  unfold good stays
  rw [show (256*q+101) % 256 = 101 by omega]
  have h := smallStep (256*q+101) (192*q+76) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_229 (q : ℕ) : good (256*q+229) := by
  unfold good stays
  rw [show (256*q+229) % 256 = 229 by omega]
  have h := smallStep (256*q+229) (192*q+172) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_101 : ∀ q : ℕ, good (128*q+101) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+101 = 256*q+101 by omega]
    exact case256_101 q
  · intro q
    rw [show 128*(2*q+1)+101 = 256*q+229 by omega]
    exact case256_229 q

private lemma case64_37 : ∀ q : ℕ, good (64*q+37) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+37 = 128*q+37 by omega]
    exact case128_37 q
  · intro q
    rw [show 64*(2*q+1)+37 = 128*q+101 by omega]
    exact case128_101 q

private lemma case32_5 : ∀ q : ℕ, good (32*q+5) := by
  apply paritySplit
  · intro q
    rw [show 32*(2*q)+5 = 64*q+5 by omega]
    exact case64_5 q
  · intro q
    rw [show 32*(2*q+1)+5 = 64*q+37 by omega]
    exact case64_37 q

private lemma case256_21 (q : ℕ) : good (256*q+21) := by
  unfold good stays
  rw [show (256*q+21) % 256 = 21 by omega]
  have h := smallStep (256*q+21) (192*q+16) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_149 (q : ℕ) : good (256*q+149) := by
  unfold good stays
  rw [show (256*q+149) % 256 = 149 by omega]
  have h := smallStep (256*q+149) (192*q+112) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_21 : ∀ q : ℕ, good (128*q+21) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+21 = 256*q+21 by omega]
    exact case256_21 q
  · intro q
    rw [show 128*(2*q+1)+21 = 256*q+149 by omega]
    exact case256_149 q

private lemma case256_85 (q : ℕ) : good (256*q+85) := by
  unfold good stays
  rw [show (256*q+85) % 256 = 85 by omega]
  have h := smallStep (256*q+85) (192*q+64) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_213 (q : ℕ) : good (256*q+213) := by
  unfold good stays
  rw [show (256*q+213) % 256 = 213 by omega]
  have h := smallStep (256*q+213) (192*q+160) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_85 : ∀ q : ℕ, good (128*q+85) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+85 = 256*q+85 by omega]
    exact case256_85 q
  · intro q
    rw [show 128*(2*q+1)+85 = 256*q+213 by omega]
    exact case256_213 q

private lemma case64_21 : ∀ q : ℕ, good (64*q+21) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+21 = 128*q+21 by omega]
    exact case128_21 q
  · intro q
    rw [show 64*(2*q+1)+21 = 128*q+85 by omega]
    exact case128_85 q

private lemma case256_53 (q : ℕ) : good (256*q+53) := by
  unfold good stays
  rw [show (256*q+53) % 256 = 53 by omega]
  have h := smallStep (256*q+53) (192*q+40) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_181 (q : ℕ) : good (256*q+181) := by
  unfold good stays
  rw [show (256*q+181) % 256 = 181 by omega]
  have h := smallStep (256*q+181) (192*q+136) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_53 : ∀ q : ℕ, good (128*q+53) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+53 = 256*q+53 by omega]
    exact case256_53 q
  · intro q
    rw [show 128*(2*q+1)+53 = 256*q+181 by omega]
    exact case256_181 q

private lemma case256_117 (q : ℕ) : good (256*q+117) := by
  unfold good stays
  rw [show (256*q+117) % 256 = 117 by omega]
  have h := smallStep (256*q+117) (192*q+88) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_245 (q : ℕ) : good (256*q+245) := by
  unfold good stays
  rw [show (256*q+245) % 256 = 245 by omega]
  have h := smallStep (256*q+245) (192*q+184) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_117 : ∀ q : ℕ, good (128*q+117) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+117 = 256*q+117 by omega]
    exact case256_117 q
  · intro q
    rw [show 128*(2*q+1)+117 = 256*q+245 by omega]
    exact case256_245 q

private lemma case64_53 : ∀ q : ℕ, good (64*q+53) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+53 = 128*q+53 by omega]
    exact case128_53 q
  · intro q
    rw [show 64*(2*q+1)+53 = 128*q+117 by omega]
    exact case128_117 q

private lemma case32_21 : ∀ q : ℕ, good (32*q+21) := by
  apply paritySplit
  · intro q
    rw [show 32*(2*q)+21 = 64*q+21 by omega]
    exact case64_21 q
  · intro q
    rw [show 32*(2*q+1)+21 = 64*q+53 by omega]
    exact case64_53 q

private lemma case16_5 : ∀ q : ℕ, good (16*q+5) := by
  apply paritySplit
  · intro q
    rw [show 16*(2*q)+5 = 32*q+5 by omega]
    exact case32_5 q
  · intro q
    rw [show 16*(2*q+1)+5 = 32*q+21 by omega]
    exact case32_21 q

private lemma case256_13 (q : ℕ) : good (256*q+13) := by
  unfold good stays
  rw [show (256*q+13) % 256 = 13 by omega]
  have h := smallStep (256*q+13) (192*q+10) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_141 (q : ℕ) : good (256*q+141) := by
  unfold good stays
  rw [show (256*q+141) % 256 = 141 by omega]
  have h := smallStep (256*q+141) (192*q+106) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_13 : ∀ q : ℕ, good (128*q+13) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+13 = 256*q+13 by omega]
    exact case256_13 q
  · intro q
    rw [show 128*(2*q+1)+13 = 256*q+141 by omega]
    exact case256_141 q

private lemma case256_77 (q : ℕ) : good (256*q+77) := by
  unfold good stays
  rw [show (256*q+77) % 256 = 77 by omega]
  have h := smallStep (256*q+77) (192*q+58) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_205 (q : ℕ) : good (256*q+205) := by
  unfold good stays
  rw [show (256*q+205) % 256 = 205 by omega]
  have h := smallStep (256*q+205) (192*q+154) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_77 : ∀ q : ℕ, good (128*q+77) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+77 = 256*q+77 by omega]
    exact case256_77 q
  · intro q
    rw [show 128*(2*q+1)+77 = 256*q+205 by omega]
    exact case256_205 q

private lemma case64_13 : ∀ q : ℕ, good (64*q+13) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+13 = 128*q+13 by omega]
    exact case128_13 q
  · intro q
    rw [show 64*(2*q+1)+13 = 128*q+77 by omega]
    exact case128_77 q

private lemma case256_45 (q : ℕ) : good (256*q+45) := by
  unfold good stays
  rw [show (256*q+45) % 256 = 45 by omega]
  have h := smallStep (256*q+45) (192*q+34) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_173 (q : ℕ) : good (256*q+173) := by
  unfold good stays
  rw [show (256*q+173) % 256 = 173 by omega]
  have h := smallStep (256*q+173) (192*q+130) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_45 : ∀ q : ℕ, good (128*q+45) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+45 = 256*q+45 by omega]
    exact case256_45 q
  · intro q
    rw [show 128*(2*q+1)+45 = 256*q+173 by omega]
    exact case256_173 q

private lemma case256_109 (q : ℕ) : good (256*q+109) := by
  unfold good stays
  rw [show (256*q+109) % 256 = 109 by omega]
  have h := smallStep (256*q+109) (192*q+82) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_237 (q : ℕ) : good (256*q+237) := by
  unfold good stays
  rw [show (256*q+237) % 256 = 237 by omega]
  have h := smallStep (256*q+237) (192*q+178) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_109 : ∀ q : ℕ, good (128*q+109) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+109 = 256*q+109 by omega]
    exact case256_109 q
  · intro q
    rw [show 128*(2*q+1)+109 = 256*q+237 by omega]
    exact case256_237 q

private lemma case64_45 : ∀ q : ℕ, good (64*q+45) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+45 = 128*q+45 by omega]
    exact case128_45 q
  · intro q
    rw [show 64*(2*q+1)+45 = 128*q+109 by omega]
    exact case128_109 q

private lemma case32_13 : ∀ q : ℕ, good (32*q+13) := by
  apply paritySplit
  · intro q
    rw [show 32*(2*q)+13 = 64*q+13 by omega]
    exact case64_13 q
  · intro q
    rw [show 32*(2*q+1)+13 = 64*q+45 by omega]
    exact case64_45 q

private lemma case256_29 (q : ℕ) : good (256*q+29) := by
  unfold good stays
  rw [show (256*q+29) % 256 = 29 by omega]
  have h := smallStep (256*q+29) (192*q+22) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_157 (q : ℕ) : good (256*q+157) := by
  unfold good stays
  rw [show (256*q+157) % 256 = 157 by omega]
  have h := smallStep (256*q+157) (192*q+118) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_29 : ∀ q : ℕ, good (128*q+29) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+29 = 256*q+29 by omega]
    exact case256_29 q
  · intro q
    rw [show 128*(2*q+1)+29 = 256*q+157 by omega]
    exact case256_157 q

private lemma case256_93 (q : ℕ) : good (256*q+93) := by
  unfold good stays
  rw [show (256*q+93) % 256 = 93 by omega]
  have h := smallStep (256*q+93) (192*q+70) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_221 (q : ℕ) : good (256*q+221) := by
  unfold good stays
  rw [show (256*q+221) % 256 = 221 by omega]
  have h := smallStep (256*q+221) (192*q+166) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_93 : ∀ q : ℕ, good (128*q+93) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+93 = 256*q+93 by omega]
    exact case256_93 q
  · intro q
    rw [show 128*(2*q+1)+93 = 256*q+221 by omega]
    exact case256_221 q

private lemma case64_29 : ∀ q : ℕ, good (64*q+29) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+29 = 128*q+29 by omega]
    exact case128_29 q
  · intro q
    rw [show 64*(2*q+1)+29 = 128*q+93 by omega]
    exact case128_93 q

private lemma case256_61 (q : ℕ) : good (256*q+61) := by
  unfold good stays
  rw [show (256*q+61) % 256 = 61 by omega]
  have h := smallStep (256*q+61) (192*q+46) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_189 (q : ℕ) : good (256*q+189) := by
  unfold good stays
  rw [show (256*q+189) % 256 = 189 by omega]
  have h := smallStep (256*q+189) (192*q+142) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_61 : ∀ q : ℕ, good (128*q+61) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+61 = 256*q+61 by omega]
    exact case256_61 q
  · intro q
    rw [show 128*(2*q+1)+61 = 256*q+189 by omega]
    exact case256_189 q

private lemma case256_125 (q : ℕ) : good (256*q+125) := by
  unfold good stays
  rw [show (256*q+125) % 256 = 125 by omega]
  have h := smallStep (256*q+125) (192*q+94) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_253 (q : ℕ) : good (256*q+253) := by
  unfold good stays
  rw [show (256*q+253) % 256 = 253 by omega]
  have h := smallStep (256*q+253) (192*q+190) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_125 : ∀ q : ℕ, good (128*q+125) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+125 = 256*q+125 by omega]
    exact case256_125 q
  · intro q
    rw [show 128*(2*q+1)+125 = 256*q+253 by omega]
    exact case256_253 q

private lemma case64_61 : ∀ q : ℕ, good (64*q+61) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+61 = 128*q+61 by omega]
    exact case128_61 q
  · intro q
    rw [show 64*(2*q+1)+61 = 128*q+125 by omega]
    exact case128_125 q

private lemma case32_29 : ∀ q : ℕ, good (32*q+29) := by
  apply paritySplit
  · intro q
    rw [show 32*(2*q)+29 = 64*q+29 by omega]
    exact case64_29 q
  · intro q
    rw [show 32*(2*q+1)+29 = 64*q+61 by omega]
    exact case64_61 q

private lemma case16_13 : ∀ q : ℕ, good (16*q+13) := by
  apply paritySplit
  · intro q
    rw [show 16*(2*q)+13 = 32*q+13 by omega]
    exact case32_13 q
  · intro q
    rw [show 16*(2*q+1)+13 = 32*q+29 by omega]
    exact case32_29 q

private lemma case8_5 : ∀ q : ℕ, good (8*q+5) := by
  apply paritySplit
  · intro q
    rw [show 8*(2*q)+5 = 16*q+5 by omega]
    exact case16_5 q
  · intro q
    rw [show 8*(2*q+1)+5 = 16*q+13 by omega]
    exact case16_13 q

private lemma case256_9 (q : ℕ) : good (256*q+9) := by
  unfold good stays
  rw [show (256*q+9) % 256 = 9 by omega]
  have h := smallStep (256*q+9) (192*q+7) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_137 (q : ℕ) : good (256*q+137) := by
  unfold good stays
  rw [show (256*q+137) % 256 = 137 by omega]
  have h := smallStep (256*q+137) (192*q+103) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_9 : ∀ q : ℕ, good (128*q+9) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+9 = 256*q+9 by omega]
    exact case256_9 q
  · intro q
    rw [show 128*(2*q+1)+9 = 256*q+137 by omega]
    exact case256_137 q

private lemma case256_73 (q : ℕ) : good (256*q+73) := by
  unfold good stays
  rw [show (256*q+73) % 256 = 73 by omega]
  have h := smallStep (256*q+73) (192*q+55) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_201 (q : ℕ) : good (256*q+201) := by
  unfold good stays
  rw [show (256*q+201) % 256 = 201 by omega]
  have h := smallStep (256*q+201) (192*q+151) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_73 : ∀ q : ℕ, good (128*q+73) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+73 = 256*q+73 by omega]
    exact case256_73 q
  · intro q
    rw [show 128*(2*q+1)+73 = 256*q+201 by omega]
    exact case256_201 q

private lemma case64_9 : ∀ q : ℕ, good (64*q+9) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+9 = 128*q+9 by omega]
    exact case128_9 q
  · intro q
    rw [show 64*(2*q+1)+9 = 128*q+73 by omega]
    exact case128_73 q

private lemma case256_41 (q : ℕ) : good (256*q+41) := by
  unfold good stays
  rw [show (256*q+41) % 256 = 41 by omega]
  have h := smallStep (256*q+41) (192*q+31) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_169 (q : ℕ) : good (256*q+169) := by
  unfold good stays
  rw [show (256*q+169) % 256 = 169 by omega]
  have h := smallStep (256*q+169) (192*q+127) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_41 : ∀ q : ℕ, good (128*q+41) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+41 = 256*q+41 by omega]
    exact case256_41 q
  · intro q
    rw [show 128*(2*q+1)+41 = 256*q+169 by omega]
    exact case256_169 q

private lemma case256_105 (q : ℕ) : good (256*q+105) := by
  unfold good stays
  rw [show (256*q+105) % 256 = 105 by omega]
  have h := smallStep (256*q+105) (192*q+79) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_233 (q : ℕ) : good (256*q+233) := by
  unfold good stays
  rw [show (256*q+233) % 256 = 233 by omega]
  have h := smallStep (256*q+233) (192*q+175) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_105 : ∀ q : ℕ, good (128*q+105) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+105 = 256*q+105 by omega]
    exact case256_105 q
  · intro q
    rw [show 128*(2*q+1)+105 = 256*q+233 by omega]
    exact case256_233 q

private lemma case64_41 : ∀ q : ℕ, good (64*q+41) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+41 = 128*q+41 by omega]
    exact case128_41 q
  · intro q
    rw [show 64*(2*q+1)+41 = 128*q+105 by omega]
    exact case128_105 q

private lemma case32_9 : ∀ q : ℕ, good (32*q+9) := by
  apply paritySplit
  · intro q
    rw [show 32*(2*q)+9 = 64*q+9 by omega]
    exact case64_9 q
  · intro q
    rw [show 32*(2*q+1)+9 = 64*q+41 by omega]
    exact case64_41 q

private lemma case256_25 (q : ℕ) : good (256*q+25) := by
  unfold good stays
  rw [show (256*q+25) % 256 = 25 by omega]
  have h := smallStep (256*q+25) (192*q+19) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_153 (q : ℕ) : good (256*q+153) := by
  unfold good stays
  rw [show (256*q+153) % 256 = 153 by omega]
  have h := smallStep (256*q+153) (192*q+115) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_25 : ∀ q : ℕ, good (128*q+25) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+25 = 256*q+25 by omega]
    exact case256_25 q
  · intro q
    rw [show 128*(2*q+1)+25 = 256*q+153 by omega]
    exact case256_153 q

private lemma case256_89 (q : ℕ) : good (256*q+89) := by
  unfold good stays
  rw [show (256*q+89) % 256 = 89 by omega]
  have h := smallStep (256*q+89) (192*q+67) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_217 (q : ℕ) : good (256*q+217) := by
  unfold good stays
  rw [show (256*q+217) % 256 = 217 by omega]
  have h := smallStep (256*q+217) (192*q+163) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_89 : ∀ q : ℕ, good (128*q+89) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+89 = 256*q+89 by omega]
    exact case256_89 q
  · intro q
    rw [show 128*(2*q+1)+89 = 256*q+217 by omega]
    exact case256_217 q

private lemma case64_25 : ∀ q : ℕ, good (64*q+25) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+25 = 128*q+25 by omega]
    exact case128_25 q
  · intro q
    rw [show 64*(2*q+1)+25 = 128*q+89 by omega]
    exact case128_89 q

private lemma case256_57 (q : ℕ) : good (256*q+57) := by
  unfold good stays
  rw [show (256*q+57) % 256 = 57 by omega]
  have h := smallStep (256*q+57) (192*q+43) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_185 (q : ℕ) : good (256*q+185) := by
  unfold good stays
  rw [show (256*q+185) % 256 = 185 by omega]
  have h := smallStep (256*q+185) (192*q+139) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_57 : ∀ q : ℕ, good (128*q+57) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+57 = 256*q+57 by omega]
    exact case256_57 q
  · intro q
    rw [show 128*(2*q+1)+57 = 256*q+185 by omega]
    exact case256_185 q

private lemma case256_121 (q : ℕ) : good (256*q+121) := by
  unfold good stays
  rw [show (256*q+121) % 256 = 121 by omega]
  have h := smallStep (256*q+121) (192*q+91) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_249 (q : ℕ) : good (256*q+249) := by
  unfold good stays
  rw [show (256*q+249) % 256 = 249 by omega]
  have h := smallStep (256*q+249) (192*q+187) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_121 : ∀ q : ℕ, good (128*q+121) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+121 = 256*q+121 by omega]
    exact case256_121 q
  · intro q
    rw [show 128*(2*q+1)+121 = 256*q+249 by omega]
    exact case256_249 q

private lemma case64_57 : ∀ q : ℕ, good (64*q+57) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+57 = 128*q+57 by omega]
    exact case128_57 q
  · intro q
    rw [show 64*(2*q+1)+57 = 128*q+121 by omega]
    exact case128_121 q

private lemma case32_25 : ∀ q : ℕ, good (32*q+25) := by
  apply paritySplit
  · intro q
    rw [show 32*(2*q)+25 = 64*q+25 by omega]
    exact case64_25 q
  · intro q
    rw [show 32*(2*q+1)+25 = 64*q+57 by omega]
    exact case64_57 q

private lemma case16_9 : ∀ q : ℕ, good (16*q+9) := by
  apply paritySplit
  · intro q
    rw [show 16*(2*q)+9 = 32*q+9 by omega]
    exact case32_9 q
  · intro q
    rw [show 16*(2*q+1)+9 = 32*q+25 by omega]
    exact case32_25 q

private lemma case256_17 (q : ℕ) : good (256*q+17) := by
  unfold good stays
  rw [show (256*q+17) % 256 = 17 by omega]
  have h := smallStep (256*q+17) (192*q+13) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_145 (q : ℕ) : good (256*q+145) := by
  unfold good stays
  rw [show (256*q+145) % 256 = 145 by omega]
  have h := smallStep (256*q+145) (192*q+109) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_17 : ∀ q : ℕ, good (128*q+17) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+17 = 256*q+17 by omega]
    exact case256_17 q
  · intro q
    rw [show 128*(2*q+1)+17 = 256*q+145 by omega]
    exact case256_145 q

private lemma case256_81 (q : ℕ) : good (256*q+81) := by
  unfold good stays
  rw [show (256*q+81) % 256 = 81 by omega]
  have h := smallStep (256*q+81) (192*q+61) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_209 (q : ℕ) : good (256*q+209) := by
  unfold good stays
  rw [show (256*q+209) % 256 = 209 by omega]
  have h := smallStep (256*q+209) (192*q+157) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_81 : ∀ q : ℕ, good (128*q+81) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+81 = 256*q+81 by omega]
    exact case256_81 q
  · intro q
    rw [show 128*(2*q+1)+81 = 256*q+209 by omega]
    exact case256_209 q

private lemma case64_17 : ∀ q : ℕ, good (64*q+17) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+17 = 128*q+17 by omega]
    exact case128_17 q
  · intro q
    rw [show 64*(2*q+1)+17 = 128*q+81 by omega]
    exact case128_81 q

private lemma case256_49 (q : ℕ) : good (256*q+49) := by
  unfold good stays
  rw [show (256*q+49) % 256 = 49 by omega]
  have h := smallStep (256*q+49) (192*q+37) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_177 (q : ℕ) : good (256*q+177) := by
  unfold good stays
  rw [show (256*q+177) % 256 = 177 by omega]
  have h := smallStep (256*q+177) (192*q+133) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_49 : ∀ q : ℕ, good (128*q+49) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+49 = 256*q+49 by omega]
    exact case256_49 q
  · intro q
    rw [show 128*(2*q+1)+49 = 256*q+177 by omega]
    exact case256_177 q

private lemma case256_113 (q : ℕ) : good (256*q+113) := by
  unfold good stays
  rw [show (256*q+113) % 256 = 113 by omega]
  have h := smallStep (256*q+113) (192*q+85) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_241 (q : ℕ) : good (256*q+241) := by
  unfold good stays
  rw [show (256*q+241) % 256 = 241 by omega]
  have h := smallStep (256*q+241) (192*q+181) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_113 : ∀ q : ℕ, good (128*q+113) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+113 = 256*q+113 by omega]
    exact case256_113 q
  · intro q
    rw [show 128*(2*q+1)+113 = 256*q+241 by omega]
    exact case256_241 q

private lemma case64_49 : ∀ q : ℕ, good (64*q+49) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+49 = 128*q+49 by omega]
    exact case128_49 q
  · intro q
    rw [show 64*(2*q+1)+49 = 128*q+113 by omega]
    exact case128_113 q

private lemma case32_17 : ∀ q : ℕ, good (32*q+17) := by
  apply paritySplit
  · intro q
    rw [show 32*(2*q)+17 = 64*q+17 by omega]
    exact case64_17 q
  · intro q
    rw [show 32*(2*q+1)+17 = 64*q+49 by omega]
    exact case64_49 q

private lemma case256_33 (q : ℕ) : good (256*q+33) := by
  unfold good stays
  rw [show (256*q+33) % 256 = 33 by omega]
  have h := smallStep (256*q+33) (192*q+25) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_161 (q : ℕ) : good (256*q+161) := by
  unfold good stays
  rw [show (256*q+161) % 256 = 161 by omega]
  have h := smallStep (256*q+161) (192*q+121) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_33 : ∀ q : ℕ, good (128*q+33) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+33 = 256*q+33 by omega]
    exact case256_33 q
  · intro q
    rw [show 128*(2*q+1)+33 = 256*q+161 by omega]
    exact case256_161 q

private lemma case256_97 (q : ℕ) : good (256*q+97) := by
  unfold good stays
  rw [show (256*q+97) % 256 = 97 by omega]
  have h := smallStep (256*q+97) (192*q+73) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_225 (q : ℕ) : good (256*q+225) := by
  unfold good stays
  rw [show (256*q+225) % 256 = 225 by omega]
  have h := smallStep (256*q+225) (192*q+169) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_97 : ∀ q : ℕ, good (128*q+97) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+97 = 256*q+97 by omega]
    exact case256_97 q
  · intro q
    rw [show 128*(2*q+1)+97 = 256*q+225 by omega]
    exact case256_225 q

private lemma case64_33 : ∀ q : ℕ, good (64*q+33) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+33 = 128*q+33 by omega]
    exact case128_33 q
  · intro q
    rw [show 64*(2*q+1)+33 = 128*q+97 by omega]
    exact case128_97 q

private lemma case256_65 (q : ℕ) : good (256*q+65) := by
  unfold good stays
  rw [show (256*q+65) % 256 = 65 by omega]
  have h := smallStep (256*q+65) (192*q+49) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_193 (q : ℕ) : good (256*q+193) := by
  unfold good stays
  rw [show (256*q+193) % 256 = 193 by omega]
  have h := smallStep (256*q+193) (192*q+145) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_65 : ∀ q : ℕ, good (128*q+65) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+65 = 256*q+65 by omega]
    exact case256_65 q
  · intro q
    rw [show 128*(2*q+1)+65 = 256*q+193 by omega]
    exact case256_193 q

private lemma case256_129 (q : ℕ) : good (256*q+129) := by
  unfold good stays
  rw [show (256*q+129) % 256 = 129 by omega]
  have h := smallStep (256*q+129) (192*q+97) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case256_257 (q : ℕ) : good (256*q+257) := by
  unfold good stays
  rw [show (256*q+257) % 256 = 1 by omega]
  have h := smallStep (256*q+257) (192*q+193) 2 (by norm_num; omega)
  constructor
  · intro hs
    exfalso
    omega
  · intro hmem
    exact absurd hmem (by decide)

private lemma case128_129 : ∀ q : ℕ, good (128*q+129) := by
  apply paritySplit
  · intro q
    rw [show 128*(2*q)+129 = 256*q+129 by omega]
    exact case256_129 q
  · intro q
    rw [show 128*(2*q+1)+129 = 256*q+257 by omega]
    exact case256_257 q

private lemma case64_65 : ∀ q : ℕ, good (64*q+65) := by
  apply paritySplit
  · intro q
    rw [show 64*(2*q)+65 = 128*q+65 by omega]
    exact case128_65 q
  · intro q
    rw [show 64*(2*q+1)+65 = 128*q+129 by omega]
    exact case128_129 q

private lemma case32_33 : ∀ q : ℕ, good (32*q+33) := by
  apply paritySplit
  · intro q
    rw [show 32*(2*q)+33 = 64*q+33 by omega]
    exact case64_33 q
  · intro q
    rw [show 32*(2*q+1)+33 = 64*q+65 by omega]
    exact case64_65 q

private lemma case16_17 : ∀ q : ℕ, good (16*q+17) := by
  apply paritySplit
  · intro q
    rw [show 16*(2*q)+17 = 32*q+17 by omega]
    exact case32_17 q
  · intro q
    rw [show 16*(2*q+1)+17 = 32*q+33 by omega]
    exact case32_33 q

private lemma case8_9 : ∀ q : ℕ, good (8*q+9) := by
  apply paritySplit
  · intro q
    rw [show 8*(2*q)+9 = 16*q+9 by omega]
    exact case16_9 q
  · intro q
    rw [show 8*(2*q+1)+9 = 16*q+17 by omega]
    exact case16_17 q

private lemma case4_5 : ∀ q : ℕ, good (4*q+5) := by
  apply paritySplit
  · intro q
    rw [show 4*(2*q)+5 = 8*q+5 by omega]
    exact case8_5 q
  · intro q
    rw [show 4*(2*q+1)+5 = 8*q+9 by omega]
    exact case8_9 q

private lemma case2_3 : ∀ q : ℕ, good (2*q+3) := by
  apply paritySplit
  · intro q
    rw [show 2*(2*q)+3 = 4*q+3 by omega]
    exact case4_3 q
  · intro q
    rw [show 2*(2*q+1)+3 = 4*q+5 by omega]
    exact case4_5 q

theorem OMA.solution : type_of% @OMA.S_oeis_a324248_c2.main := by
  intro n hn ho
  have hg : good n := by
    obtain ⟨q, rfl⟩ : ∃ q, n = 2*q+3 := ⟨(n-3)/2, by omega⟩
    exact case2_3 q
  have test : (∀ j : ℕ, j ≤ 5 → n ≤ step^[j] n) ↔ n % 256 ∈ residues := by
    refine Iff.trans ?_ hg
    constructor
    · intro h
      exact ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide),
        h 4 (by decide), h 5 (by decide)⟩
    · rintro ⟨a,b,c,d,e⟩ j hj
      interval_cases j
      · exact le_rfl
      · exact a
      · exact b
      · exact c
      · exact d
      · exact e
  refine ⟨test, fun hc => ?_⟩
  constructor
  · rintro ⟨k,hk,_,hmin⟩
    exact test.mp fun j hj => hmin j (by omega)
  · intro hr
    obtain ⟨t,ht⟩ := hc n ho
    have ex : ∃ k : ℕ, step^[k] n < n := ⟨t, by rw [ht]; exact hn⟩
    refine ⟨Nat.find ex, ?_, Nat.find_spec ex, ?_⟩
    · exact lt_of_not_ge fun h => (Nat.not_lt_of_ge (test.mpr hr _ h)) (Nat.find_spec ex)
    · intro j hj
      exact le_of_not_gt (Nat.find_min ex hj)
