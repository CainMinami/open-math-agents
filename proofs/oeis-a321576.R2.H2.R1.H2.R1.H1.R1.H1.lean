import OMAReductions.R_oeis_a321576_R2_H2_R1_H2_R1_H1_R1

-- Step oeis-a321576.R2.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a321576.R2.H2.R1.H2.R1.H1.R1
-- Credit: @damred


-- A structurally recursive prefix of the usual least-factor computation.
private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, d => Nat.minFacAux n d
  | t+1, d => if n < d*d then n else if d ∣ n then d else trial n t (d+2)

private theorem trial_eq (n t d : ℕ) : trial n t d = Nat.minFacAux n d := by
  induction t generalizing d with
  | zero => rfl
  | succ t ih =>
    rw [trial, Nat.minFacAux, ih]

private def least (n : ℕ) := if 2 ∣ n then 2 else trial n 25 3

private theorem least_eq (n : ℕ) : least n = n.minFac := by
  rw [least, Nat.minFac, trial_eq]

-- Candidate divisors from OEIS A005420, https://oeis.org/A005420/b005420.txt.
-- Only divisibility is used, and it is checked below.
private def witness : ℕ → ℕ
  | 307 => 112177476474470525577861298937835338545723093134076373561
  | 311 => 294803681348959296477194164064643062187559537539328375831
  | 313 => 26693012026551688286164949958620483258358551879
  | 317 => 9815639231755686605031317440031161584572466128599
  | 331 => 298542624980197463613767215333569428005686468835821253721796682625551919
  | 337 => 78778047326466742993612420842416198311394008068822475527239136925369
  | 347 => 20270345302545987116040069442814496729341666112096057885992643120463337596490211193
  | 349 => 18555393648630683868229284313709360336855095474246691696225599
  | 353 => 6725414756111955781503880188940925566051960039574573675843402666863
  | 359 => 100361196281293745682520861860411315001
  | 367 => 19755740081951910036006278827509875120092863638283602681
  | 373 => 752440346497356983142327449546457327748644897934114291899411428982990336039662496766303354959577078458241
  | 379 => 6809649408891001685768937590233308625949604176033855796938978177320539702698633946720428389517879894953
  | 383 => 240522700235167893496900256599634325263
  | 389 => 4684435266636161232578932847604331726884269415306219621279642876954933236537677535849040755779223719
  | 397 => 6597485910270326519900042655193
  | 401 => 4743358775443804666040010704534780418840545962266329593
  | 409 => 3881196575913244673719425770871246487895686937951690944453838586764072695131586617955811936945129
  | 419 => 29919490848598531825060153417921002916701815927
  | 421 => 8819779591697258388298117725624832271141577326602771028307143781815455970700534027206522451123308835472505327249
  | 431 => 1807482391092819529831423005040763105191863029850140579776353298087457
  | 433 => 270704078857734344240200528055897595961633472511075822112527121
  | 439 => 873880146833642190373525520936770796845382029997855219402285283144955696825577908510162169
  | 443 => 123219439267346362049744425289349676468781136823956005602631224069302162695430546376768705960936201429580820215522273
  | 449 => 89396693392545895668303801721053258296972567022618106513441
  | _ => 1

-- If d were 1 modulo p*q, then p*q would divide the gcd.
-- The resulting cofactor b bounds q even though q has no given upper bound.
private def valid (p : ℕ) : Bool :=
  let d := witness p
  let g := Nat.gcd (2^p - 2) (d - 1)
  let b := g / p
  decide (1 ≤ d) && decide (d ∣ 2^p - 1) && (g == p*b) && decide (0 < b) &&
    (List.range' 2 b).all (fun q => !(decide (q ∣ b)) || ((2^q - 1) % p != 1 % p))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem verified : (List.range' 301 150).all
    (fun p => (least p != p) || valid p) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a321576_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro p q lo hi hp hq _ h₁ h₂
  have mem : p ∈ List.range' 301 150 :=
    List.mem_range'.mpr ⟨p-301, by omega, by omega⟩
  have h := List.all_eq_true.mp verified p mem
  simp only [least_eq, hp.minFac_eq, bne_self_eq_false, Bool.false_or,
    valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hpos, hd⟩, hg⟩, hb⟩, tests⟩ := h
  have large : 2 ≤ 2^p := by
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hp.pos
  refine ⟨witness p, ?_, ?_⟩
  · have hm := (Nat.modEq_iff_dvd' (show 1 ≤ 2^p by omega)).mpr hd
    rw [pow_mul]
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow q (2^p) (by omega))).mp
    simpa only [one_pow] using hm.pow q
  intro bad
  have hdiv := (Nat.modEq_iff_dvd' (show 1 ≤ 2^p - 1 by omega)).mp h₁.symm
  rw [Nat.sub_sub] at hdiv
  have hgcd := Nat.dvd_gcd hdiv ((Nat.modEq_iff_dvd' hpos).mp bad.symm)
  rw [hg] at hgcd
  have hqdiv := Nat.dvd_of_mul_dvd_mul_left hp.pos hgcd
  have hle := Nat.le_of_dvd hb hqdiv
  have htwo := hq.two_le
  have hn := List.all_eq_true.mp tests q
    (List.mem_range'.mpr ⟨q-2, by omega, by omega⟩)
  have he : (2^q - 1) % p = 1 % p := h₂.of_dvd (Nat.dvd_mul_right p q)
  simp [hqdiv, he] at hn
