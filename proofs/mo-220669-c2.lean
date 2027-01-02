import OMAStatements.S_mo_220669_c2

open OMA.S_mo_220669_c2 Finset

namespace BaseExtension

variable {k : ℕ} {p a q r : Fin k → ℕ}

lemma digitQuot_eq (x y : ℕ) (hy : 0 < y) : digitQuot x y = x / y := by
  let z := x + 2
  have hq : x / y + 1 < z := by have := Nat.div_le_self x y; unfold z; omega
  have hr : x % y + 1 ≤ y := Nat.mod_lt x hy
  have hz : 1 ≤ y * z := by unfold z; nlinarith
  have hu : x % y * z + x / y < y * z - 1 := by
    have := Nat.mul_le_mul_right z hr
    rw [Nat.add_mul, one_mul] at this
    omega
  have he : x * z = x % y * z + x / y + (y * z - 1) * (x / y) := by
    have := congrArg (· * z) (Nat.mod_add_div x y)
    have h1 := Nat.mul_le_mul_right (x / y) hz
    rw [one_mul] at h1
    rw [Nat.sub_mul, one_mul, add_assoc, Nat.add_sub_of_le h1]
    nlinarith
  change x * z % (y * z - 1) % z = _
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (by omega : x / y < z)]

lemma row_eq (x b j : ℕ) : row x b j = x ^ (b ^ j) := by
  induction j with
  | zero => simp [row]
  | succ j ih => rw [row, ih, pow_succ b, pow_mul]

lemma table_eq (x b : ℕ) (hb : 2 ≤ b) (n j e : ℕ) (he : e < b ^ n) :
    lookupPow x b n j e = (x ^ (b ^ j)) ^ e := by
  induction n generalizing j e with
  | zero =>
    rw [pow_zero] at he
    have : e = 0 := by omega
    simp [this, lookupPow]
  | succ n ih =>
    rw [pow_succ] at he
    rw [lookupPow, digitQuot_eq _ _ (by omega), row_eq,
      ih _ _ ((Nat.div_lt_iff_lt_mul (by omega)).mpr he),
      pow_succ b j, pow_mul, ← pow_mul (x ^ (b ^ j)) b, ← pow_add, Nat.mod_add_div]

lemma weight_eq (hq : ∀ i, 0 < q i) (i : Fin k) :
    weight q i = ∏ j ∈ univ.erase i, q j := by
  unfold weight
  rw [digitQuot_eq _ _ (hq i)]
  unfold volume
  rw [← prod_erase_mul _ _ (mem_univ i), Nat.mul_div_cancel _ (hq i)]

lemma weight_mul (hq : ∀ i, 0 < q i) (i : Fin k) : weight q i * q i = volume q := by
  rw [weight_eq hq, prod_erase_mul _ _ (mem_univ i)]
  rfl

lemma cross (hq : ∀ i, 0 < q i) {i j : Fin k} (h : j ≠ i) : q i ∣ weight q j := by
  rw [weight_eq hq]
  exact dvd_prod_of_mem q (mem_erase.mpr ⟨Ne.symm h, mem_univ i⟩)

lemma combine (hc : Pairwise (fun i j => Nat.Coprime (q i) (q j))) {x y : ℕ}
    (h : ∀ i, x ≡ y [MOD q i]) : x ≡ y [MOD volume q] := by
  unfold volume
  suffices ∀ s : Finset (Fin k), x ≡ y [MOD ∏ i ∈ s, q i] from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert i s hi ih =>
    rw [prod_insert hi]
    have hcop : Nat.Coprime (q i) (∏ j ∈ s, q j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj => hc (by rintro rfl; contradiction)
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h i, ih⟩

lemma isolate {m : ℕ} (f : Fin k → ℕ) (i : Fin k) (h : ∀ j, j ≠ i → m ∣ f j) :
    ∑ j, f j ≡ f i [MOD m] := by
  rw [← add_sum_erase _ _ (mem_univ i)]
  have hz : ∑ j ∈ univ.erase i, f j ≡ 0 [MOD m] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_sum fun j hj => h j (mem_erase.mp hj).1)
  simpa using (Nat.ModEq.refl (f i)).add hz

lemma seed_ok {d b : ℕ} (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (ha : ∀ i, q i = p i ^ a i) (hq : ∀ i, 0 < q i)
    (hb : 2 ≤ b) (hpb : ∀ i, p i < b ^ d) (i : Fin k) (hi : a i ≠ 0) :
    denom q * seed d b p q ≡ 1 [MOD p i] := by
  have hdiv : p i ∣ q i := by rw [ha]; exact dvd_pow_self _ hi
  have hcop : Nat.Coprime (weight q i) (p i) := by
    rw [weight_eq hq, Nat.coprime_comm, Nat.coprime_prod_right_iff]
    intro j hj
    rw [ha]
    exact ((Nat.coprime_primes (hp i) (hp j)).mpr
      (hinj.ne (Ne.symm (mem_erase.mp hj).1))).pow_right _
  have hd : denom q ≡ weight q i [MOD p i] :=
    isolate _ _ fun _ hj => hdiv.trans (cross hq hj)
  have hs : seed d b p q ≡ weight q i * (lookupPow (denom q) b d 0 (p i - 2)) ^ 2 [MOD p i] :=
    isolate (fun j => weight q j * (lookupPow (denom q) b d 0 (p j - 2)) ^ 2) i
      fun j hj => dvd_mul_of_dvd_left (hdiv.trans (cross hq hj)) _
  rw [table_eq _ _ hb _ _ _ (lt_of_le_of_lt (Nat.sub_le _ _) (hpb i)), pow_zero, pow_one] at hs
  refine (hd.mul (hs.trans ((Nat.ModEq.refl _).mul ((hd.pow _).pow 2)))).trans ?_
  have hfer := Nat.ModEq.pow_card_sub_one_eq_one (hp i) hcop
  have hh : p i - 1 = p i - 2 + 1 := by have := (hp i).two_le; omega
  rw [hh, pow_succ] at hfer
  convert hfer.pow 2 using 1 <;> ring

lemma lift_error (D x : ℤ) (t : ℕ) :
    1 - D * liftInv D x t = (1 - D * x) ^ (2 ^ t) := by
  induction t with
  | zero => simp [liftInv]
  | succ t ih =>
    rw [liftInv, pow_succ (2 : ℕ), pow_mul, ← ih]
    ring

lemma dvd_volume (q : Fin k → ℕ) (i : Fin k) : q i ∣ volume q :=
  dvd_prod_of_mem _ (mem_univ i)

lemma inverse_ok {d b : ℕ} (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (ha : ∀ i, q i = p i ^ a i) (hq : ∀ i, 0 < q i)
    (hb : 2 ≤ b) (hpb : ∀ i, p i < b ^ d)
    (hqb : ∀ i, q i ≤ 2 ^ (2 ^ (b*d))) (i : Fin k) :
    denom q * inverse d b p q ≡ 1 [MOD q i] := by
  have hpv : 0 < volume q := prod_pos (fun j _ => hq j)
  let y := liftInv (denom q) (seed d b p q) (b*d)
  have hred : (inverse d b p q : ℤ) ≡ y [ZMOD (q i : ℤ)] := by
    change ((y % (volume q : ℤ)).toNat : ℤ) ≡ y [ZMOD (q i : ℤ)]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    exact Int.ModEq.of_dvd (Nat.cast_dvd_cast (dvd_volume q i)) (Int.mod_modEq _ _)
  by_cases hi : a i = 0
  · simp [ha, hi, Nat.ModEq, Nat.mod_one]
  have ht : a i ≤ 2 ^ (b*d) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    refine (Nat.pow_le_pow_left (hp i).two_le _).trans ?_
    rw [← ha]
    exact hqb i
  have hs := (seed_ok hp hinj ha hq hb hpb i hi).dvd
  push_cast at hs
  apply Int.natCast_modEq_iff.mp
  push_cast
  refine ((Int.ModEq.refl _).mul hred).trans ?_
  rw [Int.modEq_iff_dvd]
  unfold y
  rw [lift_error, ha, Nat.cast_pow]
  exact (pow_dvd_pow (p i : ℤ) ht).trans (pow_dvd_pow_of_dvd hs _)

lemma weight_pos (hq : ∀ i, 0 < q i) (i : Fin k) : 0 < weight q i := by
  rw [weight_eq hq]
  exact prod_pos fun j _ => hq j

lemma term_eq (hq : ∀ i, 0 < q i) (r : Fin k → ℕ) (v : ℕ) (i : Fin k) :
    term q r v i = volume q + weight q i * digit q r v i := by
  have hw := weight_pos hq i
  unfold term
  dsimp only
  rw [Nat.mul_sub, mul_one, add_mul, mul_comm (digit _ _ _ _)]
  have : volume q ≤ volume q * weight q i := Nat.le_mul_of_pos_right _ hw
  omega

/- 下述总和只用于证明，不在算法中求值。 -/
def total (q r : Fin k → ℕ) (v : ℕ) : ℕ := ∑ i, term q r v i

lemma bins (q r : Fin k → ℕ) (v : ℕ) :
    firstBin q r v + restBin q r v = total q r v :=
  sum_filter_add_sum_filter_not _ (fun i : Fin k => i.val = 0) _

lemma total_ok {N v : ℕ} (hq : ∀ i, 0 < q i)
    (hc : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (hr : ∀ i, r i = N % q i) (hv : ∀ i, denom q * v ≡ 1 [MOD q i]) :
    total q r v ≡ N [MOD volume q] := by
  apply combine hc
  intro i
  have hz := Nat.modEq_zero_iff_dvd.mpr (dvd_volume q i)
  have hd : denom q ≡ weight q i [MOD q i] := isolate _ _ fun _ hj => cross hq hj
  have hw : weight q i * v ≡ 1 [MOD q i] := (hd.symm.mul_right v).trans (hv i)
  have ht : digit q r v i ≡ v * N [MOD q i] := by
    unfold digit
    rw [hr]
    refine (Nat.mod_modEq _ _).trans ?_
    simpa using (hz.add (Nat.ModEq.refl v)).mul (Nat.mod_modEq N (q i))
  have hterm : total q r v ≡ term q r v i [MOD q i] := by
    apply isolate
    intro j hj
    rw [term_eq hq]
    exact dvd_add (dvd_volume q i) (dvd_mul_of_dvd_left (cross hq hj) _)
  refine hterm.trans ?_
  rw [term_eq hq]
  refine (hz.add ((Nat.ModEq.refl _).mul ht)).trans ?_
  rw [zero_add, ← mul_assoc]
  simpa using hw.mul_right N

lemma total_bound (hq : ∀ i, 0 < q i) (r : Fin k → ℕ) (v : ℕ) :
    total q r v ≤ 2 * k * volume q := by
  calc
    total q r v ≤ ∑ _i : Fin k, 2 * volume q := by
      apply sum_le_sum
      intro i _
      rw [term_eq hq, two_mul]
      apply Nat.add_le_add_left
      exact (Nat.mul_le_mul_left _ (Nat.mod_lt _ (hq i)).le).trans (weight_mul hq i).le
    _ = 2 * k * volume q := by simp; ring

lemma first_bound (hq : ∀ i, 0 < q i) (r : Fin k → ℕ) (v : ℕ) :
    firstBin q r v ≤ 2 * volume q := by
  let s := univ.filter (fun i : Fin k => i.val = 0)
  have hs : s.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
    Fin.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  calc
    firstBin q r v ≤ ∑ _i ∈ s, 2 * volume q := by
      apply sum_le_sum
      intro i _
      rw [term_eq hq, two_mul]
      exact Nat.add_le_add_left
        ((Nat.mul_le_mul_left _ (Nat.mod_lt _ (hq i)).le).trans (weight_mul hq i).le) _
    _ ≤ 2 * volume q := by
      simpa using Nat.mul_le_mul_right (2 * volume q) hs

lemma level_eq {P A B : ℕ} (hP : 0 < P) (hS : A+B ≤ 2*k*P) :
    level k P A B = (A+B) / P := by
  have hbound : (A+B) / P ≤ 2*k := by
    apply Nat.le_of_mul_le_mul_right _ hP
    exact (Nat.div_mul_le_self _ _).trans hS
  have ht (j : ℕ) : ((j+3)*P - A ≤ B + 3*P) ↔ j*P ≤ A+B := by
    rw [add_mul]
    omega
  have h := (ht _).mpr (Nat.div_mul_le_self (A+B) P)
  exact le_antisymm ((Nat.le_div_iff_mul_le hP).mpr ((ht _).mp
    (Nat.findGreatest_spec (P := fun j => (j+3)*P - A ≤ B + 3*P) hbound h)))
    (Nat.le_findGreatest (P := fun j => (j+3)*P - A ≤ B + 3*P) hbound h)

lemma finish_eq {P A B M N : ℕ} (hN : N < P) (hS : A+B ≤ 2*k*P)
    (he : A+B ≡ N [MOD P]) : finish M P A B (level k P A B) = N % M := by
  have h : (A+B) % P = N := Eq.trans he (Nat.mod_eq_of_lt hN)
  have hsum : N + (A+B) / P * P = A+B := by
    rw [mul_comm ((A+B) / P), ← h, Nat.mod_add_div]
  unfold finish
  dsimp only
  rw [← Nat.add_mod, level_eq (by omega) hS, Int.natCast_emod, Int.natCast_emod,
    ← Int.sub_emod]
  have hi : ((A+B : ℕ) : ℤ) - (((A+B) / P * P : ℕ) : ℤ) = (N : ℤ) := by omega
  rw [hi, ← Int.natCast_emod, Int.toNat_natCast]

lemma max_le {N : ℕ} (hr : ∀ i, r i = N % q i) : univ.sup r ≤ N :=
  Finset.sup_le_iff.mpr fun i _ => by rw [hr]; exact Nat.mod_le _ _

lemma short_iff {N : ℕ} (hr : ∀ i, r i = N % q i) :
    shortcut q r ↔ ∀ i, univ.sup r ≡ N [MOD q i] := by
  unfold shortcut
  dsimp only
  have h (i : Fin k) :
      (if univ.sup r < q i then univ.sup r else univ.sup r % q i) = univ.sup r % q i := by
    split
    · exact (Nat.mod_eq_of_lt (by assumption)).symm
    · rfl
  simp only [h, Nat.ModEq]
  exact forall_congr' fun i => by rw [hr i]

lemma long_bound {N : ℕ} (hr : ∀ i, r i = N % q i) (hs : ¬ shortcut q r) :
    ∀ i, q i ≤ N := by
  intro i
  by_contra! hi
  have hu : univ.sup r = N := le_antisymm (max_le hr) (by
    have hv : r i ≤ univ.sup r := le_sup (mem_univ i)
    rwa [hr, Nat.mod_eq_of_lt hi] at hv)
  apply hs
  rw [short_iff hr, hu]
  intro j
  exact Nat.ModEq.refl _

lemma big_mul {N x : ℕ} (hn : 0 < N) (hx : N < x) (y : ℕ) : x*y ≠ N := by
  by_cases h : y = 0
  · rw [h, mul_zero]; omega
  exact (hx.trans_le (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h))).ne'

lemma no_reconstruction {N M d b : ℕ} (p : Fin k → ℕ)
    (hm : 0 < M) (h2m : 2*M < N) (hq : ∀ i, 0 < q i)
    (hn : N < volume q) (hr : ∀ i, r i = N % q i)
    (hans : answer d b M p q r = N % M) : avoids d b M N p q r := by
  have hmn : M < N := by omega
  have hN : 0 < N := hm.trans hmn
  refine ⟨fun i hi => ((Nat.mod_lt _ (hq i)).trans_le (hi.trans (max_le hr))).ne,
    ?_, ?_⟩
  · rw [hans]
    exact ((Nat.mod_lt _ hm).trans hmn).ne
  intro hs
  let v := inverse d b p q
  let A := firstBin q r v
  let B := restBin q r v
  let j := level k (volume q) A B
  have h1 : A % M + B % M < N := by
    have := Nat.mod_lt A hm
    have := Nat.mod_lt B hm
    omega
  have h2 : j * volume q % M < N := (Nat.mod_lt _ hm).trans hmn
  have h3 : (A % M + B % M) % M < N := (Nat.mod_lt _ hm).trans hmn
  refine ⟨?_, ?_, ?_, ?_, ?_, h2, (Nat.mod_lt _ hm).trans hmn,
    (Nat.mod_lt _ hm).trans hmn, h1, h3, ?_⟩
  · intro i
    have ha : N < volume q + digit q r v i := hn.trans_le (Nat.le_add_right _ _)
    exact ⟨big_mul hN (hn.trans_le (Nat.le_add_right _ _)) _,
      (Nat.mod_lt _ (hq i)).trans_le (long_bound hr hs i), ha,
      ha.trans_le (Nat.le_mul_of_pos_right _ (weight_pos hq i))⟩
  · intro s hne
    obtain ⟨i, hi⟩ := hne
    refine lt_of_lt_of_le ?_ (single_le_sum (f := term q r v) (fun _ _ => Nat.zero_le _) hi)
    rw [term_eq hq]
    exact hn.trans_le (Nat.le_add_right _ _)
  · intro t
    change N < (t+3)*volume q - A
    have : A ≤ 2 * volume q := first_bound hq r v
    rw [add_mul]
    omega
  · change N < B + 3*volume q
    omega
  · change j * volume q ≠ N
    rw [mul_comm]
    exact big_mul hN hn _
  · change (((A % M + B % M) % M : ℕ) : ℤ) - ((j * volume q % M : ℕ) : ℤ) ≠ (N : ℤ)
    omega

lemma search_bound {α : ℝ} {N d : ℕ} (hα : 2 < α) (hd : α ≤ (d : ℝ))
    (hN : 0 < N) (hl : 1 < Real.logb 2 N)
    (hsmall : ∀ i, (p i : ℝ) < Real.logb 2 N) (hr : ∀ i, r i = N % q i) :
    ∃ b : ℕ, IsLeast {t | stopAt d p q r t} b ∧
      (b : ℝ) ≤ 3 * (Real.logb 2 N) ^ (1 / α) := by
  let L := Real.logb 2 N
  let X := L ^ (1 / α)
  have hL : 1 ≤ L := hl.le
  have hX : 1 ≤ X := Real.one_le_rpow hL (one_div_nonneg.mpr (by linarith))
  let B := ⌈X⌉₊ + 1
  have hB : X < (B : ℝ) := by
    unfold B
    push_cast
    linarith [Nat.le_ceil X]
  have hB2 : 2 ≤ B := by
    have : (1 : ℝ) < B := hX.trans_lt hB
    exact_mod_cast this
  have hBX : (B : ℝ) ≤ 3 * X := by
    unfold B
    push_cast
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ X)]
  have hpow : L ≤ ((B ^ d : ℕ) : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    calc
      L = X ^ α := by
        unfold X
        rw [one_div, Real.rpow_inv_rpow (by linarith) (by linarith)]
      _ ≤ X ^ (d : ℝ) := Real.rpow_le_rpow_of_exponent_le hX hd
      _ ≤ (B : ℝ) ^ (d : ℝ) := Real.rpow_le_rpow (by linarith) hB.le (by positivity)
  have hP : univ.sup p < B ^ d := by
    have hp : 0 < B ^ d := pow_pos (by omega) _
    suffices univ.sup p ≤ B ^ d - 1 by omega
    apply Finset.sup_le_iff.mpr
    intro i _
    have : p i < B ^ d := by exact_mod_cast (hsmall i).trans_le hpow
    omega
  have hQ : N ≤ 2 ^ (2 ^ (B*d)) := by
    have hx : B ^ d ≤ 2 ^ (B*d) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    have hu : L ≤ ((2 ^ (B*d) : ℕ) : ℝ) := hpow.trans (by exact_mod_cast hx)
    have hv := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast hN : (0 : ℝ) < N)).mp hu
    rw [Real.rpow_natCast] at hv
    exact_mod_cast hv
  let A := {t | stopAt d p q r t}
  have hex : ∃ t ∈ A, t ≤ B := by
    by_cases h : shortcut q r
    · exact ⟨0, by simp [A, stopAt, h], Nat.zero_le _⟩
    refine ⟨B, ?_, le_rfl⟩
    change stopAt _ _ _ _ _
    rw [stopAt, if_neg h]
    exact ⟨hB2, hP, Finset.sup_le_iff.mpr fun i _ => (long_bound hr h i).trans hQ⟩
  obtain ⟨t, ht, htb⟩ := hex
  exact ⟨sInf A, ⟨Nat.sInf_mem ⟨t, ht⟩, fun _ hy => Nat.sInf_le hy⟩,
    le_trans (by exact_mod_cast (Nat.sInf_le ht).trans htb : ((sInf A : ℕ) : ℝ) ≤ B) hBX⟩

lemma lookup_len (x b n j e : ℕ) : (lookupLog x b n j e).length = n*9 := by
  induction n generalizing j e with
  | zero => rfl
  | succ n ih =>
    simp only [lookupLog, quotLog, List.length_append, List.length_cons, List.length_nil, ih]
    omega

lemma setup_len (d b : ℕ) (p q : Fin k → ℕ) :
    (setupLog d b p q).length =
      (b+1)*(d+d+1) + k + k*7 + d*b + k*(1+d*9+3) + 1 + (b*d)*3 + 1 := by
  simp [setupLog, probeLog, OMA.S_mo_220669_c2.pass, List.length_flatMap,
    quotLog, lookup_len, List.map_const']
  ring

lemma bins_len (q r : Fin k → ℕ) (v : ℕ) : (binsLog q r v).length = 1 + k*8 := by
  simp [binsLog, OMA.S_mo_220669_c2.pass, List.length_flatMap, List.map_const']
  ring

lemma close_len (k M P A B : ℕ) : (closeLog k M P A B).length = 3 + (2*k+1)*3 + 8 := by
  simp [closeLog, OMA.S_mo_220669_c2.pass, List.length_flatMap, List.map_const']
  ring

lemma last_gate {N M d b : ℕ} (hm : 0 < M)
    (hans : answer d b M p q r = N % M) :
    ((execution d b M p q r).map Gate.eval).getLast? = some ((N % M : ℕ) : ℤ) := by
  rw [← hans]
  unfold execution answer
  dsimp only
  split
  · simp [List.getLast?_append, Gate.eval, Int.natCast_emod]
  · simp only [closeLog, List.map_append, List.getLast?_append]
    simp [Gate.eval, finish,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity : (M : ℤ) ≠ 0))]

lemma cost_bound {X : ℝ} {b d M : ℕ} (p q r : Fin k → ℕ)
    (hk : (k : ℝ) < X) (hb : (b : ℝ) ≤ 3 * X) (hx : 1 ≤ X) :
    ((execution d b M p q r).length : ℝ) ≤ 100 * ((d : ℝ) + 1) * X := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hdk := mul_le_mul_of_nonneg_left hk.le hd
  have hdb := mul_le_mul_of_nonneg_left hb hd
  have hdx := mul_le_mul_of_nonneg_left hx hd
  have hcheck (u : ℕ) :
      (pass k fun i => [.rem (if u < q i then 0 else (u : ℤ)) (q i)]).length = k := by
    simp [OMA.S_mo_220669_c2.pass, List.length_flatMap, List.map_const']
  unfold execution
  dsimp only
  rw [List.length_append, hcheck]
  split
  · simp only [List.length_cons, List.length_nil]
    push_cast
    linarith
  · simp only [List.length_append, setup_len, bins_len, close_len]
    push_cast
    linarith

lemma correct {N M d b : ℕ} (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (ha : ∀ i, q i = p i ^ a i) (hq : ∀ i, 0 < q i)
    (hn : N < volume q) (hr : ∀ i, r i = N % q i)
    (hb : stopAt d p q r b) : answer d b M p q r = N % M := by
  have hc : Pairwise (fun i j => Nat.Coprime (q i) (q j)) := by
    intro i j hij
    rw [ha, ha]
    exact ((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)).pow _ _
  unfold answer
  split
  · rename_i hs
    have hu := (combine hc ((short_iff hr).mp hs)).eq_of_lt_of_lt
      ((max_le hr).trans_lt hn) hn
    rw [hu]
  · rename_i hs
    rw [stopAt, if_neg hs] at hb
    obtain ⟨hb, hbp, hbq⟩ := hb
    apply finish_eq hn
    · rw [bins]
      exact total_bound hq _ _
    rw [bins]
    apply total_ok hq hc hr
    exact inverse_ok hp hinj ha hq hb
      (fun i => lt_of_le_of_lt (Finset.le_sup (mem_univ i)) hbp)
      (fun i => le_trans (Finset.le_sup (mem_univ i)) hbq)

end BaseExtension

open BaseExtension

theorem OMA.solution : type_of% @OMA.S_mo_220669_c2.main := by
  intro α hα
  let d := ⌈α⌉₊
  refine ⟨d, 100 * ((d : ℝ) + 1), by positivity, ?_⟩
  intro N M k p a q r hN hM hlog hk hp hinj hsmall ha hn hr
  have hl : 1 < Real.logb 2 N := lt_of_le_of_lt (by exact_mod_cast hM) hlog
  have hmn : 2*M < N := by
    have h := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast hN : (0 : ℝ) < N)).mp hlog
    rw [Real.rpow_natCast] at h
    have hpow (n : ℕ) : 2*n ≤ 2^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        have := Nat.lt_two_pow_self (n := n)
        omega
    exact (hpow M).trans_lt (by exact_mod_cast h)
  have hq : ∀ i, 0 < q i := by
    intro i
    rw [ha]
    exact pow_pos (hp i).pos _
  obtain ⟨b, hleast, hb⟩ := search_bound hα (Nat.le_ceil α) hN hl hsmall hr
  have hans := correct (M := M) hp hinj ha hq hn hr hleast.1
  exact ⟨b, hleast, hans, no_reconstruction p hM hmn hq hn hr hans,
    last_gate hM hans, cost_bound p q r hk hb (Real.one_le_rpow hl.le (one_div_nonneg.mpr (by linarith)))⟩
