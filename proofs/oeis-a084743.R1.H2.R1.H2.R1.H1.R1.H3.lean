import OMAReductions.R_oeis_a084743_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Step H3: two primes

* `q = 452674661407663574726321264090972924678104087481319166808031210967640288836297045818532753`
  by a Lucas (Pratt) certificate tree: `q - 1` factors completely and each large factor is
  certified in turn.
* `N = 13^54 + 54` by the `N + 1` test. `N + 1 = 2^4 * 7 * 3517 * 117673 * 1066523 * 104372927 *
  275623167540001493558456334984411317` factors completely, and `3` is a non-residue mod `N`.
  For `x = (4 + √3) / (4 - √3)` in `ℤ/N[√3]`, `x ^ (N + 1) = 1` while `x ^ ((N + 1) / l) - 1`
  has first coordinate prime to `N` for every prime `l ∣ N + 1`. Mapped to `ℤ/r[√3]` for the
  least prime factor `r` of `N`, the order of `x` would be `N + 1`, more than the number of units,
  which is below `r ^ 2 ≤ N` (Mathlib's `LucasLehmer.X.card_units_lt`).

Modular powers are computed by binary exponentiation, which the kernel evaluates with `decide`.
-/

namespace OMA.P_oeis_a084743_R1_H2_R1_H2_R1_H1_R1_H3


def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

theorem mem_factors {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hf : ∀ d ∈ fs, Nat.Prime d) (h : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

theorem lucas_cert (N a : ℕ) (fs : List ℕ) (hN : 1 < N)
    (hprod : fs.prod = N - 1) (hf : ∀ d ∈ fs, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : fs.all (fun q => decide (modPower a ((N - 1) / q) N ≠ 1)) = true) :
    N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_factors hq fs hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    have hne := of_decide_eq_true ((List.all_eq_true.mp hrest) q hmem)
    exact hne (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt hN] using hcong)

set_option maxRecDepth 100000 in
theorem p13078861 : Nat.Prime 13078861 := by
  apply lucas_cert 13078861 2 [2, 2, 3, 5, 217981]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · decide
  · decide

set_option maxRecDepth 100000 in
theorem p6215074747201 : Nat.Prime 6215074747201 := by
  apply lucas_cert 6215074747201 13 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 11, 13078861]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p13078861 | norm_num
  · decide
  · decide

set_option maxRecDepth 100000 in
theorem p71925114571 : Nat.Prime 71925114571 := by
  apply lucas_cert 71925114571 2 [2, 3, 5, 29527, 81197]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · decide
  · decide

set_option maxRecDepth 100000 in
theorem p242099935645987 : Nat.Prime 242099935645987 := by
  apply lucas_cert 242099935645987 3 [2, 3, 3, 11, 17, 71925114571]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p71925114571 | norm_num
  · decide
  · decide

set_option maxRecDepth 100000 in
theorem p3793739233 : Nat.Prime 3793739233 := by
  apply lucas_cert 3793739233 13 [2, 2, 2, 2, 2, 3, 23, 47, 139, 263]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · decide
  · decide

set_option maxRecDepth 100000 in
theorem p363150181 : Nat.Prime 363150181 := by
  apply lucas_cert 363150181 14 [2, 2, 3, 3, 5, 29, 73, 953]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · decide
  · decide

set_option maxRecDepth 100000 in
theorem p76744527750731 : Nat.Prime 76744527750731 := by
  apply lucas_cert 76744527750731 2 [2, 5, 7, 3019, 363150181]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p363150181 | norm_num
  · decide
  · decide

set_option maxRecDepth 100000 in
theorem p14973866897175265228063698945547 : Nat.Prime 14973866897175265228063698945547 := by
  apply lucas_cert 14973866897175265228063698945547 11 [2, 3, 3, 3, 3, 7, 7, 11, 19, 31, 3793739233, 76744527750731]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p3793739233 | exact p76744527750731 | norm_num
  · decide
  · decide

set_option maxRecDepth 100000 in
theorem p452674661407663574726321264090972924678104087481319166808031210967640288836297045818532753 : Nat.Prime 452674661407663574726321264090972924678104087481319166808031210967640288836297045818532753 := by
  apply lucas_cert 452674661407663574726321264090972924678104087481319166808031210967640288836297045818532753 7 [2, 2, 2, 2, 3, 3, 19, 67, 683, 5347, 20857, 23761, 87211, 694387, 6215074747201, 242099935645987, 14973866897175265228063698945547]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p6215074747201 | exact p242099935645987 | exact p14973866897175265228063698945547 | norm_num
  · decide
  · decide

set_option maxRecDepth 100000 in
theorem p4201187396309 : Nat.Prime 4201187396309 := by
  apply lucas_cert 4201187396309 2 [2, 2, 7, 7, 7, 4973, 615743]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · decide
  · decide

set_option maxRecDepth 100000 in
theorem p126035621889271 : Nat.Prime 126035621889271 := by
  apply lucas_cert 126035621889271 17 [2, 3, 5, 4201187396309]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact p4201187396309 | norm_num
  · decide
  · decide

set_option maxRecDepth 100000 in
theorem p508665089 : Nat.Prime 508665089 := by
  apply lucas_cert 508665089 3 [2, 2, 2, 2, 2, 2, 2, 2, 101, 103, 191]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · decide
  · decide

set_option maxRecDepth 100000 in
theorem p131853112380047 : Nat.Prime 131853112380047 := by
  apply lucas_cert 131853112380047 5 [2, 129607, 508665089]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact p508665089 | norm_num
  · decide
  · decide

set_option maxRecDepth 100000 in
theorem p518088660789476491651233712376713 : Nat.Prime 518088660789476491651233712376713 := by
  apply lucas_cert 518088660789476491651233712376713 5 [2, 2, 2, 3, 3, 433, 126035621889271, 131853112380047]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p126035621889271 | exact p131853112380047 | norm_num
  · decide
  · decide

set_option maxRecDepth 100000 in
theorem p275623167540001493558456334984411317 : Nat.Prime 275623167540001493558456334984411317 := by
  apply lucas_cert 275623167540001493558456334984411317 2 [2, 2, 7, 19, 518088660789476491651233712376713]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p518088660789476491651233712376713 | norm_num
  · decide
  · decide


/-! ### The `N + 1` test in `ℤ/N[√3]`, through Mathlib's `LucasLehmer.X` -/

def pmul (N : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + 3 * x.2 * y.2) % N, (x.1 * y.2 + x.2 * y.1) % N)

def ppow (N : ℕ) (x : ℕ × ℕ) (n : ℕ) : ℕ × ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ × ℕ) (1 % N, 0)
    (fun b _ t => if b then pmul N x (pmul N t t) else pmul N t t) n

def toX (r : ℕ) (x : ℕ × ℕ) : LucasLehmer.X r := ((x.1 : ZMod r), (x.2 : ZMod r))

theorem cast_mod {r N : ℕ} (h : r ∣ N) (n : ℕ) : ((n % N : ℕ) : ZMod r) = (n : ZMod r) :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod_of_dvd n h)

theorem toX_pmul {r N : ℕ} (h : r ∣ N) (x y : ℕ × ℕ) :
    toX r (pmul N x y) = toX r x * toX r y := by
  apply LucasLehmer.X.ext
  · rw [LucasLehmer.X.mul_fst]
    simp only [toX, pmul, cast_mod h]
    push_cast
    ring
  · rw [LucasLehmer.X.mul_snd]
    simp only [toX, pmul, cast_mod h]
    push_cast
    ring

theorem toX_one {r N : ℕ} (h : r ∣ N) : toX r (1 % N, 0) = 1 := by
  apply LucasLehmer.X.ext
  · rw [LucasLehmer.X.one_fst]
    simp only [toX, cast_mod h, Nat.cast_one]
  · rw [LucasLehmer.X.one_snd]
    simp only [toX, Nat.cast_zero]

theorem toX_ppow {r N : ℕ} (h : r ∣ N) (x : ℕ × ℕ) (n : ℕ) :
    toX r (ppow N x n) = toX r x ^ n := by
  induction n using Nat.binaryRec with
  | zero =>
    unfold ppow
    rw [Nat.binaryRec_zero, pow_zero, toX_one h]
  | bit b n ih =>
    unfold ppow
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change pmul N (1 % N, 0) (1 % N, 0) = (1 % N, 0)
      simp only [pmul, mul_zero, add_zero, zero_mul, Nat.zero_mod]
      rw [← Nat.mul_mod, one_mul]))]
    change toX r (if b then pmul N x (pmul N (ppow N x n) (ppow N x n))
      else pmul N (ppow N x n) (ppow N x n)) = toX r x ^ (n.bit b)
    cases b
    · simp only [Bool.false_eq_true, if_false, toX_pmul h, ih, Nat.bit, cond_false, ← pow_add]
      congr 1
      omega
    · simp only [if_true, toX_pmul h, ih, Nat.bit, cond_true, ← pow_add, ← pow_succ']
      congr 1
      omega

/-- The `N + 1` test: if `x ^ (N + 1) = 1` in `ℤ/N[√3]` and, for every prime `l ∣ N + 1`,
the first coordinate of `x ^ ((N + 1) / l)` minus one is prime to `N`, then `N` is prime. -/
theorem plus_one_test (N : ℕ) (x : ℕ × ℕ) (fs : List ℕ) (hN : 1 < N)
    (hprod : fs.prod = N + 1) (hf : ∀ d ∈ fs, Nat.Prime d)
    (hfirst : ppow N x (N + 1) = (1, 0))
    (hrest : fs.all (fun l => decide (Nat.Coprime (((ppow N x ((N + 1) / l)).1 + N - 1) % N) N))
      = true) : N.Prime := by
  by_contra hNp
  set r := N.minFac with hrdef
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrN : r ∣ N := Nat.minFac_dvd N
  have hr2 : r ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hNp
  have : NeZero r := ⟨hr.ne_zero⟩
  have hw : toX r x ^ (N + 1) = 1 := by
    rw [← toX_ppow hrN, hfirst]
    apply LucasLehmer.X.ext
    · rw [LucasLehmer.X.one_fst]; simp [toX]
    · rw [LucasLehmer.X.one_snd]; simp [toX]
  have hd : ∀ l : ℕ, l.Prime → l ∣ N + 1 → toX r x ^ ((N + 1) / l) ≠ 1 := by
    intro l hl hld heq
    have hmem := mem_factors hl fs hf (hprod.symm ▸ hld)
    have hc : Nat.Coprime (((ppow N x ((N + 1) / l)).1 + N - 1) % N) N :=
      of_decide_eq_true ((List.all_eq_true.mp hrest) l hmem)
    rw [← toX_ppow hrN] at heq
    have h1 := congrArg Prod.fst heq
    set u := (ppow N x ((N + 1) / l)).1
    have hu : ((u : ℕ) : ZMod r) = 1 := by
      have : (toX r (ppow N x ((N + 1) / l))).1 = ((u : ℕ) : ZMod r) := rfl
      rw [← this]
      exact h1.trans (LucasLehmer.X.one_fst)
    have hz : (((u + N - 1) % N : ℕ) : ZMod r) = 0 := by
      rw [cast_mod hrN, Nat.add_sub_assoc (by omega), Nat.cast_add, Nat.cast_sub (by omega),
        (ZMod.natCast_eq_zero_iff N r).mpr hrN, hu]
      ring
    have hdvd : r ∣ (u + N - 1) % N := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have := Nat.dvd_gcd hdvd hrN
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hr.one_lt.ne' (Nat.dvd_one.mp this)
  have hord : orderOf (toX r x) = N + 1 := orderOf_eq_of_pow_and_pow_div_prime (by omega) hw hd
  let wu : (LucasLehmer.X r)ˣ := Units.mkOfMulEqOne (toX r x) (toX r x ^ N)
    (by rw [← pow_succ']; exact hw)
  have hou : orderOf wu = N + 1 := by
    rw [← orderOf_units]
    exact hord
  have hle : orderOf wu ≤ Fintype.card (LucasLehmer.X r)ˣ := orderOf_le_card_univ
  have hlt := LucasLehmer.X.card_units_lt (q := r) hr.one_lt
  omega

set_option maxRecDepth 100000 in
theorem p13pow : Nat.Prime (13 ^ 54 + 54) := by
  apply plus_one_test (13 ^ 54 + 54)
    (1093950502885142190403660568335673594411334188343824381450573,
      984555452596627971363294511502106234970200769509441943305515)
    [2, 2, 2, 2, 7, 3517, 117673, 1066523, 104372927, 275623167540001493558456334984411317]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p275623167540001493558456334984411317 | norm_num
  · decide
  · decide

end OMA.P_oeis_a084743_R1_H2_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_oeis_a084743_R1_H2_R1_H2_R1_H1_R1.H3 := by
  unfold OMA.R_oeis_a084743_R1_H2_R1_H2_R1_H1_R1.H3
  exact ⟨OMA.P_oeis_a084743_R1_H2_R1_H2_R1_H1_R1_H3.p452674661407663574726321264090972924678104087481319166808031210967640288836297045818532753,
    OMA.P_oeis_a084743_R1_H2_R1_H2_R1_H1_R1_H3.p13pow⟩
