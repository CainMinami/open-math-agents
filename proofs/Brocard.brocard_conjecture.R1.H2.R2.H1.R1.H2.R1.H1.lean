import OMAReductions.R_Brocard_brocard_conjecture_R1_H2_R2_H1_R1_H2_R1

-- Step Brocard.brocard_conjecture.R1.H2.R2.H1.R1.H2.R1.H1
-- Even x in (334, 668]: a prime witness in (x(x+1), (x+1)^2) has no prime factor at most x.

private def noOddDiv : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, y, d, x =>
    if d ≥ x then true
    else if y % d == 0 then false
    else noOddDiv fuel y (d + 2) x

private lemma noOddDiv_sound (fuel y d x : ℕ) (hodd : d % 2 = 1)
    (h : noOddDiv fuel y d x = true) :
    ∀ q : ℕ, d ≤ q → q < x → q % 2 = 1 → ¬ q ∣ y := by
  induction fuel generalizing d with
  | zero => simp [noOddDiv] at h
  | succ fuel ih =>
    simp only [noOddDiv] at h
    split_ifs at h with h1 h2
    · intro q hq1 hq2 _
      omega
    · intro q hq1 hq2 hqodd
      rcases eq_or_lt_of_le hq1 with rfl | hlt
      · intro hdvd
        have hmod : y % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at h2
      · exact ih (d + 2) (by omega) h q (by omega) hq2 hqodd

private def checkWitness (x y : ℕ) : Bool :=
  decide (x * (x + 1) < y ∧ y < (x + 1) ^ 2 ∧ (y % 6 = 1 ∨ y % 6 = 5)) &&
  noOddDiv 400 y 5 x

private lemma checkWitness_sound (x y : ℕ) (heven : x % 2 = 0) (h : checkWitness x y = true) :
    ∃ y' : ℕ, x * (x + 1) < y' ∧ y' < (x + 1) ^ 2 ∧
      (y' % 6 = 1 ∨ y' % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ x → ¬ q ∣ y' := by
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hlo, hhi, hmod6⟩, hnodiv⟩
  refine ⟨y, hlo, hhi, hmod6, fun q hqp hq5 hqx => ?_⟩
  have hqodd : q % 2 = 1 := by
    have hne2 : q ≠ 2 := by omega
    have := hqp.eq_two_or_odd
    omega
  have hqlt : q < x := by omega
  exact noOddDiv_sound 400 y 5 x (by omega) hnodiv q hq5 hqlt hqodd

private def witnesses : Array ℕ := #[
  113233, 114593, 115963, 117307, 118681, 120067, 121453, 122861, 124277, 125683, 127103, 128549,
  129967, 131413, 132863, 134327, 135799, 137273, 138763, 140263, 141761, 143263, 144791, 146309,
  147853, 149393, 150959, 152501, 154057, 155653, 157217, 158803, 160403, 162007, 163621, 165247,
  166909, 168523, 170167, 171811, 173473, 175211, 176849, 178513, 180211, 181903, 183637, 185359,
  187067, 188791, 190537, 192307, 194057, 195809, 197597, 199373, 201163, 202967, 204781, 206593,
  208393, 210229, 212081, 213919, 215767, 217643, 219503, 221393, 223259, 225157, 227053, 228983,
  230891, 232811, 234743, 236699, 238639, 240599, 242591, 244547, 246523, 248509, 250501, 252509,
  254537, 256561, 258581, 260629, 262657, 264731, 266797, 268843, 270923, 273029, 275129, 277213,
  279317, 281431, 283571, 285697, 287849, 289987, 292141, 294311, 296489, 298667, 300857, 303053,
  305267, 307471, 309707, 311951, 314161, 316423, 318671, 320923, 323201, 325477, 327757, 330053,
  332393, 334667, 336983, 339307, 341641, 343997, 346337, 348709, 351059, 353443, 355819, 358213,
  360611, 363017, 365423, 367849, 370373, 372719, 375157, 377617, 380117, 382549, 385027, 387509,
  390001, 392503, 395023, 397541, 400067, 402593, 405143, 407699, 410243, 412807, 415381, 417983,
  420557, 423173, 425779, 428401, 430999, 433627, 436273, 438913, 441563, 444253, 446893
]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma all_ok :
    (List.range 167).all (fun i => checkWitness (336 + 2 * i) (witnesses.getD i 0)) = true := by
  decide

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro x hlo hhi heven
  have h := List.all_eq_true.mp all_ok ((x - 336) / 2) (List.mem_range.mpr (by omega))
  rw [show 336 + 2 * ((x - 336) / 2) = x by omega] at h
  exact checkWitness_sound x _ heven h
