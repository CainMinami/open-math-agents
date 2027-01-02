import OMAReductions.R_Andrica_andrica_conjecture_R1_H1_R2_H1_R1_H2_R1

-- Step Andrica.andrica_conjecture.R1.H1.R2.H1.R1.H2.R1.H1
-- Even x in (334, 668]: a prime witness in (x(x-1), x^2) has no prime factor below x.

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
  decide (x * (x - 1) < y ∧ y < x ^ 2 ∧ (y % 6 = 1 ∨ y % 6 = 5)) &&
  noOddDiv 400 y 5 x

private lemma checkWitness_sound (x y : ℕ) (h : checkWitness x y = true) :
    ∃ y' ∈ Finset.Ioo (x * (x - 1)) (x ^ 2),
      (y' % 6 = 1 ∨ y' % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q < x → ¬ q ∣ y' := by
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hlo, hhi, hmod6⟩, hnodiv⟩
  refine ⟨y, Finset.mem_Ioo.mpr ⟨hlo, hhi⟩, hmod6, fun q hqp hq5 hqx => ?_⟩
  have hqodd : q % 2 = 1 := by
    have hne2 : q ≠ 2 := by omega
    have := hqp.eq_two_or_odd
    omega
  exact noOddDiv_sound 400 y 5 x (by omega) hnodiv q hq5 hqx hqodd

private def witnesses : Array ℕ := #[
  112571, 113909, 115279, 116639, 118033, 119389, 120763, 122167, 123553, 124979, 126397, 127807,
  129263, 130687, 132137, 133597, 135059, 136531, 138041, 139511, 141023, 142529, 144031, 145543,
  147073, 148627, 150169, 151717, 153277, 154849, 156421, 158009, 159617, 161221, 162821, 164431,
  166063, 167711, 169339, 171007, 172643, 174311, 175991, 177677, 179357, 181061, 182773, 184477,
  186211, 187927, 189661, 191413, 193163, 194933, 196699, 198479, 200257, 202061, 203857, 205663,
  207481, 209311, 211151, 212987, 214849, 216703, 218579, 220447, 222317, 224209, 226103, 228013,
  229937, 231859, 233777, 235723, 237673, 239611, 241589, 243553, 245521, 247519, 249503, 251513,
  253531, 255551, 257561, 259603, 261637, 263723, 265747, 267811, 269887, 271967, 274061, 276151,
  278261, 280373, 282493, 284623, 286763, 288907, 291077, 293257, 295411, 297581, 299771, 301979,
  304153, 306367, 308587, 310819, 313081, 315313, 317539, 319811, 322057, 324341, 326617, 328919,
  331207, 333517, 335821, 338153, 340477, 342821, 345181, 347513, 349903, 352249, 354643, 357031,
  359407, 361807, 364213, 366631, 369067, 371491, 373937, 376393, 378869, 381319, 383791, 386263,
  388757, 391273, 393761, 396293, 398813, 401329, 403861, 406423, 408971, 411527, 414097, 416677,
  419261, 421891, 424471, 427067, 429683, 432317, 434947, 437587, 440239, 442903, 445567
]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma all_ok :
    (List.range 167).all (fun i => checkWitness (336 + 2 * i) (witnesses.getD i 0)) = true := by
  decide

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro x hlo hhi heven
  have h := List.all_eq_true.mp all_ok ((x - 336) / 2) (List.mem_range.mpr (by omega))
  rw [show 336 + 2 * ((x - 336) / 2) = x by omega] at h
  exact checkWitness_sound x _ h
