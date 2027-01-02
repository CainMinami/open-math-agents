import OMAReductions.R_Andrica_andrica_conjecture_R1_H2_R3_H1_R1_H2_R1

-- Step Andrica.andrica_conjecture.R1.H2.R3.H1.R1.H2.R1.H1
-- Even x in (334, 668]: a prime witness in (x^2, x(x+1)) has no prime factor below x.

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
  decide (x ^ 2 < y ∧ y < x * (x + 1) ∧ (y % 6 = 1 ∨ y % 6 = 5)) &&
  noOddDiv 400 y 5 x

private lemma checkWitness_sound (x y : ℕ) (h : checkWitness x y = true) :
    ∃ y' ∈ Finset.Ioo (x ^ 2) (x * (x + 1)),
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
  112901, 114259, 115601, 116969, 118343, 119723, 121123, 122501, 123911, 125329, 126739, 128173,
  129607, 131059, 132499, 133963, 135427, 136943, 138389, 139883, 141397, 142897, 144407, 145931,
  147457, 148997, 150551, 152111, 153689, 155251, 156817, 158407, 160001, 161611, 163223, 164837,
  166471, 168109, 169751, 171401, 173059, 174737, 176401, 178091, 179779, 181499, 183191, 184901,
  186629, 188359, 190097, 191861, 193601, 195389, 197137, 198929, 200713, 202519, 204311, 206123,
  207941, 209767, 211619, 213449, 215297, 217157, 219031, 220901, 222787, 224677, 226601, 228509,
  230431, 232333, 234259, 236207, 238151, 240101, 242069, 244043, 246017, 248021, 250007, 252013,
  254021, 256049, 258067, 260111, 262147, 264211, 266261, 268343, 270407, 272507, 274579, 276707,
  278801, 280909, 283027, 285161, 287297, 289453, 291619, 293767, 295937, 298153, 300317, 302507,
  304709, 306919, 309137, 311371, 313603, 315851, 318103, 320377, 322627, 324901, 327193, 329489,
  331777, 334093, 336403, 338731, 341057, 343411, 345749, 348149, 350503, 352837, 355261, 357611,
  360007, 362407, 364829, 367243, 369673, 372107, 374557, 377011, 379459, 381937, 384403, 386887,
  389381, 391879, 394393, 396919, 399433, 401957, 404497, 407047, 409609, 412171, 414737, 417317,
  419921, 422537, 425107, 427717, 430343, 432979, 435619, 438253, 440903, 443561, 446227
]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma all_ok :
    (List.range 167).all (fun i => checkWitness (336 + 2 * i) (witnesses.getD i 0)) = true := by
  decide

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H2_R3_H1_R1_H2_R1.H1 := by
  intro x hlo hhi heven
  have h := List.all_eq_true.mp all_ok ((x - 336) / 2) (List.mem_range.mpr (by omega))
  rw [show 336 + 2 * ((x - 336) / 2) = x by omega] at h
  exact checkWitness_sound x _ h
