import OMAReductions.R_Brocard_brocard_conjecture_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- One witness for each odd input 335, 337, ..., 665.
   Check divisibility against all integers from 5 through 665. -/

private def witnesses : List ℕ :=
  [112571, 113909, 115279, 116639, 118033, 119389, 120763, 122167, 123553,
   124979, 126397, 127807, 129263, 130687, 132137, 133597, 135059, 136531,
   138041, 139511, 141023, 142529, 144031, 145543, 147073, 148627, 150169,
   151717, 153277, 154849, 156421, 158009, 159617, 161221, 162821, 164431,
   166063, 167711, 169339, 171007, 172643, 174311, 175991, 177677, 179357,
   181061, 182773, 184477, 186211, 187927, 189661, 191413, 193163, 194933,
   196699, 198479, 200257, 202061, 203857, 205663, 207481, 209311, 211151,
   212987, 214849, 216703, 218579, 220447, 222317, 224209, 226103, 228013,
   229937, 231859, 233777, 235723, 237673, 239611, 241589, 243553, 245521,
   247519, 249503, 251513, 253531, 255551, 257561, 259603, 261637, 263723,
   265747, 267811, 269887, 271967, 274061, 276151, 278261, 280373, 282493,
   284623, 286763, 288907, 291077, 293257, 295411, 297581, 299771, 301979,
   304153, 306367, 308587, 310819, 313081, 315313, 317539, 319811, 322057,
   324341, 326617, 328919, 331207, 333517, 335821, 338153, 340477, 342821,
   345181, 347513, 349903, 352249, 354643, 357031, 359407, 361807, 364213,
   366631, 369067, 371491, 373937, 376393, 378869, 381319, 383791, 386263,
   388757, 391273, 393761, 396293, 398813, 401329, 403861, 406423, 408971,
   411527, 414097, 416677, 419261, 421891, 424471, 427067, 429683, 432317,
   434947, 437587, 440239, 442903]

private def checkDiv (y : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => (y % (d + 5) != 0) && checkDiv y d

private theorem checkDiv_sound {y k : ℕ} (h : checkDiv y k = true) :
    ∀ d : ℕ, 5 ≤ d → d < k + 5 → ¬ d ∣ y := by
  induction k with
  | zero => intro d lo hi; omega
  | succ k ih =>
    simp only [checkDiv, Bool.and_eq_true, bne_iff_ne] at h
    intro d lo hi
    by_cases e : d = k + 5
    · subst d
      exact fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)
    exact ih h.2 d lo (by omega)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ i : Fin 166,
    let x := 335 + 2 * i.val
    let y := witnesses.getD i.val 0
    x * (x + 1) < y ∧ y < (x + 1) ^ 2 ∧
      (y % 6 = 1 ∨ y % 6 = 5) ∧ checkDiv y 661 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro x lo hi odd
  let i : Fin 166 := ⟨(x - 335) / 2, by omega⟩
  have e : 335 + 2 * i.val = x := by dsimp [i]; omega
  have h := table i
  dsimp only at h
  rw [e] at h
  refine ⟨witnesses.getD i.val 0, h.1, h.2.1, h.2.2.1, ?_⟩
  intro q _ hq hx
  exact checkDiv_sound h.2.2.2 q hq (by omega)
