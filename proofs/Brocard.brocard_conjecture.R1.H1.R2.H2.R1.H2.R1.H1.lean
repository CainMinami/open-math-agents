import OMAReductions.R_Brocard_brocard_conjecture_R1_H1_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- One witness for each odd input 335, 337, ..., 665.
   Check divisibility against all integers from 5 through 665. -/

private def witnesses : List ℕ :=
  [112237, 113591, 114941, 116293, 117659, 119027, 120413, 121843, 123203,
   124633, 126031, 127453, 128903, 130337, 131771, 133241, 134699, 136163,
   137653, 139133, 140627, 142151, 143651, 145177, 146701, 148229, 149771,
   151337, 152897, 154459, 156041, 157627, 159209, 160807, 162413, 164039,
   165653, 167309, 168937, 170579, 172243, 173891, 175573, 177257, 178931,
   180629, 182333, 184043, 185767, 187507, 189229, 190979, 192737, 194483,
   196271, 198031, 199811, 201611, 203417, 205211, 207029, 208877, 210709,
   212557, 214373, 216233, 218107, 219971, 221849, 223747, 225629, 227531,
   229459, 231367, 233293, 235231, 237173, 239137, 241093, 243073, 245029,
   247031, 249017, 251003, 253013, 255043, 257053, 259099, 261127, 263171,
   265231, 267299, 269377, 271451, 273551, 275641, 277741, 279847, 281971,
   284093, 286243, 288383, 290527, 292693, 294859, 297049, 299213, 301403,
   303613, 305821, 308027, 310273, 312509, 314723, 316991, 319237, 321509,
   323767, 326057, 328331, 330641, 332933, 335249, 337583, 339907, 342233,
   344587, 346933, 349291, 351653, 354031, 356441, 358811, 361211, 363611,
   366029, 368453, 370883, 373327, 375773, 378229, 380707, 383171, 385657,
   388133, 390647, 393137, 395657, 398171, 400703, 403241, 405781, 408337,
   410899, 413461, 416071, 418631, 421207, 423803, 426421, 429043, 431657,
   434293, 436957, 439573, 442229]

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
    x ^ 2 < y ∧ y < x * (x + 1) ∧
      (y % 6 = 1 ∨ y % 6 = 5) ∧ checkDiv y 661 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro x lo hi odd
  let i : Fin 166 := ⟨(x - 335) / 2, by omega⟩
  have e : 335 + 2 * i.val = x := by dsimp [i]; omega
  have h := table i
  dsimp only at h
  rw [e] at h
  refine ⟨witnesses.getD i.val 0, h.1, h.2.1, h.2.2.1, ?_⟩
  intro q _ hq hx
  exact checkDiv_sound h.2.2.2 q hq (by omega)
