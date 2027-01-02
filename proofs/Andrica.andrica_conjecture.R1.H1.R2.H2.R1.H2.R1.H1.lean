import OMAReductions.R_Andrica_andrica_conjecture_R1_H1_R2_H2_R1_H2_R1

-- Credit: @Qwert-ly

section
open Classical

namespace AndricaLowerCertificate

private def OnRange (P : ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → P i

private theorem stitch {P : ℕ → Prop} {a b c : ℕ}
    (left : OnRange P a b) (right : OnRange P b c) : OnRange P a c := by
  intro i lo hi
  by_cases h : i < b
  · exact left i lo h
  · exact right i (le_of_not_gt h) hi

-- The LCM of 1 through 666. Only the divisibilities are needed.
private def common : ℕ :=
  17425820906635494645919179823937207483165155523592427338562421653918516216613626329956392484660000377749946099168754129843898763566660797894290393054364771547883289127797394237830082711977853569203945847430315874755587796891750582857887036137514331641743338258345441198967997497542605431360000

private def covers : ℕ → ℕ → Bool
  | _, 0 => true
  | a, n + 1 => decide (common % a = 0) && covers (a + 1) n

private theorem covers_sound (a n : ℕ) (h : covers a n = true) :
    OnRange (fun q => q ∣ common) a (a + n) := by
  induction n generalizing a with
  | zero =>
    intro q lo hi
    omega
  | succ n ih =>
    rw [covers, Bool.and_eq_true] at h
    intro q lo hi
    by_cases he : q = a
    · subst q
      exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true h.1)
    · exact ih (a + 1) h.2 q (by omega) (by omega)

private theorem factor1 : OnRange (fun q => q ∣ common) 1 33 :=
  covers_sound 1 32 rfl

private theorem factor33 : OnRange (fun q => q ∣ common) 33 65 :=
  covers_sound 33 32 rfl

private theorem factor65 : OnRange (fun q => q ∣ common) 65 97 :=
  covers_sound 65 32 rfl

private theorem factor97 : OnRange (fun q => q ∣ common) 97 129 :=
  covers_sound 97 32 rfl

private theorem factor129 : OnRange (fun q => q ∣ common) 129 161 :=
  covers_sound 129 32 rfl

private theorem factor161 : OnRange (fun q => q ∣ common) 161 193 :=
  covers_sound 161 32 rfl

private theorem factor193 : OnRange (fun q => q ∣ common) 193 225 :=
  covers_sound 193 32 rfl

private theorem factor225 : OnRange (fun q => q ∣ common) 225 257 :=
  covers_sound 225 32 rfl

private theorem factor257 : OnRange (fun q => q ∣ common) 257 289 :=
  covers_sound 257 32 rfl

private theorem factor289 : OnRange (fun q => q ∣ common) 289 321 :=
  covers_sound 289 32 rfl

private theorem factor321 : OnRange (fun q => q ∣ common) 321 353 :=
  covers_sound 321 32 rfl

private theorem factor353 : OnRange (fun q => q ∣ common) 353 385 :=
  covers_sound 353 32 rfl

private theorem factor385 : OnRange (fun q => q ∣ common) 385 417 :=
  covers_sound 385 32 rfl

private theorem factor417 : OnRange (fun q => q ∣ common) 417 449 :=
  covers_sound 417 32 rfl

private theorem factor449 : OnRange (fun q => q ∣ common) 449 481 :=
  covers_sound 449 32 rfl

private theorem factor481 : OnRange (fun q => q ∣ common) 481 513 :=
  covers_sound 481 32 rfl

private theorem factor513 : OnRange (fun q => q ∣ common) 513 545 :=
  covers_sound 513 32 rfl

private theorem factor545 : OnRange (fun q => q ∣ common) 545 577 :=
  covers_sound 545 32 rfl

private theorem factor577 : OnRange (fun q => q ∣ common) 577 609 :=
  covers_sound 577 32 rfl

private theorem factor609 : OnRange (fun q => q ∣ common) 609 641 :=
  covers_sound 609 32 rfl

private theorem factor641 : OnRange (fun q => q ∣ common) 641 667 :=
  covers_sound 641 26 rfl

private theorem allFactors : OnRange (fun q => q ∣ common) 1 667 :=
  stitch
    (stitch
      (stitch
        (stitch factor1 factor33)
        (stitch factor65 (stitch factor97 factor129)))
      (stitch
        (stitch factor161 factor193)
        (stitch factor225 (stitch factor257 factor289))))
    (stitch
      (stitch
        (stitch factor321 factor353)
        (stitch factor385 (stitch factor417 factor449)))
      (stitch
        (stitch factor481 (stitch factor513 factor545))
        (stitch factor577 (stitch factor609 factor641))))

-- A row at index i supplies the witness for x = 2*i + 1.
private abbrev SieveRow (x y : ℕ) : Prop :=
  x * (x - 1) < y ∧ y < x ^ 2 ∧
    (y % 6 = 1 ∨ y % 6 = 5) ∧ Nat.gcd y common = 1

private def HasWitness (i : ℕ) : Prop :=
  ∃ y : ℕ, SieveRow (2 * i + 1) y

private def rows : ℕ → List ℕ → Bool
  | _, [] => true
  | a, y :: ys => decide (SieveRow (2 * a + 1) y) && rows (a + 1) ys

private theorem rows_sound (a : ℕ) (ys : List ℕ) (h : rows a ys = true) :
    OnRange HasWitness a (a + ys.length) := by
  induction ys generalizing a with
  | nil =>
    intro i lo hi
    rw [List.length_nil] at hi
    omega
  | cons y ys ih =>
    rw [rows, Bool.and_eq_true] at h
    intro i lo hi
    by_cases he : i = a
    · subst i
      exact ⟨y, of_decide_eq_true h.1⟩
    · rw [List.length_cons] at hi
      exact ih (a + 1) h.2 i (by omega) (by omega)

private theorem row167 : OnRange HasWitness 167 175 :=
  rows_sound 167 [112223, 113567, 114913, 116279, 117643, 118973, 120401, 121789] rfl

private theorem row175 : OnRange HasWitness 175 183 :=
  rows_sound 175 [123191, 124601, 126023, 127447, 128879, 130307, 131759, 133213] rfl

private theorem row183 : OnRange HasWitness 183 191 :=
  rows_sound 183 [134683, 136139, 137639, 139123, 140617, 142123, 143629, 145139] rfl

private theorem row191 : OnRange HasWitness 191 199 :=
  rows_sound 191 [146683, 148207, 149767, 151303, 152879, 154439, 156019, 157579] rfl

private theorem row199 : OnRange HasWitness 199 207 :=
  rows_sound 199 [159199, 160789, 162391, 164023, 165617, 167269, 168913, 170557] rfl

private theorem row207 : OnRange HasWitness 207 215 :=
  rows_sound 207 [172223, 173867, 175543, 177239, 178921, 180623, 182309, 184039] rfl

private theorem row215 : OnRange HasWitness 215 223 :=
  rows_sound 215 [185753, 187477, 189223, 190921, 192697, 194479, 196247, 198017] rfl

private theorem row223 : OnRange HasWitness 223 231 :=
  rows_sound 223 [199807, 201599, 203393, 205201, 207017, 208843, 210671, 212507] rfl

private theorem row231 : OnRange HasWitness 231 239 :=
  rows_sound 231 [214363, 216217, 218087, 219959, 221831, 223711, 225619, 227519] rfl

private theorem row239 : OnRange HasWitness 239 247 :=
  rows_sound 239 [229433, 231359, 233279, 235211, 237163, 239119, 241079, 243031] rfl

private theorem row247 : OnRange HasWitness 247 255 :=
  rows_sound 247 [245023, 247007, 248987, 250993, 253003, 255023, 257017, 259033] rfl

private theorem row255 : OnRange HasWitness 255 263 :=
  rows_sound 255 [261101, 263167, 265207, 267277, 269351, 271429, 273527, 275623] rfl

private theorem row263 : OnRange HasWitness 263 271 :=
  rows_sound 263 [277703, 279823, 281959, 284083, 286199, 288361, 290509, 292679] rfl

private theorem row271 : OnRange HasWitness 271 279 :=
  rows_sound 271 [294829, 297023, 299197, 301381, 303593, 305803, 308017, 310243] rfl

private theorem row279 : OnRange HasWitness 279 287 :=
  rows_sound 279 [312469, 314719, 316961, 319223, 321469, 323759, 326023, 328327] rfl

private theorem row287 : OnRange HasWitness 287 295 :=
  rows_sound 287 [330623, 332921, 335221, 337543, 339887, 342211, 344567, 346903] rfl

private theorem row295 : OnRange HasWitness 295 303 :=
  rows_sound 295 [349241, 351643, 354023, 356399, 358793, 361183, 363589, 366019] rfl

private theorem row303 : OnRange HasWitness 303 311 :=
  rows_sound 303 [368447, 370879, 373301, 375761, 378223, 380657, 383153, 385639] rfl

private theorem row311 : OnRange HasWitness 311 319 :=
  rows_sound 311 [388117, 390581, 393121, 395627, 398149, 400681, 403219, 405767] rfl

private theorem row319 : OnRange HasWitness 319 327 :=
  rows_sound 319 [408311, 410857, 413443, 416023, 418603, 421189, 423791, 426407] rfl

private theorem row327 : OnRange HasWitness 327 333 :=
  rows_sound 327 [429017, 431621, 434267, 436913, 439567, 442217] rfl

private theorem allRows : OnRange HasWitness 167 333 :=
  stitch
    (stitch
      (stitch
        (stitch row167 row175)
        (stitch row183 (stitch row191 row199)))
      (stitch
        (stitch row207 row215)
        (stitch row223 (stitch row231 row239))))
    (stitch
      (stitch
        (stitch row247 row255)
        (stitch row263 (stitch row271 row279)))
      (stitch
        (stitch row287 (stitch row295 row303))
        (stitch row311 (stitch row319 row327))))

end AndricaLowerCertificate
end

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro x hlo hhi hodd
  have hx : 2 * (x / 2) + 1 = x := by omega
  obtain ⟨y, hy⟩ := AndricaLowerCertificate.allRows (x / 2) (by omega) (by omega)
  rw [hx] at hy
  obtain ⟨hloy, hhiy, hmod, hgcd⟩ := hy
  refine ⟨y, Finset.mem_Ioo.mpr ⟨hloy, hhiy⟩, hmod, ?_⟩
  intro q _ hq hqx hqy
  have hdiv := AndricaLowerCertificate.allFactors q (by omega) (by omega)
  have hd := Nat.dvd_gcd hqy hdiv
  rw [hgcd] at hd
  have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
  omega
