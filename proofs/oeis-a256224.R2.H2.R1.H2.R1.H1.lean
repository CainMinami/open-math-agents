import OMAReductions.R_oeis_a256224_R2_H2_R1_H2_R1
import Mathlib

/-!
Finite band `300 < m ≤ 600` with at least four distinct prime factors. Such `m` is one of
330, 390, 420, 462, 510, 546, 570 (checked by a factor certificate for every other `m`). These terms
occur as a(387), a(424), a(475), a(561), a(592), a(631) and a(651). The greedy sequence is replayed
for 651 steps by a structurally recursive search with a bitmask of used values, and each step is
proved equal to the `sInf` in the definition of `f`.
-/

namespace A256224Replay

open OMA.S_oeis_a256224

/-! ### Prime powers by trial division -/

/-- Least divisor of `g` that is at least `d` (or `g` itself once `d * d > g`). -/
def lf (g : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => g
  | k + 1, d => if g < d * d then g else if g % d = 0 then d else lf g k (d + 1)

theorem lf_spec (g : ℕ) (hg : 2 ≤ g) : ∀ k d, 2 ≤ d → (∀ e, 2 ≤ e → e < d → ¬ e ∣ g) →
    g + 2 ≤ d + k → lf g k d = g.minFac := by
  intro k
  induction k with
  | zero =>
    intro d hd hno hk
    exact absurd (dvd_refl g) (hno g hg (by omega))
  | succ k ih =>
    intro d hd hno hk
    have hmf : 2 ≤ g.minFac := (Nat.minFac_prime (by omega)).two_le
    have hge : d ≤ g.minFac := by
      by_contra h
      exact hno g.minFac hmf (by omega) (Nat.minFac_dvd g)
    simp only [lf]
    by_cases h1 : g < d * d
    · rw [if_pos h1]
      have hp : g.Prime := by
        by_contra hnp
        have h2 := Nat.minFac_sq_le_self (by omega) hnp
        have h3 : d * d ≤ g.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul hge hge
        omega
      exact hp.minFac_eq.symm
    · rw [if_neg h1]
      by_cases h2 : g % d = 0
      · rw [if_pos h2]
        exact le_antisymm hge (Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero h2))
      · rw [if_neg h2]
        apply ih (d + 1) (by omega) _ (by omega)
        intro e he1 he2
        by_cases hed : e < d
        · exact hno e he1 hed
        · have : e = d := by omega
          subst this
          exact fun hdv => h2 (Nat.mod_eq_zero_of_dvd hdv)

/-- Divide out `p` repeatedly. -/
def strip (p : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | k + 1, g => if g % p = 0 then strip p k (g / p) else g

theorem strip_spec (p : ℕ) (hp : 2 ≤ p) : ∀ k g, 1 ≤ g →
    (strip p k g = 1 ↔ ∃ j, j ≤ k ∧ g = p ^ j) := by
  intro k
  induction k with
  | zero =>
    intro g _
    simp only [strip]
    constructor
    · intro h; exact ⟨0, le_rfl, by simp [h]⟩
    · rintro ⟨j, hj, rfl⟩
      have : j = 0 := by omega
      subst this; simp
  | succ k ih =>
    intro g hg
    simp only [strip]
    by_cases h : g % p = 0
    · rw [if_pos h]
      obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero h
      have hc : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · subst h0; simp at hg
        · exact h0
      rw [Nat.mul_div_cancel_left c (by omega), ih c hc]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j + 1, by omega, by ring⟩
      · rintro ⟨j, hj, hpj⟩
        rcases j with _ | j
        · simp at hpj
          have : 2 * 1 ≤ p * c := Nat.mul_le_mul hp hc
          omega
        · refine ⟨j, by omega, ?_⟩
          have hpj' : p * c = p * p ^ j := by rw [hpj]; ring
          exact Nat.eq_of_mul_eq_mul_left (by omega) hpj'
    · rw [if_neg h]
      constructor
      · intro h1; exact ⟨0, by omega, by simp [h1]⟩
      · rintro ⟨j, hj, rfl⟩
        rcases j with _ | j
        · simp
        · exfalso; apply h; rw [pow_succ]; exact Nat.mul_mod_left _ _

/-- Boolean prime-power test. -/
def ppB (g : ℕ) : Bool := decide (2 ≤ g) && strip (lf g (g + 1) 2) (g + 1) g == 1

theorem ppB_iff (g : ℕ) : ppB g = true ↔ IsPrimePow g := by
  rw [isPrimePow_nat_iff]
  simp only [ppB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hg, hs⟩
    rw [lf_spec g hg (g + 1) 2 le_rfl (fun e h1 h2 => absurd h2 (by omega)) (by omega)] at hs
    have hmp := Nat.minFac_prime (show g ≠ 1 by omega)
    obtain ⟨j, _, hgj⟩ := (strip_spec _ hmp.two_le (g + 1) g (by omega)).mp hs
    refine ⟨g.minFac, j, hmp, ?_, hgj.symm⟩
    rcases j with _ | j
    · simp at hgj; omega
    · omega
  · rintro ⟨p, k, hp, hk, rfl⟩
    have hpk : p ≤ p ^ k := Nat.le_self_pow (by omega) p
    have hg : 2 ≤ p ^ k := hp.two_le.trans hpk
    refine ⟨hg, ?_⟩
    rw [lf_spec _ hg _ 2 le_rfl (fun e h1 h2 => absurd h2 (by omega)) (by omega),
      Nat.Prime.pow_minFac hp (by omega)]
    have hlt : k < p ^ k := Nat.lt_pow_self hp.one_lt
    exact (strip_spec p hp.two_le _ _ (by omega)).mpr ⟨k, by omega, rfl⟩

/-! ### One greedy step -/

/-- The admissible set in the definition of `f`. -/
def Adm (l : List ℕ) : Set ℕ :=
  {m : ℕ | m ∉ l ∧ IsPrimePow (Nat.gcd (l.getD 1 0) m) ∧ Nat.gcd (l.getD 0 0) m = 1}

theorem f_succ (k : ℕ) : f (k + 1) = sInf (Adm (f k)) :: f k := rfl

def okb (l : List ℕ) (u m : ℕ) : Bool :=
  !(u.testBit m) && Nat.gcd (l.getD 0 0) m == 1 && ppB (Nat.gcd (l.getD 1 0) m)

theorem okb_iff (l : List ℕ) (u : ℕ) (hu : ∀ x, x ∈ l ↔ u.testBit x = true) (m : ℕ) :
    okb l u m = true ↔ m ∈ Adm l := by
  show okb l u m = true ↔
    (m ∉ l ∧ IsPrimePow (Nat.gcd (l.getD 1 0) m) ∧ Nat.gcd (l.getD 0 0) m = 1)
  unfold okb
  rw [hu m, ← ppB_iff]
  cases ppB (Nat.gcd (l.getD 1 0) m) <;> cases u.testBit m <;> simp

def srch (l : List ℕ) (u : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | k + 1, m => bif okb l u m then some m else srch l u k (m + 1)

theorem srch_spec (l : List ℕ) (u : ℕ) : ∀ k m0 v, srch l u k m0 = some v →
    okb l u v = true ∧ ∀ m, m0 ≤ m → m < v → okb l u m = false := by
  intro k
  induction k with
  | zero => intro m0 v h; simp [srch] at h
  | succ k ih =>
    intro m0 v h
    simp only [srch] at h
    cases hb : okb l u m0 with
    | true =>
      rw [hb] at h
      simp only [cond_true, Option.some.injEq] at h
      subst h
      exact ⟨hb, fun m h1 h2 => by omega⟩
    | false =>
      rw [hb] at h
      simp only [cond_false] at h
      obtain ⟨h1, h3⟩ := ih (m0 + 1) v h
      refine ⟨h1, fun m hm1 hm2 => ?_⟩
      by_cases hm : m = m0
      · subst hm; exact hb
      · exact h3 m (by omega) hm2

/-- Advance the pointer below which every positive value is used. -/
def adv (u : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | k + 1, lo => bif u.testBit lo then adv u k (lo + 1) else lo

theorem adv_spec (u : ℕ) : ∀ k lo, (∀ x, 1 ≤ x → x < lo → u.testBit x = true) →
    ∀ x, 1 ≤ x → x < adv u k lo → u.testBit x = true := by
  intro k
  induction k with
  | zero =>
    intro lo h
    simp only [adv]
    exact h
  | succ k ih =>
    intro lo h
    simp only [adv]
    cases hb : u.testBit lo with
    | false =>
      simp only [cond_false]
      exact h
    | true =>
      simp only [cond_true]
      apply ih (lo + 1)
      intro x hx1 hx2
      by_cases hxl : x = lo
      · subst hxl; exact hb
      · exact h x hx1 (by omega)

/-! ### Replaying the history -/

abbrev St := List ℕ × ℕ × ℕ

def stepA (l : List ℕ) (u lo : ℕ) : Option St :=
  bif okb l u 0 then none else
  match srch l u 3000 lo with
  | some v => some (v :: l, u ||| 2 ^ v, adv (u ||| 2 ^ v) 3000 lo)
  | none => none

def step (s : St) : Option St := stepA s.1 s.2.1 s.2.2

def Inv (k : ℕ) (s : St) : Prop :=
  f k = s.1 ∧ (∀ x, x ∈ s.1 ↔ s.2.1.testBit x = true) ∧
    (∀ x, 1 ≤ x → x < s.2.2 → s.2.1.testBit x = true)

theorem step_inv (k : ℕ) (l : List ℕ) (u lo : ℕ) (s' : St) (hI : Inv k (l, u, lo))
    (h : stepA l u lo = some s') : Inv (k + 1) s' := by
  obtain ⟨hf, hu, hlo⟩ := hI
  change f k = l at hf
  change ∀ x, x ∈ l ↔ u.testBit x = true at hu
  change ∀ x, 1 ≤ x → x < lo → u.testBit x = true at hlo
  unfold stepA at h
  cases h0 : okb l u 0 with
  | true =>
    rw [h0] at h
    simp at h
  | false =>
    rw [h0] at h
    simp only [cond_false] at h
    cases hs : srch l u 3000 lo with
    | none =>
      rw [hs] at h
      simp at h
    | some v =>
      rw [hs] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨h1, h3⟩ := srch_spec l u 3000 lo v hs
      have hv : v ∈ Adm l := (okb_iff l u hu v).mp h1
      have hmin : sInf (Adm l) = v := by
        apply le_antisymm (Nat.sInf_le hv)
        apply le_csInf ⟨v, hv⟩
        intro m hm
        by_contra hlt
        have hmv : m < v := by omega
        have hmf : okb l u m = true := (okb_iff l u hu m).mpr hm
        by_cases hm0 : m = 0
        · subst hm0
          rw [h0] at hmf
          exact Bool.false_ne_true hmf
        · by_cases hml : m < lo
          · have ht := hlo m (by omega) hml
            unfold okb at hmf
            rw [ht] at hmf
            simp at hmf
          · rw [h3 m (by omega) hmv] at hmf
            exact Bool.false_ne_true hmf
      refine ⟨?_, ?_, ?_⟩
      · show f (k + 1) = v :: l
        rw [f_succ, hf, hmin]
      · intro x
        show x ∈ v :: l ↔ (u ||| 2 ^ v).testBit x = true
        rw [Nat.testBit_or, Nat.testBit_two_pow, List.mem_cons, hu x]
        by_cases hx : x = v
        · subst hx; simp
        · simp [hx, Ne.symm hx]
      · show ∀ x, 1 ≤ x → x < adv (u ||| 2 ^ v) 3000 lo → (u ||| 2 ^ v).testBit x = true
        apply adv_spec
        intro x hx1 hx2
        rw [Nat.testBit_or, hlo x hx1 hx2, Bool.true_or]

def run : ℕ → St → Option St
  | 0, s => some s
  | j + 1, s => (run j s).bind step

theorem run_inv : ∀ j k s s', Inv k s → run j s = some s' → Inv (k + j) s' := by
  intro j
  induction j with
  | zero =>
    intro k s s' hI h
    simp only [run, Option.some.injEq] at h
    subst h
    exact hI
  | succ j ih =>
    intro k s s' hI h
    have h' : (run j s).bind step = some s' := h
    cases hr : run j s with
    | none =>
      rw [hr] at h'
      simp at h'
    | some t =>
      rw [hr] at h'
      obtain ⟨l, u, lo⟩ := t
      have h'' : stepA l u lo = some s' := h'
      rw [show k + (j + 1) = k + j + 1 by omega]
      exact step_inv (k + j) l u lo s' (ih k s (l, u, lo) hI hr) h''

theorem base_mem (x : ℕ) : x ∈ [3, 2, 1] ↔ (14 : ℕ).testBit x = true := by
  by_cases hx : x < 4
  · interval_cases x <;> decide
  · have h16 : (14 : ℕ) < 2 ^ x :=
      lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 4 ≤ x by omega))
    rw [Nat.testBit_eq_false_of_lt h16]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h) <;> omega
    · intro h; exact absurd h (by decide)

def C0 : St := ([3, 2, 1], 14, 4)

theorem inv0 : Inv 0 C0 := by
  refine ⟨rfl, base_mem, ?_⟩
  intro x h1 h2
  change x < 4 at h2
  change (14 : ℕ).testBit x = true
  interval_cases x <;> decide

/-! ### Checkpoints (each chunk replayed by the kernel) -/
def N1 : List ℕ := [148, 365, 126, 73, 225, 146, 215, 114, 205, 136, 355, 108, 71, 201, 142, 335, 102, 67, 195, 134, 189, 130, 171, 128, 183, 124, 305, 96, 61, 177, 122, 413, 90, 59, 175, 118, 161, 78, 133, 116, 147, 100, 153, 112, 159, 110, 53, 121, 106, 165, 94, 155, 84, 145, 104, 235, 72, 47, 98, 141, 92, 117, 80, 129, 88, 301, 60, 43, 111, 86, 123, 70, 41, 135, 82, 125, 66, 85, 76, 185, 54, 37, 105, 74, 91, 48, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 50, 69, 52, 115, 36, 23, 75, 46, 63, 40, 57, 44, 45, 34, 95, 42, 19, 49, 38, 119, 30, 17, 32, 51, 20, 39, 28, 65, 24, 13, 33, 26, 55, 18, 11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5, 14, 15, 8, 9, 4]

def C1 : St := (N1 ++ C0.1, 21153791001288030393215964323417516425039091055906858090745446767172710601583359084055082565211381477421437991330391496065022, 79)

theorem ch1 : run 149 C0 = some C1 := by decide +kernel

theorem inv1 : Inv 149 C1 := run_inv 149 0 C0 C1 inv0 ch1

def N2 : List ℕ := [208, 515, 168, 103, 279, 206, 285, 196, 505, 174, 101, 273, 202, 679, 180, 97, 265, 194, 275, 156, 253, 188, 209, 162, 247, 184, 221, 150, 169, 261, 182, 267, 170, 89, 187, 178, 255, 176, 243, 160, 249, 172, 415, 144, 83, 231, 166, 259, 120, 217, 158, 203, 138, 245, 164, 395, 132, 79, 143, 237, 154, 213, 152, 207, 140, 219]

def C2 : St := (N2 ++ C1.1, 2508228255056559327717299405517639477515382672702502739363447755368892460176129776775807253717799178837726876982471618072390923746131021319228124674296704732121984334860089361751464420236098936056804540414, 107)

theorem ch2 : run 66 C1 = some C2 := by decide +kernel

theorem inv2 : Inv 215 C2 := run_inv 66 149 C1 C2 inv1 ch2

def N3 : List ℕ := [323, 254, 399, 250, 371, 222, 343, 248, 329, 216, 287, 244, 357, 242, 345, 238, 333, 230, 321, 236, 309, 220, 339, 232, 565, 204, 113, 303, 226, 297, 200, 327, 224, 545, 198, 109, 315, 218, 535, 192, 107, 291, 214, 351, 190, 299, 212, 325, 186, 295]

def C3 : St := (N3 ++ C2.1, 2508228255056559327717299405517639598282295551657811180500503867042756422802742366091848573313977561309145717490223290607205796894847926357069729361522443365449918435200163646927189649373392883148132450302, 127)

theorem ch3 : run 50 C2 = some C3 := by decide +kernel

theorem inv3 : Inv 265 C3 := run_inv 50 215 C2 C3 inv2 ch3

def N4 : List ℕ := [405, 292, 411, 290, 393, 286, 387, 280, 381, 284, 417, 260, 139, 385, 278, 685, 252, 137, 369, 274, 429, 272, 377, 240, 403, 266, 341, 234, 319, 268, 1441, 210, 131, 363, 262, 375, 256, 635, 228, 127]

def C4 : St := (N4 ++ C3.1, 60844839774924148238142269859916978064086373404491991975915826011673682734432134714646288481719754139091013723359270405284690822168610426907578157328806806119856417378962370441098516368027172400671582678279255116968452403213273090903532034493797918281563314002835249268268268759041000818327154238108213589596899710667901206687442395125088726812225993282277280330084595476294816211360658133671411963786334450863783093887208453193072638, 149)

theorem ch4 : run 40 C3 = some C4 := by decide +kernel

theorem inv4 : Inv 305 C4 := run_inv 40 265 C3 C4 inv3 ch4

def N5 : List ℕ := [447, 322, 459, 320, 289, 288, 391, 310, 437, 282, 361, 308, 475, 276, 445, 316, 785, 264, 157, 441, 314, 455, 258, 427, 304, 1057, 270, 151, 425, 302, 745, 246, 149, 435, 298, 423, 296]

def C5 : St := (N5 ++ C4.1, 60844839774924148238142269859916978064086373404491991975915826011673682734432134714646288481719754139091013723359271949491335317641467730491461205709140130984432864996442510374555146543347362794858889139166652736594968353863330414709565940046693085174282350051965085809629400066692505486019051751957684220634828900786367547663782875150558074414815264962848241271338136457632037645614181053283827680587254662917901299107639679294373886, 163)

theorem ch5 : run 37 C4 = some C5 := by decide +kernel

theorem inv5 : Inv 342 C5 := run_inv 37 305 C4 C5 inv4 ch5

def N6 : List ℕ := [356, 575, 318, 485, 352, 865, 312, 173, 495, 346, 489, 340, 483, 344, 497, 306, 469, 338, 1169, 300, 167, 477, 334, 471, 332, 465, 328, 815, 294, 163, 453, 326]

def C6 : St := (N6 ++ C5.1, 60844839774924148238142269859916978064086373404491991975915826011673682734432134722664267790862205228929243632923004973818384696621740143598672356124726760513798026149690340722803136752042369632975298861354165759753483407509486977045365954159046594975150933790240449457659429335450003188201093802461026857091484372727348815315446912279009116037237749471834987945651794309917720401017863589772083861138772399238720895963738921385328638, 179)

theorem ch6 : run 32 C5 = some C6 := by decide +kernel

theorem inv6 : Inv 374 C6 := run_inv 32 342 C5 C6 inv5 ch6

def N7 : List ℕ := [513, 364, 573, 374, 191, 493, 382, 561, 350, 517, 348, 473, 376, 407, 336, 451, 370, 539, 342, 511, 368, 1267, 330, 181, 537, 362, 895, 324, 179, 501, 358, 525]

def C7 : St := (N7 ++ C6.1, 60844839774924148238142269859916978064086373404491994516914896974661739845086511520536713741853964815527096494034418646574258640313219150493067310305435950558137370720724274108889238522808186930077988272467468163588050474717464970163408458494022834371137409769698135997869810591754068413347215603256382349069994527300199540863365727636190120642198783404876890696818565430549850651262126330488652166925107298674314947458938103463411710, 193)

theorem ch7 : run 32 C6 = some C7 := by decide +kernel

theorem inv7 : Inv 406 C7 := run_inv 32 374 C6 C7 inv6 ch7

def N8 : List ℕ := [412, 531, 380, 519, 406, 585, 404, 995, 378, 199, 553, 398, 1379, 390, 197, 559, 394, 533, 360, 481, 392, 555, 388, 965, 354, 193, 507, 386]

def C8 : St := (N8 ++ C7.1, 60844839774924148251335891353618016494534877941537894923672344978758531075737009590607273738011238536017055316717925280919025987728189546578695345355867532199336800091818908340189498190283145336033255658667094256675143407355213042214431735555361956083128950897386364783851270905816337453421428919498880469726034102456655005477583360966684837359158547886827088474484080709093915258730062006239419095389627453531986113718834929980145662, 211)

theorem ch8 : run 28 C7 = some C8 := by decide +kernel

theorem inv8 : Inv 434 C8 := run_inv 28 406 C7 C8 inv7 ch8

def N9 : List ℕ := [629, 396, 527, 436, 589, 384, 551, 430, 609, 428, 581, 372, 595, 424, 1055, 366, 211, 597, 422, 591, 418, 579, 410, 567, 416, 549, 400, 543]

def C9 : St := (N9 ++ C8.1, 60844839774924148251335891353618016494534877941537894923672344978758531075737009590607273738011238536017055316717925666970687111596403872474666107450950863415480911996188943323553655734113192934580031400976095105682740733782413963868010283621956182499505447487371373526916750092607307655474082497647981914348032367620636854113893853929963401152366100576249816375112532683821871727138607055805418376743176565077550424541111311763767294, 223)

theorem ch9 : run 28 C8 = some C9 := by decide +kernel

theorem inv9 : Inv 462 C9 := run_inv 28 434 C8 C9 inv8 ch9

def N10 : List ℕ := [1135, 408, 227, 621, 454, 627, 448, 649, 402, 583, 452, 2453, 420, 223, 605, 446, 615, 442, 603, 440, 663, 434]

def C10 : St := (N10 ++ C9.1, 2670418719608855466300400528981999349779645681900736612537086783321396989509379043679848036793052616628347506019210710521670846811670811615982098252919600415571423776244135425960198066367405060593353945188408574868303085969341137086771447252020649679010907656673638040143891845461713283717000760214969084197887630913561822196978011318596547539826217787709895274447297334614591095359395459322289192879243462032405340088498617911275433277584265354133243612183411105231751866507643008629940030309243598881040102312153297515128448484483998783487599269250790395476771544029043835263016865176153489470155193534339567566444128133961825204994116140513824166632124718381064157576584708246642199466605405705765724970478167073075686475940201557393406, 229)

theorem ch10 : run 22 C9 = some C10 := by decide +kernel

theorem inv10 : Inv 484 C10 := run_inv 22 462 C9 C10 inv9 ch10

def N11 : List ℕ := [1195, 426, 239, 651, 478, 639, 460, 633, 476, 645, 472, 1165, 468, 233, 611, 466, 637, 414, 623, 464, 1603, 450, 229, 625, 458]

def C11 : St := (N11 ++ C10.1, 2670418719608855466300400528981999349779645681900736612537086783321396989509379043679848036793052616628347506019210710521670846811670811615982098252919600415571423776244135425960198066367405060593353945188408574868303085969341137086771447252020649679010908012372969856896248805596225807855915286768845181300602186259346572226442569471814459418086827179465235162075466463009661056753924585107302137595385821051420524798785209190315393363660528446553399401908216257659084350456843828564525394189727728767017122458720784965374915686306698348601832893741127301569305961792844869252407804501950748551880201931701467317930833765014314999349207178773466628567420151132069870146104628324368979139309027990539401572968730746386313327030148354015230, 241)

theorem ch11 : run 25 C10 = some C11 := by decide +kernel

theorem inv11 : Inv 509 C11 := run_inv 25 484 C10 C11 inv10 ch11

def N12 : List ℕ := [444, 725, 506, 1255, 438, 251, 705, 502, 695, 432, 665, 496, 675, 494, 681, 490, 669, 488, 657, 484, 723, 470, 241, 655, 482]

def C12 : St := (N12 ++ C11.1, 2670418719608855466300400528981999349779645681900736612537086783321396989509379043679848036793052616628347506019210710521670846811670811615982098252919600415571423776244135425960198066367405060593353945188408574868303085969341137086771447252020649679010908012372969856896248805596225807855915286768845181300602186259346572226442569471814459418086827179465235162695827564318984312884455438817720215220139668606742266219954987919015557900694580938470976295018740962259753135688017331449841184862236499479625615171535638331262975051576260142921316837272048016905339994414834472234555546960555179883708886527577354460086948757109658148793291091261117885801063834712030572611057504089299007189889548907910657066850820232489440938479785514893310, 257)

theorem ch12 : run 25 C11 = some C12 := by decide +kernel

theorem inv12 : Inv 534 C12 := run_inv 25 509 C11 C12 inv11 ch12

def N13 : List ℕ := [1315, 462, 263, 699, 526, 693, 524, 687, 518, 771, 520, 257, 689, 514, 715, 474, 671, 512, 759, 508, 713, 456, 529, 500, 667]

def C13 : St := (N13 ++ C12.1, 2670418719608855466300400528981999349779645681900736612537086783321396989509379043679848036793052616628347506019210710521670846811670811615982098252919600415571423776244135425960198066367405060593353945188408574868303085969341137086771447252020649679010908012372969856896248805596225807855915286768845181300602186259346572226442569471814459418802054833786340758733608875086489613257240982473303615676645818826473290487140570677213673260080660297959932221053527644786370857742396477207673873884291869170200116748236259756497642969947663402452390336673049579488943754764161643095456723412064306044978432495520184758327421413952529776364308933573514651930072532918191951875822457424913280130812645986966931220609418811701673305371316741734398, 269)

theorem ch13 : run 25 C12 = some C13 := by decide +kernel

theorem inv13 : Inv 559 C13 := run_inv 25 534 C12 C13 inv12 ch13

def N14 : List ℕ := [791, 492, 763, 530, 749, 486, 721, 544, 1897, 480, 271, 755, 542, 1345, 504, 269, 707, 538, 735, 536]

def C14 : St := (N14 ++ C13.1, 2670418719608855466300400528981999349779645681900736612537086783321396989509379043679848036793052616628347506019210710521670846811670811615982098252919600415571423776255456868705024042429878103045198753050534504538003364816892596915456393107959565155226483636877190940557918161034932670708617281730113930451135032529182918146646191168629282065577084143387551019224509497798423099757962836596560164614194981814912697811947870036206495772260438918396359489825468972129507489011364686307840503617916603711648247812385283918150592547635792423967429776058631838088261782660761727775963737463857533879137771305786155875729049899332448657335405335285070767851475453677573793053700353937734342763258075836014840704485613756242346257088638064001022, 277)

theorem ch14 : run 20 C13 = some C14 := by decide +kernel

theorem inv14 : Inv 579 C14 := run_inv 20 559 C13 C14 inv13 ch14

def N15 : List ℕ := [522, 281, 711, 562, 765, 532, 775, 516, 805, 556, 1939, 510, 277, 697, 554, 779, 498, 703, 550, 777, 548]

def C15 : St := (N15 ++ C14.1, 2670418719608855466300400528981999349779645681900736612537086783321396989509379043679848036793052616628347506019210710521670846811670811615982098252919600465363655540801034237896007939818017249525372797168324991387631157466728259034746601419422633889081990356160196764195123647741962269537227092537262170059656759932785703710586299982608056149704558387569544946317913579626300157544958740040735410133504206959739145765128134845549465169443984939358366947870690613931987797030376566034958937377785280558421583167688554232533240917234438778509444067211386319115229147833414108221329572363860664717748067995030583069970445676498040841193783379164832777848599965651541510369000530259146893318031877694970196990154045897021367971171181803864062, 283)

theorem ch15 : run 21 C14 = some C15 := by decide +kernel

theorem inv15 : Inv 600 C15 := run_inv 21 579 C14 C15 inv14 ch15

def N16 : List ℕ := [584, 753, 580, 747, 578, 741, 560, 729, 572, 717, 574, 825, 568, 1415, 528, 283, 795, 566, 1405]

def C16 : St := (N16 ++ C15.1, 2670418719608855466300400528981999349779645681900736612537086783321396989509379043679848036793052616628347506019210710521670846811670811615982098252919600465363655540801034237896007939818017249525372797168324991387631157466728259034746601419422633889081990356160196764195123647741962269537227092537262170059656760840329877961052640787543759879200757846065560517670994252096129337088331955648715247246530703953989957289367189890326304036089873173056683277664160565579791229641598558393723660282596656733961918390795866765888288785850159097199615932028966880767986434555284738114575666202187640063074957313792121056359874970728619133118939849491832193927334563731519808983686739425594799707691713835498175962581290443953122232436125908074494, 293)

theorem ch16 : run 19 C15 = some C16 := by decide +kernel

theorem inv16 : Inv 619 C16 := run_inv 19 600 C15 C16 inv15 ch16

def N17 : List ℕ := [737, 604, 871, 540, 793, 602, 767, 552, 845, 596, 905, 546, 835, 592, 1465, 534, 293, 789, 586, 783]

def C17 : St := (N17 ++ C16.1, 2670418719608855466300400528981999349779645681900736612537086783321396989509379043679848036793052616628347506019210710521670846811670811615982098252919600465363655540801034237896007939818017249525372797168324991387631157466728259034746601419422633889081990356160196764195123647741962269537227092538282977079046054658937210261222757670592198808464575365715767128487262148847167898537051101104839613904954684849752682481235989307066669588170523955444058086207113568933067261203880849789950823934607780102429429163798733859228425947199393349487810410622463346660065583737300987174331238572660873457194210399777291461262705581930317675883314778757748635466917210888264905788994108253723748785457233643273337454975148889361023766245208330600446, 307)

theorem ch17 : run 20 C16 = some C17 := by decide +kernel

theorem inv17 : Inv 639 C17 := run_inv 20 619 C16 C17 inv16 ch17

def N18 : List ℕ := [799, 614, 731, 570, 833, 598, 847, 564, 803, 590, 781, 558]

def C18 : St := (N18 ++ C17.1, 2670418719608855466300400528981999349779645681900736612537086783321396989509379043679848036793052616628347506019210710521670846811670811615982098252919600465363655540801034237896007939818017249525372797168324991387631157466728259034746601419422633889081990356160196764195123647741962269537227092538282977079046054658937210261222757670592198808464575365715767128487262148847167898537051101104839613904954684849752682481235989307066669588170523955444058086207113568933067261203880849790889320816016261259233630420278715414202394745365056172052446181657291782337451520761019390840051961859667021683797180625668180549778633975322080794632897615876667422348411245038941913751365894276598129162268279074865955836930581212715372012353509706956798, 307)

theorem ch18 : run 12 C17 = some C18 := by decide +kernel

theorem inv18 : Inv 651 C18 := run_inv 12 639 C17 C18 inv17 ch18

theorem f_len (k : ℕ) : (f k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [f_succ, List.length_cons, ih]

theorem rev_stable (n : ℕ) : ∀ j i, i < n + 3 →
    (f (n + j)).reverse.getD i 0 = (f n).reverse.getD i 0 := by
  intro j
  induction j with
  | zero => intro i _; rfl
  | succ j ih =>
    intro i hi
    rw [show n + (j + 1) = (n + j) + 1 by omega, f_succ, List.reverse_cons,
      List.getD_append _ _ _ _ (by rw [List.length_reverse, f_len]; omega), ih i hi]

/-- Target positions `(n, a n)`. -/
def targets : List (ℕ × ℕ) :=
  [(387, 330), (424, 390), (475, 420), (561, 462), (592, 510), (631, 546), (651, 570)]

def chkT (l : List ℕ) : Bool := targets.all fun e => l.reverse.getD (e.1 - 1) 0 == e.2

theorem hf651 : f 651 = C18.1 := inv18.1

theorem chk_ok : chkT C18.1 = true := by decide +kernel

theorem term_eq (n m : ℕ) (hmem : (n, m) ∈ targets) : a n = m := by
  have hn : n ≤ 651 := by
    simp only [targets, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    omega
  have hc := List.all_eq_true.mp chk_ok (n, m) hmem
  simp only [beq_iff_eq] at hc
  have hs := rev_stable n (651 - n) (n - 1) (by omega)
  rw [show n + (651 - n) = 651 by omega, hf651] at hs
  unfold a
  rw [← hs, hc]

/-! ### Factor certificate for the band -/

def tdiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, d => if n < d * d then true else if n % d = 0 then false else tdiv n k (d + 1)

theorem tdiv_spec (n : ℕ) : ∀ k d, tdiv n k d = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro k
  induction k with
  | zero => intro d h; simp [tdiv] at h
  | succ k ih =>
    intro d h m hdm hmm hdvd
    simp only [tdiv] at h
    by_cases h1 : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : n % d = 0
      · rw [if_pos h2] at h
        exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
        · exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h m hlt hmm hdvd

def isP (n : ℕ) : Bool := decide (2 ≤ n) && tdiv n 80 2

theorem isP_sound {n : ℕ} (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, ht⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hmp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  exact tdiv_spec n 80 2 ht (Nat.minFac n) hmp.two_le (by simpa [sq] using hsq) (Nat.minFac_dvd n)

/-- Prime divisors of `m` found by scanning `d` upward. -/
def pfs (m : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, d => bif m % d == 0 && isP d then d :: pfs m k (d + 1) else pfs m k (d + 1)

theorem pfs_prime (m : ℕ) : ∀ k d t, t ∈ pfs m k d → t.Prime := by
  intro k
  induction k with
  | zero => intro d t h; simp [pfs] at h
  | succ k ih =>
    intro d t h
    simp only [pfs] at h
    cases hb : (m % d == 0 && isP d) with
    | true =>
      rw [hb] at h
      simp only [cond_true, List.mem_cons] at h
      rcases h with rfl | h
      · simp only [Bool.and_eq_true] at hb
        exact isP_sound hb.2
      · exact ih (d + 1) t h
    | false =>
      rw [hb] at h
      simp only [cond_false] at h
      exact ih (d + 1) t h

theorem strip_dvd (t p : ℕ) (hp : p.Prime) (hpt : ¬ p ∣ t) : ∀ k g, p ∣ g → p ∣ strip t k g := by
  intro k
  induction k with
  | zero => intro g h; exact h
  | succ k ih =>
    intro g h
    simp only [strip]
    by_cases h0 : g % t = 0
    · rw [if_pos h0]
      apply ih
      have hg : g = t * (g / t) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)).symm
      rw [hg] at h
      exact ((Nat.Prime.dvd_mul hp).mp h).resolve_left hpt
    · rw [if_neg h0]; exact h

def rem : List ℕ → ℕ → ℕ
  | [], g => g
  | t :: T, g => rem T (strip t 16 g)

theorem rem_dvd (p : ℕ) (hp : p.Prime) : ∀ T g, p ∣ g → (∀ t ∈ T, ¬ p ∣ t) → p ∣ rem T g := by
  intro T
  induction T with
  | nil => intro g h _; exact h
  | cons t T ih =>
    intro g h hT
    simp only [rem]
    apply ih
    · exact strip_dvd t p hp (hT t (by simp)) 16 g h
    · intro t' ht'; exact hT t' (by simp [ht'])

theorem card_le (m : ℕ) (T : List ℕ) (hT : ∀ t ∈ T, t.Prime) (hr : rem T m = 1) :
    m.primeFactors.card ≤ T.length := by
  calc m.primeFactors.card ≤ T.toFinset.card := by
        apply Finset.card_le_card
        intro p hp
        rw [Nat.mem_primeFactors] at hp
        obtain ⟨hpp, hpd, _⟩ := hp
        rw [List.mem_toFinset]
        by_contra hnot
        have hnd : ∀ t ∈ T, ¬ p ∣ t := by
          intro t ht hdvd
          have := (Nat.prime_dvd_prime_iff_eq hpp (hT t ht)).mp hdvd
          exact hnot (this ▸ ht)
        have h1 := rem_dvd p hpp T m hpd hnd
        rw [hr] at h1
        exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)
    _ ≤ T.length := List.toFinset_card_le T

def tgt : List ℕ := [330, 390, 420, 462, 510, 546, 570]

def dsp : ℕ → Bool
  | 0 => true
  | k + 1 => (decide (k ≤ 300) || decide (k ∈ tgt) ||
      (decide ((pfs k k 2).length ≤ 3) && rem (pfs k k 2) k == 1)) && dsp k

theorem dsp_ok : dsp 601 = true := by decide +kernel

theorem dsp_spec : ∀ N, dsp N = true → ∀ k < N, 300 < k →
    k ∈ tgt ∨ ((pfs k k 2).length ≤ 3 ∧ rem (pfs k k 2) k = 1) := by
  intro N
  induction N with
  | zero => intro _ k hk; omega
  | succ N ih =>
    intro h k hk h1
    simp only [dsp, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨h3, h4⟩ := h
    by_cases hlt : k < N
    · exact ih h4 k hlt h1
    · have hkN : k = N := by omega
      subst hkN
      rcases h3 with (h5 | h5) | h5
      · omega
      · exact Or.inl h5
      · exact Or.inr h5

theorem dispatch (m : ℕ) (h1 : 300 < m) (h2 : m ≤ 600) (h4 : 4 ≤ m.primeFactors.card) :
    m ∈ tgt := by
  rcases dsp_spec 601 dsp_ok m (by omega) h1 with h | ⟨hl, hr⟩
  · exact h
  · have := card_le m (pfs m m 2) (pfs_prime m m 2) hr
    omega

end A256224Replay

open A256224Replay in
theorem OMA.solution : OMA.R_oeis_a256224_R2_H2_R1_H2_R1.H1 := by
  intro m h1 h2 h4
  have hm := dispatch m h1 h2 h4
  simp only [tgt, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨387, by norm_num, term_eq 387 330 (by simp [targets])⟩
  · exact ⟨424, by norm_num, term_eq 424 390 (by simp [targets])⟩
  · exact ⟨475, by norm_num, term_eq 475 420 (by simp [targets])⟩
  · exact ⟨561, by norm_num, term_eq 561 462 (by simp [targets])⟩
  · exact ⟨592, by norm_num, term_eq 592 510 (by simp [targets])⟩
  · exact ⟨631, by norm_num, term_eq 631 546 (by simp [targets])⟩
  · exact ⟨651, by norm_num, term_eq 651 570 (by simp [targets])⟩
