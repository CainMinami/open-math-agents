import OMAReductions.R_oeis_a318487_R1_H2_R1_H2_R1

/- Even numbers 200254 < n <= 400508 as sums of two lucky-indexed lucky numbers.

The sieve lemmas (`surv_*`, `lucky_*`, `chase_form`, `tb_orP`, `tb_orS`) are adapted from the merged
proof of oeis-a318487.R1.H2.R1.H1, whose table in turn goes back to @adammcarter
(oeis-a318487.R1.H1, #234825). New here: the stride table `D = [lucky 3057, ..., lucky 1]` is checked
against the first 397 strides only, each lucky-indexed value uses only the strides below it, and
a thinned set of half-values still has a sumset covering the whole band. -/

namespace A318B2

open OMA.S_oeis_a318487

/-- Undo the sieve stages with strides `ds`; the `Nat.rec` forces evaluation at every step. -/
noncomputable def chase (ds : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun k => k)
    (fun d _ ih k => Nat.rec (motive := fun _ => ℕ) (ih (nat_lit 0))
      (fun m _ => ih (Nat.add m (nat_lit 1))) (Nat.add k (Nat.div k (Nat.sub d (nat_lit 1))))) ds

theorem chase_cons (d : ℕ) (ds : List ℕ) (k : ℕ) :
    chase (d :: ds) k = chase ds (k + k / (d - 1)) := by
  show Nat.rec (motive := fun _ => ℕ) (chase ds 0) (fun m _ => chase ds (m + 1))
    (k + k / (d - 1)) = _
  cases (k + k / (d - 1)) <;> rfl

def dlist : ℕ → List ℕ
  | 0 => []
  | s + 1 => lucky (s + 1) :: dlist s

/-- `L = dlist n`, checked with all strides. -/
noncomputable def chkR : List ℕ → ℕ → Bool
  | [], n => Nat.beq n 0
  | v :: vs, n => !(Nat.beq n 0) && (Nat.beq v (Nat.add (Nat.mul 2 (chase vs n)) 1) && chkR vs (n - 1))

/-- `c` table entries `lucky n, lucky (n-1), ...` checked with the strides `S`. -/
noncomputable def chkT (S : List ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | c + 1, v :: vs, n => Nat.beq v (Nat.add (Nat.mul 2 (chase S n)) 1) && chkT S c vs (n - 1)

/-- Every entry of `A` is `0` or the half-value belonging to the matching stride. -/
noncomputable def chkA : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, v :: vs => (Nat.beq a 0 || Nat.beq a (chase (v :: vs) (Nat.sub v 1))) && chkA as vs

def orP : List ℕ → ℕ
  | [] => 0
  | a :: as => Nat.lor (Nat.pow 2 a) (orP as)

def orS (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => Nat.lor (Nat.shiftLeft B a) (orS B as)

theorem surv_succ (s k : ℕ) :
    survivors (s + 1) k = survivors s (k + k / (survivors s (s + 1) - 1)) := rfl

theorem surv_ge : ∀ s k, 2 * k + 1 ≤ survivors s k := by
  intro s
  induction s with
  | zero => intro k; simp [survivors]
  | succ s ih =>
    intro k
    rw [surv_succ]
    have := ih (k + k / (survivors s (s + 1) - 1))
    generalize k / (survivors s (s + 1) - 1) = c at this ⊢
    omega

theorem surv_mono : ∀ s, StrictMono (survivors s) := by
  intro s
  induction s with
  | zero => intro a b h; simp only [survivors]; omega
  | succ s ih =>
    intro a b h
    rw [surv_succ, surv_succ]
    apply ih
    have : a / (survivors s (s + 1) - 1) ≤ b / (survivors s (s + 1) - 1) :=
      Nat.div_le_div_right h.le
    omega

theorem surv_stab (s k : ℕ) (h : k + 1 < survivors s (s + 1)) :
    survivors (s + 1) k = survivors s k := by
  rw [surv_succ, Nat.div_eq_of_lt (by omega), Nat.add_zero]

theorem lucky_ge (k : ℕ) : 2 * k + 1 ≤ lucky k := surv_ge k k

theorem lucky_succ (s : ℕ) : lucky (s + 1) = survivors s (s + 1) := by
  unfold lucky
  apply surv_stab
  have := surv_ge s (s + 1)
  omega

theorem surv_up (s k : ℕ) : ∀ t, (∀ i, s < i → i ≤ s + t → k + 1 < lucky i) →
    survivors (s + t) k = survivors s k := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    rw [← Nat.add_assoc, surv_stab, ih (fun i h1 h2 => h i h1 (by omega))]
    rw [← lucky_succ]
    exact h _ (by omega) (by omega)

theorem lucky_mono : StrictMono lucky := by
  intro a b hab
  have e : survivors b a = survivors a a := by
    have := surv_up a a (b - a) (fun i h1 _ => by have := lucky_ge i; omega)
    rwa [Nat.add_sub_cancel' hab.le] at this
  show survivors a a < survivors b b
  rw [← e]
  exact surv_mono b hab

theorem lucky_cut (T j : ℕ) (hj : j + 1 < lucky (T + 1)) : lucky j = survivors T j := by
  rcases Nat.le_total j T with h | h
  · have := surv_up j j (T - j) (fun i h1 _ => by have := lucky_ge i; omega)
    rw [Nat.add_sub_cancel' h] at this
    rw [this]; rfl
  · have := surv_up T j (j - T) (fun i h1 _ => by
      have := lucky_mono.monotone (show T + 1 ≤ i by omega); omega)
    rw [Nat.add_sub_cancel' h] at this
    exact this

theorem chase_form : ∀ s k, survivors s k = 2 * chase (dlist s) k + 1 := by
  intro s
  induction s with
  | zero => intro k; rfl
  | succ s ih =>
    intro k
    rw [surv_succ, ← lucky_succ, ih, dlist, chase_cons]

theorem chkR_ok : ∀ L n, chkR L n = true → L = dlist n := by
  intro L
  induction L with
  | nil => intro n h; have h := Nat.eq_of_beq_eq_true h; subst h; rfl
  | cons v vs ih =>
    intro n h
    simp only [chkR, Bool.and_eq_true] at h
    obtain ⟨hn, hv, hr⟩ := h
    cases n with
    | zero => simp at hn
    | succ m =>
      have e := ih m hr
      have hv' : v = 2 * chase vs (m + 1) + 1 := Nat.eq_of_beq_eq_true hv
      rw [hv', dlist, lucky_succ, chase_form, ← e]

/-- Table chunks: entries above stage `T` only need the strides of stage `T`. -/
theorem chkT_ok (T M : ℕ) (hM : M + 1 < lucky (T + 1)) : ∀ c L n, n ≤ M → c ≤ n →
    chkT (dlist T) c L n = true → L.drop c = dlist (n - c) → L = dlist n := by
  intro c
  induction c with
  | zero => intro L n _ _ _ h; simpa using h
  | succ c ih =>
    intro L n hn hc h1 h2
    cases L with
    | nil => simp [chkT] at h1
    | cons v vs =>
      simp only [chkT, Bool.and_eq_true] at h1
      obtain ⟨hv, hr⟩ := h1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hv' : v = 2 * chase (dlist T) (m + 1) + 1 := Nat.eq_of_beq_eq_true hv
      have e : m + 1 - (c + 1) = m - c := by omega
      rw [List.drop_succ_cons, e] at h2
      have := ih vs m (by omega) (by omega) hr h2
      rw [hv', dlist, lucky_cut T (m + 1) (by omega), chase_form, ← this]

theorem chainT (T M n a b c : ℕ) (D : List ℕ) (hM : M + 1 < lucky (T + 1)) (hn : n ≤ M)
    (hb : a + c = b) (hc : b ≤ n)
    (h1 : chkT (dlist T) c (D.drop a) (n - a) = true) (h2 : D.drop b = dlist (n - b)) :
    D.drop a = dlist (n - a) := by
  subst hb
  apply chkT_ok T M hM c _ _ (by omega) (by omega) h1
  rw [List.drop_drop, h2, Nat.sub_sub]

def All (A : List ℕ) : Prop := ∀ a ∈ A, IsLuckyIndexed (2 * a + 1)

theorem All_app {A B : List ℕ} (h1 : All A) (h2 : All B) : All (A ++ B) := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · exact h1 a h
  · exact h2 a h

theorem li_zero : IsLuckyIndexed (2 * 0 + 1) := ⟨0, rfl⟩

theorem chkA_ok : ∀ A n, chkA A (dlist n) = true → All A := by
  intro A
  induction A with
  | nil => intro n _ a ha; simp at ha
  | cons b bs ih =>
    intro n h
    cases n with
    | zero => simp [dlist, chkA] at h
    | succ m =>
      simp only [dlist, chkA, Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨hb, hr⟩ := h
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · rcases hb with hb | hb
        · have := Nat.eq_of_beq_eq_true hb
          subst this
          exact li_zero
        · have hb' : a = chase (dlist (m + 1)) (lucky (m + 1) - 1) := Nat.eq_of_beq_eq_true hb
          refine ⟨m + 1, ?_⟩
          have h1 := lucky_ge (m + 1)
          have h2 : lucky (m + 1) < lucky (m + 1 + 1) := lucky_mono (by omega)
          rw [lucky_cut (m + 1) (lucky (m + 1) - 1) (by omega), chase_form, ← hb']
      · exact ih m hr a ha

theorem tb_orP (L : List ℕ) (i : ℕ) : (orP L).testBit i = true ↔ i ∈ L := by
  induction L with
  | nil => simp [orP]
  | cons a as ih =>
    have e : orP (a :: as) = 2 ^ a ||| orP as := rfl
    rw [e, Nat.testBit_lor, Bool.or_eq_true, ih, List.mem_cons, Nat.testBit_two_pow,
      decide_eq_true_eq, eq_comm]

theorem tb_orS (B : ℕ) (L : List ℕ) (i : ℕ) :
    (orS B L).testBit i = true ↔ ∃ a ∈ L, a ≤ i ∧ B.testBit (i - a) = true := by
  induction L with
  | nil => simp [orS]
  | cons a as ih =>
    have e : orS B (a :: as) = B <<< a ||| orS B as := rfl
    rw [e]
    simp [Nat.testBit_shiftLeft, ih]

/-- Bits `l .. l + w - 1` of `T` are all set. -/
def Win (T l w : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.shiftRight T l) (Nat.pow 2 w)) (Nat.sub (Nat.pow 2 w) 1)

theorem window_use (T l w i : ℕ) (h : Win T l w = true) (hi : i < w) :
    T.testBit (l + i) = true := by
  have h : (T >>> l) % 2 ^ w = 2 ^ w - 1 := Nat.eq_of_beq_eq_true h
  have := congrArg (fun z : ℕ => z.testBit i) h
  simpa [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, hi] using this

set_option maxRecDepth 1000000 in
/-- `[lucky 3057, ..., lucky 1]`. -/
def D : List ℕ :=
  [nat_lit 31021, nat_lit 31003, nat_lit 30999, nat_lit 30997, nat_lit 30969, nat_lit 30949,
  nat_lit 30945, nat_lit 30943, nat_lit 30919, nat_lit 30915, nat_lit 30901, nat_lit 30885,
  nat_lit 30877, nat_lit 30873, nat_lit 30871, nat_lit 30861, nat_lit 30849, nat_lit 30837,
  nat_lit 30817, nat_lit 30807, nat_lit 30793, nat_lit 30789, nat_lit 30777, nat_lit 30775,
  nat_lit 30765, nat_lit 30753, nat_lit 30747, nat_lit 30727, nat_lit 30687, nat_lit 30681,
  nat_lit 30651, nat_lit 30643, nat_lit 30601, nat_lit 30589, nat_lit 30567, nat_lit 30565,
  nat_lit 30559, nat_lit 30547, nat_lit 30543, nat_lit 30541, nat_lit 30537, nat_lit 30529,
  nat_lit 30523, nat_lit 30505, nat_lit 30499, nat_lit 30495, nat_lit 30477, nat_lit 30475,
  nat_lit 30471, nat_lit 30465, nat_lit 30439, nat_lit 30429, nat_lit 30411, nat_lit 30409,
  nat_lit 30397, nat_lit 30387, nat_lit 30373, nat_lit 30369, nat_lit 30367, nat_lit 30337,
  nat_lit 30327, nat_lit 30313, nat_lit 30303, nat_lit 30291, nat_lit 30289, nat_lit 30273,
  nat_lit 30265, nat_lit 30261, nat_lit 30253, nat_lit 30243, nat_lit 30241, nat_lit 30231,
  nat_lit 30229, nat_lit 30225, nat_lit 30207, nat_lit 30181, nat_lit 30163, nat_lit 30159,
  nat_lit 30121, nat_lit 30115, nat_lit 30103, nat_lit 30087, nat_lit 30075, nat_lit 30073,
  nat_lit 30067, nat_lit 30061, nat_lit 30021, nat_lit 30013, nat_lit 29995, nat_lit 29989,
  nat_lit 29973, nat_lit 29971, nat_lit 29959, nat_lit 29949, nat_lit 29925, nat_lit 29913,
  nat_lit 29905, nat_lit 29893, nat_lit 29877, nat_lit 29865, nat_lit 29851, nat_lit 29847,
  nat_lit 29845, nat_lit 29829, nat_lit 29815, nat_lit 29805, nat_lit 29791, nat_lit 29787,
  nat_lit 29781, nat_lit 29779, nat_lit 29757, nat_lit 29751, nat_lit 29721, nat_lit 29715,
  nat_lit 29709, nat_lit 29697, nat_lit 29689, nat_lit 29677, nat_lit 29665, nat_lit 29661,
  nat_lit 29659, nat_lit 29653, nat_lit 29625, nat_lit 29623, nat_lit 29613, nat_lit 29611,
  nat_lit 29599, nat_lit 29595, nat_lit 29589, nat_lit 29577, nat_lit 29563, nat_lit 29535,
  nat_lit 29533, nat_lit 29521, nat_lit 29517, nat_lit 29515, nat_lit 29497, nat_lit 29493,
  nat_lit 29487, nat_lit 29485, nat_lit 29473, nat_lit 29467, nat_lit 29457, nat_lit 29451,
  nat_lit 29437, nat_lit 29413, nat_lit 29391, nat_lit 29371, nat_lit 29349, nat_lit 29341,
  nat_lit 29329, nat_lit 29319, nat_lit 29317, nat_lit 29311, nat_lit 29295, nat_lit 29287,
  nat_lit 29283, nat_lit 29281, nat_lit 29253, nat_lit 29239, nat_lit 29205, nat_lit 29203,
  nat_lit 29193, nat_lit 29185, nat_lit 29175, nat_lit 29157, nat_lit 29149, nat_lit 29143,
  nat_lit 29137, nat_lit 29127, nat_lit 29121, nat_lit 29113, nat_lit 29095, nat_lit 29091,
  nat_lit 29089, nat_lit 29065, nat_lit 29055, nat_lit 29049, nat_lit 29035, nat_lit 29031,
  nat_lit 29025, nat_lit 29005, nat_lit 28995, nat_lit 28993, nat_lit 28989, nat_lit 28987,
  nat_lit 28969, nat_lit 28963, nat_lit 28951, nat_lit 28933, nat_lit 28923, nat_lit 28921,
  nat_lit 28905, nat_lit 28891, nat_lit 28887, nat_lit 28869, nat_lit 28867, nat_lit 28857,
  nat_lit 28855, nat_lit 28843, nat_lit 28837, nat_lit 28827, nat_lit 28825, nat_lit 28815,
  nat_lit 28803, nat_lit 28801, nat_lit 28797, nat_lit 28791, nat_lit 28771, nat_lit 28765,
  nat_lit 28759, nat_lit 28735, nat_lit 28707, nat_lit 28701, nat_lit 28689, nat_lit 28677,
  nat_lit 28639, nat_lit 28633, nat_lit 28605, nat_lit 28593, nat_lit 28581, nat_lit 28569,
  nat_lit 28563, nat_lit 28525, nat_lit 28513, nat_lit 28509, nat_lit 28483, nat_lit 28467,
  nat_lit 28459, nat_lit 28437, nat_lit 28435, nat_lit 28429, nat_lit 28417, nat_lit 28405,
  nat_lit 28393, nat_lit 28375, nat_lit 28365, nat_lit 28359, nat_lit 28351, nat_lit 28339,
  nat_lit 28329, nat_lit 28321, nat_lit 28311, nat_lit 28293, nat_lit 28245, nat_lit 28239,
  nat_lit 28233, nat_lit 28203, nat_lit 28195, nat_lit 28191, nat_lit 28167, nat_lit 28161,
  nat_lit 28141, nat_lit 28131, nat_lit 28129, nat_lit 28123, nat_lit 28119, nat_lit 28105,
  nat_lit 28101, nat_lit 28089, nat_lit 28087, nat_lit 28083, nat_lit 28071, nat_lit 28069,
  nat_lit 28039, nat_lit 28027, nat_lit 28023, nat_lit 28021, nat_lit 27975, nat_lit 27963,
  nat_lit 27961, nat_lit 27951, nat_lit 27915, nat_lit 27913, nat_lit 27879, nat_lit 27871,
  nat_lit 27859, nat_lit 27855, nat_lit 27847, nat_lit 27831, nat_lit 27829, nat_lit 27813,
  nat_lit 27807, nat_lit 27805, nat_lit 27793, nat_lit 27783, nat_lit 27765, nat_lit 27757,
  nat_lit 27751, nat_lit 27741, nat_lit 27711, nat_lit 27705, nat_lit 27693, nat_lit 27691,
  nat_lit 27667, nat_lit 27663, nat_lit 27639, nat_lit 27603, nat_lit 27597, nat_lit 27595,
  nat_lit 27585, nat_lit 27561, nat_lit 27541, nat_lit 27531, nat_lit 27511, nat_lit 27501,
  nat_lit 27493, nat_lit 27489, nat_lit 27483, nat_lit 27477, nat_lit 27475, nat_lit 27469,
  nat_lit 27457, nat_lit 27453, nat_lit 27435, nat_lit 27427, nat_lit 27417, nat_lit 27415,
  nat_lit 27409, nat_lit 27393, nat_lit 27387, nat_lit 27363, nat_lit 27357, nat_lit 27349,
  nat_lit 27333, nat_lit 27331, nat_lit 27325, nat_lit 27321, nat_lit 27315, nat_lit 27309,
  nat_lit 27301, nat_lit 27283, nat_lit 27271, nat_lit 27265, nat_lit 27237, nat_lit 27217,
  nat_lit 27207, nat_lit 27205, nat_lit 27201, nat_lit 27199, nat_lit 27195, nat_lit 27189,
  nat_lit 27157, nat_lit 27141, nat_lit 27105, nat_lit 27097, nat_lit 27093, nat_lit 27091,
  nat_lit 27079, nat_lit 27075, nat_lit 27063, nat_lit 27061, nat_lit 27039, nat_lit 27037,
  nat_lit 27033, nat_lit 27031, nat_lit 27027, nat_lit 27013, nat_lit 27009, nat_lit 27007,
  nat_lit 27001, nat_lit 26997, nat_lit 26943, nat_lit 26935, nat_lit 26925, nat_lit 26923,
  nat_lit 26913, nat_lit 26907, nat_lit 26905, nat_lit 26893, nat_lit 26883, nat_lit 26881,
  nat_lit 26847, nat_lit 26845, nat_lit 26841, nat_lit 26805, nat_lit 26797, nat_lit 26781,
  nat_lit 26757, nat_lit 26755, nat_lit 26749, nat_lit 26733, nat_lit 26727, nat_lit 26721,
  nat_lit 26719, nat_lit 26703, nat_lit 26697, nat_lit 26695, nat_lit 26683, nat_lit 26665,
  nat_lit 26659, nat_lit 26655, nat_lit 26649, nat_lit 26641, nat_lit 26629, nat_lit 26617,
  nat_lit 26599, nat_lit 26595, nat_lit 26565, nat_lit 26553, nat_lit 26547, nat_lit 26533,
  nat_lit 26529, nat_lit 26523, nat_lit 26505, nat_lit 26467, nat_lit 26445, nat_lit 26431,
  nat_lit 26413, nat_lit 26409, nat_lit 26397, nat_lit 26385, nat_lit 26365, nat_lit 26359,
  nat_lit 26347, nat_lit 26343, nat_lit 26319, nat_lit 26313, nat_lit 26301, nat_lit 26295,
  nat_lit 26293, nat_lit 26281, nat_lit 26263, nat_lit 26251, nat_lit 26229, nat_lit 26221,
  nat_lit 26217, nat_lit 26215, nat_lit 26209, nat_lit 26179, nat_lit 26169, nat_lit 26167,
  nat_lit 26155, nat_lit 26149, nat_lit 26119, nat_lit 26115, nat_lit 26107, nat_lit 26103,
  nat_lit 26085, nat_lit 26071, nat_lit 26041, nat_lit 26035, nat_lit 26025, nat_lit 26011,
  nat_lit 26007, nat_lit 26005, nat_lit 25987, nat_lit 25977, nat_lit 25971, nat_lit 25963,
  nat_lit 25959, nat_lit 25939, nat_lit 25929, nat_lit 25923, nat_lit 25917, nat_lit 25909,
  nat_lit 25893, nat_lit 25875, nat_lit 25861, nat_lit 25855, nat_lit 25845, nat_lit 25837,
  nat_lit 25833, nat_lit 25821, nat_lit 25819, nat_lit 25815, nat_lit 25803, nat_lit 25773,
  nat_lit 25771, nat_lit 25759, nat_lit 25753, nat_lit 25737, nat_lit 25687, nat_lit 25677,
  nat_lit 25671, nat_lit 25657, nat_lit 25647, nat_lit 25645, nat_lit 25623, nat_lit 25621,
  nat_lit 25611, nat_lit 25593, nat_lit 25591, nat_lit 25581, nat_lit 25569, nat_lit 25567,
  nat_lit 25561, nat_lit 25549, nat_lit 25525, nat_lit 25503, nat_lit 25497, nat_lit 25489,
  nat_lit 25483, nat_lit 25477, nat_lit 25461, nat_lit 25455, nat_lit 25441, nat_lit 25431,
  nat_lit 25425, nat_lit 25413, nat_lit 25389, nat_lit 25377, nat_lit 25347, nat_lit 25341,
  nat_lit 25335, nat_lit 25317, nat_lit 25309, nat_lit 25293, nat_lit 25287, nat_lit 25285,
  nat_lit 25263, nat_lit 25255, nat_lit 25237, nat_lit 25225, nat_lit 25215, nat_lit 25213,
  nat_lit 25201, nat_lit 25189, nat_lit 25185, nat_lit 25171, nat_lit 25167, nat_lit 25159,
  nat_lit 25153, nat_lit 25147, nat_lit 25129, nat_lit 25119, nat_lit 25117, nat_lit 25107,
  nat_lit 25099, nat_lit 25095, nat_lit 25063, nat_lit 25057, nat_lit 25033, nat_lit 25021,
  nat_lit 25017, nat_lit 25015, nat_lit 24991, nat_lit 24985, nat_lit 24963, nat_lit 24957,
  nat_lit 24951, nat_lit 24933, nat_lit 24909, nat_lit 24907, nat_lit 24895, nat_lit 24877,
  nat_lit 24873, nat_lit 24865, nat_lit 24855, nat_lit 24843, nat_lit 24831, nat_lit 24829,
  nat_lit 24811, nat_lit 24805, nat_lit 24789, nat_lit 24783, nat_lit 24771, nat_lit 24763,
  nat_lit 24759, nat_lit 24741, nat_lit 24739, nat_lit 24733, nat_lit 24729, nat_lit 24727,
  nat_lit 24711, nat_lit 24709, nat_lit 24669, nat_lit 24663, nat_lit 24649, nat_lit 24645,
  nat_lit 24643, nat_lit 24639, nat_lit 24637, nat_lit 24633, nat_lit 24619, nat_lit 24603,
  nat_lit 24591, nat_lit 24585, nat_lit 24573, nat_lit 24571, nat_lit 24531, nat_lit 24523,
  nat_lit 24499, nat_lit 24481, nat_lit 24451, nat_lit 24447, nat_lit 24429, nat_lit 24423,
  nat_lit 24405, nat_lit 24403, nat_lit 24397, nat_lit 24387, nat_lit 24381, nat_lit 24363,
  nat_lit 24343, nat_lit 24333, nat_lit 24331, nat_lit 24327, nat_lit 24321, nat_lit 24309,
  nat_lit 24301, nat_lit 24289, nat_lit 24285, nat_lit 24277, nat_lit 24261, nat_lit 24255,
  nat_lit 24247, nat_lit 24237, nat_lit 24217, nat_lit 24213, nat_lit 24183, nat_lit 24181,
  nat_lit 24151, nat_lit 24145, nat_lit 24133, nat_lit 24129, nat_lit 24121, nat_lit 24117,
  nat_lit 24073, nat_lit 24069, nat_lit 24037, nat_lit 24033, nat_lit 24025, nat_lit 24015,
  nat_lit 24013, nat_lit 23991, nat_lit 23973, nat_lit 23971, nat_lit 23965, nat_lit 23961,
  nat_lit 23955, nat_lit 23953, nat_lit 23943, nat_lit 23929, nat_lit 23925, nat_lit 23919,
  nat_lit 23913, nat_lit 23893, nat_lit 23889, nat_lit 23881, nat_lit 23857, nat_lit 23851,
  nat_lit 23835, nat_lit 23829, nat_lit 23815, nat_lit 23805, nat_lit 23799, nat_lit 23781,
  nat_lit 23775, nat_lit 23767, nat_lit 23721, nat_lit 23709, nat_lit 23701, nat_lit 23689,
  nat_lit 23677, nat_lit 23671, nat_lit 23649, nat_lit 23613, nat_lit 23607, nat_lit 23577,
  nat_lit 23571, nat_lit 23569, nat_lit 23565, nat_lit 23563, nat_lit 23551, nat_lit 23533,
  nat_lit 23529, nat_lit 23523, nat_lit 23515, nat_lit 23499, nat_lit 23479, nat_lit 23469,
  nat_lit 23457, nat_lit 23451, nat_lit 23449, nat_lit 23445, nat_lit 23427, nat_lit 23421,
  nat_lit 23419, nat_lit 23397, nat_lit 23377, nat_lit 23373, nat_lit 23365, nat_lit 23361,
  nat_lit 23355, nat_lit 23353, nat_lit 23343, nat_lit 23341, nat_lit 23323, nat_lit 23311,
  nat_lit 23295, nat_lit 23293, nat_lit 23271, nat_lit 23269, nat_lit 23205, nat_lit 23199,
  nat_lit 23193, nat_lit 23191, nat_lit 23173, nat_lit 23169, nat_lit 23163, nat_lit 23145,
  nat_lit 23137, nat_lit 23109, nat_lit 23101, nat_lit 23095, nat_lit 23089, nat_lit 23083,
  nat_lit 23067, nat_lit 23061, nat_lit 23041, nat_lit 23037, nat_lit 23031, nat_lit 23007,
  nat_lit 22999, nat_lit 22987, nat_lit 22981, nat_lit 22975, nat_lit 22969, nat_lit 22965,
  nat_lit 22957, nat_lit 22953, nat_lit 22947, nat_lit 22941, nat_lit 22921, nat_lit 22911,
  nat_lit 22893, nat_lit 22885, nat_lit 22881, nat_lit 22879, nat_lit 22869, nat_lit 22855,
  nat_lit 22851, nat_lit 22843, nat_lit 22839, nat_lit 22827, nat_lit 22807, nat_lit 22795,
  nat_lit 22791, nat_lit 22789, nat_lit 22779, nat_lit 22743, nat_lit 22711, nat_lit 22701,
  nat_lit 22689, nat_lit 22687, nat_lit 22683, nat_lit 22651, nat_lit 22629, nat_lit 22627,
  nat_lit 22617, nat_lit 22603, nat_lit 22597, nat_lit 22591, nat_lit 22587, nat_lit 22585,
  nat_lit 22569, nat_lit 22555, nat_lit 22533, nat_lit 22527, nat_lit 22525, nat_lit 22521,
  nat_lit 22507, nat_lit 22503, nat_lit 22479, nat_lit 22473, nat_lit 22471, nat_lit 22461,
  nat_lit 22437, nat_lit 22431, nat_lit 22417, nat_lit 22411, nat_lit 22401, nat_lit 22399,
  nat_lit 22381, nat_lit 22377, nat_lit 22371, nat_lit 22369, nat_lit 22339, nat_lit 22333,
  nat_lit 22327, nat_lit 22305, nat_lit 22281, nat_lit 22269, nat_lit 22231, nat_lit 22227,
  nat_lit 22225, nat_lit 22197, nat_lit 22185, nat_lit 22177, nat_lit 22167, nat_lit 22165,
  nat_lit 22155, nat_lit 22147, nat_lit 22125, nat_lit 22119, nat_lit 22113, nat_lit 22099,
  nat_lit 22095, nat_lit 22093, nat_lit 22087, nat_lit 22075, nat_lit 22039, nat_lit 22035,
  nat_lit 22017, nat_lit 22009, nat_lit 21993, nat_lit 21987, nat_lit 21967, nat_lit 21957,
  nat_lit 21933, nat_lit 21931, nat_lit 21927, nat_lit 21925, nat_lit 21915, nat_lit 21913,
  nat_lit 21897, nat_lit 21891, nat_lit 21885, nat_lit 21867, nat_lit 21847, nat_lit 21841,
  nat_lit 21819, nat_lit 21787, nat_lit 21771, nat_lit 21759, nat_lit 21757, nat_lit 21751,
  nat_lit 21739, nat_lit 21735, nat_lit 21721, nat_lit 21717, nat_lit 21709, nat_lit 21703,
  nat_lit 21693, nat_lit 21687, nat_lit 21663, nat_lit 21655, nat_lit 21621, nat_lit 21615,
  nat_lit 21613, nat_lit 21609, nat_lit 21597, nat_lit 21591, nat_lit 21571, nat_lit 21567,
  nat_lit 21549, nat_lit 21537, nat_lit 21531, nat_lit 21529, nat_lit 21505, nat_lit 21499,
  nat_lit 21475, nat_lit 21471, nat_lit 21469, nat_lit 21453, nat_lit 21451, nat_lit 21445,
  nat_lit 21433, nat_lit 21421, nat_lit 21411, nat_lit 21409, nat_lit 21405, nat_lit 21381,
  nat_lit 21373, nat_lit 21345, nat_lit 21337, nat_lit 21331, nat_lit 21327, nat_lit 21315,
  nat_lit 21309, nat_lit 21307, nat_lit 21255, nat_lit 21253, nat_lit 21231, nat_lit 21223,
  nat_lit 21211, nat_lit 21205, nat_lit 21199, nat_lit 21193, nat_lit 21189, nat_lit 21177,
  nat_lit 21175, nat_lit 21169, nat_lit 21153, nat_lit 21147, nat_lit 21139, nat_lit 21129,
  nat_lit 21115, nat_lit 21111, nat_lit 21075, nat_lit 21073, nat_lit 21055, nat_lit 21051,
  nat_lit 21049, nat_lit 21043, nat_lit 21027, nat_lit 21021, nat_lit 21015, nat_lit 21013,
  nat_lit 20991, nat_lit 20965, nat_lit 20959, nat_lit 20953, nat_lit 20941, nat_lit 20937,
  nat_lit 20923, nat_lit 20905, nat_lit 20899, nat_lit 20889, nat_lit 20887, nat_lit 20875,
  nat_lit 20859, nat_lit 20845, nat_lit 20839, nat_lit 20835, nat_lit 20833, nat_lit 20823,
  nat_lit 20821, nat_lit 20811, nat_lit 20805, nat_lit 20797, nat_lit 20793, nat_lit 20773,
  nat_lit 20769, nat_lit 20763, nat_lit 20757, nat_lit 20739, nat_lit 20733, nat_lit 20731,
  nat_lit 20713, nat_lit 20697, nat_lit 20679, nat_lit 20665, nat_lit 20649, nat_lit 20613,
  nat_lit 20611, nat_lit 20605, nat_lit 20587, nat_lit 20583, nat_lit 20581, nat_lit 20563,
  nat_lit 20551, nat_lit 20539, nat_lit 20511, nat_lit 20509, nat_lit 20487, nat_lit 20485,
  nat_lit 20475, nat_lit 20461, nat_lit 20455, nat_lit 20449, nat_lit 20445, nat_lit 20425,
  nat_lit 20403, nat_lit 20397, nat_lit 20385, nat_lit 20379, nat_lit 20371, nat_lit 20359,
  nat_lit 20355, nat_lit 20353, nat_lit 20349, nat_lit 20341, nat_lit 20319, nat_lit 20307,
  nat_lit 20295, nat_lit 20271, nat_lit 20257, nat_lit 20253, nat_lit 20227, nat_lit 20215,
  nat_lit 20203, nat_lit 20197, nat_lit 20185, nat_lit 20181, nat_lit 20169, nat_lit 20151,
  nat_lit 20149, nat_lit 20133, nat_lit 20121, nat_lit 20103, nat_lit 20101, nat_lit 20089,
  nat_lit 20085, nat_lit 20077, nat_lit 20071, nat_lit 20067, nat_lit 20043, nat_lit 20017,
  nat_lit 20013, nat_lit 20005, nat_lit 19993, nat_lit 19981, nat_lit 19963, nat_lit 19939,
  nat_lit 19929, nat_lit 19921, nat_lit 19917, nat_lit 19893, nat_lit 19875, nat_lit 19869,
  nat_lit 19861, nat_lit 19851, nat_lit 19825, nat_lit 19807, nat_lit 19791, nat_lit 19783,
  nat_lit 19773, nat_lit 19771, nat_lit 19767, nat_lit 19755, nat_lit 19735, nat_lit 19731,
  nat_lit 19725, nat_lit 19723, nat_lit 19719, nat_lit 19711, nat_lit 19707, nat_lit 19705,
  nat_lit 19693, nat_lit 19687, nat_lit 19659, nat_lit 19657, nat_lit 19629, nat_lit 19627,
  nat_lit 19615, nat_lit 19609, nat_lit 19603, nat_lit 19581, nat_lit 19579, nat_lit 19551,
  nat_lit 19543, nat_lit 19533, nat_lit 19521, nat_lit 19503, nat_lit 19479, nat_lit 19477,
  nat_lit 19467, nat_lit 19455, nat_lit 19435, nat_lit 19417, nat_lit 19411, nat_lit 19405,
  nat_lit 19395, nat_lit 19389, nat_lit 19371, nat_lit 19365, nat_lit 19363, nat_lit 19357,
  nat_lit 19351, nat_lit 19347, nat_lit 19341, nat_lit 19333, nat_lit 19329, nat_lit 19327,
  nat_lit 19323, nat_lit 19309, nat_lit 19285, nat_lit 19269, nat_lit 19263, nat_lit 19261,
  nat_lit 19237, nat_lit 19225, nat_lit 19207, nat_lit 19197, nat_lit 19195, nat_lit 19173,
  nat_lit 19161, nat_lit 19159, nat_lit 19155, nat_lit 19153, nat_lit 19131, nat_lit 19125,
  nat_lit 19119, nat_lit 19113, nat_lit 19081, nat_lit 19051, nat_lit 19033, nat_lit 19017,
  nat_lit 19015, nat_lit 19009, nat_lit 18987, nat_lit 18979, nat_lit 18975, nat_lit 18969,
  nat_lit 18967, nat_lit 18951, nat_lit 18943, nat_lit 18937, nat_lit 18915, nat_lit 18879,
  nat_lit 18873, nat_lit 18871, nat_lit 18853, nat_lit 18849, nat_lit 18837, nat_lit 18825,
  nat_lit 18819, nat_lit 18817, nat_lit 18787, nat_lit 18783, nat_lit 18777, nat_lit 18775,
  nat_lit 18765, nat_lit 18759, nat_lit 18757, nat_lit 18747, nat_lit 18745, nat_lit 18723,
  nat_lit 18717, nat_lit 18715, nat_lit 18693, nat_lit 18681, nat_lit 18661, nat_lit 18655,
  nat_lit 18639, nat_lit 18633, nat_lit 18621, nat_lit 18619, nat_lit 18615, nat_lit 18597,
  nat_lit 18591, nat_lit 18589, nat_lit 18543, nat_lit 18535, nat_lit 18523, nat_lit 18513,
  nat_lit 18501, nat_lit 18495, nat_lit 18493, nat_lit 18475, nat_lit 18469, nat_lit 18465,
  nat_lit 18459, nat_lit 18451, nat_lit 18445, nat_lit 18441, nat_lit 18409, nat_lit 18403,
  nat_lit 18399, nat_lit 18397, nat_lit 18381, nat_lit 18375, nat_lit 18333, nat_lit 18315,
  nat_lit 18303, nat_lit 18295, nat_lit 18285, nat_lit 18283, nat_lit 18279, nat_lit 18261,
  nat_lit 18253, nat_lit 18237, nat_lit 18211, nat_lit 18207, nat_lit 18195, nat_lit 18189,
  nat_lit 18187, nat_lit 18181, nat_lit 18175, nat_lit 18169, nat_lit 18153, nat_lit 18151,
  nat_lit 18147, nat_lit 18145, nat_lit 18127, nat_lit 18123, nat_lit 18087, nat_lit 18085,
  nat_lit 18067, nat_lit 18055, nat_lit 18049, nat_lit 18043, nat_lit 18025, nat_lit 18019,
  nat_lit 18007, nat_lit 18001, nat_lit 17997, nat_lit 17991, nat_lit 17977, nat_lit 17965,
  nat_lit 17947, nat_lit 17943, nat_lit 17935, nat_lit 17925, nat_lit 17913, nat_lit 17893,
  nat_lit 17883, nat_lit 17875, nat_lit 17851, nat_lit 17829, nat_lit 17811, nat_lit 17797,
  nat_lit 17787, nat_lit 17781, nat_lit 17775, nat_lit 17769, nat_lit 17767, nat_lit 17749,
  nat_lit 17737, nat_lit 17733, nat_lit 17725, nat_lit 17713, nat_lit 17703, nat_lit 17695,
  nat_lit 17689, nat_lit 17677, nat_lit 17671, nat_lit 17625, nat_lit 17619, nat_lit 17589,
  nat_lit 17581, nat_lit 17565, nat_lit 17563, nat_lit 17547, nat_lit 17545, nat_lit 17535,
  nat_lit 17527, nat_lit 17517, nat_lit 17497, nat_lit 17485, nat_lit 17473, nat_lit 17467,
  nat_lit 17463, nat_lit 17455, nat_lit 17433, nat_lit 17431, nat_lit 17409, nat_lit 17401,
  nat_lit 17391, nat_lit 17389, nat_lit 17367, nat_lit 17359, nat_lit 17355, nat_lit 17341,
  nat_lit 17335, nat_lit 17329, nat_lit 17313, nat_lit 17305, nat_lit 17287, nat_lit 17283,
  nat_lit 17253, nat_lit 17251, nat_lit 17229, nat_lit 17223, nat_lit 17221, nat_lit 17215,
  nat_lit 17211, nat_lit 17209, nat_lit 17181, nat_lit 17173, nat_lit 17157, nat_lit 17151,
  nat_lit 17127, nat_lit 17125, nat_lit 17119, nat_lit 17115, nat_lit 17103, nat_lit 17085,
  nat_lit 17083, nat_lit 17061, nat_lit 17053, nat_lit 17047, nat_lit 17035, nat_lit 17019,
  nat_lit 17017, nat_lit 17011, nat_lit 17001, nat_lit 16995, nat_lit 16981, nat_lit 16971,
  nat_lit 16969, nat_lit 16959, nat_lit 16957, nat_lit 16953, nat_lit 16947, nat_lit 16939,
  nat_lit 16933, nat_lit 16921, nat_lit 16917, nat_lit 16915, nat_lit 16893, nat_lit 16867,
  nat_lit 16863, nat_lit 16845, nat_lit 16827, nat_lit 16825, nat_lit 16795, nat_lit 16791,
  nat_lit 16773, nat_lit 16771, nat_lit 16765, nat_lit 16747, nat_lit 16725, nat_lit 16707,
  nat_lit 16701, nat_lit 16677, nat_lit 16665, nat_lit 16657, nat_lit 16639, nat_lit 16635,
  nat_lit 16621, nat_lit 16617, nat_lit 16615, nat_lit 16611, nat_lit 16591, nat_lit 16573,
  nat_lit 16557, nat_lit 16539, nat_lit 16521, nat_lit 16507, nat_lit 16491, nat_lit 16479,
  nat_lit 16473, nat_lit 16467, nat_lit 16449, nat_lit 16447, nat_lit 16431, nat_lit 16429,
  nat_lit 16417, nat_lit 16413, nat_lit 16395, nat_lit 16393, nat_lit 16389, nat_lit 16387,
  nat_lit 16381, nat_lit 16365, nat_lit 16359, nat_lit 16353, nat_lit 16341, nat_lit 16333,
  nat_lit 16329, nat_lit 16309, nat_lit 16297, nat_lit 16287, nat_lit 16279, nat_lit 16275,
  nat_lit 16267, nat_lit 16255, nat_lit 16245, nat_lit 16237, nat_lit 16227, nat_lit 16213,
  nat_lit 16203, nat_lit 16197, nat_lit 16195, nat_lit 16191, nat_lit 16153, nat_lit 16135,
  nat_lit 16101, nat_lit 16095, nat_lit 16081, nat_lit 16077, nat_lit 16057, nat_lit 16053,
  nat_lit 16047, nat_lit 16045, nat_lit 16023, nat_lit 16009, nat_lit 16003, nat_lit 15993,
  nat_lit 15981, nat_lit 15975, nat_lit 15969, nat_lit 15955, nat_lit 15939, nat_lit 15927,
  nat_lit 15919, nat_lit 15907, nat_lit 15901, nat_lit 15891, nat_lit 15883, nat_lit 15879,
  nat_lit 15855, nat_lit 15847, nat_lit 15843, nat_lit 15835, nat_lit 15819, nat_lit 15817,
  nat_lit 15805, nat_lit 15793, nat_lit 15783, nat_lit 15771, nat_lit 15763, nat_lit 15735,
  nat_lit 15717, nat_lit 15697, nat_lit 15693, nat_lit 15675, nat_lit 15673, nat_lit 15661,
  nat_lit 15655, nat_lit 15645, nat_lit 15609, nat_lit 15597, nat_lit 15585, nat_lit 15577,
  nat_lit 15573, nat_lit 15567, nat_lit 15547, nat_lit 15543, nat_lit 15531, nat_lit 15523,
  nat_lit 15519, nat_lit 15511, nat_lit 15489, nat_lit 15487, nat_lit 15481, nat_lit 15471,
  nat_lit 15469, nat_lit 15457, nat_lit 15445, nat_lit 15417, nat_lit 15397, nat_lit 15385,
  nat_lit 15381, nat_lit 15379, nat_lit 15355, nat_lit 15333, nat_lit 15313, nat_lit 15301,
  nat_lit 15291, nat_lit 15271, nat_lit 15261, nat_lit 15259, nat_lit 15255, nat_lit 15247,
  nat_lit 15237, nat_lit 15235, nat_lit 15231, nat_lit 15229, nat_lit 15217, nat_lit 15213,
  nat_lit 15205, nat_lit 15193, nat_lit 15189, nat_lit 15187, nat_lit 15183, nat_lit 15175,
  nat_lit 15169, nat_lit 15165, nat_lit 15141, nat_lit 15133, nat_lit 15129, nat_lit 15121,
  nat_lit 15109, nat_lit 15103, nat_lit 15081, nat_lit 15073, nat_lit 15069, nat_lit 15063,
  nat_lit 15057, nat_lit 15049, nat_lit 15031, nat_lit 15025, nat_lit 15009, nat_lit 15007,
  nat_lit 15003, nat_lit 14997, nat_lit 14977, nat_lit 14973, nat_lit 14947, nat_lit 14943,
  nat_lit 14935, nat_lit 14931, nat_lit 14923, nat_lit 14919, nat_lit 14905, nat_lit 14899,
  nat_lit 14883, nat_lit 14881, nat_lit 14875, nat_lit 14841, nat_lit 14817, nat_lit 14797,
  nat_lit 14793, nat_lit 14785, nat_lit 14779, nat_lit 14775, nat_lit 14755, nat_lit 14751,
  nat_lit 14749, nat_lit 14731, nat_lit 14721, nat_lit 14715, nat_lit 14713, nat_lit 14691,
  nat_lit 14689, nat_lit 14667, nat_lit 14661, nat_lit 14625, nat_lit 14607, nat_lit 14601,
  nat_lit 14599, nat_lit 14595, nat_lit 14587, nat_lit 14565, nat_lit 14541, nat_lit 14539,
  nat_lit 14523, nat_lit 14521, nat_lit 14505, nat_lit 14493, nat_lit 14491, nat_lit 14473,
  nat_lit 14461, nat_lit 14457, nat_lit 14449, nat_lit 14443, nat_lit 14439, nat_lit 14437,
  nat_lit 14427, nat_lit 14419, nat_lit 14407, nat_lit 14395, nat_lit 14367, nat_lit 14353,
  nat_lit 14349, nat_lit 14347, nat_lit 14331, nat_lit 14317, nat_lit 14313, nat_lit 14307,
  nat_lit 14293, nat_lit 14287, nat_lit 14281, nat_lit 14253, nat_lit 14247, nat_lit 14245,
  nat_lit 14229, nat_lit 14217, nat_lit 14211, nat_lit 14209, nat_lit 14205, nat_lit 14199,
  nat_lit 14185, nat_lit 14181, nat_lit 14179, nat_lit 14163, nat_lit 14137, nat_lit 14119,
  nat_lit 14115, nat_lit 14113, nat_lit 14095, nat_lit 14091, nat_lit 14079, nat_lit 14073,
  nat_lit 14059, nat_lit 14053, nat_lit 14049, nat_lit 14041, nat_lit 14037, nat_lit 14035,
  nat_lit 14031, nat_lit 14017, nat_lit 14007, nat_lit 13995, nat_lit 13957, nat_lit 13953,
  nat_lit 13947, nat_lit 13929, nat_lit 13897, nat_lit 13893, nat_lit 13873, nat_lit 13861,
  nat_lit 13851, nat_lit 13849, nat_lit 13833, nat_lit 13831, nat_lit 13821, nat_lit 13803,
  nat_lit 13801, nat_lit 13759, nat_lit 13743, nat_lit 13741, nat_lit 13737, nat_lit 13725,
  nat_lit 13723, nat_lit 13707, nat_lit 13695, nat_lit 13693, nat_lit 13681, nat_lit 13677,
  nat_lit 13657, nat_lit 13633, nat_lit 13609, nat_lit 13599, nat_lit 13587, nat_lit 13581,
  nat_lit 13575, nat_lit 13567, nat_lit 13551, nat_lit 13537, nat_lit 13533, nat_lit 13531,
  nat_lit 13527, nat_lit 13519, nat_lit 13515, nat_lit 13513, nat_lit 13489, nat_lit 13485,
  nat_lit 13473, nat_lit 13465, nat_lit 13443, nat_lit 13441, nat_lit 13419, nat_lit 13387,
  nat_lit 13371, nat_lit 13363, nat_lit 13359, nat_lit 13347, nat_lit 13345, nat_lit 13335,
  nat_lit 13327, nat_lit 13323, nat_lit 13317, nat_lit 13309, nat_lit 13293, nat_lit 13285,
  nat_lit 13281, nat_lit 13279, nat_lit 13273, nat_lit 13267, nat_lit 13245, nat_lit 13243,
  nat_lit 13219, nat_lit 13215, nat_lit 13209, nat_lit 13203, nat_lit 13179, nat_lit 13177,
  nat_lit 13167, nat_lit 13141, nat_lit 13135, nat_lit 13129, nat_lit 13125, nat_lit 13119,
  nat_lit 13117, nat_lit 13113, nat_lit 13083, nat_lit 13077, nat_lit 13063, nat_lit 13057,
  nat_lit 13053, nat_lit 13029, nat_lit 13027, nat_lit 13021, nat_lit 13011, nat_lit 13009,
  nat_lit 12999, nat_lit 12991, nat_lit 12969, nat_lit 12961, nat_lit 12957, nat_lit 12951,
  nat_lit 12937, nat_lit 12925, nat_lit 12907, nat_lit 12903, nat_lit 12885, nat_lit 12877,
  nat_lit 12867, nat_lit 12861, nat_lit 12819, nat_lit 12813, nat_lit 12801, nat_lit 12799,
  nat_lit 12781, nat_lit 12777, nat_lit 12763, nat_lit 12759, nat_lit 12741, nat_lit 12735,
  nat_lit 12729, nat_lit 12711, nat_lit 12709, nat_lit 12699, nat_lit 12679, nat_lit 12673,
  nat_lit 12651, nat_lit 12649, nat_lit 12645, nat_lit 12631, nat_lit 12621, nat_lit 12609,
  nat_lit 12607, nat_lit 12589, nat_lit 12579, nat_lit 12567, nat_lit 12553, nat_lit 12547,
  nat_lit 12543, nat_lit 12519, nat_lit 12499, nat_lit 12495, nat_lit 12487, nat_lit 12481,
  nat_lit 12457, nat_lit 12435, nat_lit 12427, nat_lit 12417, nat_lit 12411, nat_lit 12399,
  nat_lit 12391, nat_lit 12379, nat_lit 12373, nat_lit 12363, nat_lit 12357, nat_lit 12337,
  nat_lit 12333, nat_lit 12321, nat_lit 12319, nat_lit 12315, nat_lit 12307, nat_lit 12301,
  nat_lit 12295, nat_lit 12285, nat_lit 12267, nat_lit 12265, nat_lit 12243, nat_lit 12237,
  nat_lit 12223, nat_lit 12207, nat_lit 12201, nat_lit 12193, nat_lit 12165, nat_lit 12163,
  nat_lit 12159, nat_lit 12151, nat_lit 12141, nat_lit 12139, nat_lit 12133, nat_lit 12121,
  nat_lit 12117, nat_lit 12103, nat_lit 12097, nat_lit 12079, nat_lit 12069, nat_lit 12063,
  nat_lit 12057, nat_lit 12049, nat_lit 12025, nat_lit 12015, nat_lit 12007, nat_lit 11995,
  nat_lit 11991, nat_lit 11961, nat_lit 11959, nat_lit 11953, nat_lit 11943, nat_lit 11929,
  nat_lit 11923, nat_lit 11911, nat_lit 11887, nat_lit 11877, nat_lit 11865, nat_lit 11853,
  nat_lit 11847, nat_lit 11845, nat_lit 11835, nat_lit 11833, nat_lit 11827, nat_lit 11823,
  nat_lit 11815, nat_lit 11811, nat_lit 11803, nat_lit 11797, nat_lit 11781, nat_lit 11769,
  nat_lit 11731, nat_lit 11725, nat_lit 11721, nat_lit 11707, nat_lit 11679, nat_lit 11677,
  nat_lit 11667, nat_lit 11659, nat_lit 11643, nat_lit 11641, nat_lit 11629, nat_lit 11623,
  nat_lit 11617, nat_lit 11599, nat_lit 11583, nat_lit 11581, nat_lit 11577, nat_lit 11541,
  nat_lit 11539, nat_lit 11535, nat_lit 11529, nat_lit 11521, nat_lit 11491, nat_lit 11487,
  nat_lit 11479, nat_lit 11475, nat_lit 11439, nat_lit 11437, nat_lit 11427, nat_lit 11425,
  nat_lit 11419, nat_lit 11407, nat_lit 11395, nat_lit 11391, nat_lit 11389, nat_lit 11377,
  nat_lit 11373, nat_lit 11371, nat_lit 11343, nat_lit 11341, nat_lit 11323, nat_lit 11301,
  nat_lit 11289, nat_lit 11283, nat_lit 11269, nat_lit 11263, nat_lit 11259, nat_lit 11247,
  nat_lit 11245, nat_lit 11239, nat_lit 11227, nat_lit 11223, nat_lit 11217, nat_lit 11205,
  nat_lit 11197, nat_lit 11193, nat_lit 11181, nat_lit 11173, nat_lit 11163, nat_lit 11157,
  nat_lit 11137, nat_lit 11113, nat_lit 11097, nat_lit 11091, nat_lit 11089, nat_lit 11077,
  nat_lit 11073, nat_lit 11059, nat_lit 11055, nat_lit 11047, nat_lit 11017, nat_lit 11011,
  nat_lit 11005, nat_lit 10977, nat_lit 10975, nat_lit 10965, nat_lit 10953, nat_lit 10945,
  nat_lit 10923, nat_lit 10921, nat_lit 10911, nat_lit 10909, nat_lit 10903, nat_lit 10891,
  nat_lit 10881, nat_lit 10873, nat_lit 10849, nat_lit 10843, nat_lit 10809, nat_lit 10797,
  nat_lit 10789, nat_lit 10785, nat_lit 10773, nat_lit 10759, nat_lit 10755, nat_lit 10753,
  nat_lit 10747, nat_lit 10731, nat_lit 10725, nat_lit 10723, nat_lit 10683, nat_lit 10671,
  nat_lit 10659, nat_lit 10653, nat_lit 10651, nat_lit 10635, nat_lit 10609, nat_lit 10605,
  nat_lit 10599, nat_lit 10597, nat_lit 10587, nat_lit 10585, nat_lit 10575, nat_lit 10569,
  nat_lit 10563, nat_lit 10555, nat_lit 10533, nat_lit 10531, nat_lit 10525, nat_lit 10509,
  nat_lit 10507, nat_lit 10501, nat_lit 10471, nat_lit 10461, nat_lit 10459, nat_lit 10443,
  nat_lit 10441, nat_lit 10431, nat_lit 10417, nat_lit 10411, nat_lit 10399, nat_lit 10387,
  nat_lit 10365, nat_lit 10363, nat_lit 10341, nat_lit 10321, nat_lit 10317, nat_lit 10315,
  nat_lit 10311, nat_lit 10291, nat_lit 10279, nat_lit 10275, nat_lit 10261, nat_lit 10255,
  nat_lit 10239, nat_lit 10221, nat_lit 10197, nat_lit 10195, nat_lit 10191, nat_lit 10173,
  nat_lit 10153, nat_lit 10149, nat_lit 10147, nat_lit 10143, nat_lit 10131, nat_lit 10125,
  nat_lit 10117, nat_lit 10111, nat_lit 10095, nat_lit 10089, nat_lit 10087, nat_lit 10083,
  nat_lit 10071, nat_lit 10069, nat_lit 10059, nat_lit 10051, nat_lit 10041, nat_lit 10017,
  nat_lit 10009, nat_lit 10003, nat_lit 9999, nat_lit 9997, nat_lit 9987, nat_lit 9985, nat_lit 9979,
  nat_lit 9961, nat_lit 9957, nat_lit 9937, nat_lit 9927, nat_lit 9915, nat_lit 9895, nat_lit 9883,
  nat_lit 9841, nat_lit 9837, nat_lit 9813, nat_lit 9811, nat_lit 9807, nat_lit 9801, nat_lit 9795,
  nat_lit 9789, nat_lit 9787, nat_lit 9775, nat_lit 9753, nat_lit 9751, nat_lit 9733, nat_lit 9727,
  nat_lit 9703, nat_lit 9691, nat_lit 9687, nat_lit 9675, nat_lit 9663, nat_lit 9661, nat_lit 9649,
  nat_lit 9643, nat_lit 9631, nat_lit 9625, nat_lit 9621, nat_lit 9613, nat_lit 9567, nat_lit 9561,
  nat_lit 9555, nat_lit 9549, nat_lit 9547, nat_lit 9543, nat_lit 9537, nat_lit 9535, nat_lit 9501,
  nat_lit 9487, nat_lit 9483, nat_lit 9481, nat_lit 9475, nat_lit 9471, nat_lit 9457, nat_lit 9451,
  nat_lit 9441, nat_lit 9429, nat_lit 9423, nat_lit 9421, nat_lit 9409, nat_lit 9403, nat_lit 9399,
  nat_lit 9387, nat_lit 9373, nat_lit 9349, nat_lit 9339, nat_lit 9331, nat_lit 9315, nat_lit 9303,
  nat_lit 9291, nat_lit 9285, nat_lit 9277, nat_lit 9273, nat_lit 9267, nat_lit 9253, nat_lit 9249,
  nat_lit 9235, nat_lit 9231, nat_lit 9223, nat_lit 9213, nat_lit 9211, nat_lit 9181, nat_lit 9177,
  nat_lit 9151, nat_lit 9145, nat_lit 9139, nat_lit 9135, nat_lit 9123, nat_lit 9121, nat_lit 9117,
  nat_lit 9115, nat_lit 9085, nat_lit 9081, nat_lit 9075, nat_lit 9073, nat_lit 9063, nat_lit 9061,
  nat_lit 9033, nat_lit 9031, nat_lit 9009, nat_lit 8997, nat_lit 8995, nat_lit 8989, nat_lit 8979,
  nat_lit 8977, nat_lit 8961, nat_lit 8955, nat_lit 8947, nat_lit 8937, nat_lit 8931, nat_lit 8913,
  nat_lit 8895, nat_lit 8871, nat_lit 8869, nat_lit 8841, nat_lit 8835, nat_lit 8833, nat_lit 8829,
  nat_lit 8827, nat_lit 8809, nat_lit 8805, nat_lit 8793, nat_lit 8787, nat_lit 8773, nat_lit 8769,
  nat_lit 8757, nat_lit 8719, nat_lit 8683, nat_lit 8673, nat_lit 8661, nat_lit 8655, nat_lit 8647,
  nat_lit 8641, nat_lit 8637, nat_lit 8635, nat_lit 8617, nat_lit 8611, nat_lit 8605, nat_lit 8601,
  nat_lit 8589, nat_lit 8583, nat_lit 8577, nat_lit 8575, nat_lit 8553, nat_lit 8551, nat_lit 8539,
  nat_lit 8535, nat_lit 8515, nat_lit 8493, nat_lit 8487, nat_lit 8479, nat_lit 8475, nat_lit 8473,
  nat_lit 8467, nat_lit 8449, nat_lit 8445, nat_lit 8421, nat_lit 8413, nat_lit 8409, nat_lit 8379,
  nat_lit 8367, nat_lit 8365, nat_lit 8359, nat_lit 8347, nat_lit 8331, nat_lit 8325, nat_lit 8299,
  nat_lit 8289, nat_lit 8283, nat_lit 8269, nat_lit 8263, nat_lit 8257, nat_lit 8253, nat_lit 8233,
  nat_lit 8227, nat_lit 8223, nat_lit 8221, nat_lit 8193, nat_lit 8191, nat_lit 8175, nat_lit 8173,
  nat_lit 8169, nat_lit 8161, nat_lit 8151, nat_lit 8139, nat_lit 8131, nat_lit 8127, nat_lit 8109,
  nat_lit 8107, nat_lit 8089, nat_lit 8085, nat_lit 8073, nat_lit 8071, nat_lit 8047, nat_lit 8037,
  nat_lit 8013, nat_lit 8007, nat_lit 8005, nat_lit 8001, nat_lit 7971, nat_lit 7969, nat_lit 7963,
  nat_lit 7951, nat_lit 7947, nat_lit 7939, nat_lit 7929, nat_lit 7921, nat_lit 7917, nat_lit 7909,
  nat_lit 7899, nat_lit 7897, nat_lit 7885, nat_lit 7881, nat_lit 7855, nat_lit 7837, nat_lit 7833,
  nat_lit 7827, nat_lit 7813, nat_lit 7803, nat_lit 7801, nat_lit 7795, nat_lit 7791, nat_lit 7779,
  nat_lit 7755, nat_lit 7737, nat_lit 7717, nat_lit 7711, nat_lit 7701, nat_lit 7689, nat_lit 7687,
  nat_lit 7677, nat_lit 7645, nat_lit 7639, nat_lit 7633, nat_lit 7629, nat_lit 7609, nat_lit 7603,
  nat_lit 7593, nat_lit 7591, nat_lit 7585, nat_lit 7575, nat_lit 7567, nat_lit 7563, nat_lit 7551,
  nat_lit 7549, nat_lit 7533, nat_lit 7531, nat_lit 7507, nat_lit 7503, nat_lit 7501, nat_lit 7489,
  nat_lit 7471, nat_lit 7459, nat_lit 7447, nat_lit 7443, nat_lit 7437, nat_lit 7435, nat_lit 7419,
  nat_lit 7405, nat_lit 7401, nat_lit 7395, nat_lit 7377, nat_lit 7371, nat_lit 7359, nat_lit 7357,
  nat_lit 7345, nat_lit 7341, nat_lit 7339, nat_lit 7333, nat_lit 7321, nat_lit 7311, nat_lit 7299,
  nat_lit 7293, nat_lit 7279, nat_lit 7249, nat_lit 7245, nat_lit 7237, nat_lit 7233, nat_lit 7231,
  nat_lit 7215, nat_lit 7207, nat_lit 7197, nat_lit 7195, nat_lit 7191, nat_lit 7183, nat_lit 7173,
  nat_lit 7171, nat_lit 7167, nat_lit 7153, nat_lit 7135, nat_lit 7129, nat_lit 7111, nat_lit 7101,
  nat_lit 7087, nat_lit 7081, nat_lit 7077, nat_lit 7069, nat_lit 7047, nat_lit 7045, nat_lit 7041,
  nat_lit 7035, nat_lit 7009, nat_lit 7003, nat_lit 6999, nat_lit 6985, nat_lit 6981, nat_lit 6951,
  nat_lit 6937, nat_lit 6933, nat_lit 6931, nat_lit 6921, nat_lit 6915, nat_lit 6909, nat_lit 6891,
  nat_lit 6883, nat_lit 6871, nat_lit 6867, nat_lit 6849, nat_lit 6841, nat_lit 6789, nat_lit 6787,
  nat_lit 6783, nat_lit 6765, nat_lit 6763, nat_lit 6757, nat_lit 6753, nat_lit 6747, nat_lit 6745,
  nat_lit 6741, nat_lit 6733, nat_lit 6723, nat_lit 6715, nat_lit 6693, nat_lit 6687, nat_lit 6679,
  nat_lit 6669, nat_lit 6667, nat_lit 6663, nat_lit 6661, nat_lit 6631, nat_lit 6625, nat_lit 6621,
  nat_lit 6601, nat_lit 6573, nat_lit 6567, nat_lit 6559, nat_lit 6553, nat_lit 6541, nat_lit 6535,
  nat_lit 6531, nat_lit 6523, nat_lit 6505, nat_lit 6501, nat_lit 6477, nat_lit 6475, nat_lit 6471,
  nat_lit 6463, nat_lit 6447, nat_lit 6435, nat_lit 6433, nat_lit 6427, nat_lit 6415, nat_lit 6411,
  nat_lit 6399, nat_lit 6385, nat_lit 6379, nat_lit 6373, nat_lit 6369, nat_lit 6367, nat_lit 6363,
  nat_lit 6355, nat_lit 6351, nat_lit 6345, nat_lit 6331, nat_lit 6309, nat_lit 6301, nat_lit 6279,
  nat_lit 6273, nat_lit 6271, nat_lit 6253, nat_lit 6249, nat_lit 6243, nat_lit 6237, nat_lit 6229,
  nat_lit 6211, nat_lit 6195, nat_lit 6177, nat_lit 6175, nat_lit 6163, nat_lit 6159, nat_lit 6147,
  nat_lit 6141, nat_lit 6123, nat_lit 6115, nat_lit 6111, nat_lit 6093, nat_lit 6079, nat_lit 6061,
  nat_lit 6055, nat_lit 6049, nat_lit 6031, nat_lit 6019, nat_lit 6009, nat_lit 5997, nat_lit 5991,
  nat_lit 5977, nat_lit 5973, nat_lit 5971, nat_lit 5967, nat_lit 5965, nat_lit 5959, nat_lit 5923,
  nat_lit 5913, nat_lit 5911, nat_lit 5905, nat_lit 5901, nat_lit 5893, nat_lit 5889, nat_lit 5883,
  nat_lit 5869, nat_lit 5851, nat_lit 5839, nat_lit 5833, nat_lit 5827, nat_lit 5817, nat_lit 5809,
  nat_lit 5803, nat_lit 5769, nat_lit 5767, nat_lit 5763, nat_lit 5755, nat_lit 5737, nat_lit 5719,
  nat_lit 5713, nat_lit 5707, nat_lit 5701, nat_lit 5691, nat_lit 5679, nat_lit 5673, nat_lit 5671,
  nat_lit 5661, nat_lit 5655, nat_lit 5649, nat_lit 5641, nat_lit 5637, nat_lit 5617, nat_lit 5613,
  nat_lit 5599, nat_lit 5593, nat_lit 5589, nat_lit 5587, nat_lit 5577, nat_lit 5569, nat_lit 5559,
  nat_lit 5551, nat_lit 5547, nat_lit 5527, nat_lit 5515, nat_lit 5503, nat_lit 5491, nat_lit 5487,
  nat_lit 5473, nat_lit 5463, nat_lit 5455, nat_lit 5449, nat_lit 5433, nat_lit 5427, nat_lit 5419,
  nat_lit 5409, nat_lit 5385, nat_lit 5379, nat_lit 5377, nat_lit 5371, nat_lit 5343, nat_lit 5341,
  nat_lit 5335, nat_lit 5325, nat_lit 5299, nat_lit 5295, nat_lit 5293, nat_lit 5283, nat_lit 5277,
  nat_lit 5259, nat_lit 5253, nat_lit 5235, nat_lit 5233, nat_lit 5229, nat_lit 5217, nat_lit 5211,
  nat_lit 5191, nat_lit 5181, nat_lit 5179, nat_lit 5169, nat_lit 5157, nat_lit 5151, nat_lit 5149,
  nat_lit 5139, nat_lit 5137, nat_lit 5127, nat_lit 5103, nat_lit 5089, nat_lit 5053, nat_lit 5049,
  nat_lit 5043, nat_lit 5041, nat_lit 5029, nat_lit 5019, nat_lit 5007, nat_lit 5001, nat_lit 4999,
  nat_lit 4993, nat_lit 4989, nat_lit 4987, nat_lit 4977, nat_lit 4969, nat_lit 4965, nat_lit 4963,
  nat_lit 4951, nat_lit 4929, nat_lit 4893, nat_lit 4887, nat_lit 4881, nat_lit 4867, nat_lit 4863,
  nat_lit 4851, nat_lit 4843, nat_lit 4839, nat_lit 4837, nat_lit 4833, nat_lit 4819, nat_lit 4813,
  nat_lit 4809, nat_lit 4801, nat_lit 4797, nat_lit 4773, nat_lit 4767, nat_lit 4761, nat_lit 4741,
  nat_lit 4725, nat_lit 4717, nat_lit 4713, nat_lit 4699, nat_lit 4695, nat_lit 4675, nat_lit 4671,
  nat_lit 4663, nat_lit 4653, nat_lit 4647, nat_lit 4645, nat_lit 4629, nat_lit 4623, nat_lit 4621,
  nat_lit 4611, nat_lit 4609, nat_lit 4587, nat_lit 4573, nat_lit 4569, nat_lit 4567, nat_lit 4561,
  nat_lit 4551, nat_lit 4539, nat_lit 4521, nat_lit 4519, nat_lit 4509, nat_lit 4495, nat_lit 4485,
  nat_lit 4483, nat_lit 4465, nat_lit 4461, nat_lit 4455, nat_lit 4443, nat_lit 4441, nat_lit 4431,
  nat_lit 4413, nat_lit 4399, nat_lit 4389, nat_lit 4383, nat_lit 4377, nat_lit 4363, nat_lit 4335,
  nat_lit 4329, nat_lit 4321, nat_lit 4315, nat_lit 4287, nat_lit 4285, nat_lit 4269, nat_lit 4263,
  nat_lit 4257, nat_lit 4255, nat_lit 4251, nat_lit 4237, nat_lit 4227, nat_lit 4207, nat_lit 4203,
  nat_lit 4201, nat_lit 4195, nat_lit 4189, nat_lit 4179, nat_lit 4173, nat_lit 4165, nat_lit 4161,
  nat_lit 4131, nat_lit 4129, nat_lit 4107, nat_lit 4105, nat_lit 4095, nat_lit 4081, nat_lit 4069,
  nat_lit 4063, nat_lit 4045, nat_lit 4041, nat_lit 4035, nat_lit 4033, nat_lit 4023, nat_lit 4015,
  nat_lit 4003, nat_lit 3999, nat_lit 3991, nat_lit 3981, nat_lit 3975, nat_lit 3969, nat_lit 3955,
  nat_lit 3951, nat_lit 3943, nat_lit 3931, nat_lit 3915, nat_lit 3909, nat_lit 3897, nat_lit 3891,
  nat_lit 3889, nat_lit 3879, nat_lit 3873, nat_lit 3865, nat_lit 3849, nat_lit 3847, nat_lit 3843,
  nat_lit 3811, nat_lit 3795, nat_lit 3793, nat_lit 3789, nat_lit 3781, nat_lit 3771, nat_lit 3763,
  nat_lit 3753, nat_lit 3747, nat_lit 3727, nat_lit 3721, nat_lit 3717, nat_lit 3709, nat_lit 3697,
  nat_lit 3687, nat_lit 3685, nat_lit 3675, nat_lit 3669, nat_lit 3663, nat_lit 3661, nat_lit 3655,
  nat_lit 3633, nat_lit 3625, nat_lit 3621, nat_lit 3613, nat_lit 3607, nat_lit 3603, nat_lit 3597,
  nat_lit 3595, nat_lit 3579, nat_lit 3571, nat_lit 3565, nat_lit 3559, nat_lit 3507, nat_lit 3499,
  nat_lit 3495, nat_lit 3489, nat_lit 3487, nat_lit 3481, nat_lit 3477, nat_lit 3465, nat_lit 3453,
  nat_lit 3451, nat_lit 3439, nat_lit 3433, nat_lit 3427, nat_lit 3411, nat_lit 3409, nat_lit 3405,
  nat_lit 3403, nat_lit 3381, nat_lit 3363, nat_lit 3355, nat_lit 3351, nat_lit 3339, nat_lit 3325,
  nat_lit 3313, nat_lit 3307, nat_lit 3301, nat_lit 3297, nat_lit 3289, nat_lit 3261, nat_lit 3259,
  nat_lit 3243, nat_lit 3235, nat_lit 3229, nat_lit 3223, nat_lit 3213, nat_lit 3199, nat_lit 3187,
  nat_lit 3183, nat_lit 3175, nat_lit 3171, nat_lit 3163, nat_lit 3153, nat_lit 3133, nat_lit 3123,
  nat_lit 3121, nat_lit 3111, nat_lit 3109, nat_lit 3099, nat_lit 3097, nat_lit 3091, nat_lit 3075,
  nat_lit 3073, nat_lit 3055, nat_lit 3049, nat_lit 3039, nat_lit 3037, nat_lit 3031, nat_lit 3027,
  nat_lit 3007, nat_lit 3003, nat_lit 2983, nat_lit 2977, nat_lit 2973, nat_lit 2971, nat_lit 2961,
  nat_lit 2953, nat_lit 2943, nat_lit 2923, nat_lit 2913, nat_lit 2905, nat_lit 2901, nat_lit 2899,
  nat_lit 2887, nat_lit 2877, nat_lit 2851, nat_lit 2845, nat_lit 2841, nat_lit 2835, nat_lit 2827,
  nat_lit 2823, nat_lit 2821, nat_lit 2817, nat_lit 2815, nat_lit 2797, nat_lit 2787, nat_lit 2785,
  nat_lit 2781, nat_lit 2773, nat_lit 2763, nat_lit 2755, nat_lit 2725, nat_lit 2715, nat_lit 2697,
  nat_lit 2689, nat_lit 2671, nat_lit 2667, nat_lit 2661, nat_lit 2653, nat_lit 2649, nat_lit 2647,
  nat_lit 2635, nat_lit 2625, nat_lit 2607, nat_lit 2599, nat_lit 2593, nat_lit 2589, nat_lit 2587,
  nat_lit 2575, nat_lit 2571, nat_lit 2563, nat_lit 2557, nat_lit 2545, nat_lit 2527, nat_lit 2523,
  nat_lit 2511, nat_lit 2505, nat_lit 2493, nat_lit 2491, nat_lit 2479, nat_lit 2473, nat_lit 2467,
  nat_lit 2461, nat_lit 2445, nat_lit 2439, nat_lit 2427, nat_lit 2419, nat_lit 2415, nat_lit 2409,
  nat_lit 2407, nat_lit 2403, nat_lit 2395, nat_lit 2379, nat_lit 2365, nat_lit 2355, nat_lit 2343,
  nat_lit 2335, nat_lit 2323, nat_lit 2317, nat_lit 2311, nat_lit 2301, nat_lit 2283, nat_lit 2281,
  nat_lit 2277, nat_lit 2271, nat_lit 2257, nat_lit 2253, nat_lit 2251, nat_lit 2239, nat_lit 2221,
  nat_lit 2217, nat_lit 2215, nat_lit 2211, nat_lit 2209, nat_lit 2187, nat_lit 2173, nat_lit 2163,
  nat_lit 2133, nat_lit 2127, nat_lit 2125, nat_lit 2121, nat_lit 2115, nat_lit 2113, nat_lit 2095,
  nat_lit 2085, nat_lit 2083, nat_lit 2079, nat_lit 2067, nat_lit 2065, nat_lit 2059, nat_lit 2053,
  nat_lit 2031, nat_lit 2023, nat_lit 2019, nat_lit 2001, nat_lit 1995, nat_lit 1987, nat_lit 1983,
  nat_lit 1977, nat_lit 1965, nat_lit 1963, nat_lit 1959, nat_lit 1945, nat_lit 1941, nat_lit 1933,
  nat_lit 1923, nat_lit 1921, nat_lit 1915, nat_lit 1899, nat_lit 1893, nat_lit 1879, nat_lit 1869,
  nat_lit 1857, nat_lit 1839, nat_lit 1833, nat_lit 1831, nat_lit 1827, nat_lit 1819, nat_lit 1809,
  nat_lit 1801, nat_lit 1797, nat_lit 1777, nat_lit 1773, nat_lit 1771, nat_lit 1767, nat_lit 1765,
  nat_lit 1749, nat_lit 1737, nat_lit 1731, nat_lit 1723, nat_lit 1711, nat_lit 1705, nat_lit 1701,
  nat_lit 1693, nat_lit 1675, nat_lit 1663, nat_lit 1659, nat_lit 1645, nat_lit 1641, nat_lit 1639,
  nat_lit 1611, nat_lit 1599, nat_lit 1597, nat_lit 1587, nat_lit 1585, nat_lit 1579, nat_lit 1575,
  nat_lit 1567, nat_lit 1563, nat_lit 1545, nat_lit 1543, nat_lit 1533, nat_lit 1519, nat_lit 1503,
  nat_lit 1501, nat_lit 1497, nat_lit 1495, nat_lit 1491, nat_lit 1485, nat_lit 1473, nat_lit 1471,
  nat_lit 1459, nat_lit 1455, nat_lit 1441, nat_lit 1435, nat_lit 1419, nat_lit 1417, nat_lit 1401,
  nat_lit 1395, nat_lit 1389, nat_lit 1387, nat_lit 1369, nat_lit 1365, nat_lit 1357, nat_lit 1339,
  nat_lit 1329, nat_lit 1323, nat_lit 1309, nat_lit 1303, nat_lit 1291, nat_lit 1285, nat_lit 1281,
  nat_lit 1275, nat_lit 1263, nat_lit 1261, nat_lit 1251, nat_lit 1249, nat_lit 1245, nat_lit 1233,
  nat_lit 1231, nat_lit 1219, nat_lit 1209, nat_lit 1203, nat_lit 1201, nat_lit 1197, nat_lit 1189,
  nat_lit 1183, nat_lit 1179, nat_lit 1167, nat_lit 1155, nat_lit 1147, nat_lit 1123, nat_lit 1117,
  nat_lit 1107, nat_lit 1105, nat_lit 1101, nat_lit 1095, nat_lit 1093, nat_lit 1087, nat_lit 1057,
  nat_lit 1053, nat_lit 1041, nat_lit 1039, nat_lit 1029, nat_lit 1023, nat_lit 1021, nat_lit 1011,
  nat_lit 1009, nat_lit 997, nat_lit 993, nat_lit 991, nat_lit 981, nat_lit 979, nat_lit 975,
  nat_lit 961, nat_lit 957, nat_lit 937, nat_lit 933, nat_lit 931, nat_lit 927, nat_lit 925,
  nat_lit 903, nat_lit 897, nat_lit 895, nat_lit 885, nat_lit 883, nat_lit 873, nat_lit 867,
  nat_lit 855, nat_lit 841, nat_lit 831, nat_lit 823, nat_lit 819, nat_lit 805, nat_lit 801,
  nat_lit 787, nat_lit 781, nat_lit 777, nat_lit 769, nat_lit 745, nat_lit 741, nat_lit 739,
  nat_lit 735, nat_lit 729, nat_lit 727, nat_lit 723, nat_lit 717, nat_lit 699, nat_lit 693,
  nat_lit 685, nat_lit 679, nat_lit 673, nat_lit 655, nat_lit 651, nat_lit 645, nat_lit 643,
  nat_lit 639, nat_lit 631, nat_lit 621, nat_lit 619, nat_lit 615, nat_lit 613, nat_lit 601,
  nat_lit 591, nat_lit 583, nat_lit 579, nat_lit 577, nat_lit 559, nat_lit 553, nat_lit 541,
  nat_lit 537, nat_lit 535, nat_lit 529, nat_lit 519, nat_lit 517, nat_lit 511, nat_lit 495,
  nat_lit 489, nat_lit 487, nat_lit 483, nat_lit 477, nat_lit 475, nat_lit 463, nat_lit 451,
  nat_lit 433, nat_lit 429, nat_lit 427, nat_lit 421, nat_lit 415, nat_lit 409, nat_lit 399,
  nat_lit 393, nat_lit 391, nat_lit 385, nat_lit 367, nat_lit 361, nat_lit 357, nat_lit 349,
  nat_lit 339, nat_lit 331, nat_lit 327, nat_lit 321, nat_lit 319, nat_lit 307, nat_lit 303,
  nat_lit 297, nat_lit 289, nat_lit 285, nat_lit 283, nat_lit 273, nat_lit 267, nat_lit 261,
  nat_lit 259, nat_lit 241, nat_lit 237, nat_lit 235, nat_lit 231, nat_lit 223, nat_lit 219,
  nat_lit 211, nat_lit 205, nat_lit 201, nat_lit 195, nat_lit 193, nat_lit 189, nat_lit 171,
  nat_lit 169, nat_lit 163, nat_lit 159, nat_lit 151, nat_lit 141, nat_lit 135, nat_lit 133,
  nat_lit 129, nat_lit 127, nat_lit 115, nat_lit 111, nat_lit 105, nat_lit 99, nat_lit 93,
  nat_lit 87, nat_lit 79, nat_lit 75, nat_lit 73, nat_lit 69, nat_lit 67, nat_lit 63, nat_lit 51,
  nat_lit 49, nat_lit 43, nat_lit 37, nat_lit 33, nat_lit 31, nat_lit 25, nat_lit 21, nat_lit 15,
  nat_lit 13, nat_lit 9, nat_lit 7, nat_lit 3]

set_option maxRecDepth 1000000 in
/-- The first strides `[lucky 397, ..., lucky 1]`. -/
def SL : List ℕ :=
  [nat_lit 3055, nat_lit 3049, nat_lit 3039, nat_lit 3037, nat_lit 3031, nat_lit 3027, nat_lit 3007,
  nat_lit 3003, nat_lit 2983, nat_lit 2977, nat_lit 2973, nat_lit 2971, nat_lit 2961, nat_lit 2953,
  nat_lit 2943, nat_lit 2923, nat_lit 2913, nat_lit 2905, nat_lit 2901, nat_lit 2899, nat_lit 2887,
  nat_lit 2877, nat_lit 2851, nat_lit 2845, nat_lit 2841, nat_lit 2835, nat_lit 2827, nat_lit 2823,
  nat_lit 2821, nat_lit 2817, nat_lit 2815, nat_lit 2797, nat_lit 2787, nat_lit 2785, nat_lit 2781,
  nat_lit 2773, nat_lit 2763, nat_lit 2755, nat_lit 2725, nat_lit 2715, nat_lit 2697, nat_lit 2689,
  nat_lit 2671, nat_lit 2667, nat_lit 2661, nat_lit 2653, nat_lit 2649, nat_lit 2647, nat_lit 2635,
  nat_lit 2625, nat_lit 2607, nat_lit 2599, nat_lit 2593, nat_lit 2589, nat_lit 2587, nat_lit 2575,
  nat_lit 2571, nat_lit 2563, nat_lit 2557, nat_lit 2545, nat_lit 2527, nat_lit 2523, nat_lit 2511,
  nat_lit 2505, nat_lit 2493, nat_lit 2491, nat_lit 2479, nat_lit 2473, nat_lit 2467, nat_lit 2461,
  nat_lit 2445, nat_lit 2439, nat_lit 2427, nat_lit 2419, nat_lit 2415, nat_lit 2409, nat_lit 2407,
  nat_lit 2403, nat_lit 2395, nat_lit 2379, nat_lit 2365, nat_lit 2355, nat_lit 2343, nat_lit 2335,
  nat_lit 2323, nat_lit 2317, nat_lit 2311, nat_lit 2301, nat_lit 2283, nat_lit 2281, nat_lit 2277,
  nat_lit 2271, nat_lit 2257, nat_lit 2253, nat_lit 2251, nat_lit 2239, nat_lit 2221, nat_lit 2217,
  nat_lit 2215, nat_lit 2211, nat_lit 2209, nat_lit 2187, nat_lit 2173, nat_lit 2163, nat_lit 2133,
  nat_lit 2127, nat_lit 2125, nat_lit 2121, nat_lit 2115, nat_lit 2113, nat_lit 2095, nat_lit 2085,
  nat_lit 2083, nat_lit 2079, nat_lit 2067, nat_lit 2065, nat_lit 2059, nat_lit 2053, nat_lit 2031,
  nat_lit 2023, nat_lit 2019, nat_lit 2001, nat_lit 1995, nat_lit 1987, nat_lit 1983, nat_lit 1977,
  nat_lit 1965, nat_lit 1963, nat_lit 1959, nat_lit 1945, nat_lit 1941, nat_lit 1933, nat_lit 1923,
  nat_lit 1921, nat_lit 1915, nat_lit 1899, nat_lit 1893, nat_lit 1879, nat_lit 1869, nat_lit 1857,
  nat_lit 1839, nat_lit 1833, nat_lit 1831, nat_lit 1827, nat_lit 1819, nat_lit 1809, nat_lit 1801,
  nat_lit 1797, nat_lit 1777, nat_lit 1773, nat_lit 1771, nat_lit 1767, nat_lit 1765, nat_lit 1749,
  nat_lit 1737, nat_lit 1731, nat_lit 1723, nat_lit 1711, nat_lit 1705, nat_lit 1701, nat_lit 1693,
  nat_lit 1675, nat_lit 1663, nat_lit 1659, nat_lit 1645, nat_lit 1641, nat_lit 1639, nat_lit 1611,
  nat_lit 1599, nat_lit 1597, nat_lit 1587, nat_lit 1585, nat_lit 1579, nat_lit 1575, nat_lit 1567,
  nat_lit 1563, nat_lit 1545, nat_lit 1543, nat_lit 1533, nat_lit 1519, nat_lit 1503, nat_lit 1501,
  nat_lit 1497, nat_lit 1495, nat_lit 1491, nat_lit 1485, nat_lit 1473, nat_lit 1471, nat_lit 1459,
  nat_lit 1455, nat_lit 1441, nat_lit 1435, nat_lit 1419, nat_lit 1417, nat_lit 1401, nat_lit 1395,
  nat_lit 1389, nat_lit 1387, nat_lit 1369, nat_lit 1365, nat_lit 1357, nat_lit 1339, nat_lit 1329,
  nat_lit 1323, nat_lit 1309, nat_lit 1303, nat_lit 1291, nat_lit 1285, nat_lit 1281, nat_lit 1275,
  nat_lit 1263, nat_lit 1261, nat_lit 1251, nat_lit 1249, nat_lit 1245, nat_lit 1233, nat_lit 1231,
  nat_lit 1219, nat_lit 1209, nat_lit 1203, nat_lit 1201, nat_lit 1197, nat_lit 1189, nat_lit 1183,
  nat_lit 1179, nat_lit 1167, nat_lit 1155, nat_lit 1147, nat_lit 1123, nat_lit 1117, nat_lit 1107,
  nat_lit 1105, nat_lit 1101, nat_lit 1095, nat_lit 1093, nat_lit 1087, nat_lit 1057, nat_lit 1053,
  nat_lit 1041, nat_lit 1039, nat_lit 1029, nat_lit 1023, nat_lit 1021, nat_lit 1011, nat_lit 1009,
  nat_lit 997, nat_lit 993, nat_lit 991, nat_lit 981, nat_lit 979, nat_lit 975, nat_lit 961,
  nat_lit 957, nat_lit 937, nat_lit 933, nat_lit 931, nat_lit 927, nat_lit 925, nat_lit 903,
  nat_lit 897, nat_lit 895, nat_lit 885, nat_lit 883, nat_lit 873, nat_lit 867, nat_lit 855,
  nat_lit 841, nat_lit 831, nat_lit 823, nat_lit 819, nat_lit 805, nat_lit 801, nat_lit 787,
  nat_lit 781, nat_lit 777, nat_lit 769, nat_lit 745, nat_lit 741, nat_lit 739, nat_lit 735,
  nat_lit 729, nat_lit 727, nat_lit 723, nat_lit 717, nat_lit 699, nat_lit 693, nat_lit 685,
  nat_lit 679, nat_lit 673, nat_lit 655, nat_lit 651, nat_lit 645, nat_lit 643, nat_lit 639,
  nat_lit 631, nat_lit 621, nat_lit 619, nat_lit 615, nat_lit 613, nat_lit 601, nat_lit 591,
  nat_lit 583, nat_lit 579, nat_lit 577, nat_lit 559, nat_lit 553, nat_lit 541, nat_lit 537,
  nat_lit 535, nat_lit 529, nat_lit 519, nat_lit 517, nat_lit 511, nat_lit 495, nat_lit 489,
  nat_lit 487, nat_lit 483, nat_lit 477, nat_lit 475, nat_lit 463, nat_lit 451, nat_lit 433,
  nat_lit 429, nat_lit 427, nat_lit 421, nat_lit 415, nat_lit 409, nat_lit 399, nat_lit 393,
  nat_lit 391, nat_lit 385, nat_lit 367, nat_lit 361, nat_lit 357, nat_lit 349, nat_lit 339,
  nat_lit 331, nat_lit 327, nat_lit 321, nat_lit 319, nat_lit 307, nat_lit 303, nat_lit 297,
  nat_lit 289, nat_lit 285, nat_lit 283, nat_lit 273, nat_lit 267, nat_lit 261, nat_lit 259,
  nat_lit 241, nat_lit 237, nat_lit 235, nat_lit 231, nat_lit 223, nat_lit 219, nat_lit 211,
  nat_lit 205, nat_lit 201, nat_lit 195, nat_lit 193, nat_lit 189, nat_lit 171, nat_lit 169,
  nat_lit 163, nat_lit 159, nat_lit 151, nat_lit 141, nat_lit 135, nat_lit 133, nat_lit 129,
  nat_lit 127, nat_lit 115, nat_lit 111, nat_lit 105, nat_lit 99, nat_lit 93, nat_lit 87, nat_lit 79,
  nat_lit 75, nat_lit 73, nat_lit 69, nat_lit 67, nat_lit 63, nat_lit 51, nat_lit 49, nat_lit 43,
  nat_lit 37, nat_lit 33, nat_lit 31, nat_lit 25, nat_lit 21, nat_lit 15, nat_lit 13, nat_lit 9,
  nat_lit 7, nat_lit 3]

set_option maxRecDepth 1000000 in
def A0 : List ℕ :=
  [nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 199773, nat_lit 199725, nat_lit 0,
  nat_lit 199558, nat_lit 0, nat_lit 199413, nat_lit 0, nat_lit 199281, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 198804, nat_lit 198718, nat_lit 198639, nat_lit 0,
  nat_lit 198531, nat_lit 198523, nat_lit 198433, nat_lit 198357, nat_lit 0, nat_lit 198199,
  nat_lit 197932, nat_lit 197890, nat_lit 0, nat_lit 0, nat_lit 197331, nat_lit 197244, nat_lit 0,
  nat_lit 0, nat_lit 197007, nat_lit 196923, nat_lit 0, nat_lit 196887, nat_lit 196846, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 196438, nat_lit 196417,
  nat_lit 196387, nat_lit 196207, nat_lit 196134, nat_lit 0, nat_lit 0, nat_lit 195925,
  nat_lit 195871, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 195514, nat_lit 0, nat_lit 195342,
  nat_lit 0, nat_lit 0, nat_lit 195150, nat_lit 0, nat_lit 194968, nat_lit 0, nat_lit 0,
  nat_lit 194832, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 194241,
  nat_lit 0, nat_lit 0, nat_lit 193903, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 193590, nat_lit 0,
  nat_lit 193515, nat_lit 0, nat_lit 0, nat_lit 193039, nat_lit 0, nat_lit 192889, nat_lit 192874]

set_option maxRecDepth 1000000 in
def A1 : List ℕ :=
  [nat_lit 0, nat_lit 0, nat_lit 192562, nat_lit 0, nat_lit 192403, nat_lit 192319, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 192010, nat_lit 0, nat_lit 191809, nat_lit 0,
  nat_lit 191638, nat_lit 191607, nat_lit 191557, nat_lit 191542, nat_lit 0, nat_lit 0,
  nat_lit 191191, nat_lit 0, nat_lit 191091, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 190513, nat_lit 0, nat_lit 190423, nat_lit 0, nat_lit 190303,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 190039, nat_lit 0, nat_lit 0, nat_lit 189718,
  nat_lit 189696, nat_lit 189682, nat_lit 0, nat_lit 0, nat_lit 189475, nat_lit 189468, nat_lit 0,
  nat_lit 189322, nat_lit 0, nat_lit 0, nat_lit 189115, nat_lit 0, nat_lit 0, nat_lit 188701,
  nat_lit 0, nat_lit 188485, nat_lit 188401, nat_lit 0, nat_lit 0, nat_lit 188239, nat_lit 0,
  nat_lit 0, nat_lit 188067, nat_lit 0, nat_lit 187858, nat_lit 187779, nat_lit 187512,
  nat_lit 187467, nat_lit 0, nat_lit 0, nat_lit 187257, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 186922, nat_lit 0, nat_lit 0, nat_lit 186696, nat_lit 0, nat_lit 186507,
  nat_lit 186432, nat_lit 0, nat_lit 186291, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 185982,
  nat_lit 185971, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 185527,
  nat_lit 185520, nat_lit 185400]

set_option maxRecDepth 1000000 in
def A2 : List ℕ :=
  [nat_lit 0, nat_lit 185245, nat_lit 0, nat_lit 185079, nat_lit 0, nat_lit 184995, nat_lit 0,
  nat_lit 184884, nat_lit 184813, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 184573,
  nat_lit 184518, nat_lit 184375, nat_lit 0, nat_lit 184261, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 183274, nat_lit 0, nat_lit 183088, nat_lit 0,
  nat_lit 182946, nat_lit 0, nat_lit 0, nat_lit 182611, nat_lit 182427, nat_lit 182332,
  nat_lit 182274, nat_lit 182140, nat_lit 182119, nat_lit 0, nat_lit 181998, nat_lit 181912,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 181429, nat_lit 181347,
  nat_lit 181297, nat_lit 181192, nat_lit 181063, nat_lit 0, nat_lit 180708, nat_lit 180675,
  nat_lit 180480, nat_lit 180435, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 180097, nat_lit 180006,
  nat_lit 0, nat_lit 179913, nat_lit 0, nat_lit 179797, nat_lit 179775, nat_lit 179676, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 179323, nat_lit 179257, nat_lit 0, nat_lit 179179,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 177684, nat_lit 177613,
  nat_lit 177528, nat_lit 0, nat_lit 177367, nat_lit 0, nat_lit 0, nat_lit 177085]

set_option maxRecDepth 1000000 in
def A3 : List ℕ :=
  [nat_lit 0, nat_lit 176935, nat_lit 176919, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 175678, nat_lit 0, nat_lit 175566,
  nat_lit 175540, nat_lit 175476, nat_lit 175447, nat_lit 175435, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 175068, nat_lit 0, nat_lit 174975, nat_lit 174937, nat_lit 0, nat_lit 174819,
  nat_lit 174606, nat_lit 0, nat_lit 174516, nat_lit 174421, nat_lit 174400, nat_lit 174358,
  nat_lit 0, nat_lit 0, nat_lit 174261, nat_lit 174184, nat_lit 174052, nat_lit 173974,
  nat_lit 173914, nat_lit 0, nat_lit 173575, nat_lit 0, nat_lit 173463, nat_lit 173439, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 173013, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 172678,
  nat_lit 0, nat_lit 172578, nat_lit 0, nat_lit 0, nat_lit 172360, nat_lit 0, nat_lit 172297,
  nat_lit 0, nat_lit 0, nat_lit 172131, nat_lit 0, nat_lit 172084, nat_lit 0, nat_lit 171973,
  nat_lit 171636, nat_lit 171592, nat_lit 0, nat_lit 0, nat_lit 171465, nat_lit 171418,
  nat_lit 171396, nat_lit 171288, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 170931,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 170346, nat_lit 170241, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 170007, nat_lit 169986, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 169701]

set_option maxRecDepth 1000000 in
def A4 : List ℕ :=
  [nat_lit 0, nat_lit 169600, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 169062, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 168724, nat_lit 0, nat_lit 168384, nat_lit 168234,
  nat_lit 0, nat_lit 167980, nat_lit 0, nat_lit 0, nat_lit 167803, nat_lit 0, nat_lit 167658,
  nat_lit 167548, nat_lit 0, nat_lit 167370, nat_lit 0, nat_lit 0, nat_lit 167181, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 166627, nat_lit 0, nat_lit 0, nat_lit 166521,
  nat_lit 0, nat_lit 166294, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 165922, nat_lit 0,
  nat_lit 165817, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 165291, nat_lit 0,
  nat_lit 165177, nat_lit 0, nat_lit 0, nat_lit 164983, nat_lit 0, nat_lit 164889, nat_lit 164856,
  nat_lit 164748, nat_lit 164700, nat_lit 164644, nat_lit 0, nat_lit 0, nat_lit 164400,
  nat_lit 164245, nat_lit 164158, nat_lit 0, nat_lit 0, nat_lit 163980, nat_lit 0, nat_lit 163885,
  nat_lit 163863, nat_lit 163818, nat_lit 0, nat_lit 163564, nat_lit 163555, nat_lit 0,
  nat_lit 163429, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 162783, nat_lit 162700,
  nat_lit 0, nat_lit 162534, nat_lit 162520, nat_lit 0, nat_lit 0, nat_lit 162298, nat_lit 162220,
  nat_lit 162153, nat_lit 0, nat_lit 0, nat_lit 162009, nat_lit 161827, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 161511, nat_lit 0, nat_lit 161304, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 160998, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 160494]

set_option maxRecDepth 1000000 in
def A5 : List ℕ :=
  [nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 160126, nat_lit 0, nat_lit 159996, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 159657, nat_lit 159637, nat_lit 0, nat_lit 159499, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 158952, nat_lit 0, nat_lit 158854,
  nat_lit 158809, nat_lit 158766, nat_lit 158563, nat_lit 158512, nat_lit 158350, nat_lit 0,
  nat_lit 0, nat_lit 158227, nat_lit 158059, nat_lit 158016, nat_lit 157870, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 157512, nat_lit 0, nat_lit 157416, nat_lit 157311, nat_lit 157264, nat_lit 0,
  nat_lit 0, nat_lit 157066, nat_lit 0, nat_lit 156957, nat_lit 156859, nat_lit 156831,
  nat_lit 156720, nat_lit 156670, nat_lit 156594, nat_lit 0, nat_lit 156523, nat_lit 0,
  nat_lit 156390, nat_lit 0, nat_lit 156313, nat_lit 0, nat_lit 156141, nat_lit 156120,
  nat_lit 155899, nat_lit 0, nat_lit 155754, nat_lit 0, nat_lit 155706, nat_lit 0, nat_lit 155662,
  nat_lit 155635, nat_lit 0, nat_lit 155425, nat_lit 155337, nat_lit 0, nat_lit 155217, nat_lit 0,
  nat_lit 154953, nat_lit 0, nat_lit 154728, nat_lit 0, nat_lit 154386, nat_lit 154362,
  nat_lit 154227, nat_lit 154176, nat_lit 154056, nat_lit 154039]

set_option maxRecDepth 1000000 in
def A6 : List ℕ :=
  [nat_lit 0, nat_lit 0, nat_lit 153898, nat_lit 0, nat_lit 153646, nat_lit 153546, nat_lit 153538,
  nat_lit 153514, nat_lit 153463, nat_lit 0, nat_lit 153342, nat_lit 0, nat_lit 153234,
  nat_lit 153184, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 152907, nat_lit 0, nat_lit 152697,
  nat_lit 152515, nat_lit 152497, nat_lit 152337, nat_lit 152289, nat_lit 0, nat_lit 0,
  nat_lit 152124, nat_lit 152098, nat_lit 151804, nat_lit 151771, nat_lit 151564, nat_lit 151522,
  nat_lit 151476, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 150963, nat_lit 150942, nat_lit 0, nat_lit 150784, nat_lit 0, nat_lit 150714, nat_lit 0,
  nat_lit 0, nat_lit 150529, nat_lit 150466, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 150114,
  nat_lit 150037, nat_lit 0, nat_lit 0, nat_lit 149800, nat_lit 149767, nat_lit 0, nat_lit 149427,
  nat_lit 149344, nat_lit 149280, nat_lit 149178, nat_lit 149097, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 148176, nat_lit 148045,
  nat_lit 148012, nat_lit 147973, nat_lit 147924, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 147526,
  nat_lit 0, nat_lit 0, nat_lit 147441, nat_lit 147306, nat_lit 147285, nat_lit 147274,
  nat_lit 147130, nat_lit 146991, nat_lit 146965]

set_option maxRecDepth 1000000 in
def A7 : List ℕ :=
  [nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 146805, nat_lit 146731, nat_lit 146706, nat_lit 146580,
  nat_lit 146485, nat_lit 0, nat_lit 0, nat_lit 146256, nat_lit 0, nat_lit 0, nat_lit 145729,
  nat_lit 145674, nat_lit 145663, nat_lit 0, nat_lit 0, nat_lit 145438, nat_lit 0, nat_lit 0,
  nat_lit 145120, nat_lit 145072, nat_lit 145018, nat_lit 144969, nat_lit 0, nat_lit 144829,
  nat_lit 144790, nat_lit 144685, nat_lit 144628, nat_lit 0, nat_lit 144450, nat_lit 144387,
  nat_lit 144297, nat_lit 0, nat_lit 0, nat_lit 144171, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 143991, nat_lit 143940, nat_lit 0, nat_lit 143760, nat_lit 0, nat_lit 0, nat_lit 143536,
  nat_lit 0, nat_lit 143466, nat_lit 0, nat_lit 143343, nat_lit 0, nat_lit 0, nat_lit 143184,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 142927, nat_lit 0, nat_lit 142608, nat_lit 142428,
  nat_lit 0, nat_lit 142287, nat_lit 0, nat_lit 142249, nat_lit 0, nat_lit 141871, nat_lit 0,
  nat_lit 141777, nat_lit 141702, nat_lit 141660, nat_lit 141613, nat_lit 141586, nat_lit 0,
  nat_lit 141481, nat_lit 141405, nat_lit 0, nat_lit 141184, nat_lit 141153, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 140832, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 140526, nat_lit 140491,
  nat_lit 0, nat_lit 140367, nat_lit 140284, nat_lit 0, nat_lit 140136, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 139143,
  nat_lit 139126]

set_option maxRecDepth 1000000 in
def A8 : List ℕ :=
  [nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 138727, nat_lit 138711, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 138366, nat_lit 138277, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 138033, nat_lit 137803, nat_lit 0, nat_lit 137662, nat_lit 137593, nat_lit 137488,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 137071, nat_lit 137046, nat_lit 0, nat_lit 136989,
  nat_lit 0, nat_lit 0, nat_lit 136816, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 136464,
  nat_lit 0, nat_lit 136083, nat_lit 0, nat_lit 135913, nat_lit 135891, nat_lit 135870,
  nat_lit 135780, nat_lit 135741, nat_lit 0, nat_lit 135613, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 134946, nat_lit 134908, nat_lit 0, nat_lit 134853,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 134334, nat_lit 0,
  nat_lit 134164, nat_lit 134137, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 133512, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 133005, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 132787, nat_lit 132484,
  nat_lit 132474, nat_lit 0, nat_lit 132268, nat_lit 0, nat_lit 132150, nat_lit 0, nat_lit 132072,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 131655, nat_lit 0,
  nat_lit 131493, nat_lit 131461, nat_lit 131220, nat_lit 131209, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 130962, nat_lit 130873, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 130636, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 130200, nat_lit 130086, nat_lit 130024,
  nat_lit 0, nat_lit 0, nat_lit 129835, nat_lit 129729, nat_lit 129618, nat_lit 129583,
  nat_lit 129544, nat_lit 129534, nat_lit 0, nat_lit 129435, nat_lit 129388, nat_lit 129331]

set_option maxRecDepth 1000000 in
def A9 : List ℕ :=
  [nat_lit 129291, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 129046, nat_lit 128905,
  nat_lit 0, nat_lit 0, nat_lit 128734, nat_lit 128635, nat_lit 0, nat_lit 0, nat_lit 128283,
  nat_lit 0, nat_lit 128047, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 127618,
  nat_lit 127539, nat_lit 127344, nat_lit 127317, nat_lit 127173, nat_lit 127144, nat_lit 127089,
  nat_lit 127008, nat_lit 0, nat_lit 126949, nat_lit 126898, nat_lit 126735, nat_lit 126610,
  nat_lit 0, nat_lit 126505, nat_lit 126457, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 126267,
  nat_lit 0, nat_lit 126192, nat_lit 0, nat_lit 125995, nat_lit 0, nat_lit 0, nat_lit 125623,
  nat_lit 125593, nat_lit 125412, nat_lit 0, nat_lit 125260, nat_lit 125220, nat_lit 125134,
  nat_lit 125113, nat_lit 125028, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 124492, nat_lit 124471, nat_lit 0, nat_lit 0, nat_lit 124336, nat_lit 124180,
  nat_lit 123957, nat_lit 0, nat_lit 0, nat_lit 123822, nat_lit 123723, nat_lit 0, nat_lit 0,
  nat_lit 123376, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 122982, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 122668, nat_lit 122560, nat_lit 122476, nat_lit 122431, nat_lit 0, nat_lit 122310,
  nat_lit 122278, nat_lit 122214, nat_lit 0, nat_lit 122055, nat_lit 122022, nat_lit 122007,
  nat_lit 121959, nat_lit 121911, nat_lit 121891, nat_lit 0, nat_lit 0, nat_lit 121779,
  nat_lit 121558, nat_lit 121548, nat_lit 121416]

set_option maxRecDepth 1000000 in
def A10 : List ℕ :=
  [nat_lit 121369, nat_lit 121300, nat_lit 0, nat_lit 121206, nat_lit 0, nat_lit 121041, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 120681, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 120120, nat_lit 120000, nat_lit 119953, nat_lit 119925, nat_lit 119848, nat_lit 119802,
  nat_lit 0, nat_lit 119641, nat_lit 119611, nat_lit 0, nat_lit 119536, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 119395, nat_lit 119377, nat_lit 119328, nat_lit 119232, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 118618, nat_lit 0, nat_lit 118443, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 118135, nat_lit 118129, nat_lit 0, nat_lit 117921, nat_lit 117885,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 117255, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 116982, nat_lit 116953, nat_lit 0, nat_lit 116907, nat_lit 0, nat_lit 116743,
  nat_lit 116707, nat_lit 116566, nat_lit 0, nat_lit 0, nat_lit 116259, nat_lit 0, nat_lit 0,
  nat_lit 116053, nat_lit 0, nat_lit 115921, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 115495, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 114949, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 114475,
  nat_lit 114454, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 113947, nat_lit 113874,
  nat_lit 113802, nat_lit 113733, nat_lit 0, nat_lit 0, nat_lit 113562, nat_lit 113521, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 113368, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 112513, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 112330,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 111993, nat_lit 111825, nat_lit 0, nat_lit 111724,
  nat_lit 111675, nat_lit 0, nat_lit 111619, nat_lit 111588, nat_lit 111525, nat_lit 0,
  nat_lit 111411, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 111237, nat_lit 110989, nat_lit 0,
  nat_lit 0, nat_lit 110746, nat_lit 0, nat_lit 110694, nat_lit 0, nat_lit 110529, nat_lit 0,
  nat_lit 110412, nat_lit 110379]

set_option maxRecDepth 1000000 in
def A11 : List ℕ :=
  [nat_lit 110340, nat_lit 110220, nat_lit 110148, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 109852,
  nat_lit 0, nat_lit 109668, nat_lit 109593, nat_lit 109542, nat_lit 109380, nat_lit 0, nat_lit 0,
  nat_lit 109021, nat_lit 108960, nat_lit 0, nat_lit 108879, nat_lit 0, nat_lit 108819, nat_lit 0,
  nat_lit 108624, nat_lit 108597, nat_lit 0, nat_lit 108460, nat_lit 108375, nat_lit 108307,
  nat_lit 0, nat_lit 0, nat_lit 108157, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 107563, nat_lit 0,
  nat_lit 0, nat_lit 107335, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 107136, nat_lit 0,
  nat_lit 106903, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 106534, nat_lit 0,
  nat_lit 106345, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 105658, nat_lit 0, nat_lit 105531, nat_lit 0, nat_lit 0,
  nat_lit 105202, nat_lit 0, nat_lit 105133, nat_lit 105105, nat_lit 0, nat_lit 105045,
  nat_lit 104871, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 104520, nat_lit 104454,
  nat_lit 104433, nat_lit 104338, nat_lit 104218, nat_lit 104196, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 103909, nat_lit 103809, nat_lit 0, nat_lit 0, nat_lit 103684, nat_lit 0, nat_lit 103540,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 103374, nat_lit 0, nat_lit 0, nat_lit 103269,
  nat_lit 103230, nat_lit 0, nat_lit 0, nat_lit 103084, nat_lit 0, nat_lit 0, nat_lit 102753,
  nat_lit 0, nat_lit 0, nat_lit 102505, nat_lit 102276, nat_lit 0, nat_lit 102165, nat_lit 102145,
  nat_lit 0, nat_lit 0, nat_lit 101820, nat_lit 101692, nat_lit 101643, nat_lit 0, nat_lit 101431,
  nat_lit 0, nat_lit 101265, nat_lit 101232, nat_lit 0, nat_lit 0, nat_lit 101121, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 100701, nat_lit 100584, nat_lit 0, nat_lit 100363, nat_lit 100281,
  nat_lit 100207, nat_lit 0, nat_lit 100123, nat_lit 100012, nat_lit 99997, nat_lit 99897,
  nat_lit 99888]

set_option maxRecDepth 1000000 in
def A12 : List ℕ :=
  [nat_lit 99804, nat_lit 99784, nat_lit 99672, nat_lit 99655, nat_lit 99598, nat_lit 99592,
  nat_lit 99534, nat_lit 99462, nat_lit 99430, nat_lit 99387, nat_lit 99258, nat_lit 99205,
  nat_lit 99180, nat_lit 99051, nat_lit 98952, nat_lit 98874, nat_lit 98827, nat_lit 98809,
  nat_lit 98764, nat_lit 98665, nat_lit 98616, nat_lit 98569, nat_lit 98496, nat_lit 98395,
  nat_lit 98326, nat_lit 98284, nat_lit 98263, nat_lit 98218, nat_lit 98001, nat_lit 97897,
  nat_lit 97689, nat_lit 97639, nat_lit 97576, nat_lit 97519, nat_lit 97398, nat_lit 97377,
  nat_lit 97338, nat_lit 97299, nat_lit 97182, nat_lit 97072, nat_lit 97015, nat_lit 96949,
  nat_lit 96852, nat_lit 96816, nat_lit 96783, nat_lit 96699, nat_lit 96594, nat_lit 96505,
  nat_lit 96439, nat_lit 96361, nat_lit 96316, nat_lit 96250, nat_lit 96207, nat_lit 96186,
  nat_lit 96054, nat_lit 95997, nat_lit 95943, nat_lit 95892, nat_lit 95808, nat_lit 95793,
  nat_lit 95712, nat_lit 95646, nat_lit 95593, nat_lit 95509, nat_lit 95463, nat_lit 95271,
  nat_lit 95145, nat_lit 95016, nat_lit 94995, nat_lit 94878, nat_lit 94864]

set_option maxRecDepth 1000000 in
def A13 : List ℕ :=
  [nat_lit 94777, nat_lit 94714, nat_lit 94651, nat_lit 94444, nat_lit 94380, nat_lit 94287,
  nat_lit 94227, nat_lit 94206, nat_lit 94165, nat_lit 94042, nat_lit 94000, nat_lit 93912,
  nat_lit 93853, nat_lit 93832, nat_lit 93748, nat_lit 93612, nat_lit 93597, nat_lit 93544,
  nat_lit 93487, nat_lit 93478, nat_lit 93382, nat_lit 93307, nat_lit 93120, nat_lit 92998,
  nat_lit 92896, nat_lit 92878, nat_lit 92857, nat_lit 92731, nat_lit 92602, nat_lit 92476,
  nat_lit 92410, nat_lit 92337, nat_lit 92176, nat_lit 92124, nat_lit 92098, nat_lit 92064,
  nat_lit 91998, nat_lit 91933, nat_lit 91917, nat_lit 91887, nat_lit 91864, nat_lit 91785,
  nat_lit 91755, nat_lit 91704, nat_lit 91638, nat_lit 91606, nat_lit 91594, nat_lit 91566,
  nat_lit 91503, nat_lit 91456, nat_lit 91431, nat_lit 91294, nat_lit 91240, nat_lit 91207,
  nat_lit 91152, nat_lit 91089, nat_lit 91066, nat_lit 90915, nat_lit 90862, nat_lit 90832,
  nat_lit 90772, nat_lit 90703, nat_lit 90658, nat_lit 90546, nat_lit 90499, nat_lit 90391,
  nat_lit 90379, nat_lit 90363, nat_lit 90318, nat_lit 90217, nat_lit 90195, nat_lit 90013,
  nat_lit 89979, nat_lit 89901]

set_option maxRecDepth 1000000 in
def A14 : List ℕ :=
  [nat_lit 89848, nat_lit 89812, nat_lit 89796, nat_lit 89712, nat_lit 89673, nat_lit 89557,
  nat_lit 89547, nat_lit 89526, nat_lit 89307, nat_lit 89145, nat_lit 88995, nat_lit 88962,
  nat_lit 88915, nat_lit 88866, nat_lit 88842, nat_lit 88743, nat_lit 88722, nat_lit 88698,
  nat_lit 88588, nat_lit 88527, nat_lit 88494, nat_lit 88464, nat_lit 88332, nat_lit 88321,
  nat_lit 88161, nat_lit 88128, nat_lit 87906, nat_lit 87802, nat_lit 87742, nat_lit 87727,
  nat_lit 87702, nat_lit 87649, nat_lit 87499, nat_lit 87372, nat_lit 87355, nat_lit 87216,
  nat_lit 87196, nat_lit 87084, nat_lit 87034, nat_lit 87025, nat_lit 86893, nat_lit 86824,
  nat_lit 86775, nat_lit 86704, nat_lit 86659, nat_lit 86646, nat_lit 86635, nat_lit 86563,
  nat_lit 86490, nat_lit 86436, nat_lit 86356, nat_lit 86176, nat_lit 86082, nat_lit 86059,
  nat_lit 86041, nat_lit 85917, nat_lit 85849, nat_lit 85789, nat_lit 85746, nat_lit 85665,
  nat_lit 85627, nat_lit 85578, nat_lit 85387, nat_lit 85348, nat_lit 85329, nat_lit 85245,
  nat_lit 85165, nat_lit 85131, nat_lit 85108, nat_lit 85072, nat_lit 85033, nat_lit 84960,
  nat_lit 84946, nat_lit 84918, nat_lit 84829, nat_lit 84679, nat_lit 84561, nat_lit 84517]

set_option maxRecDepth 1000000 in
def A15 : List ℕ :=
  [nat_lit 84504, nat_lit 84394, nat_lit 84351, nat_lit 84274, nat_lit 84237, nat_lit 84157,
  nat_lit 84120, nat_lit 84078, nat_lit 84018, nat_lit 83997, nat_lit 83968, nat_lit 83934,
  nat_lit 83848, nat_lit 83785, nat_lit 83721, nat_lit 83490, nat_lit 83467, nat_lit 83401,
  nat_lit 83247, nat_lit 83070, nat_lit 83040, nat_lit 82933, nat_lit 82857, nat_lit 82786,
  nat_lit 82771, nat_lit 82641, nat_lit 82632, nat_lit 82561, nat_lit 82453, nat_lit 82446,
  nat_lit 82188, nat_lit 82111, nat_lit 82084, nat_lit 82062, nat_lit 81939, nat_lit 81925,
  nat_lit 81849, nat_lit 81754, nat_lit 81738, nat_lit 81654, nat_lit 81619, nat_lit 81483,
  nat_lit 81357, nat_lit 81211, nat_lit 81159, nat_lit 81070, nat_lit 81019, nat_lit 80970,
  nat_lit 80940, nat_lit 80841, nat_lit 80761, nat_lit 80718, nat_lit 80692, nat_lit 80661,
  nat_lit 80604, nat_lit 80584, nat_lit 80556, nat_lit 80398, nat_lit 80368, nat_lit 80298,
  nat_lit 80251, nat_lit 80097, nat_lit 80080, nat_lit 79930, nat_lit 79710, nat_lit 79621,
  nat_lit 79575, nat_lit 79548, nat_lit 79482, nat_lit 79468, nat_lit 79398, nat_lit 79342,
  nat_lit 79312, nat_lit 79285, nat_lit 79201, nat_lit 79108, nat_lit 79059, nat_lit 79020,
  nat_lit 79006, nat_lit 78973, nat_lit 78915, nat_lit 78781]

set_option maxRecDepth 1000000 in
def A16 : List ℕ :=
  [nat_lit 78762, nat_lit 78597, nat_lit 78579, nat_lit 78541, nat_lit 78490, nat_lit 78366,
  nat_lit 78355, nat_lit 78304, nat_lit 78127, nat_lit 78100, nat_lit 78046, nat_lit 78004,
  nat_lit 77958, nat_lit 77952, nat_lit 77889, nat_lit 77722, nat_lit 77694, nat_lit 77601,
  nat_lit 77538, nat_lit 77517, nat_lit 77380, nat_lit 77364, nat_lit 77323, nat_lit 77272,
  nat_lit 77259, nat_lit 77178, nat_lit 77098, nat_lit 76962, nat_lit 76923, nat_lit 76884,
  nat_lit 76818, nat_lit 76755, nat_lit 76666, nat_lit 76555, nat_lit 76528, nat_lit 76408,
  nat_lit 76348, nat_lit 76276, nat_lit 76222, nat_lit 75982, nat_lit 75949, nat_lit 75885,
  nat_lit 75859, nat_lit 75744, nat_lit 75721, nat_lit 75634, nat_lit 75616, nat_lit 75495,
  nat_lit 75450, nat_lit 75391, nat_lit 75289, nat_lit 75264, nat_lit 75223, nat_lit 75117,
  nat_lit 75060, nat_lit 74919, nat_lit 74896, nat_lit 74862, nat_lit 74788, nat_lit 74751,
  nat_lit 74688, nat_lit 74659, nat_lit 74563, nat_lit 74481, nat_lit 74407, nat_lit 74331,
  nat_lit 74268, nat_lit 74241, nat_lit 74071, nat_lit 73953, nat_lit 73933, nat_lit 73873,
  nat_lit 73839, nat_lit 73683, nat_lit 73525, nat_lit 73473, nat_lit 73401, nat_lit 73357,
  nat_lit 73276, nat_lit 73242, nat_lit 73159, nat_lit 73123, nat_lit 73059, nat_lit 73021,
  nat_lit 72852, nat_lit 72832, nat_lit 72780]

set_option maxRecDepth 1000000 in
def A17 : List ℕ :=
  [nat_lit 72766, nat_lit 72726, nat_lit 72628, nat_lit 72594, nat_lit 72556, nat_lit 72507,
  nat_lit 72351, nat_lit 72328, nat_lit 72213, nat_lit 72172, nat_lit 72109, nat_lit 72004,
  nat_lit 71964, nat_lit 71898, nat_lit 71731, nat_lit 71718, nat_lit 71694, nat_lit 71614,
  nat_lit 71569, nat_lit 71551, nat_lit 71491, nat_lit 71404, nat_lit 71383, nat_lit 71295,
  nat_lit 71265, nat_lit 71149, nat_lit 71080, nat_lit 71035, nat_lit 71022, nat_lit 70975,
  nat_lit 70837, nat_lit 70785, nat_lit 70743, nat_lit 70678, nat_lit 70669, nat_lit 70449,
  nat_lit 70434, nat_lit 70404, nat_lit 70341, nat_lit 70230, nat_lit 70198, nat_lit 70131,
  nat_lit 69934, nat_lit 69870, nat_lit 69798, nat_lit 69735, nat_lit 69700, nat_lit 69690,
  nat_lit 69618, nat_lit 69601, nat_lit 69583, nat_lit 69552, nat_lit 69495, nat_lit 69463,
  nat_lit 69412, nat_lit 69370, nat_lit 69270, nat_lit 69213, nat_lit 68968, nat_lit 68929,
  nat_lit 68893, nat_lit 68766, nat_lit 68611, nat_lit 68592, nat_lit 68533, nat_lit 68466,
  nat_lit 68379, nat_lit 68359, nat_lit 68277, nat_lit 68241, nat_lit 68208, nat_lit 68106,
  nat_lit 68010, nat_lit 67989, nat_lit 67960, nat_lit 67758, nat_lit 67746, nat_lit 67719,
  nat_lit 67635, nat_lit 67593, nat_lit 67401, nat_lit 67365, nat_lit 67305, nat_lit 67267,
  nat_lit 67047, nat_lit 67036, nat_lit 66976, nat_lit 66964, nat_lit 66910, nat_lit 66829,
  nat_lit 66760, nat_lit 66741, nat_lit 66711]

set_option maxRecDepth 1000000 in
def A18 : List ℕ :=
  [nat_lit 66630, nat_lit 66598, nat_lit 66583, nat_lit 66418, nat_lit 66397, nat_lit 66303,
  nat_lit 66192, nat_lit 66108, nat_lit 66057, nat_lit 65983, nat_lit 65922, nat_lit 65892,
  nat_lit 65841, nat_lit 65820, nat_lit 65776, nat_lit 65688, nat_lit 65662, nat_lit 65622,
  nat_lit 65535, nat_lit 65473, nat_lit 65443, nat_lit 65379, nat_lit 65325, nat_lit 65268,
  nat_lit 65220, nat_lit 65113, nat_lit 64959, nat_lit 64879, nat_lit 64822, nat_lit 64810,
  nat_lit 64705, nat_lit 64674, nat_lit 64600, nat_lit 64578, nat_lit 64527, nat_lit 64372,
  nat_lit 64318, nat_lit 64282, nat_lit 64074, nat_lit 64065, nat_lit 64024, nat_lit 63939,
  nat_lit 63888, nat_lit 63736, nat_lit 63718, nat_lit 63646, nat_lit 63640, nat_lit 63606,
  nat_lit 63511, nat_lit 63463, nat_lit 63412, nat_lit 63253, nat_lit 63214, nat_lit 63012,
  nat_lit 62941, nat_lit 62884, nat_lit 62866, nat_lit 62785, nat_lit 62671, nat_lit 62655,
  nat_lit 62643, nat_lit 62611, nat_lit 62517, nat_lit 62451, nat_lit 62434, nat_lit 62202,
  nat_lit 62149, nat_lit 62041, nat_lit 62007, nat_lit 61986, nat_lit 61852, nat_lit 61698,
  nat_lit 61650, nat_lit 61620, nat_lit 61603, nat_lit 61543, nat_lit 61522, nat_lit 61464,
  nat_lit 61408, nat_lit 61380, nat_lit 61330, nat_lit 61194, nat_lit 61180, nat_lit 61146,
  nat_lit 61039, nat_lit 61026, nat_lit 60979, nat_lit 60805, nat_lit 60750, nat_lit 60727,
  nat_lit 60663, nat_lit 60643, nat_lit 60568, nat_lit 60481, nat_lit 60448, nat_lit 60366,
  nat_lit 60277, nat_lit 60156, nat_lit 60127, nat_lit 60022]

set_option maxRecDepth 1000000 in
def A19 : List ℕ :=
  [nat_lit 59889, nat_lit 59865, nat_lit 59842, nat_lit 59824, nat_lit 59695, nat_lit 59634,
  nat_lit 59605, nat_lit 59487, nat_lit 59446, nat_lit 59346, nat_lit 59214, nat_lit 59073,
  nat_lit 59052, nat_lit 59035, nat_lit 58917, nat_lit 58803, nat_lit 58764, nat_lit 58749,
  nat_lit 58716, nat_lit 58647, nat_lit 58594, nat_lit 58551, nat_lit 58521, nat_lit 58422,
  nat_lit 58387, nat_lit 58359, nat_lit 58332, nat_lit 58269, nat_lit 58246, nat_lit 58165,
  nat_lit 58122, nat_lit 58066, nat_lit 57930, nat_lit 57873, nat_lit 57828, nat_lit 57792,
  nat_lit 57775, nat_lit 57703, nat_lit 57687, nat_lit 57652, nat_lit 57552, nat_lit 57514,
  nat_lit 57393, nat_lit 57315, nat_lit 57238, nat_lit 57114, nat_lit 57040, nat_lit 56779,
  nat_lit 56757, nat_lit 56629, nat_lit 56607, nat_lit 56586, nat_lit 56538, nat_lit 56511,
  nat_lit 56464, nat_lit 56448, nat_lit 56361, nat_lit 56232, nat_lit 56221, nat_lit 56119,
  nat_lit 56076, nat_lit 55935, nat_lit 55845, nat_lit 55821, nat_lit 55761, nat_lit 55692,
  nat_lit 55677, nat_lit 55618, nat_lit 55576, nat_lit 55464, nat_lit 55426, nat_lit 55410,
  nat_lit 55350, nat_lit 55105, nat_lit 55069, nat_lit 55033, nat_lit 54973, nat_lit 54954,
  nat_lit 54922, nat_lit 54889, nat_lit 54876, nat_lit 54643, nat_lit 54549, nat_lit 54529,
  nat_lit 54517, nat_lit 54480, nat_lit 54448, nat_lit 54345, nat_lit 54321, nat_lit 54259,
  nat_lit 54175, nat_lit 54151, nat_lit 54142, nat_lit 54055, nat_lit 54009, nat_lit 53985,
  nat_lit 53904, nat_lit 53829, nat_lit 53698, nat_lit 53638, nat_lit 53584, nat_lit 53490,
  nat_lit 53403, nat_lit 53323, nat_lit 53289, nat_lit 53235, nat_lit 53193, nat_lit 53161,
  nat_lit 53083, nat_lit 53041]

set_option maxRecDepth 1000000 in
def A20 : List ℕ :=
  [nat_lit 52968, nat_lit 52941, nat_lit 52888, nat_lit 52825, nat_lit 52800, nat_lit 52626,
  nat_lit 52584, nat_lit 52434, nat_lit 52377, nat_lit 52338, nat_lit 52315, nat_lit 52237,
  nat_lit 52213, nat_lit 52197, nat_lit 52179, nat_lit 51976, nat_lit 51958, nat_lit 51922,
  nat_lit 51903, nat_lit 51843, nat_lit 51832, nat_lit 51681, nat_lit 51664, nat_lit 51525,
  nat_lit 51451, nat_lit 51445, nat_lit 51393, nat_lit 51331, nat_lit 51319, nat_lit 51229,
  nat_lit 51178, nat_lit 51111, nat_lit 51064, nat_lit 51015, nat_lit 50916, nat_lit 50790,
  nat_lit 50652, nat_lit 50635, nat_lit 50464, nat_lit 50418, nat_lit 50404, nat_lit 50368,
  nat_lit 50347, nat_lit 50227, nat_lit 50197, nat_lit 50143, nat_lit 50100, nat_lit 50002,
  nat_lit 49974, nat_lit 49921, nat_lit 49729, nat_lit 49489, nat_lit 49408, nat_lit 49339,
  nat_lit 49305, nat_lit 49255, nat_lit 49225, nat_lit 49195, nat_lit 49174, nat_lit 49063,
  nat_lit 49020, nat_lit 48978, nat_lit 48955, nat_lit 48864, nat_lit 48835, nat_lit 48799,
  nat_lit 48787, nat_lit 48673, nat_lit 48661, nat_lit 48552, nat_lit 48534, nat_lit 48406,
  nat_lit 48264, nat_lit 48211, nat_lit 48171, nat_lit 48154, nat_lit 48133, nat_lit 48093,
  nat_lit 47997, nat_lit 47961, nat_lit 47817, nat_lit 47769, nat_lit 47739, nat_lit 47556,
  nat_lit 47478, nat_lit 47461, nat_lit 47424, nat_lit 47350, nat_lit 47244, nat_lit 47221,
  nat_lit 47079, nat_lit 47008, nat_lit 46984, nat_lit 46906, nat_lit 46857, nat_lit 46813,
  nat_lit 46788, nat_lit 46669, nat_lit 46630, nat_lit 46611, nat_lit 46584, nat_lit 46420,
  nat_lit 46411, nat_lit 46329, nat_lit 46317, nat_lit 46284, nat_lit 46216, nat_lit 46170,
  nat_lit 46089, nat_lit 46029, nat_lit 45997, nat_lit 45880, nat_lit 45864, nat_lit 45754,
  nat_lit 45739, nat_lit 45639, nat_lit 45628, nat_lit 45496, nat_lit 45445, nat_lit 45289,
  nat_lit 45244, nat_lit 45217, nat_lit 45186]

set_option maxRecDepth 1000000 in
def A21 : List ℕ :=
  [nat_lit 45004, nat_lit 44988, nat_lit 44950, nat_lit 44871, nat_lit 44818, nat_lit 44763,
  nat_lit 44710, nat_lit 44674, nat_lit 44659, nat_lit 44604, nat_lit 44532, nat_lit 44520,
  nat_lit 44457, nat_lit 44440, nat_lit 44293, nat_lit 44181, nat_lit 44164, nat_lit 44110,
  nat_lit 44032, nat_lit 43978, nat_lit 43965, nat_lit 43917, nat_lit 43891, nat_lit 43819,
  nat_lit 43693, nat_lit 43575, nat_lit 43482, nat_lit 43450, nat_lit 43371, nat_lit 43296,
  nat_lit 43272, nat_lit 43210, nat_lit 42999, nat_lit 42958, nat_lit 42921, nat_lit 42906,
  nat_lit 42777, nat_lit 42724, nat_lit 42663, nat_lit 42651, nat_lit 42598, nat_lit 42543,
  nat_lit 42495, nat_lit 42474, nat_lit 42406, nat_lit 42393, nat_lit 42295, nat_lit 42274,
  nat_lit 42117, nat_lit 42094, nat_lit 42076, nat_lit 41997, nat_lit 41899, nat_lit 41827,
  nat_lit 41779, nat_lit 41739, nat_lit 41709, nat_lit 41695, nat_lit 41566, nat_lit 41469,
  nat_lit 41439, nat_lit 41412, nat_lit 41338, nat_lit 41271, nat_lit 41196, nat_lit 41181,
  nat_lit 41098, nat_lit 41082, nat_lit 41067, nat_lit 41047, nat_lit 40965, nat_lit 40890,
  nat_lit 40824, nat_lit 40786, nat_lit 40701, nat_lit 40519, nat_lit 40500, nat_lit 40450,
  nat_lit 40425, nat_lit 40417, nat_lit 40312, nat_lit 40272, nat_lit 40206, nat_lit 40188,
  nat_lit 40167, nat_lit 40134, nat_lit 40053, nat_lit 40036, nat_lit 40011, nat_lit 39942,
  nat_lit 39796, nat_lit 39765, nat_lit 39682, nat_lit 39603, nat_lit 39516, nat_lit 39484,
  nat_lit 39450, nat_lit 39412, nat_lit 39276, nat_lit 39264, nat_lit 39204, nat_lit 39177,
  nat_lit 39033, nat_lit 38968, nat_lit 38938, nat_lit 38878, nat_lit 38844, nat_lit 38676,
  nat_lit 38604, nat_lit 38563, nat_lit 38545, nat_lit 38484, nat_lit 38436, nat_lit 38398,
  nat_lit 38304, nat_lit 38248, nat_lit 38169, nat_lit 38119, nat_lit 38022, nat_lit 37968,
  nat_lit 37699, nat_lit 37678, nat_lit 37644, nat_lit 37549, nat_lit 37527, nat_lit 37470,
  nat_lit 37453, nat_lit 37428, nat_lit 37407, nat_lit 37386, nat_lit 37348, nat_lit 37279,
  nat_lit 37227, nat_lit 37113, nat_lit 37087, nat_lit 37050, nat_lit 36984, nat_lit 36966,
  nat_lit 36936, nat_lit 36921, nat_lit 36715, nat_lit 36681]

set_option maxRecDepth 1000000 in
def A22 : List ℕ :=
  [nat_lit 36645, nat_lit 36532, nat_lit 36363, nat_lit 36324, nat_lit 36282, nat_lit 36246,
  nat_lit 36151, nat_lit 36117, nat_lit 36091, nat_lit 36061, nat_lit 35934, nat_lit 35901,
  nat_lit 35758, nat_lit 35739, nat_lit 35715, nat_lit 35664, nat_lit 35578, nat_lit 35491,
  nat_lit 35461, nat_lit 35422, nat_lit 35358, nat_lit 35338, nat_lit 35269, nat_lit 35202,
  nat_lit 35166, nat_lit 35130, nat_lit 35103, nat_lit 35082, nat_lit 35052, nat_lit 34992,
  nat_lit 34959, nat_lit 34908, nat_lit 34839, nat_lit 34717, nat_lit 34666, nat_lit 34536,
  nat_lit 34504, nat_lit 34494, nat_lit 34399, nat_lit 34377, nat_lit 34321, nat_lit 34288,
  nat_lit 34248, nat_lit 34146, nat_lit 34030, nat_lit 33943, nat_lit 33936, nat_lit 33855,
  nat_lit 33820, nat_lit 33736, nat_lit 33708, nat_lit 33594, nat_lit 33552, nat_lit 33528,
  nat_lit 33411, nat_lit 33328, nat_lit 33234, nat_lit 33184, nat_lit 33145, nat_lit 33051,
  nat_lit 32992, nat_lit 32928, nat_lit 32856, nat_lit 32830, nat_lit 32739, nat_lit 32713,
  nat_lit 32692, nat_lit 32670, nat_lit 32644, nat_lit 32598, nat_lit 32409, nat_lit 32323,
  nat_lit 32311, nat_lit 32280, nat_lit 32260, nat_lit 32217, nat_lit 32184, nat_lit 32163,
  nat_lit 32079, nat_lit 31944, nat_lit 31873, nat_lit 31840, nat_lit 31804, nat_lit 31741,
  nat_lit 31689, nat_lit 31651, nat_lit 31464, nat_lit 31459, nat_lit 31431, nat_lit 31384,
  nat_lit 31273, nat_lit 31161, nat_lit 31122, nat_lit 31086, nat_lit 31071, nat_lit 31012,
  nat_lit 30937, nat_lit 30895, nat_lit 30886, nat_lit 30807, nat_lit 30775, nat_lit 30718,
  nat_lit 30667, nat_lit 30649, nat_lit 30528, nat_lit 30496, nat_lit 30430, nat_lit 30391,
  nat_lit 30372, nat_lit 30352, nat_lit 30297, nat_lit 30264, nat_lit 30184, nat_lit 30129,
  nat_lit 30108, nat_lit 30015, nat_lit 29931, nat_lit 29847, nat_lit 29790, nat_lit 29758,
  nat_lit 29676, nat_lit 29616, nat_lit 29547, nat_lit 29518, nat_lit 29422, nat_lit 29376,
  nat_lit 29343, nat_lit 29274, nat_lit 29143, nat_lit 29113, nat_lit 29098, nat_lit 29067,
  nat_lit 28878, nat_lit 28864, nat_lit 28839, nat_lit 28780, nat_lit 28624, nat_lit 28608,
  nat_lit 28572, nat_lit 28510, nat_lit 28465, nat_lit 28351, nat_lit 28318, nat_lit 28218,
  nat_lit 28198, nat_lit 28173, nat_lit 28125, nat_lit 28090, nat_lit 27951, nat_lit 27900,
  nat_lit 27873, nat_lit 27832, nat_lit 27757, nat_lit 27738, nat_lit 27711, nat_lit 27627,
  nat_lit 27618, nat_lit 27564, nat_lit 27439, nat_lit 27364, nat_lit 27154, nat_lit 27136,
  nat_lit 27111, nat_lit 27084, nat_lit 27021, nat_lit 26940, nat_lit 26886, nat_lit 26848,
  nat_lit 26814, nat_lit 26787, nat_lit 26766, nat_lit 26758, nat_lit 26703, nat_lit 26659]

set_option maxRecDepth 1000000 in
def A23 : List ℕ :=
  [nat_lit 26643, nat_lit 26632, nat_lit 26526, nat_lit 26392, nat_lit 26212, nat_lit 26169,
  nat_lit 26137, nat_lit 26050, nat_lit 26035, nat_lit 25951, nat_lit 25896, nat_lit 25873,
  nat_lit 25864, nat_lit 25836, nat_lit 25771, nat_lit 25705, nat_lit 25689, nat_lit 25635,
  nat_lit 25603, nat_lit 25491, nat_lit 25452, nat_lit 25422, nat_lit 25297, nat_lit 25203,
  nat_lit 25158, nat_lit 25123, nat_lit 25042, nat_lit 25011, nat_lit 24897, nat_lit 24871,
  nat_lit 24837, nat_lit 24780, nat_lit 24744, nat_lit 24735, nat_lit 24637, nat_lit 24601,
  nat_lit 24577, nat_lit 24540, nat_lit 24522, nat_lit 24388, nat_lit 24319, nat_lit 24279,
  nat_lit 24267, nat_lit 24219, nat_lit 24171, nat_lit 24078, nat_lit 23979, nat_lit 23973,
  nat_lit 23916, nat_lit 23832, nat_lit 23761, nat_lit 23743, nat_lit 23656, nat_lit 23632,
  nat_lit 23589, nat_lit 23532, nat_lit 23514, nat_lit 23457, nat_lit 23367, nat_lit 23293,
  nat_lit 23230, nat_lit 23184, nat_lit 23154, nat_lit 23083, nat_lit 22915, nat_lit 22881,
  nat_lit 22840, nat_lit 22795, nat_lit 22633, nat_lit 22617, nat_lit 22525, nat_lit 22476,
  nat_lit 22444, nat_lit 22431, nat_lit 22375, nat_lit 22297, nat_lit 22249, nat_lit 22146,
  nat_lit 22114, nat_lit 22093, nat_lit 22054, nat_lit 22003, nat_lit 21961, nat_lit 21928,
  nat_lit 21885, nat_lit 21864, nat_lit 21706, nat_lit 21690, nat_lit 21579, nat_lit 21564,
  nat_lit 21483, nat_lit 21423, nat_lit 21337, nat_lit 21312, nat_lit 21223, nat_lit 21201,
  nat_lit 21154, nat_lit 21139, nat_lit 21076, nat_lit 21025, nat_lit 20952, nat_lit 20922,
  nat_lit 20889, nat_lit 20833, nat_lit 20797, nat_lit 20763, nat_lit 20674, nat_lit 20656,
  nat_lit 20617, nat_lit 20521, nat_lit 20430, nat_lit 20407, nat_lit 20350, nat_lit 20296,
  nat_lit 20277, nat_lit 20223, nat_lit 20184, nat_lit 20143, nat_lit 20070, nat_lit 20050,
  nat_lit 20020, nat_lit 19846, nat_lit 19776, nat_lit 19753, nat_lit 19725, nat_lit 19672,
  nat_lit 19617, nat_lit 19557, nat_lit 19483, nat_lit 19456, nat_lit 19365, nat_lit 19326,
  nat_lit 19305, nat_lit 19240, nat_lit 19194, nat_lit 19132, nat_lit 19122, nat_lit 19048,
  nat_lit 19015, nat_lit 18978, nat_lit 18969, nat_lit 18922, nat_lit 18792, nat_lit 18753,
  nat_lit 18727, nat_lit 18685, nat_lit 18642, nat_lit 18627, nat_lit 18592, nat_lit 18564,
  nat_lit 18493, nat_lit 18438, nat_lit 18402, nat_lit 18357, nat_lit 18093, nat_lit 18057,
  nat_lit 18033, nat_lit 18001, nat_lit 17982, nat_lit 17956, nat_lit 17923, nat_lit 17836,
  nat_lit 17755, nat_lit 17740, nat_lit 17695, nat_lit 17650, nat_lit 17601, nat_lit 17517,
  nat_lit 17497, nat_lit 17475, nat_lit 17457, nat_lit 17343, nat_lit 17236, nat_lit 17193,
  nat_lit 17178, nat_lit 17098, nat_lit 17026, nat_lit 16971, nat_lit 16942, nat_lit 16906,
  nat_lit 16878, nat_lit 16816, nat_lit 16663, nat_lit 16654, nat_lit 16570, nat_lit 16522,
  nat_lit 16492, nat_lit 16458, nat_lit 16401, nat_lit 16317, nat_lit 16254, nat_lit 16227,
  nat_lit 16186, nat_lit 16143, nat_lit 16111, nat_lit 16048, nat_lit 15943, nat_lit 15886,
  nat_lit 15877, nat_lit 15808, nat_lit 15786, nat_lit 15712, nat_lit 15702, nat_lit 15681,
  nat_lit 15603, nat_lit 15594, nat_lit 15498, nat_lit 15457, nat_lit 15403, nat_lit 15394,
  nat_lit 15363, nat_lit 15321, nat_lit 15214, nat_lit 15193, nat_lit 15090, nat_lit 15043,
  nat_lit 15030, nat_lit 15006, nat_lit 14946, nat_lit 14902, nat_lit 14848, nat_lit 14757,
  nat_lit 14706, nat_lit 14655, nat_lit 14640, nat_lit 14619, nat_lit 14556, nat_lit 14502,
  nat_lit 14395, nat_lit 14350, nat_lit 14316, nat_lit 14262, nat_lit 14214, nat_lit 14187,
  nat_lit 14179, nat_lit 14160, nat_lit 14146, nat_lit 14041, nat_lit 13975, nat_lit 13956,
  nat_lit 13927, nat_lit 13891, nat_lit 13831, nat_lit 13765, nat_lit 13632, nat_lit 13570,
  nat_lit 13498, nat_lit 13446, nat_lit 13347, nat_lit 13327, nat_lit 13297, nat_lit 13233]

set_option maxRecDepth 1000000 in
def A24 : List ℕ :=
  [nat_lit 13204, nat_lit 13192, nat_lit 13125, nat_lit 13074, nat_lit 12969, nat_lit 12927,
  nat_lit 12907, nat_lit 12879, nat_lit 12868, nat_lit 12790, nat_lit 12774, nat_lit 12727,
  nat_lit 12688, nat_lit 12612, nat_lit 12528, nat_lit 12507, nat_lit 12432, nat_lit 12402,
  nat_lit 12354, nat_lit 12331, nat_lit 12285, nat_lit 12223, nat_lit 12193, nat_lit 12163,
  nat_lit 12072, nat_lit 12034, nat_lit 11976, nat_lit 11940, nat_lit 11914, nat_lit 11883,
  nat_lit 11854, nat_lit 11835, nat_lit 11781, nat_lit 11698, nat_lit 11634, nat_lit 11554,
  nat_lit 11493, nat_lit 11470, nat_lit 11413, nat_lit 11371, nat_lit 11325, nat_lit 11277,
  nat_lit 11188, nat_lit 11184, nat_lit 11152, nat_lit 11098, nat_lit 11037, nat_lit 11004,
  nat_lit 10993, nat_lit 10933, nat_lit 10827, nat_lit 10804, nat_lit 10795, nat_lit 10768,
  nat_lit 10764, nat_lit 10653, nat_lit 10573, nat_lit 10521, nat_lit 10381, nat_lit 10348,
  nat_lit 10332, nat_lit 10302, nat_lit 10269, nat_lit 10254, nat_lit 10170, nat_lit 10098,
  nat_lit 10090, nat_lit 10066, nat_lit 10002, nat_lit 9990, nat_lit 9946, nat_lit 9903,
  nat_lit 9804, nat_lit 9751, nat_lit 9727, nat_lit 9654, nat_lit 9612, nat_lit 9576, nat_lit 9556,
  nat_lit 9504, nat_lit 9435, nat_lit 9424, nat_lit 9408, nat_lit 9340, nat_lit 9316, nat_lit 9267,
  nat_lit 9225, nat_lit 9220, nat_lit 9187, nat_lit 9090, nat_lit 9072, nat_lit 8995, nat_lit 8937,
  nat_lit 8866, nat_lit 8758, nat_lit 8727, nat_lit 8715, nat_lit 8694, nat_lit 8652, nat_lit 8604,
  nat_lit 8557, nat_lit 8530, nat_lit 8457, nat_lit 8422, nat_lit 8412, nat_lit 8385, nat_lit 8373,
  nat_lit 8269, nat_lit 8206, nat_lit 8182, nat_lit 8143, nat_lit 8095, nat_lit 8038, nat_lit 8022,
  nat_lit 7977, nat_lit 7885, nat_lit 7798, nat_lit 7783, nat_lit 7708, nat_lit 7689, nat_lit 7666,
  nat_lit 7551, nat_lit 7498, nat_lit 7486, nat_lit 7440, nat_lit 7420, nat_lit 7387, nat_lit 7365,
  nat_lit 7312, nat_lit 7297, nat_lit 7209, nat_lit 7197, nat_lit 7143, nat_lit 7081, nat_lit 7008,
  nat_lit 6997, nat_lit 6964, nat_lit 6946, nat_lit 6924, nat_lit 6879, nat_lit 6816, nat_lit 6799,
  nat_lit 6756, nat_lit 6732, nat_lit 6654, nat_lit 6633, nat_lit 6556, nat_lit 6538, nat_lit 6462,
  nat_lit 6430, nat_lit 6388, nat_lit 6379, nat_lit 6283, nat_lit 6259, nat_lit 6208, nat_lit 6132,
  nat_lit 6075, nat_lit 6051, nat_lit 5976, nat_lit 5938, nat_lit 5898, nat_lit 5853, nat_lit 5829,
  nat_lit 5799, nat_lit 5737, nat_lit 5718, nat_lit 5685, nat_lit 5670, nat_lit 5641, nat_lit 5596,
  nat_lit 5586, nat_lit 5523, nat_lit 5460, nat_lit 5436, nat_lit 5421, nat_lit 5392, nat_lit 5361,
  nat_lit 5317, nat_lit 5298, nat_lit 5250, nat_lit 5181, nat_lit 5137, nat_lit 5025, nat_lit 4998,
  nat_lit 4941, nat_lit 4918, nat_lit 4900, nat_lit 4875, nat_lit 4863, nat_lit 4830, nat_lit 4693,
  nat_lit 4665, nat_lit 4611, nat_lit 4605, nat_lit 4557, nat_lit 4530, nat_lit 4515, nat_lit 4468,
  nat_lit 4456, nat_lit 4393, nat_lit 4359, nat_lit 4336, nat_lit 4300, nat_lit 4291, nat_lit 4275,
  nat_lit 4204, nat_lit 4179, nat_lit 4080, nat_lit 4063, nat_lit 4053, nat_lit 4035, nat_lit 4018,
  nat_lit 3913, nat_lit 3889, nat_lit 3868, nat_lit 3814, nat_lit 3801, nat_lit 3765, nat_lit 3729,
  nat_lit 3678, nat_lit 3615, nat_lit 3576, nat_lit 3534, nat_lit 3517, nat_lit 3441, nat_lit 3420,
  nat_lit 3346, nat_lit 3330, nat_lit 3300, nat_lit 3261, nat_lit 3154, nat_lit 3135, nat_lit 3124,
  nat_lit 3105, nat_lit 3073, nat_lit 3061, nat_lit 3039, nat_lit 3004, nat_lit 2925, nat_lit 2901,
  nat_lit 2853, nat_lit 2830, nat_lit 2806, nat_lit 2724, nat_lit 2704, nat_lit 2670, nat_lit 2662,
  nat_lit 2641, nat_lit 2605, nat_lit 2563, nat_lit 2544, nat_lit 2520, nat_lit 2509, nat_lit 2464,
  nat_lit 2416, nat_lit 2380, nat_lit 2356, nat_lit 2347, nat_lit 2269, nat_lit 2241, nat_lit 2181,
  nat_lit 2157, nat_lit 2142, nat_lit 2118, nat_lit 2080, nat_lit 2064, nat_lit 2031, nat_lit 1965,
  nat_lit 1939, nat_lit 1932, nat_lit 1905, nat_lit 1881, nat_lit 1873, nat_lit 1827, nat_lit 1779,
  nat_lit 1690, nat_lit 1669, nat_lit 1656, nat_lit 1629, nat_lit 1599, nat_lit 1576, nat_lit 1536,
  nat_lit 1513, nat_lit 1501, nat_lit 1476, nat_lit 1398, nat_lit 1377, nat_lit 1344, nat_lit 1312,
  nat_lit 1272, nat_lit 1236, nat_lit 1219, nat_lit 1201, nat_lit 1189, nat_lit 1135, nat_lit 1119,
  nat_lit 1093, nat_lit 1056, nat_lit 1039, nat_lit 1032, nat_lit 988, nat_lit 966, nat_lit 939,
  nat_lit 928, nat_lit 855, nat_lit 837, nat_lit 829, nat_lit 805, nat_lit 781, nat_lit 759,
  nat_lit 735, nat_lit 708, nat_lit 693, nat_lit 661, nat_lit 651, nat_lit 637, nat_lit 573,
  nat_lit 558, nat_lit 543, nat_lit 519, nat_lit 495, nat_lit 462, nat_lit 436, nat_lit 427,
  nat_lit 409, nat_lit 400, nat_lit 358, nat_lit 339, nat_lit 319, nat_lit 300, nat_lit 276,
  nat_lit 258, nat_lit 231, nat_lit 213, nat_lit 207, nat_lit 195, nat_lit 183, nat_lit 169,
  nat_lit 133, nat_lit 129, nat_lit 109, nat_lit 94, nat_lit 79, nat_lit 70, nat_lit 55, nat_lit 43,
  nat_lit 31, nat_lit 24, nat_lit 15, nat_lit 10, nat_lit 3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckS : PLift (chkR (nat_lit 3073 :: SL) 398 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckD : PLift (D.drop 2660 = SL) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckT0 : PLift (chkT SL 251 (D.drop 0) 3057 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckT1 : PLift (chkT SL 251 (D.drop 251) 2806 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckT2 : PLift (chkT SL 251 (D.drop 502) 2555 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckT3 : PLift (chkT SL 251 (D.drop 753) 2304 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckT4 : PLift (chkT SL 251 (D.drop 1004) 2053 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckT5 : PLift (chkT SL 251 (D.drop 1255) 1802 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckT6 : PLift (chkT SL 251 (D.drop 1506) 1551 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckT7 : PLift (chkT SL 251 (D.drop 1757) 1300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckT8 : PLift (chkT SL 251 (D.drop 2008) 1049 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckT9 : PLift (chkT SL 251 (D.drop 2259) 798 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckT10 : PLift (chkT SL 150 (D.drop 2510) 547 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA0 : PLift (chkA A0 (D.drop 0) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA1 : PLift (chkA A1 (D.drop 92) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA2 : PLift (chkA A2 (D.drop 193) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA3 : PLift (chkA A3 (D.drop 291) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA4 : PLift (chkA A4 (D.drop 392) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA5 : PLift (chkA A5 (D.drop 505) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA6 : PLift (chkA A6 (D.drop 590) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA7 : PLift (chkA A7 (D.drop 682) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA8 : PLift (chkA A8 (D.drop 786) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA9 : PLift (chkA A9 (D.drop 921) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA10 : PLift (chkA A10 (D.drop 1025) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA11 : PLift (chkA A11 (D.drop 1179) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA12 : PLift (chkA A12 (D.drop 1320) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA13 : PLift (chkA A13 (D.drop 1391) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA14 : PLift (chkA A14 (D.drop 1465) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA15 : PLift (chkA A15 (D.drop 1543) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA16 : PLift (chkA A16 (D.drop 1625) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA17 : PLift (chkA A17 (D.drop 1712) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA18 : PLift (chkA A18 (D.drop 1805) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA19 : PLift (chkA A19 (D.drop 1905) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA20 : PLift (chkA A20 (D.drop 2015) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA21 : PLift (chkA A21 (D.drop 2138) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA22 : PLift (chkA A22 (D.drop 2280) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA23 : PLift (chkA A23 (D.drop 2454) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def ckA24 : PLift (chkA A24 (D.drop 2706) = true) := ⟨by decide +kernel⟩

/-- Half-values up to 100127 (and a few more). -/
def AS : List ℕ :=
  A11 ++
  (A12 ++
  (A13 ++
  (A14 ++
  (A15 ++
  (A16 ++
  (A17 ++
  (A18 ++
  (A19 ++
  (A20 ++
  (A21 ++
  (A22 ++
  (A23 ++
  A24))))))))))))

def AL : List ℕ :=
  A0 ++
  (A1 ++
  (A2 ++
  (A3 ++
  (A4 ++
  (A5 ++
  (A6 ++
  (A7 ++
  (A8 ++
  (A9 ++
  (A10 ++
  AS))))))))))

def Bh : ℕ := orP AL
def Ts : ℕ := orS Bh AS

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private def window : PLift (Win Ts 100127 100127 = true) := ⟨by decide +kernel⟩

theorem hS : nat_lit 3073 :: SL = dlist 398 := chkR_ok _ _ ckS.down

theorem hl : lucky 398 = 3073 ∧ dlist 397 = SL := by
  obtain ⟨h1, h2⟩ := List.cons.inj (show _ = lucky 398 :: dlist 397 from hS)
  exact ⟨h1.symm, h2.symm⟩

theorem hlt : 3057 + 1 < lucky (397 + 1) := by
  rw [show 397 + 1 = 398 from rfl, hl.1]; decide

theorem t11 : D.drop 2660 = dlist (3057 - 2660) := ckD.down.trans hl.2.symm

theorem t10 : D.drop 2510 = dlist (3057 - 2510) :=
  chainT 397 3057 3057 2510 2660 150 D hlt le_rfl (by norm_num) (by norm_num) (by rw [hl.2]; exact ckT10.down) t11

theorem t9 : D.drop 2259 = dlist (3057 - 2259) :=
  chainT 397 3057 3057 2259 2510 251 D hlt le_rfl (by norm_num) (by norm_num) (by rw [hl.2]; exact ckT9.down) t10

theorem t8 : D.drop 2008 = dlist (3057 - 2008) :=
  chainT 397 3057 3057 2008 2259 251 D hlt le_rfl (by norm_num) (by norm_num) (by rw [hl.2]; exact ckT8.down) t9

theorem t7 : D.drop 1757 = dlist (3057 - 1757) :=
  chainT 397 3057 3057 1757 2008 251 D hlt le_rfl (by norm_num) (by norm_num) (by rw [hl.2]; exact ckT7.down) t8

theorem t6 : D.drop 1506 = dlist (3057 - 1506) :=
  chainT 397 3057 3057 1506 1757 251 D hlt le_rfl (by norm_num) (by norm_num) (by rw [hl.2]; exact ckT6.down) t7

theorem t5 : D.drop 1255 = dlist (3057 - 1255) :=
  chainT 397 3057 3057 1255 1506 251 D hlt le_rfl (by norm_num) (by norm_num) (by rw [hl.2]; exact ckT5.down) t6

theorem t4 : D.drop 1004 = dlist (3057 - 1004) :=
  chainT 397 3057 3057 1004 1255 251 D hlt le_rfl (by norm_num) (by norm_num) (by rw [hl.2]; exact ckT4.down) t5

theorem t3 : D.drop 753 = dlist (3057 - 753) :=
  chainT 397 3057 3057 753 1004 251 D hlt le_rfl (by norm_num) (by norm_num) (by rw [hl.2]; exact ckT3.down) t4

theorem t2 : D.drop 502 = dlist (3057 - 502) :=
  chainT 397 3057 3057 502 753 251 D hlt le_rfl (by norm_num) (by norm_num) (by rw [hl.2]; exact ckT2.down) t3

theorem t1 : D.drop 251 = dlist (3057 - 251) :=
  chainT 397 3057 3057 251 502 251 D hlt le_rfl (by norm_num) (by norm_num) (by rw [hl.2]; exact ckT1.down) t2

theorem t0 : D.drop 0 = dlist (3057 - 0) :=
  chainT 397 3057 3057 0 251 251 D hlt le_rfl (by norm_num) (by norm_num) (by rw [hl.2]; exact ckT0.down) t1

theorem hD : D = dlist 3057 := t0

theorem drop_dlist : ∀ j n, (dlist n).drop j = dlist (n - j) := by
  intro j
  induction j with
  | zero => intro n; rfl
  | succ j ih =>
    intro n
    cases n with
    | zero => simp [dlist]
    | succ m => rw [dlist, List.drop_succ_cons, ih, Nat.succ_sub_succ]

theorem all_of (A : List ℕ) (j : ℕ) (h : chkA A (D.drop j) = true) : All A := by
  rw [hD, drop_dlist] at h
  exact chkA_ok A _ h

theorem al0 : All A0 := all_of A0 0 ckA0.down
theorem al1 : All A1 := all_of A1 92 ckA1.down
theorem al2 : All A2 := all_of A2 193 ckA2.down
theorem al3 : All A3 := all_of A3 291 ckA3.down
theorem al4 : All A4 := all_of A4 392 ckA4.down
theorem al5 : All A5 := all_of A5 505 ckA5.down
theorem al6 : All A6 := all_of A6 590 ckA6.down
theorem al7 : All A7 := all_of A7 682 ckA7.down
theorem al8 : All A8 := all_of A8 786 ckA8.down
theorem al9 : All A9 := all_of A9 921 ckA9.down
theorem al10 : All A10 := all_of A10 1025 ckA10.down
theorem al11 : All A11 := all_of A11 1179 ckA11.down
theorem al12 : All A12 := all_of A12 1320 ckA12.down
theorem al13 : All A13 := all_of A13 1391 ckA13.down
theorem al14 : All A14 := all_of A14 1465 ckA14.down
theorem al15 : All A15 := all_of A15 1543 ckA15.down
theorem al16 : All A16 := all_of A16 1625 ckA16.down
theorem al17 : All A17 := all_of A17 1712 ckA17.down
theorem al18 : All A18 := all_of A18 1805 ckA18.down
theorem al19 : All A19 := all_of A19 1905 ckA19.down
theorem al20 : All A20 := all_of A20 2015 ckA20.down
theorem al21 : All A21 := all_of A21 2138 ckA21.down
theorem al22 : All A22 := all_of A22 2280 ckA22.down
theorem al23 : All A23 := all_of A23 2454 ckA23.down
theorem al24 : All A24 := all_of A24 2706 ckA24.down

theorem allS : All AS :=
  All_app al11 (All_app al12 (All_app al13 (All_app al14 (All_app al15 (All_app al16 (All_app al17
    (All_app al18 (All_app al19 (All_app al20 (All_app al21 (All_app al22 (All_app al23
    al24))))))))))))

theorem allL : All AL :=
  All_app al0 (All_app al1 (All_app al2 (All_app al3 (All_app al4 (All_app al5 (All_app al6
    (All_app al7 (All_app al8 (All_app al9 (All_app al10 allS))))))))))

end A318B2

open A318B2 OMA.S_oeis_a318487 in
theorem OMA.solution : OMA.R_oeis_a318487_R1_H2_R1_H2_R1.H1 := by
  rintro n hlo hhi ⟨m, rfl⟩
  have h := window_use Ts 100127 100127 (m - 100128) window.down (by omega)
  rw [show 100127 + (m - 100128) = m - 1 by omega, show Ts = orS Bh AS from rfl, tb_orS] at h
  obtain ⟨a, ha, hle, hb⟩ := h
  rw [show Bh = orP AL from rfl, tb_orP] at hb
  exact ⟨2 * a + 1, 2 * (m - 1 - a) + 1, allS a ha, allL _ hb, by omega⟩
