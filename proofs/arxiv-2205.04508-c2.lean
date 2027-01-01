import OMAStatements.S_arxiv_2205_04508_c2

/-!
Proof of `arxiv-2205.04508-c2`:
1. Parent Proposition 5 (periodic words in an energy condition).
2. Proposition 7 (`wordOmega P` is prefix-independent, `per = P`, fairly mixing).
3. Unconditional proof of Gimbert-Zielonka's theorem (Theorem 2): every
   prefix-independent fairly mixing condition over any color type `C` is
   bi-positional on all finite arenas.
4. Theorem 4: every energy condition over any totally ordered (possibly
   non-commutative) group is prefix-independent, fairly mixing, and
   bi-positional.
5. Refutation of Kopczynski's ICALP 2006 conjecture (Section 5) via the
   explicit non-abelian bi-ordered unitriangular formal power series group
   `U` on `List Bool → ℤ`, the 3-node 6-edge arena, and Infinite Ramsey; plus
   non-permuting witness for `W₁`.
-/

open OMA.S_arxiv_2205_04508_c2

namespace LP5_2205
open scoped Classical

/-! ### Part 1: Parent Proposition 5 -/

private lemma map_take_prod_mul_drop {C G : Type} [Monoid G] (val : C → G) (w : List C) (r : ℕ) :
    ((w.take r).map val).prod * ((w.drop r).map val).prod = (w.map val).prod := by
  rw [← List.prod_append, ← List.map_append, List.take_append_drop]

private lemma prefixValue_add_len {C G : Type} [Monoid G] (val : C → G) (w : List C)
    (hw : w ≠ []) (n : ℕ) :
    prefixValue val w (n + w.length) = (w.map val).prod ^ (n / w.length + 1) *
      ((w.take (n % w.length)).map val).prod := by
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
  simp only [prefixValue, Nat.add_div_right _ hpos, Nat.add_mod_right]

private theorem part1_prop5 :
    ∀ (C G : Type) [Group G] [LinearOrder G]
      [MulLeftStrictMono G] [MulRightMono G] (val : C → G) (word : List C),
      word ≠ [] →
      ((∃ f : ℕ → ℕ, StrictMono f ∧ StrictAnti (fun n => prefixValue val word (f n))) ↔
        (word.map val).prod < 1) := by
  intro C G _ _ _ _ val w hw
  have : MulLeftMono G := mulLeftMono_of_mulLeftStrictMono G
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
  set p : G := (w.map val).prod
  constructor
  · rintro ⟨f, hf_mono, hf_anti⟩
    by_contra hge
    push Not at hge
    -- Only finitely many distinct values modulo w.length; pick i < j with same residue
    have hres_ex : ∃ i j : ℕ, i < j ∧ f i % w.length = f j % w.length := by
      let g : Fin (w.length + 1) → Fin w.length := fun k => ⟨f k.val % w.length, Nat.mod_lt _ hlen⟩
      have hnot_inj : ¬ Function.Injective g := fun hinj => by
        have := Fintype.card_le_of_injective g hinj
        simp at this
      rw [Function.not_injective_iff] at hnot_inj
      rcases hnot_inj with ⟨a, b, hab, hne⟩
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact ⟨a.val, b.val, hlt, congrArg Fin.val hab⟩
      · exact ⟨b.val, a.val, hgt, (congrArg Fin.val hab).symm⟩
    rcases hres_ex with ⟨i, j, hij, hmod⟩
    have hfi_lt : f i < f j := hf_mono hij
    have hdiv_lt : f i / w.length < f j / w.length := by
      have hi := Nat.div_add_mod (f i) w.length
      have hj := Nat.div_add_mod (f j) w.length
      rw [hmod] at hi
      by_contra hle; push Not at hle
      have := Nat.mul_le_mul_left w.length hle
      omega
    have hpow_le : p ^ (f i / w.length) ≤ p ^ (f j / w.length) := by
      have : ∀ m, p ^ (f i / w.length) ≤ p ^ (f i / w.length + m) := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show f i / w.length + (m + 1) = (f i / w.length + m) + 1 by omega, pow_succ]
          exact ih.trans (le_mul_of_one_le_right' hge)
      have := this (f j / w.length - f i / w.length)
      rwa [show f i / w.length + (f j / w.length - f i / w.length) = f j / w.length by omega] at this
    have hval_le : prefixValue val w (f i) ≤ prefixValue val w (f j) := by
      dsimp only [prefixValue]
      rw [hmod]
      exact mul_le_mul_left hpow_le _
    exact not_lt_of_ge hval_le (hf_anti hij)
  · intro hlt
    refine ⟨fun n => n * w.length, fun a b hab => Nat.mul_lt_mul_of_pos_right hab hlen, ?_⟩
    intro a b hab
    change prefixValue val w (b * w.length) < prefixValue val w (a * w.length)
    simp only [prefixValue, Nat.mul_div_cancel _ hlen, Nat.mul_mod_left, List.take_zero,
      List.map_nil, List.prod_nil, mul_one]
    have : ∀ m, p ^ (a + (m + 1)) < p ^ a := fun m => by
      induction m with
      | zero =>
        rw [Nat.add_zero, pow_succ]
        exact mul_lt_of_lt_one_right' _ hlt
      | succ m ih =>
        rw [show a + (m + 1 + 1) = (a + (m + 1)) + 1 by omega, pow_succ]
        exact (mul_lt_of_lt_one_right' _ hlt).trans ih
    have h := this (b - a - 1)
    rwa [show a + (b - a - 1 + 1) = b by omega] at h

/-! ### Part 2: Word-language helpers and Proposition 7 -/

private lemma concatCut_def {C : Type} (x : ℕ → List C) (n : ℕ) :
    (List.range (n + 1)).foldr (fun i acc => (x i).length + acc) 0 =
    (List.range n).foldr (fun i acc => (x i).length + acc) 0 + (x n).length := by
  rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
  have hfold : ∀ l : List ℕ, ∀ init : ℕ,
      l.foldr (fun i acc => (x i).length + acc) init =
      l.foldr (fun i acc => (x i).length + acc) 0 + init := by
    intro l init
    induction l with
    | nil => simp
    | cons a t iht => simp only [List.foldr_cons, iht]; omega
  rw [hfold]; simp

private def concatCut {C : Type} (x : ℕ → List C) (n : ℕ) : ℕ :=
  (List.range n).foldr (fun i acc => (x i).length + acc) 0

private lemma concatCut_zero {C : Type} (x : ℕ → List C) : concatCut x 0 = 0 := rfl

private lemma concatCut_succ {C : Type} (x : ℕ → List C) (n : ℕ) :
    concatCut x (n + 1) = concatCut x n + (x n).length :=
  concatCut_def x n

private lemma concatCut_strictMono {C : Type} (x : ℕ → List C) (hx : ∀ n, x n ≠ []) :
    StrictMono (concatCut x) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [concatCut_succ]
    have := List.length_pos_of_ne_nil (hx n)
    omega

private lemma concatCut_ge {C : Type} (x : ℕ → List C) (hx : ∀ n, x n ≠ []) (n : ℕ) :
    n ≤ concatCut x n := by
  induction n with
  | zero => simp [concatCut_zero]
  | succ n ih =>
    rw [concatCut_succ]
    have := List.length_pos_of_ne_nil (hx n)
    omega

private lemma concatOmega_apply {C : Type} (x : ℕ → List C) (hx : ∀ n, x n ≠ [])
    (n t : ℕ) (ht : t < (x n).length) :
    concatOmega x hx (concatCut x n + t) = (x n)[t]'ht := by
  unfold concatOmega
  dsimp only
  set k := concatCut x n + t
  have hex : ∃ m, k < (List.range (m + 1)).foldr (fun i acc => (x i).length + acc) 0 := by
    refine ⟨n, ?_⟩
    change k < concatCut x (n + 1)
    rw [concatCut_succ]
    omega
  have hfind : Nat.find hex = n := by
    refine le_antisymm ?_ ?_
    · refine Nat.find_min' hex ?_
      change k < concatCut x (n + 1)
      rw [concatCut_succ]; omega
    · by_contra hlt
      push Not at hlt
      have hspec : k < concatCut x (Nat.find hex + 1) := Nat.find_spec hex
      have hle : concatCut x (Nat.find hex + 1) ≤ concatCut x n :=
        (concatCut_strictMono x hx).monotone (by omega)
      omega
  have hprev : (List.range (Nat.find hex)).foldr (fun i acc => (x i).length + acc) 0 = concatCut x n := by
    rw [hfind]; rfl
  have hsub : k - (List.range (Nat.find hex)).foldr (fun i acc => (x i).length + acc) 0 = t := by
    rw [hprev]; omega
  have hget : ∀ (a b : ℕ) (i j : ℕ) (hi : i < (x a).length) (hj : j < (x b).length),
      a = b → i = j → (x a)[i]'hi = (x b)[j]'hj := by
    intro a b i j hi hj ha hij; subst ha; subst hij; rfl
  exact hget (Nat.find hex) n _ t _ ht hfind hsub

private lemma slice_concatOmega_block {C : Type} (x : ℕ → List C) (hx : ∀ n, x n ≠ []) (n : ℕ) :
    slice (concatOmega x hx) (concatCut x n) (concatCut x (n + 1)) = x n := by
  apply List.ext_getElem
  · simp only [slice, List.length_map, List.length_range, concatCut_succ]; omega
  · intro i h1 h2
    simp only [slice, List.getElem_map, List.getElem_range]
    exact concatOmega_apply x hx n i h2

private lemma slice_append {C : Type} (α : ℕ → C) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    slice α i j ++ slice α j k = slice α i k := by
  apply List.ext_getElem
  · simp only [List.length_append, slice, List.length_map, List.length_range]; omega
  · intro t h1 h2
    simp only [slice, List.getElem_map, List.getElem_range]
    by_cases ht : t < j - i
    · rw [List.getElem_append_left (by simp [ht])]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      congr 1; omega

private lemma slice_length {C : Type} (α : ℕ → C) (i j : ℕ) :
    (slice α i j).length = j - i := by
  simp [slice]

private lemma slice_shift {C : Type} (α : ℕ → C) (d i j : ℕ) :
    slice (fun n => α (d + n)) i j = slice α (d + i) (d + j) := by
  apply List.ext_getElem
  · simp [slice]; omega
  · intro t h1 h2
    simp only [slice, List.getElem_map, List.getElem_range]
    congr 1; omega

private lemma slice_repeatWord_len {C : Type} (w : List C) (hw : w ≠ []) (i : ℕ) :
    slice (repeatWord w hw) i (i + w.length) = w.drop (i % w.length) ++ w.take (i % w.length) := by
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
  apply List.ext_getElem
  · simp only [slice, List.length_map, List.length_range, List.length_append, List.length_drop,
      List.length_take]
    have := Nat.mod_lt i hpos
    omega
  · intro t h1 h2
    simp only [slice, List.getElem_map, List.getElem_range, repeatWord]
    have hmod : i % w.length < w.length := Nat.mod_lt i hpos
    have ht_lt : t < w.length := by simp [slice] at h1; omega
    by_cases hcase : t < w.length - i % w.length
    · rw [List.getElem_append_left (by simp [hcase])]
      rw [List.getElem_drop]
      congr 1
      have : (i + t) % w.length = i % w.length + t := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt ht_lt, Nat.mod_eq_of_lt (by omega)]
      exact this
    · rw [List.getElem_append_right (by simp; omega)]
      rw [List.getElem_take]
      congr 1
      simp only [List.length_drop]
      have : (i + t) % w.length = t - (w.length - i % w.length) := by
        have h1' : i + t = (i / w.length + 1) * w.length + (t - (w.length - i % w.length)) := by
          have := Nat.div_add_mod i w.length
          have hmul : (i / w.length + 1) * w.length = w.length * (i / w.length) + w.length := by ring
          omega
        rw [h1', Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      exact this

private lemma slice_repeatWord_mul {C : Type} (w : List C) (hw : w ≠ []) (i m : ℕ) :
    slice (repeatWord w hw) i (i + m * w.length) =
      (List.replicate m (w.drop (i % w.length) ++ w.take (i % w.length))).flatten := by
  induction m with
  | zero => simp [slice]
  | succ m ih =>
    rw [show i + (m + 1) * w.length = (i + m * w.length) + w.length by ring]
    rw [← slice_append _ (by omega : i ≤ i + m * w.length) (by omega)]
    rw [ih, slice_repeatWord_len w hw (i + m * w.length)]
    rw [Nat.add_mul_mod_self_right, List.replicate_succ', List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil]

private lemma prepend_def_eq {C : Type} (x : List C) (α : ℕ → C) :
    (fun n => if h : n < x.length then x[n] else α (n - x.length)) =
      fun n => if h : n < x.length then x[n] else α (n - x.length) := rfl

private lemma slice_prepend_right {C : Type} (x : List C) (α : ℕ → C) (i j : ℕ) :
    slice (fun n => if h : n < x.length then x[n] else α (n - x.length)) (x.length + i) (x.length + j) =
      slice α i j := by
  apply List.ext_getElem
  · simp [slice]; omega
  · intro t h1 h2
    simp only [slice, List.getElem_map, List.getElem_range]
    rw [dif_neg (by omega)]
    congr 1; omega

private lemma slice_concat_P {C : Type} {P : Set (List C)}
    (hconcat : ∀ u ∈ P, ∀ v ∈ P, u ++ v ∈ P) (α : ℕ → C) (f : ℕ → ℕ)
    (hf : StrictMono f) (hP : ∀ k, slice α (f k) (f (k + 1)) ∈ P)
    {i j : ℕ} (hij : i < j) :
    slice α (f i) (f j) ∈ P := by
  have haux : ∀ d : ℕ, slice α (f i) (f (i + d + 1)) ∈ P := by
    intro d
    induction d with
    | zero => exact hP i
    | succ d ih =>
      rw [show i + (d + 1) + 1 = (i + d + 1) + 1 by omega]
      rw [← slice_append α (hf.monotone (Nat.le_add_right i (d + 1))) (hf.monotone (Nat.le_succ (i + d + 1)))]
      exact hconcat _ ih _ (hP (i + d + 1))
  have := haux (j - i - 1)
  rwa [show i + (j - i - 1) + 1 = j by omega] at this

private lemma wordOmega_prefixIndep {C : Type} {P : Set (List C)}
    (hconcat : ∀ u ∈ P, ∀ v ∈ P, u ++ v ∈ P) :
    prefixIndep (wordOmega P) := by
  intro x α
  let xα : ℕ → C := fun n => if h : n < x.length then x[n] else α (n - x.length)
  constructor
  · rintro ⟨f, hf, hP⟩
    -- Find first index k0 with x.length ≤ f k0
    have hex : ∃ k, x.length ≤ f k := ⟨x.length, by
      have : ∀ k, k ≤ f k := fun k => by
        induction k with
        | zero => omega
        | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hf (Nat.lt_succ_self k)))
      exact this x.length⟩
    let k0 := Nat.find hex
    have hk0 : x.length ≤ f k0 := Nat.find_spec hex
    refine ⟨fun k => f (k0 + k) - x.length, ?_, ?_⟩
    · intro a b hab
      dsimp only
      have h1 : x.length ≤ f (k0 + a) := hk0.trans (hf.monotone (by omega))
      have h2 : f (k0 + a) < f (k0 + b) := hf (by omega)
      omega
    · intro k
      have h1 : x.length ≤ f (k0 + k) := hk0.trans (hf.monotone (by omega))
      have h2 : x.length ≤ f (k0 + (k + 1)) := hk0.trans (hf.monotone (by omega))
      have hs : slice α (f (k0 + k) - x.length) (f (k0 + (k + 1)) - x.length) =
          slice xα (f (k0 + k)) (f (k0 + (k + 1))) := by
        rw [← slice_prepend_right x α]
        congr 1 <;> omega
      rw [hs]
      exact hP (k0 + k)
  · rintro ⟨f, hf, hP⟩
    refine ⟨fun k => x.length + f k, fun a b hab => by dsimp only; exact Nat.add_lt_add_left (hf hab) x.length, ?_⟩
    intro k
    change slice xα (x.length + f k) (x.length + f (k + 1)) ∈ P
    rw [slice_prepend_right x α]
    exact hP k

private lemma replicate_flatten_mem_P {C : Type} {P : Set (List C)}
    (hconcat : ∀ u ∈ P, ∀ v ∈ P, u ++ v ∈ P)
    (hconcat_not : ∀ u v : List C, u ≠ [] → v ≠ [] → u ∉ P → v ∉ P → u ++ v ∉ P)
    (z : List C) (hz : z ≠ []) (m : ℕ) (hm : 0 < m)
    (hmem : (List.replicate m z).flatten ∈ P) : z ∈ P := by
  by_contra hz_not
  have hrep_not : ∀ k : ℕ, 0 < k → (List.replicate k z).flatten ∉ P := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hz_not
      | succ k' =>
        rw [List.replicate_succ, List.flatten_cons]
        have hne : (List.replicate (k' + 1) z).flatten ≠ [] := by
          rw [List.replicate_succ, List.flatten_cons]
          exact List.append_ne_nil_of_left_ne_nil hz _
        exact hconcat_not z _ hz hne hz_not (ih (Nat.succ_pos k'))
  exact hrep_not m hm hmem

private lemma insert_not_P {C : Type} {P : Set (List C)}
    (hconcat_not : ∀ u v : List C, u ≠ [] → v ≠ [] → u ∉ P → v ∉ P → u ++ v ∉ P)
    (hshift : ∀ u v : List C, u ++ v ∈ P → v ++ u ∈ P)
    {L z R : List C} (hz : z ≠ []) (hzP : z ∉ P) (hLR : L ++ R ≠ []) (hLRP : L ++ R ∉ P) :
    L ++ z ++ R ∉ P := by
  intro hmem
  have h1 : R ++ (L ++ z) ∈ P := by
    have := hshift (L ++ z) R hmem
    exact this
  have h2 : (R ++ L) ++ z ∈ P := by simpa [List.append_assoc] using h1
  have hRLP : R ++ L ∉ P := fun h => hLRP (hshift R L h)
  have hRL_ne : R ++ L ≠ [] := by
    intro h
    apply hLR
    have hR : R = [] := (List.append_eq_nil_iff.mp h).1
    have hL : L = [] := (List.append_eq_nil_iff.mp h).2
    simp [hL, hR]
  exact hconcat_not (R ++ L) z hRL_ne hz hRLP hzP h2

private lemma slice_concatOmega_eq_interleave {C : Type} (x : ℕ → List C) (hx : ∀ n, x n ≠ [])
    {s t : ℕ} (a b : ℕ) (_ha : concatCut x (2 * a) ≤ s) (ha' : s < concatCut x (2 * a + 1))
    (hb : concatCut x (2 * b) ≤ t) (_hb' : t < concatCut x (2 * b + 1)) (hab : a < b) :
    let u := slice (concatOmega x hx) s (concatCut x (2 * a + 1))
    let v := slice (concatOmega x hx) (concatCut x (2 * b)) t
    let evens := u ++ (List.range (b - a - 1)).flatMap (fun j => x (2 * (a + 1 + j))) ++ v
    evens ≠ [] ∧
      (∀ {P : Set (List C)},
        (∀ u v : List C, u ≠ [] → v ≠ [] → u ∉ P → v ∉ P → u ++ v ∉ P) →
        (∀ u v : List C, u ++ v ∈ P → v ++ u ∈ P) →
        (∀ n, x n ∉ P) →
        slice (concatOmega x hx) s t ∈ P →
        evens ∈ P) := by
  intro u v evens
  have hu_ne : u ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [u, slice_length, List.length_nil] at this
    omega
  have hev_ne : evens ≠ [] := by
    dsimp only [evens]
    rw [List.append_assoc]
    exact List.append_ne_nil_of_left_ne_nil hu_ne _
  refine ⟨hev_ne, ?_⟩
  intro P hconcat_not hshift hx_not hmem
  -- Generalize suffix step-by-step induction on m = b - a - 1
  have hstep : ∀ (m : ℕ) (L R : List C),
      L ≠ [] →
      L ++ (List.range m).flatMap (fun j => x (2 * (a + 1 + j) - 1) ++ x (2 * (a + 1 + j))) ++
        x (2 * (a + 1 + m) - 1) ++ R ∈ P →
      L ++ (List.range m).flatMap (fun j => x (2 * (a + 1 + j))) ++ R ∈ P := by
    intro m
    induction m with
    | zero =>
      intro L R hL hm
      simp only [List.range_zero, List.flatMap_nil, List.append_nil] at hm ⊢
      by_contra hLR
      have hLR_ne : L ++ R ≠ [] := List.append_ne_nil_of_left_ne_nil hL R
      have := insert_not_P hconcat_not hshift (hx (2 * (a + 1) - 1)) (hx_not _) hLR_ne hLR
      exact this hm
    | succ m ih =>
      intro L R hL hm
      have hL' : L ++ (List.range m).flatMap (fun j => x (2 * (a + 1 + j))) ++
          x (2 * (a + 1 + m)) ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ (hx _)
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil] at hm
      -- First remove the last odd block x (2 * (a + 1 + (m + 1)) - 1)
      have hmid_mem :
          (L ++ (List.range m).flatMap (fun j => x (2 * (a + 1 + j) - 1) ++ x (2 * (a + 1 + j))) ++
            x (2 * (a + 1 + m) - 1) ++ x (2 * (a + 1 + m))) ++ R ∈ P := by
        by_contra hnot
        have hne : (L ++ (List.range m).flatMap (fun j => x (2 * (a + 1 + j) - 1) ++ x (2 * (a + 1 + j))) ++
            x (2 * (a + 1 + m) - 1) ++ x (2 * (a + 1 + m))) ++ R ≠ [] := by
          simp only [List.append_assoc]
          exact List.append_ne_nil_of_left_ne_nil hL _
        have hbad := insert_not_P hconcat_not hshift
          (hx (2 * (a + 1 + (m + 1)) - 1)) (hx_not _) hne hnot
        apply hbad
        simpa [List.append_assoc] using hm
      have hres := ih L (x (2 * (a + 1 + m)) ++ R) hL (by simpa [List.append_assoc] using hmid_mem)
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
      simpa [List.append_assoc] using hres
  have hdecomp : ∀ (m : ℕ),
      slice (concatOmega x hx) (concatCut x (2 * a + 1)) (concatCut x (2 * (a + 1 + m))) =
        (List.range m).flatMap (fun j => x (2 * (a + 1 + j) - 1) ++ x (2 * (a + 1 + j))) ++
          x (2 * (a + 1 + m) - 1) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, List.range_zero, List.flatMap_nil, List.nil_append]
      rw [show 2 * (a + 1) - 1 = 2 * a + 1 by omega, show 2 * (a + 1) = (2 * a + 1) + 1 by omega]
      exact slice_concatOmega_block x hx (2 * a + 1)
    | succ m ih =>
      have hle1 : concatCut x (2 * a + 1) ≤ concatCut x (2 * (a + 1 + m)) :=
        (concatCut_strictMono x hx).monotone (by omega)
      have hle2 : concatCut x (2 * (a + 1 + m)) ≤ concatCut x (2 * (a + 1 + m) + 1) :=
        (concatCut_strictMono x hx).monotone (by omega)
      have hle3 : concatCut x (2 * (a + 1 + m) + 1) ≤ concatCut x (2 * (a + 1 + (m + 1))) :=
        (concatCut_strictMono x hx).monotone (by omega)
      rw [← slice_append _ hle1 (hle2.trans hle3), ← slice_append _ hle2 hle3, ih]
      rw [show 2 * (a + 1 + (m + 1)) = (2 * (a + 1 + m) + 1) + 1 by omega]
      rw [slice_concatOmega_block x hx (2 * (a + 1 + m)),
          slice_concatOmega_block x hx (2 * (a + 1 + m) + 1)]
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
      rw [show 2 * (a + 1 + m) + 1 + 1 - 1 = 2 * (a + 1 + m) + 1 by omega]
      simp [List.append_assoc]
  have hle_s : s ≤ concatCut x (2 * a + 1) := ha'.le
  have hle_m : concatCut x (2 * a + 1) ≤ concatCut x (2 * b) :=
    (concatCut_strictMono x hx).monotone (by omega)
  have hsplit : slice (concatOmega x hx) s t =
      u ++ (List.range (b - a - 1)).flatMap (fun j => x (2 * (a + 1 + j) - 1) ++ x (2 * (a + 1 + j))) ++
        x (2 * (a + 1 + (b - a - 1)) - 1) ++ v := by
    rw [← slice_append _ hle_s (hle_m.trans hb), ← slice_append _ hle_m hb]
    have hd := hdecomp (b - a - 1)
    have hidx : a + 1 + (b - a - 1) = b := by omega
    rw [hidx] at hd
    rw [hd]
    rw [hidx]
    simp [u, v, List.append_assoc]
  rw [hsplit] at hmem
  exact hstep (b - a - 1) u v hu_ne hmem

private lemma concatCut_even_map {C : Type} (x : ℕ → List C) (hx : ∀ n, x n ≠ [])
    {s : ℕ} {a : ℕ} (ha : concatCut x (2 * a) ≤ s) (ha' : s < concatCut x (2 * a + 1)) :
    let ePos := concatCut (fun n => x (2 * n)) a + (s - concatCut x (2 * a))
    ePos < concatCut (fun n => x (2 * n)) (a + 1) ∧
    slice (concatOmega (fun n => x (2 * n)) (fun n => hx (2 * n)))
      ePos (concatCut (fun n => x (2 * n)) (a + 1)) =
      slice (concatOmega x hx) s (concatCut x (2 * a + 1)) := by
  intro ePos
  have hlt_len : s - concatCut x (2 * a) < (x (2 * a)).length := by
    have := concatCut_succ x (2 * a); omega
  have hlt_pos : ePos < concatCut (fun n => x (2 * n)) (a + 1) := by
    rw [concatCut_succ]; dsimp only [ePos]; omega
  refine ⟨hlt_pos, ?_⟩
  apply List.ext_getElem
  · simp only [slice_length, concatCut_succ, ePos]; omega
  · intro i h1 h2
    simp only [slice, List.getElem_map, List.getElem_range]
    have hi_lt : s - concatCut x (2 * a) + i < (x (2 * a)).length := by
      simp only [slice_length, concatCut_succ, ePos] at h1; omega
    have hL : concatOmega (fun n => x (2 * n)) (fun n => hx (2 * n)) (ePos + i) =
        (x (2 * a))[s - concatCut x (2 * a) + i]'hi_lt := by
      rw [show ePos + i = concatCut (fun n => x (2 * n)) a + (s - concatCut x (2 * a) + i) by dsimp only [ePos]; omega]
      exact concatOmega_apply (fun n => x (2 * n)) (fun n => hx (2 * n)) a _ hi_lt
    have hR : concatOmega x hx (s + i) = (x (2 * a))[s - concatCut x (2 * a) + i]'hi_lt := by
      rw [show s + i = concatCut x (2 * a) + (s - concatCut x (2 * a) + i) by omega]
      exact concatOmega_apply x hx (2 * a) _ hi_lt
    rw [hL, hR]

private lemma slice_concatOmega_even_prefix {C : Type} (x : ℕ → List C) (hx : ∀ n, x n ≠ [])
    {t : ℕ} {b : ℕ} (hb : concatCut x (2 * b) ≤ t) (hb' : t < concatCut x (2 * b + 1)) :
    let ePos := concatCut (fun n => x (2 * n)) b + (t - concatCut x (2 * b))
    slice (concatOmega (fun n => x (2 * n)) (fun n => hx (2 * n)))
      (concatCut (fun n => x (2 * n)) b) ePos =
      slice (concatOmega x hx) (concatCut x (2 * b)) t := by
  intro ePos
  apply List.ext_getElem
  · simp only [slice_length, ePos]; omega
  · intro i h1 h2
    simp only [slice, List.getElem_map, List.getElem_range]
    have hi_lt : i < (x (2 * b)).length := by
      simp only [slice_length, ePos] at h1
      have := concatCut_succ x (2 * b); omega
    rw [concatOmega_apply (fun n => x (2 * n)) (fun n => hx (2 * n)) b i hi_lt]
    rw [concatOmega_apply x hx (2 * b) i hi_lt]

private lemma slice_concatOmega_even_mid {C : Type} (x : ℕ → List C) (hx : ∀ n, x n ≠ [])
    (a m : ℕ) :
    slice (concatOmega (fun n => x (2 * n)) (fun n => hx (2 * n)))
      (concatCut (fun n => x (2 * n)) (a + 1)) (concatCut (fun n => x (2 * n)) (a + 1 + m)) =
      (List.range m).flatMap (fun j => x (2 * (a + 1 + j))) := by
  induction m with
  | zero => simp [slice]
  | succ m ih =>
    have hle1 : concatCut (fun n => x (2 * n)) (a + 1) ≤ concatCut (fun n => x (2 * n)) (a + 1 + m) :=
      (concatCut_strictMono _ (fun n => hx (2 * n))).monotone (by omega)
    have hle2 : concatCut (fun n => x (2 * n)) (a + 1 + m) ≤ concatCut (fun n => x (2 * n)) (a + 1 + (m + 1)) :=
      (concatCut_strictMono _ (fun n => hx (2 * n))).monotone (by omega)
    rw [← slice_append _ hle1 hle2, ih]
    rw [show a + 1 + (m + 1) = (a + 1 + m) + 1 by omega]
    rw [slice_concatOmega_block (fun n => x (2 * n)) (fun n => hx (2 * n)) (a + 1 + m)]
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private lemma concatOmega_tail {C : Type} (x : ℕ → List C) (hx : ∀ n, x n ≠ []) (n : ℕ) :
    (fun k => concatOmega x hx (concatCut x 0 + (x 0).length + k)) =
      concatOmega (fun i => x (i + 1)) (fun i => hx (i + 1)) := by
  funext k
  have hcut_shift : ∀ m : ℕ,
      concatCut x (m + 1) = (x 0).length + concatCut (fun i => x (i + 1)) m := by
    intro m
    induction m with
    | zero => simp [concatCut_zero, concatCut_succ]
    | succ m ih => rw [concatCut_succ, ih, concatCut_succ]; omega
  -- Find unique index m for k in shifted concatOmega
  have hex : ∃ m, k < concatCut (fun i => x (i + 1)) (m + 1) := by
    refine ⟨k, ?_⟩
    have := concatCut_ge (fun i => x (i + 1)) (fun i => hx (i + 1)) (k + 1)
    omega
  let m := Nat.find hex
  have hm_lt : k < concatCut (fun i => x (i + 1)) (m + 1) := Nat.find_spec hex
  have hm_ge : concatCut (fun i => x (i + 1)) m ≤ k := by
    cases hm : m with
    | zero => simp [concatCut_zero]
    | succ m' =>
      have := Nat.find_min hex (by omega : m' < m)
      omega
  set t := k - concatCut (fun i => x (i + 1)) m
  have ht_lt : t < (x (m + 1)).length := by
    have := concatCut_succ (fun i => x (i + 1)) m; omega
  have hR := concatOmega_apply (fun i => x (i + 1)) (fun i => hx (i + 1)) m t ht_lt
  have hL := concatOmega_apply x hx (m + 1) t ht_lt
  rw [show concatCut (fun i => x (i + 1)) m + t = k by omega] at hR
  rw [show concatCut x (m + 1) + t = concatCut x 0 + (x 0).length + k by
    rw [concatCut_zero, hcut_shift m]; omega] at hL
  rw [hL, hR]

private lemma concatOmega_hard {C : Type} {P : Set (List C)}
    (hconcat : ∀ u ∈ P, ∀ v ∈ P, u ++ v ∈ P)
    (hconcat_not : ∀ u v : List C, u ≠ [] → v ≠ [] → u ∉ P → v ∉ P → u ++ v ∉ P)
    (hshift : ∀ u v : List C, u ++ v ∈ P → v ++ u ∈ P)
    (x : ℕ → List C) (hx : ∀ n, x n ≠ [])
    (hx_not : ∀ n, x n ∉ P)
    (heven_not : concatOmega (fun n => x (2 * n)) (fun n => hx (2 * n)) ∉ wordOmega P)
    (hodd_not : concatOmega (fun n => x (2 * n + 1)) (fun n => hx (2 * n + 1)) ∉ wordOmega P) :
    concatOmega x hx ∉ wordOmega P := by
  rintro ⟨f, hf, hP⟩
  -- For each pos k, find unique block index blk k with concatCut x (blk k) ≤ k < concatCut x (blk k + 1)
  have hblk_ex : ∀ k : ℕ, ∃ n, k < concatCut x (n + 1) := fun k =>
    ⟨k, by have := concatCut_ge x hx (k + 1); omega⟩
  let blk : ℕ → ℕ := fun k => Nat.find (hblk_ex k)
  have hblk_lt : ∀ k, k < concatCut x (blk k + 1) := fun k => Nat.find_spec (hblk_ex k)
  have hblk_ge : ∀ k, concatCut x (blk k) ≤ k := fun k => by
    cases hb : blk k with
    | zero => simp [concatCut_zero]
    | succ m =>
      have := Nat.find_min (hblk_ex k) (by omega : m < blk k)
      omega
  have hblk_mono : Monotone blk := fun a b hab => by
    by_contra hlt
    push Not at hlt
    have h1 := hblk_lt b
    have h2 := hblk_ge a
    have h3 : concatCut x (blk b + 1) ≤ concatCut x (blk a) :=
      (concatCut_strictMono x hx).monotone (by omega)
    omega
  have hblk_unbdd : ∀ M : ℕ, ∃ i : ℕ, M ≤ blk (f i) := by
    intro M
    refine ⟨concatCut x M, ?_⟩
    have hfi : concatCut x M ≤ f (concatCut x M) := by
      have : ∀ k, k ≤ f k := fun k => by
        induction k with
        | zero => omega
        | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hf (Nat.lt_succ_self k)))
      exact this _
    by_contra hlt
    push Not at hlt
    have h1 := hblk_lt (f (concatCut x M))
    have h2 : concatCut x (blk (f (concatCut x M)) + 1) ≤ concatCut x M :=
      (concatCut_strictMono x hx).monotone (by omega)
    omega
  -- Helper: given a strictly increasing sequence of indices i_k with blk (f i_k) = 2 * a_k strictly increasing,
  -- derive concatOmega (fun n => x (2*n)) ∈ wordOmega P
  have hpar_contra : ∀ (y : ℕ → List C) (hy : ∀ n, y n ≠ [])
      (hy_not : ∀ n, y n ∉ P)
      (g : ℕ → ℕ) (hg : StrictMono g)
      (hgP : ∀ k, slice (concatOmega y hy) (g k) (g (k + 1)) ∈ P)
      (a : ℕ → ℕ) (ha : StrictMono a)
      (ha_lo : ∀ k, concatCut y (2 * a k) ≤ g k)
      (ha_hi : ∀ k, g k < concatCut y (2 * a k + 1)),
      concatOmega (fun n => y (2 * n)) (fun n => hy (2 * n)) ∈ wordOmega P := by
    intro y hy hy_not g hg hgP a ha ha_lo ha_hi
    let pos : ℕ → ℕ := fun k => concatCut (fun n => y (2 * n)) (a k) + (g k - concatCut y (2 * a k))
    refine ⟨pos, ?_, ?_⟩
    · intro i j hij
      have haij : a i < a j := ha hij
      have h1 := (concatCut_even_map y hy (ha_lo i) (ha_hi i)).1
      have h2 : concatCut (fun n => y (2 * n)) (a i + 1) ≤ concatCut (fun n => y (2 * n)) (a j) :=
        (concatCut_strictMono _ (fun n => hy (2 * n))).monotone (by omega)
      dsimp only [pos]; omega
    · intro k
      have hak : a k < a (k + 1) := ha (Nat.lt_succ_self k)
      have hmap1 := (concatCut_even_map y hy (ha_lo k) (ha_hi k)).2
      have hmap2 := slice_concatOmega_even_mid y hy (a k) (a (k + 1) - a k - 1)
      rw [show a k + 1 + (a (k + 1) - a k - 1) = a (k + 1) by omega] at hmap2
      have hmap3 := slice_concatOmega_even_prefix y hy (ha_lo (k + 1)) (ha_hi (k + 1))
      have hle1 : pos k ≤ concatCut (fun n => y (2 * n)) (a k + 1) :=
        (concatCut_even_map y hy (ha_lo k) (ha_hi k)).1.le
      have hle2 : concatCut (fun n => y (2 * n)) (a k + 1) ≤ concatCut (fun n => y (2 * n)) (a (k + 1)) :=
        (concatCut_strictMono _ (fun n => hy (2 * n))).monotone (by omega)
      have hle3 : concatCut (fun n => y (2 * n)) (a (k + 1)) ≤ pos (k + 1) := by
        dsimp only [pos]; omega
      rw [← slice_append _ hle1 (hle2.trans hle3), ← slice_append _ hle2 hle3,
          hmap1, hmap2, hmap3]
      have hres := (slice_concatOmega_eq_interleave y hy (a k) (a (k + 1))
        (ha_lo k) (ha_hi k) (ha_lo (k + 1)) (ha_hi (k + 1)) hak).2
        (P := P) hconcat_not hshift hy_not (hgP k)
      simpa [List.append_assoc] using hres
  -- Either infinitely many i have Even (blk (f i)) or infinitely many have Odd (blk (f i))
  have hinf_par : (∀ M, ∃ i, M ≤ blk (f i) ∧ Even (blk (f i))) ∨
                  (∀ M, ∃ i, M ≤ blk (f i) ∧ Odd (blk (f i))) := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨⟨M1, hM1⟩, ⟨M2, hM2⟩⟩
    obtain ⟨i, hi⟩ := hblk_unbdd (max M1 M2)
    have h1 := hM1 i ((le_max_left _ _).trans hi)
    have h2 := hM2 i ((le_max_right _ _).trans hi)
    rcases Nat.even_or_odd (blk (f i)) with he | ho
    · exact h1 he
    · exact h2 ho
  rcases hinf_par with hev | hodd
  · -- Build strictly increasing subsequence of indices with strictly increasing even blk
    let pick : ℕ → ℕ := Nat.rec
      (Classical.choose (hev 0))
      (fun _ prev => Classical.choose (hev (blk (f prev) + 1)))
    have hpick_even : ∀ k, Even (blk (f (pick k))) := fun k => by
      cases k with
      | zero => exact (Classical.choose_spec (hev 0)).2
      | succ k => exact (Classical.choose_spec (hev (blk (f (pick k)) + 1))).2
    have hpick_blk_lt : ∀ k, blk (f (pick k)) < blk (f (pick (k + 1))) := fun k =>
      Nat.lt_of_succ_le (Classical.choose_spec (hev (blk (f (pick k)) + 1))).1
    have hpick_lt : ∀ k, pick k < pick (k + 1) := fun k => by
      by_contra hge; push Not at hge
      have h1 : blk (f (pick (k + 1))) ≤ blk (f (pick k)) := hblk_mono (hf.monotone hge)
      have h2 := hpick_blk_lt k; omega
    have hpick_mono : StrictMono pick := strictMono_nat_of_lt_succ hpick_lt
    let a : ℕ → ℕ := fun k => blk (f (pick k)) / 2
    have ha_eq : ∀ k, 2 * a k = blk (f (pick k)) := fun k => by
      rcases hpick_even k with ⟨t, ht⟩; dsimp only [a]; omega
    have ha_mono : StrictMono a := strictMono_nat_of_lt_succ fun k => by
      have h1 := hpick_blk_lt k; have h2 := ha_eq k; have h3 := ha_eq (k + 1); omega
    exact heven_not (hpar_contra x hx hx_not (fun k => f (pick k)) (hf.comp hpick_mono)
      (fun k => slice_concat_P hconcat _ f hf hP (hpick_mono (Nat.lt_succ_self k)))
      a ha_mono
      (fun k => by rw [ha_eq k]; exact hblk_ge _)
      (fun k => by rw [ha_eq k]; exact hblk_lt _))
  · -- Shift off x 0 to turn Odd into Even
    let x' : ℕ → List C := fun i => x (i + 1)
    have hx' : ∀ i, x' i ≠ [] := fun i => hx (i + 1)
    have hx'_not : ∀ i, x' i ∉ P := fun i => hx_not (i + 1)
    have hcut_shift : ∀ m : ℕ, concatCut x (m + 1) = (x 0).length + concatCut x' m := by
      intro m
      induction m with
      | zero => simp [concatCut_zero, concatCut_succ]
      | succ m ih => rw [concatCut_succ, ih, concatCut_succ]; dsimp only [x']; omega
    let pick : ℕ → ℕ := Nat.rec
      (Classical.choose (hodd 1))
      (fun _ prev => Classical.choose (hodd (blk (f prev) + 1)))
    have hpick_ge1 : ∀ k, 1 ≤ blk (f (pick k)) := fun k => by
      cases k with
      | zero => exact (Classical.choose_spec (hodd 1)).1
      | succ k =>
        have h1 : blk (f (pick k)) + 1 ≤ blk (f (pick (k + 1))) := (Classical.choose_spec (hodd (blk (f (pick k)) + 1))).1
        omega
    have hpick_odd : ∀ k, Odd (blk (f (pick k))) := fun k => by
      cases k with
      | zero => exact (Classical.choose_spec (hodd 1)).2
      | succ k => exact (Classical.choose_spec (hodd (blk (f (pick k)) + 1))).2
    have hpick_blk_lt : ∀ k, blk (f (pick k)) < blk (f (pick (k + 1))) := fun k =>
      Nat.lt_of_succ_le (Classical.choose_spec (hodd (blk (f (pick k)) + 1))).1
    have hpick_lt : ∀ k, pick k < pick (k + 1) := fun k => by
      by_contra hge; push Not at hge
      have h1 : blk (f (pick (k + 1))) ≤ blk (f (pick k)) := hblk_mono (hf.monotone hge)
      have h2 := hpick_blk_lt k; omega
    have hpick_mono : StrictMono pick := strictMono_nat_of_lt_succ hpick_lt
    let a : ℕ → ℕ := fun k => (blk (f (pick k)) - 1) / 2
    have ha_eq : ∀ k, 2 * a k + 1 = blk (f (pick k)) := fun k => by
      rcases hpick_odd k with ⟨t, ht⟩; dsimp only [a]; omega
    have ha_mono : StrictMono a := strictMono_nat_of_lt_succ fun k => by
      have h1 := hpick_blk_lt k; have h2 := ha_eq k; have h3 := ha_eq (k + 1); omega
    let g : ℕ → ℕ := fun k => f (pick k) - (x 0).length
    have hge_x0 : ∀ k, (x 0).length ≤ f (pick k) := fun k => by
      have h1 := hblk_ge (f (pick k))
      have h2 : (x 0).length ≤ concatCut x (blk (f (pick k))) := by
        have := (concatCut_strictMono x hx).monotone (hpick_ge1 k)
        simpa [concatCut_zero, concatCut_succ] using this
      omega
    have hg_mono : StrictMono g := strictMono_nat_of_lt_succ fun k => by
      have h1 := hf (hpick_lt k); have h2 := hge_x0 k; dsimp only [g]; omega
    have htail_eq : concatOmega x' hx' = fun n => concatOmega x hx ((x 0).length + n) := by
      have := concatOmega_tail x hx 0
      simpa [concatCut_zero] using this.symm
    have hgP : ∀ k, slice (concatOmega x' hx') (g k) (g (k + 1)) ∈ P := by
      intro k
      rw [htail_eq, slice_shift]
      rw [show (x 0).length + g k = f (pick k) by dsimp only [g]; have := hge_x0 k; omega,
          show (x 0).length + g (k + 1) = f (pick (k + 1)) by dsimp only [g]; have := hge_x0 (k + 1); omega]
      exact slice_concat_P hconcat _ f hf hP (hpick_mono (Nat.lt_succ_self k))
    have hcontra := hpar_contra x' hx' hx'_not g hg_mono hgP a ha_mono
      (fun k => by
        have h1 := hblk_ge (f (pick k))
        rw [← ha_eq k, hcut_shift (2 * a k)] at h1
        dsimp only [g]; omega)
      (fun k => by
        have h1 := hblk_lt (f (pick k))
        rw [← ha_eq k] at h1
        have hcs : concatCut x (2 * a k + 1 + 1) = (x 0).length + concatCut x' (2 * a k + 1) :=
          hcut_shift (2 * a k + 1)
        have hge : (x 0).length ≤ f (pick k) := hge_x0 k
        dsimp only [g]; omega)
    exact hodd_not (by simpa [x'] using hcontra)

private theorem part2_prop7 :
    ∀ (C : Type) (P : Set (List C)),
      (∀ w ∈ P, w ≠ []) →
      (∀ u ∈ P, ∀ v ∈ P, u ++ v ∈ P) →
      (∀ (u v : List C), u ≠ [] → v ≠ [] → u ∉ P → v ∉ P → u ++ v ∉ P) →
      (∀ (u v : List C), u ++ v ∈ P → v ++ u ∈ P) →
      prefixIndep (wordOmega P) ∧
      (∀ (w : List C) (hw : w ≠ []), repeatWord w hw ∈ wordOmega P ↔ w ∈ P) ∧
      fairlyMixing (wordOmega P) := by
  intro C P hne hconcat hconcat_not hshift
  have hpi : prefixIndep (wordOmega P) := wordOmega_prefixIndep hconcat
  have hper : ∀ (w : List C) (hw : w ≠ []), repeatWord w hw ∈ wordOmega P ↔ w ∈ P := by
    intro w hw
    have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
    constructor
    · rintro ⟨f, hf, hP⟩
      let g : Fin (w.length + 1) → Fin w.length := fun k => ⟨f k.val % w.length, Nat.mod_lt _ hlen⟩
      have hnot_inj : ¬ Function.Injective g := fun hinj => by
        have := Fintype.card_le_of_injective g hinj; simp at this
      rw [Function.not_injective_iff] at hnot_inj
      rcases hnot_inj with ⟨a, b, hab, hne_ab⟩
      have hex_ij : ∃ i j : ℕ, i < j ∧ f i % w.length = f j % w.length := by
        rcases lt_or_gt_of_ne (fun h => hne_ab (Fin.ext h)) with hlt | hgt
        · exact ⟨a.val, b.val, hlt, congrArg Fin.val hab⟩
        · exact ⟨b.val, a.val, hgt, (congrArg Fin.val hab).symm⟩
      rcases hex_ij with ⟨i, j, hij, hmod⟩
      have hlt : f i < f j := hf hij
      have hdiv_pos : 0 < f j / w.length - f i / w.length := by
        have hi := Nat.div_add_mod (f i) w.length
        have hj := Nat.div_add_mod (f j) w.length
        rw [hmod] at hi
        by_contra hle; push Not at hle
        have hle' : f j / w.length ≤ f i / w.length := by omega
        have := Nat.mul_le_mul_left w.length hle'
        omega
      have hfj_eq : f j = f i + (f j / w.length - f i / w.length) * w.length := by
        have hi := Nat.div_add_mod (f i) w.length
        have hj := Nat.div_add_mod (f j) w.length
        rw [hmod] at hi
        zify [show f i / w.length ≤ f j / w.length by omega]
        have hi' : (w.length : ℤ) * (f i / w.length) + (f j % w.length) = f i := by exact_mod_cast hi
        have hj' : (w.length : ℤ) * (f j / w.length) + (f j % w.length) = f j := by exact_mod_cast hj
        linarith
      have hslice_mem : slice (repeatWord w hw) (f i) (f j) ∈ P :=
        slice_concat_P hconcat _ f hf hP hij
      rw [hfj_eq, slice_repeatWord_mul w hw (f i)] at hslice_mem
      let rot := w.drop (f i % w.length) ++ w.take (f i % w.length)
      have hrot_ne : rot ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [rot, List.length_append, List.length_drop, List.length_take, List.length_nil] at this
        have := Nat.mod_lt (f i) hlen
        omega
      have hrot_P : rot ∈ P :=
        replicate_flatten_mem_P hconcat hconcat_not rot hrot_ne _ hdiv_pos hslice_mem
      have hw_P : w.take (f i % w.length) ++ w.drop (f i % w.length) ∈ P := hshift _ _ hrot_P
      rwa [List.take_append_drop] at hw_P
    · intro hwP
      refine ⟨fun k => k * w.length, fun a b hab => Nat.mul_lt_mul_of_pos_right hab hlen, ?_⟩
      intro k
      dsimp only
      rw [show (k + 1) * w.length = k * w.length + w.length by ring,
          slice_repeatWord_len w hw (k * w.length)]
      simpa using hwP
  refine ⟨hpi, hper, ?_, ?_, ?_⟩
  · -- Condition A
    intro x α β hα hβ
    exact ⟨mt (hpi x α).mpr hα, (hpi x β).mp hβ⟩
  · -- Condition B
    intro S hS x hx α _ hα
    rcases hS with rfl | rfl
    · exact (hpi x α).mpr hα
    · exact (not_congr (hpi x α)).mpr hα
  · -- Condition C
    intro S hS x hx h0 h1 hall
    rcases hS with rfl | rfl
    · refine ⟨concatCut x, concatCut_strictMono x hx, fun k => ?_⟩
      rw [slice_concatOmega_block x hx k]
      exact (hper (x k) (hx k)).mp (hall k)
    · exact concatOmega_hard hconcat hconcat_not hshift x hx
        (fun k => mt (hper (x k) (hx k)).mpr (hall k)) h0 h1

/-! ### Part 3: Unconditional Gimbert-Zielonka bi-positionality theorem -/

private lemma fairlyMixing_compl {C : Type} {W : Set (ℕ → C)}
    (hpi : prefixIndep W) (hfm : fairlyMixing W) :
    prefixIndep Wᶜ ∧ fairlyMixing Wᶜ := by
  refine ⟨fun x α => not_congr (hpi x α), ?_, ?_, ?_⟩
  · intro x α β hα hβ
    exact ⟨fun h => hα ((not_congr (hpi x α)).mpr h), (not_congr (hpi x β)).mp hβ⟩
  · intro S hS x hx α hrep hα
    refine hfm.2.1 S ?_ x hx α hrep hα
    rcases hS with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (compl_compl W)
  · intro S hS x hx h0 h1 hall
    refine hfm.2.2 S ?_ x hx h0 h1 hall
    rcases hS with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (compl_compl W)

private abbrev flipArena {C : Type} (A : Arena C) : Arena C :=
  { V := A.V
    fintypeV := A.fintypeV
    decEqV := A.decEqV
    isAlice := fun u => !A.isAlice u
    edges := A.edges
    hasOut := A.hasOut }

private abbrev subArena {C : Type} (A : Arena C) (E' : Finset (A.V × C × A.V))
    (hsub : ∀ u : A.V, ∃ e ∈ E', e.1 = u) : Arena C :=
  { V := A.V
    fintypeV := A.fintypeV
    decEqV := A.decEqV
    isAlice := A.isAlice
    edges := E'
    hasOut := hsub }

private noncomputable def buildPlay {C : Type} (A : Arena C) (s : A.V)
    (σ : List (A.V × C × A.V) → A.V × C × A.V)
    (τ : List (A.V × C × A.V) → A.V × C × A.V) : ℕ → A.V × C × A.V :=
  let hist : ℕ → List (A.V × C × A.V) := Nat.rec [] fun n h =>
    let u : A.V := match h.getLast? with | none => s | some e => e.2.2
    h ++ [if A.isAlice u = true then σ h else τ h]
  fun n =>
    let h := hist n
    let u : A.V := match h.getLast? with | none => s | some e => e.2.2
    if A.isAlice u = true then σ h else τ h

private lemma buildPlay_spec {C : Type} (A : Arena C) (s : A.V)
    (σ : List (A.V × C × A.V) → A.V × C × A.V)
    (τ : List (A.V × C × A.V) → A.V × C × A.V)
    (hσ : ∀ (h : List (A.V × C × A.V)) (u : A.V),
      (h = [] → u = s) → (∀ e, h.getLast? = some e → u = e.2.2) →
      A.isAlice u = true → σ h ∈ A.edges ∧ (σ h).1 = u)
    (hτ : ∀ (h : List (A.V × C × A.V)) (u : A.V),
      (h = [] → u = s) → (∀ e, h.getLast? = some e → u = e.2.2) →
      A.isAlice u = false → τ h ∈ A.edges ∧ (τ h).1 = u) :
    let p := buildPlay A s σ τ
    isPlay A s p ∧ followsGen A true σ p ∧ followsGen A false τ p := by
  let hist : ℕ → List (A.V × C × A.V) := Nat.rec [] fun n h =>
    let u : A.V := match h.getLast? with | none => s | some e => e.2.2
    h ++ [if A.isAlice u = true then σ h else τ h]
  let p : ℕ → A.V × C × A.V := fun n =>
    let h := hist n
    let u : A.V := match h.getLast? with | none => s | some e => e.2.2
    if A.isAlice u = true then σ h else τ h
  have hhist_eq : ∀ n, hist n = (List.range n).map p := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, ← ih]
  have hlast : ∀ n, (hist n).getLast? = match n with | 0 => none | m + 1 => some (p m) := by
    intro n
    cases n with
    | zero => rfl
    | succ m =>
      change (hist m ++ [p m]).getLast? = some (p m)
      simp
  have hnode : ∀ n, (match (hist n).getLast? with | none => s | some e => e.2.2) =
      match n with | 0 => s | m + 1 => (p m).2.2 := by
    intro n; rw [hlast n]; cases n <;> rfl
  have hstep : ∀ n, p n ∈ A.edges ∧ (p n).1 = (match n with | 0 => s | m + 1 => (p m).2.2) := by
    intro n
    let u := match (hist n).getLast? with | none => s | some e => e.2.2
    have hu_eq : u = match n with | 0 => s | m + 1 => (p m).2.2 := hnode n
    have h0 : hist n = [] → u = s := fun he => by dsimp only [u]; rw [he]; rfl
    have he : ∀ e, (hist n).getLast? = some e → u = e.2.2 := fun e hge => by
      dsimp only [u]; rw [hge]
    cases hA : A.isAlice u with
    | true =>
      have := hσ (hist n) u h0 he hA
      change (if A.isAlice u = true then σ (hist n) else τ (hist n)) ∈ A.edges ∧
        (if A.isAlice u = true then σ (hist n) else τ (hist n)).1 = _
      rw [if_pos hA, ← hu_eq]; exact this
    | false =>
      have := hτ (hist n) u h0 he hA
      change (if A.isAlice u = true then σ (hist n) else τ (hist n)) ∈ A.edges ∧
        (if A.isAlice u = true then σ (hist n) else τ (hist n)).1 = _
      rw [if_neg (by simp [hA]), ← hu_eq]; exact this
  refine ⟨⟨fun n => (hstep n).1, (hstep 0).2, fun n => (hstep (n + 1)).2⟩, ?_, ?_⟩
  · intro n hA
    have hu : (match (hist n).getLast? with | none => s | some e => e.2.2) = (p n).1 := by
      rw [hnode n, (hstep n).2]
    change (if A.isAlice (match (hist n).getLast? with | none => s | some e => e.2.2) = true
      then σ (hist n) else τ (hist n)) = σ ((List.range n).map p)
    rw [hu, hhist_eq n]
    have hA' : A.isAlice (p n).1 = true := hA
    simp [hA']
  · intro n hA
    have hu : (match (hist n).getLast? with | none => s | some e => e.2.2) = (p n).1 := by
      rw [hnode n, (hstep n).2]
    change (if A.isAlice (match (hist n).getLast? with | none => s | some e => e.2.2) = true
      then σ (hist n) else τ (hist n)) = τ ((List.range n).map p)
    rw [hu, hhist_eq n]
    have hA' : A.isAlice (p n).1 = false := hA
    simp [hA']

private lemma play_shift {C : Type} (A : Arena C) (s : A.V) (p : ℕ → A.V × C × A.V)
    (hp : isPlay A s p) (N : ℕ) :
    isPlay A (p N).1 (fun n => p (N + n)) := by
  refine ⟨fun n => hp.1 (N + n), by simp, fun n => ?_⟩
  dsimp only
  rw [show N + (n + 1) = (N + n) + 1 by omega]
  exact hp.2.2 (N + n)

private lemma mem_W_of_tail {C : Type} {W : Set (ℕ → C)} (hpi : prefixIndep W)
    (α : ℕ → C) (N : ℕ) :
    (fun n => α (N + n)) ∈ W ↔ α ∈ W := by
  have hEq : α = fun n => if h : n < (slice α 0 N).length
      then (slice α 0 N)[n] else α (N + (n - (slice α 0 N).length)) := by
    funext n
    by_cases hn : n < N
    · rw [dif_pos (by simp [slice_length, hn])]
      simp [slice]
    · rw [dif_neg (by simp [slice_length]; omega)]
      simp only [slice_length, Nat.sub_zero]
      congr 1; omega
  conv_rhs => rw [hEq]
  exact (hpi (slice α 0 N) (fun n => α (N + n))).symm

private lemma no_both_win {C : Type} (A : Arena C) (W : Set (ℕ → C)) (s : A.V)
    (σ : List (A.V × C × A.V) → A.V × C × A.V)
    (τ : List (A.V × C × A.V) → A.V × C × A.V)
    (hσ : ∀ (h : List (A.V × C × A.V)) (u : A.V),
      (h = [] → u = s) → (∀ e, h.getLast? = some e → u = e.2.2) →
      A.isAlice u = true → σ h ∈ A.edges ∧ (σ h).1 = u)
    (hτ : ∀ (h : List (A.V × C × A.V)) (u : A.V),
      (h = [] → u = s) → (∀ e, h.getLast? = some e → u = e.2.2) →
      A.isAlice u = false → τ h ∈ A.edges ∧ (τ h).1 = u)
    (hwA : ∀ p, isPlay A s p → followsGen A true σ p → (fun n => (p n).2.1) ∈ W)
    (hwB : ∀ p, isPlay A s p → followsGen A false τ p → (fun n => (p n).2.1) ∉ W) :
    False := by
  obtain ⟨hp, hfs, hft⟩ := buildPlay_spec A s σ τ hσ hτ
  exact hwB _ hp hft (hwA _ hp hfs)

private lemma gz_peel {C : Type} (W : Set (ℕ → C)) (hpi : prefixIndep W)
    (A : Arena C) (σ₁ : A.V → A.V × C × A.V) (X : Finset A.V)
    (hX_ne : X.Nonempty)
    (hσ₁_valid : ∀ u ∈ X, A.isAlice u = true → σ₁ u ∈ A.edges ∧ (σ₁ u).1 = u)
    (hσ₁_closed_A : ∀ u ∈ X, A.isAlice u = true → (σ₁ u).2.2 ∈ X)
    (hσ₁_closed_B : ∀ u ∈ X, A.isAlice u = false → ∀ e ∈ A.edges, e.1 = u → e.2.2 ∈ X)
    (hσ₁_win : ∀ s ∈ X, ∀ p, isPlay A s p → followsPos A true σ₁ p → (fun n => (p n).2.1) ∈ W)
    (hIH : ∀ (A' : Arena C), A'.edges.card < A.edges.card →
      ∃ σ' : A'.V → A'.V × C × A'.V,
        (∀ u, A'.isAlice u = true → σ' u ∈ A'.edges ∧ (σ' u).1 = u) ∧
        ∀ s : A'.V,
          (∀ p, isPlay A' s p → followsPos A' true σ' p → (fun n => (p n).2.1) ∈ W) ∨
          (∃ τ : List (A'.V × C × A'.V) → A'.V × C × A'.V,
            (∀ h u, (h = [] → u = s) → (∀ e, h.getLast? = some e → u = e.2.2) →
              A'.isAlice u = false → τ h ∈ A'.edges ∧ (τ h).1 = u) ∧
            ∀ p, isPlay A' s p → followsGen A' false τ p → (fun n => (p n).2.1) ∉ W)) :
    ∃ σ : A.V → A.V × C × A.V,
      (∀ u, A.isAlice u = true → σ u ∈ A.edges ∧ (σ u).1 = u) ∧
      ∀ s : A.V,
        (∀ p, isPlay A s p → followsPos A true σ p → (fun n => (p n).2.1) ∈ W) ∨
        (∃ τ : List (A.V × C × A.V) → A.V × C × A.V,
          (∀ h u, (h = [] → u = s) → (∀ e, h.getLast? = some e → u = e.2.2) →
            A.isAlice u = false → τ h ∈ A.edges ∧ (τ h).1 = u) ∧
          ∀ p, isPlay A s p → followsGen A false τ p → (fun n => (p n).2.1) ∉ W) := by
  letI := A.fintypeV
  let attrStep : Finset A.V → Finset A.V := fun S =>
    S ∪ Finset.univ.filter fun u =>
      (A.isAlice u = true ∧ ∃ e ∈ A.edges, e.1 = u ∧ e.2.2 ∈ S) ∨
      (A.isAlice u = false ∧ ∀ e ∈ A.edges, e.1 = u → e.2.2 ∈ S)
  let attr : ℕ → Finset A.V := Nat.rec X (fun _ S => attrStep S)
  have hattr_mono : ∀ k, attr k ⊆ attr (k + 1) := fun k => Finset.subset_union_left
  have hattr_monotone : Monotone attr := monotone_nat_of_le_succ hattr_mono
  have hcard_stab : ∃ k ≤ Fintype.card A.V, attr k = attr (k + 1) := by
    by_contra hall
    push Not at hall
    have hgt : ∀ k ≤ Fintype.card A.V + 1, k ≤ (attr k).card := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        have hlt : (attr k).card < (attr (k + 1)).card :=
          Finset.card_lt_card (lt_of_le_of_ne (hattr_mono k) (hall k (by omega)))
        have := ih (by omega); omega
    have h1 := hgt (Fintype.card A.V + 1) le_rfl
    have h2 : (attr (Fintype.card A.V + 1)).card ≤ Fintype.card A.V := Finset.card_le_univ _
    omega
  rcases hcard_stab with ⟨k0, _, hk0⟩
  let R : Finset A.V := attr k0
  have hX_sub_R : X ⊆ R := hattr_monotone (Nat.zero_le k0)
  have hR_fix : attrStep R = R := hk0.symm
  let σR : A.V → A.V × C × A.V := fun u =>
    if hu : u ∈ X then σ₁ u
    else @dite _ (∃ e ∈ A.edges, e.1 = u ∧ ∃ k < k0, u ∉ attr k ∧ u ∈ attr (k + 1) ∧ e.2.2 ∈ attr k)
      (Classical.propDecidable _)
      (fun h => Classical.choose h)
      (fun _ => Classical.choose (A.hasOut u))
  have hR_rk : ∀ u ∈ R, u ∉ X → ∃ k < k0, u ∉ attr k ∧ u ∈ attr (k + 1) := by
    intro u hu hnu
    have hex : ∃ m, u ∈ attr m := ⟨k0, hu⟩
    let m := @Nat.find _ (Classical.decPred _) hex
    have hm_mem : u ∈ attr m := @Nat.find_spec _ (Classical.decPred _) hex
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h => hnu (by rwa [h] at hm_mem)
    have hm_le : m ≤ k0 := @Nat.find_min' _ (Classical.decPred _) hex k0 hu
    exact ⟨m - 1, by omega, @Nat.find_min _ (Classical.decPred _) hex (m - 1) (by omega), by rwa [show m - 1 + 1 = m by omega]⟩
  have hσR_valid : ∀ u ∈ R, A.isAlice u = true → σR u ∈ A.edges ∧ (σR u).1 = u := by
    intro u hu hA
    by_cases hX : u ∈ X
    · dsimp only [σR]; rw [dif_pos hX]; exact hσ₁_valid u hX hA
    · dsimp only [σR]; rw [dif_neg hX]
      rcases Classical.em (∃ e ∈ A.edges, e.1 = u ∧ ∃ k < k0, u ∉ attr k ∧ u ∈ attr (k + 1) ∧ e.2.2 ∈ attr k) with h | h
      · rw [dif_pos h]; exact ⟨(Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
      · rw [dif_neg h]; exact Classical.choose_spec (A.hasOut u)
  have hσR_dec : ∀ u ∈ R, u ∉ X → ∀ e ∈ A.edges, e.1 = u →
      (A.isAlice u = true → e = σR u) →
      ∃ k < k0, u ∉ attr k ∧ u ∈ attr (k + 1) ∧ e.2.2 ∈ attr k := by
    intro u hu hnu e he he1 hf
    obtain ⟨k, hk_lt, hnot, hmem⟩ := hR_rk u hu hnu
    have hmem' : (A.isAlice u = true ∧ ∃ e' ∈ A.edges, e'.1 = u ∧ e'.2.2 ∈ attr k) ∨
        (A.isAlice u = false ∧ ∀ e' ∈ A.edges, e'.1 = u → e'.2.2 ∈ attr k) := by
      have : u ∈ attrStep (attr k) := hmem
      simp only [attrStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this.resolve_left hnot
    cases hA : A.isAlice u with
    | true =>
      have hex : ∃ e' ∈ A.edges, e'.1 = u ∧ ∃ k' < k0, u ∉ attr k' ∧ u ∈ attr (k' + 1) ∧ e'.2.2 ∈ attr k' := by
        rcases hmem' with ⟨_, e', he', he'1, he'2⟩ | ⟨hf', _⟩
        · exact ⟨e', he', he'1, k, hk_lt, hnot, hmem, he'2⟩
        · simp [hA] at hf'
      rw [hf hA]; dsimp only [σR]; rw [dif_neg hnu, dif_pos hex]
      exact (Classical.choose_spec hex).2.2
    | false =>
      rcases hmem' with ⟨ht', _⟩ | ⟨_, hall⟩
      · simp [hA] at ht'
      · exact ⟨k, hk_lt, hnot, hmem, hall e he he1⟩
  have hR_closed : ∀ u ∈ R, ∀ e ∈ A.edges, e.1 = u → (A.isAlice u = true → e = σR u) → e.2.2 ∈ R := by
    intro u hu e he he1 hf
    by_cases hX : u ∈ X
    · cases hA : A.isAlice u with
      | true => rw [hf hA]; dsimp only [σR]; rw [dif_pos hX]; exact hX_sub_R (hσ₁_closed_A u hX hA)
      | false => exact hX_sub_R (hσ₁_closed_B u hX hA e he he1)
    · obtain ⟨k, hk_lt, _, _, ht⟩ := hσR_dec u hu hX e he he1 hf
      exact hattr_monotone hk_lt.le ht
  have hR_win : ∀ (σ : A.V → A.V × C × A.V), (∀ u ∈ R, σ u = σR u) →
      ∀ s ∈ R, ∀ p, isPlay A s p → followsPos A true σ p → (fun n => (p n).2.1) ∈ W := by
    intro σ hσ_eq s hs p hp hfp
    have hstay : ∀ n, (p n).1 ∈ R := by
      intro n
      induction n with
      | zero => rw [hp.2.1]; exact hs
      | succ n ih =>
        rw [hp.2.2 n]
        exact hR_closed _ ih (p n) (hp.1 n) rfl (fun hA => by
          have := hfp n hA; rw [hσ_eq _ ih] at this; exact this)
    have hhit : ∃ n, (p n).1 ∈ X := by
      have hdown : ∀ k, ∀ n, (p n).1 ∈ attr k → ∃ m, (p m).1 ∈ X := by
        intro k
        induction k with
        | zero => intro n hn; exact ⟨n, hn⟩
        | succ k ih =>
          intro n hn
          by_cases hX : (p n).1 ∈ X
          · exact ⟨n, hX⟩
          · obtain ⟨k', _, hnot, _, ht⟩ := hσR_dec _ (hstay n) hX (p n) (hp.1 n) rfl
              (fun hA => by have := hfp n hA; rw [hσ_eq _ (hstay n)] at this; exact this)
            have hk'_le : k' ≤ k := by
              by_contra hgt; push Not at hgt
              exact hnot (hattr_monotone hgt hn)
            exact ih (n + 1) (by rw [hp.2.2 n]; exact hattr_monotone hk'_le ht)
      exact hdown k0 0 (by rw [hp.2.1]; exact hs)
    rcases hhit with ⟨N, hN⟩
    have hstayX : ∀ n, (p (N + n)).1 ∈ X := by
      intro n
      induction n with
      | zero => simpa using hN
      | succ n ih =>
        rw [show N + (n + 1) = (N + n) + 1 by omega, hp.2.2 (N + n)]
        cases hA : A.isAlice (p (N + n)).1 with
        | true =>
          have h1 := hfp (N + n) hA; rw [hσ_eq _ (hX_sub_R ih)] at h1; rw [h1]
          dsimp only [σR]; rw [dif_pos ih]
          exact hσ₁_closed_A _ ih hA
        | false => exact hσ₁_closed_B _ ih hA (p (N + n)) (hp.1 (N + n)) rfl
    have hfollow_shift : followsPos A true σ₁ (fun n => p (N + n)) := by
      intro n hA
      have h1 := hfp (N + n) hA; rw [hσ_eq _ (hX_sub_R (hstayX n))] at h1
      change (p (N + n)) = σ₁ (p (N + n)).1
      have h2 : σR (p (N + n)).1 = σ₁ (p (N + n)).1 := by dsimp only [σR]; rw [dif_pos (hstayX n)]
      exact h1.trans h2
    have htail_W : (fun n => (p (N + n)).2.1) ∈ W :=
      hσ₁_win (p N).1 (by simpa using hstayX 0) _ (play_shift A s p hp N) hfollow_shift
    exact (mem_W_of_tail hpi (fun n => (p n).2.1) N).mp htail_W
  rcases Classical.em (∀ u : A.V, u ∈ R) with hfull | hfull
  · exact ⟨σR, fun u hA => hσR_valid u (hfull u) hA, fun s => Or.inl (hR_win σR (fun _ _ => rfl) s (hfull s))⟩
  · push Not at hfull
    haveI : DecidablePred (fun e : A.V × C × A.V => e.1 ∉ R ∧ e.2.2 ∉ R) := Classical.decPred _
    let E' : Finset (A.V × C × A.V) := A.edges.filter fun e => e.1 ∉ R ∧ e.2.2 ∉ R
    have hA_out_closed : ∀ u, u ∉ R → A.isAlice u = true → ∀ e ∈ A.edges, e.1 = u → e.2.2 ∉ R := by
      intro u hu hA e he he1 he2
      apply hu; rw [← hR_fix]
      dsimp only [attrStep]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (Or.inl ⟨hA, e, he, he1, he2⟩)
    have hB_out_has : ∀ u, u ∉ R → A.isAlice u = false → ∃ e ∈ A.edges, e.1 = u ∧ e.2.2 ∉ R := by
      intro u hu hA
      refine Classical.byContradiction fun hall => ?_
      have hall' : ∀ e ∈ A.edges, e.1 = u → e.2.2 ∈ R := fun e he he1 =>
        Classical.not_not.mp fun hn => hall ⟨e, he, he1, hn⟩
      apply hu; rw [← hR_fix]
      dsimp only [attrStep]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr ⟨hA, hall'⟩)
    have hE'_out : ∀ u : {u : A.V // u ∉ R}, ∃ e ∈ E', e.1 = u.1 := by
      intro ⟨u, hu⟩
      cases hA : A.isAlice u with
      | true =>
        obtain ⟨e, he, he1⟩ := A.hasOut u
        exact ⟨e, Finset.mem_filter.mpr ⟨he, by rw [he1]; exact hu, hA_out_closed u hu hA e he he1⟩, he1⟩
      | false =>
        obtain ⟨e, he, he1, he2⟩ := hB_out_has u hu hA
        exact ⟨e, Finset.mem_filter.mpr ⟨he, by rw [he1]; exact hu, he2⟩, he1⟩
    haveI : DecidablePred (fun u : A.V => u ∉ R) := Classical.decPred _
    haveI : Fintype {u : A.V // u ∉ R} := Subtype.fintype _
    let liftE : {e // e ∈ E'} → {u : A.V // u ∉ R} × C × {u : A.V // u ∉ R} :=
      fun ⟨e, he⟩ => (⟨e.1, (Finset.mem_filter.mp he).2.1⟩, e.2.1, ⟨e.2.2, (Finset.mem_filter.mp he).2.2⟩)
    let A' : Arena C :=
      { V := {u : A.V // u ∉ R}
        fintypeV := inferInstance
        decEqV := inferInstance
        isAlice := fun u => A.isAlice u.1
        edges := E'.attach.image liftE
        hasOut := fun u => by
          obtain ⟨⟨u1, c1, v1⟩, he, he1⟩ := hE'_out u
          dsimp only at he1; subst he1
          have hv1 : v1 ∉ R := (Finset.mem_filter.mp he).2.2
          exact ⟨(u, c1, ⟨v1, hv1⟩), Finset.mem_image.mpr ⟨⟨(u.1, c1, v1), he⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩ }
    have hmem_A' : ∀ e : A'.V × C × A'.V, e ∈ A'.edges ↔ (e.1.1, e.2.1, e.2.2.1) ∈ E' := by
      intro e
      constructor
      · intro he
        rcases Finset.mem_image.mp he with ⟨⟨e0, he0⟩, _, rfl⟩
        exact he0
      · intro he
        refine Finset.mem_image.mpr ⟨⟨(e.1.1, e.2.1, e.2.2.1), he⟩, Finset.mem_attach _ _, ?_⟩
        cases e with | mk u1 r1 => cases r1 with | mk c1 v1 => rfl
    have hcard_lt : A'.edges.card < A.edges.card := by
      have hle : A'.edges.card ≤ E'.card := by
        refine Finset.card_le_card_of_injOn (fun e => (e.1.1, e.2.1, e.2.2.1))
          (fun e he => (hmem_A' e).mp he)
          (fun e1 _ e2 _ h => by
            cases e1 with | mk u1 r1 => cases r1 with | mk c1 v1 =>
            cases e2 with | mk u2 r2 => cases r2 with | mk c2 v2 =>
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨h1, h2, h3⟩
            exact Prod.ext (Subtype.ext h1) (Prod.ext h2 (Subtype.ext h3)))
      rcases hX_ne with ⟨x0, hx0⟩
      obtain ⟨e0, he0, he0_1⟩ := A.hasOut x0
      have he0_not : e0 ∉ E' := fun h => (Finset.mem_filter.mp h).2.1 (by rw [he0_1]; exact hX_sub_R hx0)
      have hlt : E'.card < A.edges.card :=
        Finset.card_lt_card (lt_of_le_of_ne (Finset.filter_subset _ _) fun h => he0_not (h ▸ he0))
      omega
    obtain ⟨σ', hσ'_val, hσ'_dich⟩ := hIH A' hcard_lt
    let σ : A.V → A.V × C × A.V := fun u =>
      @dite _ (u ∈ R) (Classical.propDecidable _)
        (fun _ => σR u)
        (fun hu => let e := σ' ⟨u, hu⟩; (e.1.1, e.2.1, e.2.2.1))
    refine ⟨σ, ?_, ?_⟩
    · intro u hA
      rcases Classical.em (u ∈ R) with hu | hu
      · dsimp only [σ]; rw [dif_pos hu]; exact hσR_valid u hu hA
      · dsimp only [σ]; rw [dif_neg hu]
        have hval := hσ'_val ⟨u, hu⟩ hA
        refine ⟨(Finset.mem_filter.mp ((hmem_A' _).mp hval.1)).1, congrArg Subtype.val hval.2⟩
    · intro s
      rcases Classical.em (s ∈ R) with hs | hs
      · exact Or.inl (hR_win σ (fun u hu => by dsimp only [σ]; rw [dif_pos hu]) s hs)
      · rcases hσ'_dich ⟨s, hs⟩ with hwin' | ⟨τ', hτ'_val, hτ'_win⟩
        · left
          intro p hp hfp
          rcases Classical.em (∃ n, (p n).1 ∈ R) with henter | henter
          · let N := @Nat.find _ (Classical.decPred _) henter
            have hN : (p N).1 ∈ R := @Nat.find_spec _ (Classical.decPred _) henter
            have htail := hR_win σ (fun u hu => by dsimp only [σ]; rw [dif_pos hu]) (p N).1 hN _
              (play_shift A s p hp N) (fun n hA => hfp (N + n) hA)
            exact (mem_W_of_tail hpi (fun n => (p n).2.1) N).mp htail
          · have henter' : ∀ n, (p n).1 ∉ R := fun n hn => henter ⟨n, hn⟩
            let henter := henter'
            let p' : ℕ → A'.V × C × A'.V := fun n =>
              (⟨(p n).1, henter n⟩, (p n).2.1, ⟨(p (n + 1)).1, henter (n + 1)⟩)
            have hp' : isPlay A' ⟨s, hs⟩ p' := by
              refine ⟨fun n => ?_, Subtype.ext hp.2.1, fun n => rfl⟩
              refine (hmem_A' _).mpr (Finset.mem_filter.mpr ⟨?_, henter n, henter (n + 1)⟩)
              have hEq : ((p n).1, (p n).2.1, (p (n + 1)).1) = p n := by rw [hp.2.2 n]
              rw [hEq]; exact hp.1 n
            have hfp' : followsPos A' true σ' p' := by
              intro n hA
              have h := hfp n hA
              dsimp only [σ] at h; rw [dif_neg (henter n)] at h
              exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
                (Prod.ext (congrArg (fun e => e.2.1) h)
                  (Subtype.ext (by dsimp only [p']; rw [hp.2.2 n]; exact congrArg (fun e => e.2.2) h)))
            exact hwin' p' hp' hfp'
        · right
          let liftE_opt : (A.V × C × A.V) → Option (A'.V × C × A'.V) := fun e =>
            @dite _ (e.1 ∈ R) (Classical.propDecidable _) (fun _ => none) fun hu =>
              @dite _ (e.2.2 ∈ R) (Classical.propDecidable _) (fun _ => none) fun hv =>
                some (⟨e.1, hu⟩, e.2.1, ⟨e.2.2, hv⟩)
          let liftH : List (A.V × C × A.V) → List (A'.V × C × A'.V) := fun h => h.filterMap liftE_opt
          let τ : List (A.V × C × A.V) → A.V × C × A.V := fun h =>
            let u : A.V := match h.getLast? with | none => s | some e => e.2.2
            @dite _ (∃ hu : u ∉ R,
                (liftH h = [] → (⟨u, hu⟩ : A'.V) = ⟨s, hs⟩) ∧
                (∀ e', (liftH h).getLast? = some e' → (⟨u, hu⟩ : A'.V) = e'.2.2))
              (Classical.propDecidable _)
              (fun _ => let e := τ' (liftH h); (e.1.1, e.2.1, e.2.2.1))
              (fun _ => Classical.choose (A.hasOut u))
          have hlift_map : ∀ (p : ℕ → A.V × C × A.V) (n : ℕ)
              (hout : ∀ i ≤ n, (p i).1 ∉ R)
              (hp_step : ∀ i < n, (p (i + 1)).1 = (p i).2.2),
              liftH ((List.range n).map p) =
                (List.range n).map (fun i =>
                  @dite _ ((p i).1 ∈ R) (Classical.propDecidable _) (fun _ => (⟨s, hs⟩, (p i).2.1, ⟨s, hs⟩)) fun h1 =>
                    @dite _ ((p i).2.2 ∈ R) (Classical.propDecidable _) (fun _ => (⟨s, hs⟩, (p i).2.1, ⟨s, hs⟩)) fun h2 =>
                      (⟨(p i).1, h1⟩, (p i).2.1, ⟨(p i).2.2, h2⟩)) := by
            intro p n hout hp_step
            induction n with
            | zero => simp [liftH]
            | succ n ih =>
              rw [List.range_succ, List.map_append, List.map_singleton, List.map_append, List.map_singleton]
              simp only [liftH, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
              have ih' := ih (fun i hi => hout i (by omega)) (fun i hi => hp_step i (by omega))
              dsimp only [liftH] at ih'
              rw [ih']
              have h1 : (p n).1 ∉ R := hout n (by omega)
              have h2 : (p n).2.2 ∉ R := by rw [← hp_step n (by omega)]; exact hout (n + 1) le_rfl
              simp [liftE_opt, h1, h2]
          refine ⟨τ, ?_, ?_⟩
          · intro h u h0 hlast hA
            have hu_eq : (match h.getLast? with | none => s | some e => e.2.2) = u := by
              cases hgl : h.getLast? with
              | none => exact (h0 (List.getLast?_eq_none_iff.mp hgl)).symm
              | some e => exact (hlast e hgl).symm
            dsimp only [τ]; rw [hu_eq]
            rcases Classical.em (∃ hu : u ∉ R,
                (liftH h = [] → (⟨u, hu⟩ : A'.V) = ⟨s, hs⟩) ∧
                (∀ e', (liftH h).getLast? = some e' → (⟨u, hu⟩ : A'.V) = e'.2.2)) with hok | hok
            · rw [dif_pos hok]
              rcases hok with ⟨hu, h1, h2⟩
              have hv := hτ'_val (liftH h) ⟨u, hu⟩ h1 h2 hA
              exact ⟨(Finset.mem_filter.mp ((hmem_A' _).mp hv.1)).1, congrArg Subtype.val hv.2⟩
            · rw [dif_neg hok]
              exact Classical.choose_spec (A.hasOut u)
          · intro p hp hft
            have hstay_step : ∀ n, (p n).1 ∉ R ∧ (p n).2.2 ∉ R := by
              intro n
              induction n using Nat.strongRecOn with
              | ind n ih =>
                have hu : (p n).1 ∉ R := by
                  cases n with
                  | zero => rw [hp.2.1]; exact hs
                  | succ m => rw [hp.2.2 m]; exact (ih m (Nat.lt_succ_self m)).2
                refine ⟨hu, ?_⟩
                cases hA : A.isAlice (p n).1 with
                | true => exact hA_out_closed _ hu hA (p n) (hp.1 n) rfl
                | false =>
                  have hlt_eq : liftH ((List.range n).map p) =
                      (List.range n).map (fun i =>
                        @dite _ ((p i).1 ∈ R) (Classical.propDecidable _) (fun _ => (⟨s, hs⟩, (p i).2.1, ⟨s, hs⟩)) fun h1 =>
                          @dite _ ((p i).2.2 ∈ R) (Classical.propDecidable _) (fun _ => (⟨s, hs⟩, (p i).2.1, ⟨s, hs⟩)) fun h2 =>
                            (⟨(p i).1, h1⟩, (p i).2.1, ⟨(p i).2.2, h2⟩)) :=
                    hlift_map p n (fun i hi => by
                      by_cases hlt : i < n
                      · exact (ih i hlt).1
                      · have : i = n := by omega
                        subst this; exact hu) (fun i _ => hp.2.2 i)
                  have hgl_eq : (match ((List.range n).map p).getLast? with | none => s | some e => e.2.2) = (p n).1 := by
                    cases n with
                    | zero => simp [hp.2.1]
                    | succ m =>
                      rw [List.range_succ, List.map_append, List.map_singleton]
                      simp [hp.2.2 m]
                  have hok : ∃ hu' : (p n).1 ∉ R,
                      (liftH ((List.range n).map p) = [] → (⟨(p n).1, hu'⟩ : A'.V) = ⟨s, hs⟩) ∧
                      (∀ e', (liftH ((List.range n).map p)).getLast? = some e' → (⟨(p n).1, hu'⟩ : A'.V) = e'.2.2) := by
                    refine ⟨hu, ?_, ?_⟩
                    · intro hnil
                      rw [hlt_eq] at hnil
                      cases n with
                      | zero => exact Subtype.ext hp.2.1
                      | succ m => simp [List.range_succ] at hnil
                    · intro e' he'
                      rw [hlt_eq] at he'
                      cases n with
                      | zero => simp at he'
                      | succ m =>
                        rw [List.range_succ, List.map_append, List.map_singleton] at he'
                        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                          List.getLast?_singleton, Option.some.injEq] at he'
                        have h1m := (ih m (Nat.lt_succ_self m)).1
                        have h2m := (ih m (Nat.lt_succ_self m)).2
                        rw [dif_neg h1m, dif_neg h2m] at he'
                        subst he'
                        exact Subtype.ext (hp.2.2 m)
                  have hpn := hft n hA
                  dsimp only [τ] at hpn
                  rw [hgl_eq, dif_pos hok] at hpn
                  have hv := hτ'_val (liftH ((List.range n).map p)) ⟨(p n).1, hu⟩ hok.2.1 hok.2.2 hA
                  have hmemE' := (Finset.mem_filter.mp ((hmem_A' _).mp hv.1)).2
                  rw [hpn]
                  exact hmemE'.2
            have hout : ∀ n, (p n).1 ∉ R := fun n => (hstay_step n).1
            let p' : ℕ → A'.V × C × A'.V := fun n =>
              (⟨(p n).1, hout n⟩, (p n).2.1, ⟨(p (n + 1)).1, hout (n + 1)⟩)
            have hp' : isPlay A' ⟨s, hs⟩ p' := by
              refine ⟨fun n => ?_, Subtype.ext hp.2.1, fun n => rfl⟩
              refine (hmem_A' _).mpr (Finset.mem_filter.mpr ⟨?_, hout n, hout (n + 1)⟩)
              have hEq : ((p n).1, (p n).2.1, (p (n + 1)).1) = p n := by rw [hp.2.2 n]
              rw [hEq]; exact hp.1 n
            have hft' : followsGen A' false τ' p' := by
              intro n hA
              have hgl_eq : (match ((List.range n).map p).getLast? with | none => s | some e => e.2.2) = (p n).1 := by
                cases n with
                | zero => simp [hp.2.1]
                | succ m =>
                  rw [List.range_succ, List.map_append, List.map_singleton]
                  simp [hp.2.2 m]
              have hlt_eq : liftH ((List.range n).map p) = (List.range n).map p' := by
                rw [hlift_map p n (fun i _ => hout i) (fun i _ => hp.2.2 i)]
                refine List.map_congr_left fun i _ => ?_
                have h1 := (hstay_step i).1
                have h2 := (hstay_step i).2
                simp only [dif_neg h1, dif_neg h2, p']
                exact Prod.ext rfl (Prod.ext rfl (Subtype.ext (hp.2.2 i).symm))
              have hok : ∃ hu' : (p n).1 ∉ R,
                  (liftH ((List.range n).map p) = [] → (⟨(p n).1, hu'⟩ : A'.V) = ⟨s, hs⟩) ∧
                  (∀ e', (liftH ((List.range n).map p)).getLast? = some e' → (⟨(p n).1, hu'⟩ : A'.V) = e'.2.2) := by
                refine ⟨hout n, ?_, ?_⟩
                · intro hnil; rw [hlt_eq] at hnil
                  cases n with
                  | zero => exact Subtype.ext hp.2.1
                  | succ m => simp [List.range_succ] at hnil
                · intro e' he'; rw [hlt_eq] at he'
                  cases n with
                  | zero => simp at he'
                  | succ m =>
                    rw [List.range_succ, List.map_append, List.map_singleton] at he'
                    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                      List.getLast?_singleton, Option.some.injEq] at he'
                    subst he'; rfl
              have hpn := hft n hA
              dsimp only [τ] at hpn
              rw [hgl_eq, dif_pos hok, hlt_eq] at hpn
              exact Prod.ext (Subtype.ext (congrArg Prod.fst hpn))
                (Prod.ext (congrArg (fun e => e.2.1) hpn)
                  (Subtype.ext (by dsimp only [p']; rw [hp.2.2 n]; exact congrArg (fun e => e.2.2) hpn)))
            exact hτ'_win p' hp' hft'

/-- Switching lemma: when Bob has positional winning strategies `τ₁` in `A₁ = A \ E₂`
    and `τ₂` in `A₂ = A \ E₁` (splitting Alice vertex `v`'s outgoing edges into `E₁, E₂`),
    Bob has a general winning strategy in `A` from every vertex `s`. -/
private noncomputable def lastMode {C : Type} (A : Arena C) (v : A.V)
    (E₂ : Finset (A.V × C × A.V)) : List (A.V × C × A.V) → Bool
  | [] => false
  | e :: t => if t.any (fun e' => decide (e'.1 = v)) then lastMode A v E₂ t
              else if e.1 = v then decide (e ∈ E₂) else false

private lemma gz_switch {C : Type} (W : Set (ℕ → C)) (hpi : prefixIndep W) (hfm : fairlyMixing W)
    (A : Arena C) (v : A.V) (hvA : A.isAlice v = true) (E₁ E₂ : Finset (A.V × C × A.V))
    (_hE₁_sub : E₁ ⊆ A.edges) (_hE₂_sub : E₂ ⊆ A.edges)
    (hE₁_src : ∀ e ∈ E₁, e.1 = v) (hE₂_src : ∀ e ∈ E₂, e.1 = v)
    (hdisj : Disjoint E₁ E₂)
    (_hcov : ∀ e ∈ A.edges, e.1 = v → e ∈ E₁ ∨ e ∈ E₂)
    (hsub₁ : ∀ u : A.V, ∃ e ∈ A.edges \ E₂, e.1 = u)
    (hsub₂ : ∀ u : A.V, ∃ e ∈ A.edges \ E₁, e.1 = u)
    (τ₁ τ₂ : A.V → A.V × C × A.V)
    (hτ₁_val : ∀ u, A.isAlice u = false → τ₁ u ∈ A.edges \ E₂ ∧ (τ₁ u).1 = u)
    (hτ₂_val : ∀ u, A.isAlice u = false → τ₂ u ∈ A.edges \ E₁ ∧ (τ₂ u).1 = u)
    (hτ₁_win : ∀ s, ∀ p, isPlay (subArena A (A.edges \ E₂) hsub₁) s p →
      followsPos (subArena A (A.edges \ E₂) hsub₁) false τ₁ p → (fun n => (p n).2.1) ∈ Wᶜ)
    (hτ₂_win : ∀ s, ∀ p, isPlay (subArena A (A.edges \ E₁) hsub₂) s p →
      followsPos (subArena A (A.edges \ E₁) hsub₂) false τ₂ p → (fun n => (p n).2.1) ∈ Wᶜ)
    (s : A.V) :
    ∃ τ : List (A.V × C × A.V) → A.V × C × A.V,
      (∀ h u, (h = [] → u = s) → (∀ e, h.getLast? = some e → u = e.2.2) →
        A.isAlice u = false → τ h ∈ A.edges ∧ (τ h).1 = u) ∧
      ∀ p, isPlay A s p → followsGen A false τ p → (fun n => (p n).2.1) ∉ W := by
  have hmode_append_ne : ∀ (h : List (A.V × C × A.V)) (e : A.V × C × A.V),
      e.1 ≠ v → lastMode A v E₂ (h ++ [e]) = lastMode A v E₂ h := by
    intro h e hne
    induction h with
    | nil => simp [lastMode, hne]
    | cons a t ih =>
      simp only [List.cons_append, lastMode]
      have hany : (t ++ [e]).any (fun e' => decide (e'.1 = v)) = t.any (fun e' => decide (e'.1 = v)) := by
        simp [List.any_append, hne]
      rw [hany]
      by_cases ht : t.any (fun e' => decide (e'.1 = v)) = true
      · rw [if_pos ht, if_pos ht, ih]
      · rw [if_neg ht, if_neg ht]
  have hmode_append_v : ∀ (h : List (A.V × C × A.V)) (e : A.V × C × A.V),
      e.1 = v → lastMode A v E₂ (h ++ [e]) = decide (e ∈ E₂) := by
    intro h e hev
    induction h with
    | nil => simp [lastMode, hev]
    | cons a t ih =>
      simp only [List.cons_append, lastMode]
      have hany : (t ++ [e]).any (fun e' => decide (e'.1 = v)) = true := by
        simp [List.any_append, hev]
      rw [if_pos hany, ih]
  let τ : List (A.V × C × A.V) → A.V × C × A.V := fun h =>
    let u : A.V := match h.getLast? with | none => s | some e => e.2.2
    if lastMode A v E₂ h = true then τ₂ u else τ₁ u
  refine ⟨τ, ?_, ?_⟩
  · intro h u h0 hlast hA
    have hu_eq : (match h.getLast? with | none => s | some e => e.2.2) = u := by
      cases hgl : h.getLast? with
      | none => exact (h0 (List.getLast?_eq_none_iff.mp hgl)).symm
      | some e => exact (hlast e hgl).symm
    dsimp only [τ]; rw [hu_eq]
    split_ifs
    · exact ⟨(Finset.mem_sdiff.mp (hτ₂_val u hA).1).1, (hτ₂_val u hA).2⟩
    · exact ⟨(Finset.mem_sdiff.mp (hτ₁_val u hA).1).1, (hτ₁_val u hA).2⟩
  · intro p hp hft
    let mode : ℕ → Bool := fun n => lastMode A v E₂ ((List.range n).map p)
    have hmode_step : ∀ n, mode (n + 1) = if (p n).1 = v then decide (p n ∈ E₂) else mode n := by
      intro n
      dsimp only [mode]
      rw [List.range_succ, List.map_append, List.map_singleton]
      by_cases hv : (p n).1 = v
      · rw [if_pos hv]; exact hmode_append_v _ _ hv
      · rw [if_neg hv]; exact hmode_append_ne _ _ hv
    have hfollow_mode : ∀ n, A.isAlice (p n).1 = false →
        p n = if mode n = true then τ₂ (p n).1 else τ₁ (p n).1 := by
      intro n hA
      have hgl : (match ((List.range n).map p).getLast? with | none => s | some e => e.2.2) = (p n).1 := by
        cases n with
        | zero => simp [hp.2.1]
        | succ m => rw [List.range_succ, List.map_append, List.map_singleton]; simp [hp.2.2 m]
      have h := hft n hA
      dsimp only [τ] at h
      rwa [hgl] at h
    -- Helper: if mode is constant b from N onward, suffix plays in A₁ or A₂ and lands in Wᶜ
    have hconst_tail : ∀ (N : ℕ) (b : Bool), (∀ n ≥ N, mode n = b) → (fun n => (p n).2.1) ∈ Wᶜ := by
      intro N b hb
      cases b with
      | false =>
        have hp' : isPlay (subArena A (A.edges \ E₂) hsub₁) (p N).1 (fun n => p (N + n)) := by
          refine ⟨fun n => Finset.mem_sdiff.mpr ⟨hp.1 (N + n), ?_⟩, by simp,
                  fun n => by dsimp only; rw [show N + (n + 1) = (N + n) + 1 by omega]; exact hp.2.2 (N + n)⟩
          intro hE2
          dsimp only at hE2
          have hv : (p (N + n)).1 = v := hE₂_src _ hE2
          have h1 := hb (N + n + 1) (by omega)
          rw [hmode_step, if_pos hv, decide_eq_true hE2] at h1
          cases h1
        have hfp' : followsPos (subArena A (A.edges \ E₂) hsub₁) false τ₁ (fun n => p (N + n)) := by
          intro n hA
          have h := hfollow_mode (N + n) hA
          simpa [hb (N + n) (by omega)] using h
        have htail := hτ₁_win (p N).1 _ hp' hfp'
        exact (mem_W_of_tail (fairlyMixing_compl hpi hfm).1 (fun n => (p n).2.1) N).mp htail
      | true =>
        have hp' : isPlay (subArena A (A.edges \ E₁) hsub₂) (p N).1 (fun n => p (N + n)) := by
          refine ⟨fun n => Finset.mem_sdiff.mpr ⟨hp.1 (N + n), ?_⟩, by simp,
                  fun n => by dsimp only; rw [show N + (n + 1) = (N + n) + 1 by omega]; exact hp.2.2 (N + n)⟩
          intro hE1
          dsimp only at hE1
          have hv : (p (N + n)).1 = v := hE₁_src _ hE1
          have hnotE2 : p (N + n) ∉ E₂ := Finset.disjoint_left.mp hdisj hE1
          have h1 := hb (N + n + 1) (by omega)
          rw [hmode_step, if_pos hv, decide_eq_false hnotE2] at h1
          cases h1
        have hfp' : followsPos (subArena A (A.edges \ E₁) hsub₂) false τ₂ (fun n => p (N + n)) := by
          intro n hA
          have h := hfollow_mode (N + n) hA
          simpa [hb (N + n) (by omega)] using h
        have htail := hτ₂_win (p N).1 _ hp' hfp'
        exact (mem_W_of_tail (fairlyMixing_compl hpi hfm).1 (fun n => (p n).2.1) N).mp htail
    -- Either mode stabilizes, or switches infinitely often!
    by_cases hstab : ∃ N, ∀ n ≥ N, mode n = mode N
    · rcases hstab with ⟨N, hN⟩
      exact hconst_tail N (mode N) hN
    · push Not at hstab
      have hsw_ex : ∀ M, ∃ t ≥ M, mode (t + 1) ≠ mode t := by
        intro M
        by_contra hall; push Not at hall
        obtain ⟨n, hn, hne⟩ := hstab M
        have hall_eq : ∀ n, M ≤ n → mode n = mode M := fun n hn => by
          induction n, hn using Nat.le_induction with
          | base => rfl
          | succ n hn ih => rw [hall n hn, ih]
        exact hne (hall_eq n hn)
      let t : ℕ → ℕ := Nat.rec
        (Classical.choose (hsw_ex 0))
        (fun _ prev => Nat.find (hsw_ex (prev + 1)))
      have ht_sw : ∀ k, mode (t k + 1) ≠ mode (t k) := fun k => by
        cases k with
        | zero => exact (Classical.choose_spec (hsw_ex 0)).2
        | succ k => exact (Nat.find_spec (hsw_ex (t k + 1))).2
      have ht_lt : ∀ k, t k < t (k + 1) := fun k =>
        Nat.lt_of_succ_le (Nat.find_spec (hsw_ex (t k + 1))).1
      have ht_mono : StrictMono t := strictMono_nat_of_lt_succ ht_lt
      have ht_at_v : ∀ k, (p (t k)).1 = v := by
        intro k
        by_contra hne
        have h := hmode_step (t k)
        rw [if_neg hne] at h
        exact ht_sw k h
      have ht_const : ∀ k, ∀ m, t k + 1 ≤ m → m ≤ t (k + 1) → mode m = mode (t k + 1) := by
        intro k m hm1 hm2
        induction m, hm1 using Nat.le_induction with
        | base => rfl
        | succ m hm1 ih =>
          have hno : ¬ (m ≥ t k + 1 ∧ mode (m + 1) ≠ mode m) := by
            intro ⟨hg, hne⟩
            have hlt : m < t (k + 1) := by omega
            have := Nat.find_min (hsw_ex (t k + 1)) hlt
            exact this ⟨hg, hne⟩
          have heq : mode (m + 1) = mode m := by
            by_contra hne; exact hno ⟨hm1, hne⟩
          rw [heq, ih (by omega)]
      have ht_alt : ∀ k, mode (t (k + 1) + 1) = !mode (t k + 1) := by
        intro k
        have h1 := ht_const k (t (k + 1)) (by have := ht_lt k; omega) le_rfl
        have h2 := ht_sw (k + 1)
        rw [h1] at h2
        cases hA : mode (t k + 1) <;> cases hB : mode (t (k + 1) + 1)
        · exact absurd (hB.trans hA.symm) h2
        · rfl
        · rfl
        · exact absurd (hB.trans hA.symm) h2
      have ht_step_mode : ∀ k, ∀ m, t k ≤ m → m < t (k + 1) → mode (m + 1) = mode (t k + 1) := by
        intro k m hm1 hm2
        exact ht_const k (m + 1) (by omega) (by omega)
      -- Define segment words x k := slice colorSeq (t k) (t (k + 1))
      let x : ℕ → List C := fun k => slice (fun n => (p n).2.1) (t k) (t (k + 1))
      have hx_ne : ∀ k, x k ≠ [] := fun k => by
        intro h
        have := congrArg List.length h
        simp only [x, slice_length, List.length_nil] at this
        have := ht_lt k; omega
      -- Every segment edge p m (t k ≤ m < t (k+1)) stays in A₁ if mode (t k + 1) = false, else A₂!
      have hseg_edge : ∀ k, ∀ m, t k ≤ m → m < t (k + 1) →
          (mode (t k + 1) = false → p m ∈ A.edges \ E₂ ∧ (A.isAlice (p m).1 = false → p m = τ₁ (p m).1)) ∧
          (mode (t k + 1) = true → p m ∈ A.edges \ E₁ ∧ (A.isAlice (p m).1 = false → p m = τ₂ (p m).1)) := by
        intro k m hm1 hm2
        have hmp1 := ht_step_mode k m hm1 hm2
        constructor
        · intro hmf
          refine ⟨Finset.mem_sdiff.mpr ⟨hp.1 m, fun hE2 => ?_⟩, fun hA => ?_⟩
          · have hv := hE₂_src _ hE2
            have h1 := hmode_step m; rw [if_pos hv, decide_eq_true hE2, hmp1, hmf] at h1
            cases h1
          · have hne_tk : m ≠ t k := fun hmeq => by
              rw [hmeq, ht_at_v k, hvA] at hA; cases hA
            have hcur : mode m = false := (ht_const k m (by omega) hm2.le).trans hmf
            simpa [hcur] using hfollow_mode m hA
        · intro hmt
          refine ⟨Finset.mem_sdiff.mpr ⟨hp.1 m, fun hE1 => ?_⟩, fun hA => ?_⟩
          · have hv := hE₁_src _ hE1
            have hn2 : p m ∉ E₂ := Finset.disjoint_left.mp hdisj hE1
            have h1 := hmode_step m; rw [if_pos hv, decide_eq_false hn2, hmp1, hmt] at h1
            cases h1
          · have hne_tk : m ≠ t k := fun hmeq => by
              rw [hmeq, ht_at_v k, hvA] at hA; cases hA
            have hcur : mode m = true := (ht_const k m (by omega) hm2.le).trans hmt
            simpa [hcur] using hfollow_mode m hA
      -- Build periodic play for each x k: lands in Wᶜ!
      have hseg_rep : ∀ k, repeatWord (x k) (hx_ne k) ∈ Wᶜ := by
        intro k
        let L := t (k + 1) - t k
        have hL : 0 < L := by have := ht_lt k; omega
        let q : ℕ → A.V × C × A.V := fun n => p (t k + n % L)
        have hq_col : (fun n => (q n).2.1) = repeatWord (x k) (hx_ne k) := by
          funext n
          simp only [q, repeatWord, x, slice, List.getElem_map, List.getElem_range, List.length_map,
            List.length_range, L]
        have hq_src : ∀ n, (q n).1 = (p (t k + n % L)).1 := fun _ => rfl
        have hq_succ : ∀ n, (q (n + 1)).1 = (q n).2.2 := by
          intro n
          have hmod_lt : n % L < L := Nat.mod_lt n hL
          by_cases hlast : n % L + 1 = L
          · have h1 : (n + 1) % L = 0 := by
              rw [show n + 1 = (n / L + 1) * L by
                have := Nat.div_add_mod n L
                have hm : (n / L + 1) * L = L * (n / L) + L := by ring
                omega, Nat.mul_mod_left]
            change (p (t k + (n + 1) % L)).1 = (p (t k + n % L)).2.2
            rw [h1, Nat.add_zero, ← hp.2.2 (t k + n % L),
                show t k + n % L + 1 = t (k + 1) by omega, ht_at_v k, ht_at_v (k + 1)]
          · have h1 : (n + 1) % L = n % L + 1 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L),
                  Nat.mod_eq_of_lt (by omega)]
            change (p (t k + (n + 1) % L)).1 = (p (t k + n % L)).2.2
            rw [h1, show t k + (n % L + 1) = (t k + n % L) + 1 by omega, hp.2.2]
        rw [← hq_col]
        cases hmk : mode (t k + 1) with
        | false =>
          refine hτ₁_win v q ⟨fun n => (hseg_edge k (t k + n % L) (by omega)
            (by have := Nat.mod_lt n hL; omega)).1 hmk |>.1,
            by change (p (t k + 0 % L)).1 = v; simp [ht_at_v k], hq_succ⟩
            (fun n hA => (hseg_edge k (t k + n % L) (by omega)
              (by have := Nat.mod_lt n hL; omega)).1 hmk |>.2 hA)
        | true =>
          refine hτ₂_win v q ⟨fun n => (hseg_edge k (t k + n % L) (by omega)
            (by have := Nat.mod_lt n hL; omega)).2 hmk |>.1,
            by change (p (t k + 0 % L)).1 = v; simp [ht_at_v k], hq_succ⟩
            (fun n hA => (hseg_edge k (t k + n % L) (by omega)
              (by have := Nat.mod_lt n hL; omega)).2 hmk |>.2 hA)
      -- Helper: concatenation of any subsequence of segments with same mode b lands in Wᶜ!
      have hconcat_mode : ∀ (idx : ℕ → ℕ) (b : Bool),
          (∀ j, mode (t (idx j) + 1) = b) →
          concatOmega (fun j => x (idx j)) (fun j => hx_ne (idx j)) ∈ Wᶜ := by
        intro idx b hb
        let y : ℕ → List (A.V × C × A.V) := fun j => slice p (t (idx j)) (t (idx j + 1))
        have hy_ne : ∀ j, y j ≠ [] := fun j => by
          intro h; have := congrArg List.length h
          simp only [y, slice_length, List.length_nil] at this
          have := ht_lt (idx j); omega
        let q : ℕ → A.V × C × A.V := concatOmega y hy_ne
        have hcol : (fun n => (q n).2.1) = concatOmega (fun j => x (idx j)) (fun j => hx_ne (idx j)) := by
          funext n
          have hcut_eq : ∀ j, concatCut y j = concatCut (fun j => x (idx j)) j := by
            intro j
            induction j with
            | zero => rfl
            | succ j ih =>
              rw [concatCut_succ, concatCut_succ, ih]
              simp [y, x, slice_length]
          have hex : ∃ j, n < concatCut y (j + 1) := ⟨n, by have := concatCut_ge y hy_ne (n + 1); omega⟩
          let j := Nat.find hex
          have hlt : n < concatCut y (j + 1) := Nat.find_spec hex
          have hge : concatCut y j ≤ n := by
            cases hj : j with
            | zero => simp [concatCut_zero]
            | succ j' => have := Nat.find_min hex (by omega : j' < j); omega
          set r := n - concatCut y j
          have hr_y : r < (y j).length := by have := concatCut_succ y j; omega
          have hr_x : r < (x (idx j)).length := by simpa [y, x, slice_length] using hr_y
          have h1 := concatOmega_apply y hy_ne j r hr_y
          have h2 := concatOmega_apply (fun j => x (idx j)) (fun j => hx_ne (idx j)) j r hr_x
          rw [show concatCut y j + r = n by omega] at h1
          rw [show concatCut (fun j => x (idx j)) j + r = n by rw [← hcut_eq j]; omega] at h2
          rw [show q n = (y j)[r]'hr_y from h1, h2]
          simp [y, x, slice]
        have hq_succ : ∀ n, (q (n + 1)).1 = (q n).2.2 := by
          intro n
          have hex : ∃ j, n < concatCut y (j + 1) := ⟨n, by have := concatCut_ge y hy_ne (n + 1); omega⟩
          let j := Nat.find hex
          have hlt : n < concatCut y (j + 1) := Nat.find_spec hex
          have hge : concatCut y j ≤ n := by
            cases hj : j with
            | zero => simp [concatCut_zero]
            | succ j' => have := Nat.find_min hex (by omega : j' < j); omega
          set r := n - concatCut y j
          have hr : r < (y j).length := by have := concatCut_succ y j; omega
          have hqn : q n = p (t (idx j) + r) := by
            have h := concatOmega_apply y hy_ne j r hr
            rw [show concatCut y j + r = n by omega] at h
            change concatOmega y hy_ne n = p (t (idx j) + r)
            rw [h]; simp [y, slice]
          rw [hqn]
          by_cases hlast : r + 1 = (y j).length
          · have h0_lt : 0 < (y (j + 1)).length := List.length_pos_of_ne_nil (hy_ne (j + 1))
            have hqn1 : q (n + 1) = p (t (idx (j + 1))) := by
              have h := concatOmega_apply y hy_ne (j + 1) 0 h0_lt
              rw [show concatCut y (j + 1) + 0 = n + 1 by have := concatCut_succ y j; omega] at h
              change concatOmega y hy_ne (n + 1) = p (t (idx (j + 1)))
              rw [h]; simp [y, slice]
            rw [hqn1, ht_at_v (idx (j + 1)), ← hp.2.2 (t (idx j) + r)]
            have hlen : (y j).length = t (idx j + 1) - t (idx j) := slice_length p _ _
            have hlt_j := ht_lt (idx j)
            rw [show t (idx j) + r + 1 = t (idx j + 1) by omega, ht_at_v (idx j + 1)]
          · have hr1 : r + 1 < (y j).length := by omega
            have hqn1 : q (n + 1) = p (t (idx j) + (r + 1)) := by
              have h := concatOmega_apply y hy_ne j (r + 1) hr1
              rw [show concatCut y j + (r + 1) = n + 1 by omega] at h
              change concatOmega y hy_ne (n + 1) = p (t (idx j) + (r + 1))
              rw [h]; simp [y, slice]
            rw [hqn1, show t (idx j) + (r + 1) = (t (idx j) + r) + 1 by omega, hp.2.2]
        have hq_mem : ∀ n, ∃ j r, r < (y j).length ∧ q n = p (t (idx j) + r) := by
          intro n
          have hex : ∃ j, n < concatCut y (j + 1) := ⟨n, by have := concatCut_ge y hy_ne (n + 1); omega⟩
          let j := Nat.find hex
          have hlt : n < concatCut y (j + 1) := Nat.find_spec hex
          have hge : concatCut y j ≤ n := by
            cases hj : j with
            | zero => simp [concatCut_zero]
            | succ j' => have := Nat.find_min hex (by omega : j' < j); omega
          set r := n - concatCut y j
          have hr : r < (y j).length := by have := concatCut_succ y j; omega
          have h := concatOmega_apply y hy_ne j r hr
          rw [show concatCut y j + r = n by omega] at h
          exact ⟨j, r, hr, by change concatOmega y hy_ne n = _; rw [h]; simp [y, slice]⟩
        have hq0 : (q 0).1 = v := by
          have h0 := concatOmega_apply y hy_ne 0 0 (List.length_pos_of_ne_nil (hy_ne 0))
          rw [concatCut_zero] at h0
          change (concatOmega y hy_ne 0).1 = v
          rw [h0]; simp [y, slice, ht_at_v]
        rw [← hcol]
        cases b with
        | false =>
          refine hτ₁_win v q ⟨fun n => ?_, hq0, hq_succ⟩ (fun n hA => ?_)
          · obtain ⟨j, r, hr, hEq⟩ := hq_mem n
            have hr' : r < t (idx j + 1) - t (idx j) := by simpa [y, slice_length] using hr
            rw [hEq]; exact (hseg_edge (idx j) (t (idx j) + r) (by omega) (by omega)).1 (hb j) |>.1
          · obtain ⟨j, r, hr, hEq⟩ := hq_mem n
            have hr' : r < t (idx j + 1) - t (idx j) := by simpa [y, slice_length] using hr
            rw [hEq] at hA ⊢
            exact (hseg_edge (idx j) (t (idx j) + r) (by omega) (by omega)).1 (hb j) |>.2 hA
        | true =>
          refine hτ₂_win v q ⟨fun n => ?_, hq0, hq_succ⟩ (fun n hA => ?_)
          · obtain ⟨j, r, hr, hEq⟩ := hq_mem n
            have hr' : r < t (idx j + 1) - t (idx j) := by simpa [y, slice_length] using hr
            rw [hEq]; exact (hseg_edge (idx j) (t (idx j) + r) (by omega) (by omega)).2 (hb j) |>.1
          · obtain ⟨j, r, hr, hEq⟩ := hq_mem n
            have hr' : r < t (idx j + 1) - t (idx j) := by simpa [y, slice_length] using hr
            rw [hEq] at hA ⊢
            exact (hseg_edge (idx j) (t (idx j) + r) (by omega) (by omega)).2 (hb j) |>.2 hA
      have hmode_even : ∀ j, mode (t (2 * j) + 1) = mode (t 0 + 1) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, ht_alt (2 * j + 1), ht_alt (2 * j), Bool.not_not, ih]
      have hmode_odd : ∀ j, mode (t (2 * j + 1) + 1) = !mode (t 0 + 1) := by
        intro j
        rw [ht_alt, hmode_even]
      have hall_C : concatOmega x hx_ne ∈ Wᶜ :=
        hfm.2.2 Wᶜ (Or.inr rfl) x hx_ne
          (hconcat_mode (fun j => 2 * j) (mode (t 0 + 1)) hmode_even)
          (hconcat_mode (fun j => 2 * j + 1) (!mode (t 0 + 1)) hmode_odd)
          hseg_rep
      -- Identify concatOmega x hx_ne with the tail n ↦ (p (t 0 + n)).2.1
      have htail_eq : concatOmega x hx_ne = fun n => (p (t 0 + n)).2.1 := by
        funext n
        have hcut_t : ∀ k, concatCut x k = t k - t 0 := by
          intro k
          induction k with
          | zero => simp [concatCut_zero]
          | succ k ih =>
            rw [concatCut_succ, ih]; simp only [x, slice_length]
            have h1 := ht_mono.monotone (Nat.zero_le k)
            have h2 := ht_lt k; omega
        have hex : ∃ k, n < concatCut x (k + 1) := ⟨n, by have := concatCut_ge x hx_ne (n + 1); omega⟩
        let k := Nat.find hex
        have hlt : n < concatCut x (k + 1) := Nat.find_spec hex
        have hge : concatCut x k ≤ n := by
          cases hk : k with
          | zero => simp [concatCut_zero]
          | succ k' => have := Nat.find_min hex (by omega : k' < k); omega
        set r := n - concatCut x k
        have hr : r < (x k).length := by have := concatCut_succ x k; omega
        have h := concatOmega_apply x hx_ne k r hr
        rw [show concatCut x k + r = n by omega] at h
        rw [h]; simp only [x, slice, List.getElem_map, List.getElem_range]
        exact congrArg (fun m => (p m).2.1) (by
          have h1 : concatCut x k = t k - t 0 := hcut_t k
          have h2 : t 0 ≤ t k := ht_mono.monotone (Nat.zero_le k)
          have h3 : concatCut x k ≤ n := hge
          have h4 : r = n - concatCut x k := rfl
          omega)
      rw [htail_eq] at hall_C
      exact (mem_W_of_tail (fairlyMixing_compl hpi hfm).1 (fun n => (p n).2.1) (t 0)).mp hall_C

private theorem gz_both {C : Type} (W : Set (ℕ → C)) (hpi : prefixIndep W) (hfm : fairlyMixing W) :
    ∀ (m : ℕ) (A : Arena C), A.edges.card ≤ m →
      (∃ σ : A.V → A.V × C × A.V,
        (∀ u, A.isAlice u = true → σ u ∈ A.edges ∧ (σ u).1 = u) ∧
        ∀ s : A.V,
          (∀ p, isPlay A s p → followsPos A true σ p → (fun n => (p n).2.1) ∈ W) ∨
          (∃ τ : List (A.V × C × A.V) → A.V × C × A.V,
            (∀ h u, (h = [] → u = s) → (∀ e, h.getLast? = some e → u = e.2.2) →
              A.isAlice u = false → τ h ∈ A.edges ∧ (τ h).1 = u) ∧
            ∀ p, isPlay A s p → followsGen A false τ p → (fun n => (p n).2.1) ∉ W)) ∧
      (∃ σ : A.V → A.V × C × A.V,
        (∀ u, A.isAlice u = true → σ u ∈ A.edges ∧ (σ u).1 = u) ∧
        ∀ s : A.V,
          (∀ p, isPlay A s p → followsPos A true σ p → (fun n => (p n).2.1) ∈ Wᶜ) ∨
          (∃ τ : List (A.V × C × A.V) → A.V × C × A.V,
            (∀ h u, (h = [] → u = s) → (∀ e, h.getLast? = some e → u = e.2.2) →
              A.isAlice u = false → τ h ∈ A.edges ∧ (τ h).1 = u) ∧
            ∀ p, isPlay A s p → followsGen A false τ p → (fun n => (p n).2.1) ∉ Wᶜ)) := by
  -- Single-side reduction helper: prove halfPos for W on A assuming gz_both on strictly smaller arenas!
  have hstep_one : ∀ (U : Set (ℕ → C)), prefixIndep U → fairlyMixing U →
      ∀ (A : Arena C),
        (∀ A' : Arena C, A'.edges.card < A.edges.card →
          (∃ σ : A'.V → A'.V × C × A'.V,
            (∀ u, A'.isAlice u = true → σ u ∈ A'.edges ∧ (σ u).1 = u) ∧
            ∀ s : A'.V,
              (∀ p, isPlay A' s p → followsPos A' true σ p → (fun n => (p n).2.1) ∈ U) ∨
              (∃ τ : List (A'.V × C × A'.V) → A'.V × C × A'.V,
                (∀ h u, (h = [] → u = s) → (∀ e, h.getLast? = some e → u = e.2.2) →
                  A'.isAlice u = false → τ h ∈ A'.edges ∧ (τ h).1 = u) ∧
                ∀ p, isPlay A' s p → followsGen A' false τ p → (fun n => (p n).2.1) ∉ U)) ∧
          (∃ σ : A'.V → A'.V × C × A'.V,
            (∀ u, A'.isAlice u = true → σ u ∈ A'.edges ∧ (σ u).1 = u) ∧
            ∀ s : A'.V,
              (∀ p, isPlay A' s p → followsPos A' true σ p → (fun n => (p n).2.1) ∈ Uᶜ) ∨
              (∃ τ : List (A'.V × C × A'.V) → A'.V × C × A'.V,
                (∀ h u, (h = [] → u = s) → (∀ e, h.getLast? = some e → u = e.2.2) →
                  A'.isAlice u = false → τ h ∈ A'.edges ∧ (τ h).1 = u) ∧
                ∀ p, isPlay A' s p → followsGen A' false τ p → (fun n => (p n).2.1) ∉ Uᶜ))) →
        ∃ σ : A.V → A.V × C × A.V,
          (∀ u, A.isAlice u = true → σ u ∈ A.edges ∧ (σ u).1 = u) ∧
          ∀ s : A.V,
            (∀ p, isPlay A s p → followsPos A true σ p → (fun n => (p n).2.1) ∈ U) ∨
            (∃ τ : List (A.V × C × A.V) → A.V × C × A.V,
              (∀ h u, (h = [] → u = s) → (∀ e, h.getLast? = some e → u = e.2.2) →
                A.isAlice u = false → τ h ∈ A.edges ∧ (τ h).1 = u) ∧
              ∀ p, isPlay A s p → followsGen A false τ p → (fun n => (p n).2.1) ∉ U) := by
    intro U hUpi hUfm A hIH
    letI := A.fintypeV
    by_cases hbranch : ∃ v : A.V, A.isAlice v = true ∧ 2 ≤ (A.edges.filter fun e => e.1 = v).card
    · rcases hbranch with ⟨v, hvA, hdeg⟩
      have hne1 : (A.edges.filter fun e => e.1 = v).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne1 with ⟨e0, he0⟩
      let E₁ : Finset (A.V × C × A.V) := {e0}
      let E₂ : Finset (A.V × C × A.V) := (A.edges.filter fun e => e.1 = v).erase e0
      have hE₁_sub : E₁ ⊆ A.edges := by
        intro e he; rw [Finset.mem_singleton.mp he]; exact (Finset.mem_filter.mp he0).1
      have hE₂_sub : E₂ ⊆ A.edges := fun e he => (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).1
      have hE₂_ne : E₂.Nonempty := Finset.card_pos.mp (by
        simp only [E₂, Finset.card_erase_of_mem he0]; omega)
      have hE₁_src : ∀ e ∈ E₁, e.1 = v := fun e he => by
        rw [Finset.mem_singleton.mp he]; exact (Finset.mem_filter.mp he0).2
      have hE₂_src : ∀ e ∈ E₂, e.1 = v := fun e he => (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).2
      have hdisj : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e h1 h2 => by
        rw [Finset.mem_singleton.mp h1] at h2
        exact (Finset.mem_erase.mp h2).1 rfl
      have hcov : ∀ e ∈ A.edges, e.1 = v → e ∈ E₁ ∨ e ∈ E₂ := fun e he hv => by
        by_cases heq : e = e0
        · exact Or.inl (Finset.mem_singleton.mpr heq)
        · exact Or.inr (Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr ⟨he, hv⟩⟩)
      have hsub₁ : ∀ u : A.V, ∃ e ∈ A.edges \ E₂, e.1 = u := fun u => by
        by_cases huv : u = v
        · subst huv
          exact ⟨e0, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he0).1,
            Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self e0)⟩,
            (Finset.mem_filter.mp he0).2⟩
        · obtain ⟨e, he, he1⟩ := A.hasOut u
          exact ⟨e, Finset.mem_sdiff.mpr ⟨he, fun h => huv (by rw [← he1]; exact hE₂_src e h)⟩, he1⟩
      have hsub₂ : ∀ u : A.V, ∃ e ∈ A.edges \ E₁, e.1 = u := fun u => by
        by_cases huv : u = v
        · subst huv
          rcases hE₂_ne with ⟨e2, he2⟩
          exact ⟨e2, Finset.mem_sdiff.mpr ⟨hE₂_sub he2,
            Finset.disjoint_right.mp hdisj he2⟩, hE₂_src e2 he2⟩
        · obtain ⟨e, he, he1⟩ := A.hasOut u
          exact ⟨e, Finset.mem_sdiff.mpr ⟨he, fun h => huv (by rw [← he1]; exact hE₁_src e h)⟩, he1⟩
      let A₁ := subArena A (A.edges \ E₂) hsub₁
      let A₂ := subArena A (A.edges \ E₁) hsub₂
      have hlt₁ : A₁.edges.card < A.edges.card := by
        rcases hE₂_ne with ⟨e2, he2⟩
        exact Finset.card_lt_card (lt_of_le_of_ne Finset.sdiff_subset fun h =>
          (Finset.mem_sdiff.mp (h ▸ hE₂_sub he2)).2 he2)
      have hlt₂ : A₂.edges.card < A.edges.card :=
        Finset.card_lt_card (lt_of_le_of_ne Finset.sdiff_subset fun h =>
          (Finset.mem_sdiff.mp (h ▸ (Finset.mem_filter.mp he0).1)).2 (Finset.mem_singleton_self e0))
      -- Helper to peel a nonempty winning region from A₁ or A₂!
      have htry_peel : ∀ (E_del : Finset (A.V × C × A.V))
          (hE_src : ∀ e ∈ E_del, e.1 = v)
          (hsub : ∀ u : A.V, ∃ e ∈ A.edges \ E_del, e.1 = u)
          (σi : A.V → A.V × C × A.V)
          (hσi_val : ∀ u, A.isAlice u = true → σi u ∈ A.edges \ E_del ∧ (σi u).1 = u)
          (s0 : A.V)
          (hwin0 : ∀ p, isPlay (subArena A (A.edges \ E_del) hsub) s0 p →
            followsPos (subArena A (A.edges \ E_del) hsub) true σi p → (fun n => (p n).2.1) ∈ U),
          ∃ σ : A.V → A.V × C × A.V,
            (∀ u, A.isAlice u = true → σ u ∈ A.edges ∧ (σ u).1 = u) ∧
            ∀ s : A.V,
              (∀ p, isPlay A s p → followsPos A true σ p → (fun n => (p n).2.1) ∈ U) ∨
              (∃ τ : List (A.V × C × A.V) → A.V × C × A.V,
                (∀ h u, (h = [] → u = s) → (∀ e, h.getLast? = some e → u = e.2.2) →
                  A.isAlice u = false → τ h ∈ A.edges ∧ (τ h).1 = u) ∧
                ∀ p, isPlay A s p → followsGen A false τ p → (fun n => (p n).2.1) ∉ U) := by
        intro E_del hE_src hsub σi hσi_val s0 hwin0
        let Ai := subArena A (A.edges \ E_del) hsub
        let X : Finset A.V := Finset.univ.filter fun u =>
          ∀ p, isPlay Ai u p → followsPos Ai true σi p → (fun n => (p n).2.1) ∈ U
        have hX_ne : X.Nonempty := ⟨s0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwin0⟩⟩
        refine gz_peel U hUpi A σi X hX_ne
          (fun u _ hA => ⟨(Finset.mem_sdiff.mp (hσi_val u hA).1).1, (hσi_val u hA).2⟩)
          (fun u hu hA => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp hfp => ?_⟩
            let q : ℕ → A.V × C × A.V := fun n => match n with | 0 => σi u | m + 1 => p m
            have hq_play : isPlay Ai u q :=
              ⟨fun n => by cases n with | zero => exact (hσi_val u hA).1 | succ m => exact hp.1 m,
               (hσi_val u hA).2,
               fun n => by cases n with | zero => exact hp.2.1 | succ m => exact hp.2.2 m⟩
            have hq_fol : followsPos Ai true σi q := fun n hAn => by
              cases n with
              | zero =>
                change σi u = σi (q 0).1
                rw [show (q 0).1 = u from (hσi_val u hA).2]
              | succ m => exact hfp m hAn
            have hw := (Finset.mem_filter.mp hu).2 q hq_play hq_fol
            have h := (mem_W_of_tail hUpi (fun n => (q n).2.1) 1).mpr hw
            have hfun : (fun n => (q (1 + n)).2.1) = (fun n => (p n).2.1) := by
              funext n; simp [q, Nat.add_comm]
            rwa [hfun] at h)
          (fun u hu hA e he he1 => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp hfp => ?_⟩
            have he_in : e ∈ A.edges \ E_del :=
              Finset.mem_sdiff.mpr ⟨he, fun hE => by
                have : u = v := by rw [← he1]; exact hE_src e hE
                rw [this, hvA] at hA; cases hA⟩
            let q : ℕ → A.V × C × A.V := fun n => match n with | 0 => e | m + 1 => p m
            have hq_play : isPlay Ai u q :=
              ⟨fun n => by cases n with | zero => exact he_in | succ m => exact hp.1 m,
               he1,
               fun n => by cases n with | zero => exact hp.2.1 | succ m => exact hp.2.2 m⟩
            have hq_fol : followsPos Ai true σi q := fun n hAn => by
              cases n with
              | zero =>
                change A.isAlice (q 0).1 = true at hAn
                rw [show (q 0).1 = u from he1, hA] at hAn; cases hAn
              | succ m => exact hfp m hAn
            have hw := (Finset.mem_filter.mp hu).2 q hq_play hq_fol
            have h := (mem_W_of_tail hUpi (fun n => (q n).2.1) 1).mpr hw
            have hfun : (fun n => (q (1 + n)).2.1) = (fun n => (p n).2.1) := by
              funext n; simp [q, Nat.add_comm]
            rwa [hfun] at h)
          (fun s hs p hp hfp => by
            have hp_in : isPlay Ai s p := by
              refine ⟨fun n => Finset.mem_sdiff.mpr ⟨hp.1 n, fun hE => ?_⟩, hp.2.1, hp.2.2⟩
              have hv : (p n).1 = v := hE_src _ hE
              have hA : A.isAlice (p n).1 = true := by rw [hv, hvA]
              have hσn := hfp n hA
              rw [hσn] at hE
              exact (Finset.mem_sdiff.mp (hσi_val (p n).1 hA).1).2 hE
            exact (Finset.mem_filter.mp hs).2 p hp_in hfp)
          (fun A' hlt => (hIH A' hlt).1)
      obtain ⟨σ₁, hσ₁_val, hσ₁_dich⟩ := (hIH A₁ hlt₁).1
      obtain ⟨σ₂, hσ₂_val, hσ₂_dich⟩ := (hIH A₂ hlt₂).1
      by_cases h1 : ∃ s0 : A.V, ∀ p, isPlay A₁ s0 p → followsPos A₁ true σ₁ p → (fun n => (p n).2.1) ∈ U
      · rcases h1 with ⟨s0, hs0⟩
        exact htry_peel E₂ hE₂_src hsub₁ σ₁ hσ₁_val s0 hs0
      · by_cases h2 : ∃ s0 : A.V, ∀ p, isPlay A₂ s0 p → followsPos A₂ true σ₂ p → (fun n => (p n).2.1) ∈ U
        · rcases h2 with ⟨s0, hs0⟩
          exact htry_peel E₁ hE₁_src hsub₂ σ₂ hσ₂_val s0 hs0
        · -- Both A₁ and A₂ are everywhere won by Bob! Get Bob's positional τ₁, τ₂ via flipArena!
          push Not at h1 h2
          have hflip_lt₁ : (flipArena A₁).edges.card < A.edges.card := hlt₁
          have hflip_lt₂ : (flipArena A₂).edges.card < A.edges.card := hlt₂
          obtain ⟨τ₁, hτ₁_val, hτ₁_dich⟩ := (hIH (flipArena A₁) hflip_lt₁).2
          obtain ⟨τ₂, hτ₂_val, hτ₂_dich⟩ := (hIH (flipArena A₂) hflip_lt₂).2
          have hτ₁_win : ∀ s, ∀ p, isPlay A₁ s p → followsPos A₁ false τ₁ p → (fun n => (p n).2.1) ∈ Uᶜ := by
            intro s
            rcases hτ₁_dich s with hwin | ⟨σg, hσg_val, hσg_win⟩
            · intro p hp hfp
              exact hwin p hp (fun n hA => hfp n (by simpa [flipArena] using hA))
            · exfalso
              rcases hσ₁_dich s with hA1 | ⟨τg, hτg_val, hτg_win⟩
              · exact absurd hA1 (by rcases h1 s with ⟨p, hp, hfp, hnot⟩; exact fun h => hnot (h p hp hfp))
              · exact no_both_win A₁ U s σg τg
                  (fun h u h0 hl hA => hσg_val h u h0 hl (by simpa [flipArena] using hA))
                  hτg_val
                  (fun p hp hfp => by
                    have h := hσg_win p hp (fun n hA => hfp n (by simpa [flipArena] using hA))
                    simpa using h)
                  hτg_win
          have hτ₂_win : ∀ s, ∀ p, isPlay A₂ s p → followsPos A₂ false τ₂ p → (fun n => (p n).2.1) ∈ Uᶜ := by
            intro s
            rcases hτ₂_dich s with hwin | ⟨σg, hσg_val, hσg_win⟩
            · intro p hp hfp
              exact hwin p hp (fun n hA => hfp n (by simpa [flipArena] using hA))
            · exfalso
              rcases hσ₂_dich s with hA2 | ⟨τg, hτg_val, hτg_win⟩
              · exact absurd hA2 (by rcases h2 s with ⟨p, hp, hfp, hnot⟩; exact fun h => hnot (h p hp hfp))
              · exact no_both_win A₂ U s σg τg
                  (fun h u h0 hl hA => hσg_val h u h0 hl (by simpa [flipArena] using hA))
                  hτg_val
                  (fun p hp hfp => by
                    have h := hσg_win p hp (fun n hA => hfp n (by simpa [flipArena] using hA))
                    simpa using h)
                  hτg_win
          let σ_any : A.V → A.V × C × A.V := fun u => Classical.choose (A.hasOut u)
          refine ⟨σ_any, fun u _ => Classical.choose_spec (A.hasOut u), fun s => Or.inr ?_⟩
          exact gz_switch U hUpi hUfm A v hvA E₁ E₂ hE₁_sub hE₂_sub hE₁_src hE₂_src hdisj hcov
            hsub₁ hsub₂ τ₁ τ₂
            (fun u hA => hτ₁_val u (by dsimp only [flipArena]; rw [hA]; rfl))
            (fun u hA => hτ₂_val u (by dsimp only [flipArena]; rw [hA]; rfl))
            hτ₁_win hτ₂_win s
    · -- Every Alice vertex has out-degree 1: unique positional σ!
      push Not at hbranch
      have huniq : ∀ u : A.V, A.isAlice u = true → ∀ e₁ ∈ A.edges, ∀ e₂ ∈ A.edges, e₁.1 = u → e₂.1 = u → e₁ = e₂ := by
        intro u hA e1 he1 e2 he2 h1 h2
        have hlt2 : (A.edges.filter fun e => e.1 = u).card < 2 := hbranch u hA
        exact Finset.card_le_one.mp (Nat.le_of_lt_succ hlt2)
          e1 (Finset.mem_filter.mpr ⟨he1, h1⟩)
          e2 (Finset.mem_filter.mpr ⟨he2, h2⟩)
      let σ : A.V → A.V × C × A.V := fun u => Classical.choose (A.hasOut u)
      refine ⟨σ, fun u _ => Classical.choose_spec (A.hasOut u), fun s => ?_⟩
      by_cases hwin : ∀ p, isPlay A s p → followsPos A true σ p → (fun n => (p n).2.1) ∈ U
      · exact Or.inl hwin
      · right
        push Not at hwin
        rcases hwin with ⟨p0, hp0, hfp0, hnot⟩
        let τ : List (A.V × C × A.V) → A.V × C × A.V := fun h =>
          let u : A.V := match h.getLast? with | none => s | some e => e.2.2
          if h.length = h.length ∧ h = (List.range h.length).map p0 then p0 h.length
          else Classical.choose (A.hasOut u)
        refine ⟨τ, ?_, ?_⟩
        · intro h u h0 hlast hA
          have hu_eq : (match h.getLast? with | none => s | some e => e.2.2) = u := by
            cases hgl : h.getLast? with
            | none => exact (h0 (List.getLast?_eq_none_iff.mp hgl)).symm
            | some e => exact (hlast e hgl).symm
          dsimp only [τ]; rw [hu_eq]
          split_ifs with heq
          · refine ⟨hp0.1 h.length, ?_⟩
            cases hn : h.length with
            | zero =>
              have : h = [] := List.eq_nil_of_length_eq_zero hn
              rw [hp0.2.1, h0 this]
            | succ m =>
              have hgl : h.getLast? = some (p0 m) := by
                rw [heq.2, hn, List.range_succ, List.map_append, List.map_singleton]; simp
              rw [hlast (p0 m) hgl, hp0.2.2 m]
          · exact Classical.choose_spec (A.hasOut u)
        · intro p hp hft
          have hEq : p = p0 := by
            funext n
            induction n using Nat.strongRecOn with
            | ind n ih =>
              have hsrc : (p n).1 = (p0 n).1 := by
                cases n with
                | zero => rw [hp.2.1, hp0.2.1]
                | succ m => rw [hp.2.2 m, hp0.2.2 m, ih m (Nat.lt_succ_self m)]
              cases hA : A.isAlice (p n).1 with
              | true => exact huniq (p n).1 hA (p n) (hp.1 n) (p0 n) (hp0.1 n) rfl hsrc.symm
              | false =>
                have hmap : (List.range n).map p = (List.range n).map p0 :=
                  List.map_congr_left fun i hi => ih i (List.mem_range.mp hi)
                have hpn := hft n hA
                dsimp only [τ] at hpn
                rw [hmap] at hpn
                simpa using hpn
          rwa [hEq]
  -- Now prove gz_both by strong induction on m!
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro A hle
    have hIH : ∀ A' : Arena C, A'.edges.card < A.edges.card → _ := fun A' hlt =>
      ih A'.edges.card (lt_of_lt_of_le hlt hle) A' le_rfl
    obtain ⟨hWpi, hWfm⟩ := fairlyMixing_compl hpi hfm
    exact ⟨hstep_one W hpi hfm A hIH,
           hstep_one Wᶜ hWpi hWfm A (fun A' hlt => by
             obtain ⟨a, b⟩ := hIH A' hlt
             exact ⟨b, by rwa [compl_compl]⟩)⟩

private theorem part3_gz :
    ∀ (C : Type) [Fintype C] (W : Set (ℕ → C)),
      prefixIndep W → fairlyMixing W → biPositional W := by
  intro C _ W hpi hfm
  exact ⟨fun A => (gz_both W hpi hfm A.edges.card A le_rfl).1,
         fun A => (gz_both W hpi hfm A.edges.card A le_rfl).2⟩

/-! ### Part 4: Theorem 4 (energy conditions over totally ordered groups) -/

private lemma streamPrefix_append_slice {C G : Type} [Monoid G] (val : C → G) (α : ℕ → C)
    {i j : ℕ} (hij : i ≤ j) :
    streamPrefix val α i * ((slice α i j).map val).prod = streamPrefix val α j := by
  simp only [streamPrefix, ← List.prod_append]
  congr 2
  have : List.range i ++ (List.range (j - i)).map (fun t => i + t) = List.range j := by
    apply List.ext_getElem
    · simp; omega
    · intro t h1 h2
      simp only [List.getElem_range]
      by_cases ht : t < i
      · rw [List.getElem_append_left (by simp [ht])]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  have h1 : (List.range i).map (fun t => val (α t)) = (List.range i).map (val ∘ α) := rfl
  have h2 : (slice α i j).map val = ((List.range (j - i)).map (fun t => i + t)).map (val ∘ α) := by
    simp [slice, List.map_map, Function.comp_def]
  rw [h1, h2, ← List.map_append, this]; rfl

private theorem part4_etog :
    ∀ (C G : Type) [Fintype C] [Group G] [LinearOrder G]
      [MulLeftStrictMono G] [MulRightMono G] (val : C → G),
      prefixIndep (energyCond val) ∧
      fairlyMixing (energyCond val) ∧
      biPositional (energyCond val) := by
  intro C G _ _ _ _ _ val
  have : MulLeftMono G := mulLeftMono_of_mulLeftStrictMono G
  let P : Set (List C) := {w | w ≠ [] ∧ (w.map val).prod < 1}
  have hP_ne : ∀ w ∈ P, w ≠ [] := fun _ h => h.1
  have hP_concat : ∀ u ∈ P, ∀ v ∈ P, u ++ v ∈ P := fun u hu v hv => by
    refine ⟨List.append_ne_nil_of_left_ne_nil hu.1 v, ?_⟩
    rw [List.map_append, List.prod_append]
    have h1 : (u.map val).prod * (v.map val).prod < (u.map val).prod * 1 := mul_lt_mul_right hv.2 _
    rw [mul_one] at h1
    exact h1.trans hu.2
  have hP_concat_not : ∀ u v : List C, u ≠ [] → v ≠ [] → u ∉ P → v ∉ P → u ++ v ∉ P := by
    intro u v hu hv hnu hnv ⟨_, hlt⟩
    have h1 : 1 ≤ (u.map val).prod := by
      by_contra h; push Not at h; exact hnu ⟨hu, h⟩
    have h2 : 1 ≤ (v.map val).prod := by
      by_contra h; push Not at h; exact hnv ⟨hv, h⟩
    rw [List.map_append, List.prod_append] at hlt
    have hge : 1 ≤ (u.map val).prod * (v.map val).prod :=
      h1.trans (by simpa using mul_le_mul_right h2 (u.map val).prod)
    exact not_lt_of_ge hge hlt
  have hP_shift : ∀ u v : List C, u ++ v ∈ P → v ++ u ∈ P := by
    intro u v ⟨hne, hlt⟩
    have hne' : v ++ u ≠ [] := by
      intro h; apply hne
      rcases List.append_eq_nil_iff.mp h with ⟨hv, hu⟩
      simp [hu, hv]
    refine ⟨hne', ?_⟩
    rw [List.map_append, List.prod_append] at hlt ⊢
    set a := (u.map val).prod
    set b := (v.map val).prod
    have h1 : a⁻¹ * (a * b) * a < a⁻¹ * 1 * a := by
      have hmid : a⁻¹ * (a * b) < a⁻¹ * 1 := mul_lt_mul_right hlt a⁻¹
      have hle : a⁻¹ * (a * b) * a ≤ a⁻¹ * 1 * a := mul_le_mul_left hmid.le a
      refine lt_of_le_of_ne hle fun heq => hmid.ne (mul_right_cancel heq)
    simpa [mul_assoc] using h1
  have hEq : energyCond val = wordOmega P := by
    ext α
    simp only [energyCond, wordOmega, Set.mem_ofPred_eq, P]
    constructor
    · rintro ⟨f, hf, hanti⟩
      refine ⟨f, hf, fun k => ⟨?_, ?_⟩⟩
      · intro h; have := congrArg List.length h
        simp only [slice_length, List.length_nil] at this
        have hlt : f k < f (k + 1) := hf (Nat.lt_succ_self k); omega
      · have hlt : streamPrefix val α (f (k + 1)) < streamPrefix val α (f k) :=
          hanti (Nat.lt_succ_self k)
        have hmul := streamPrefix_append_slice val α (hf (Nat.lt_succ_self k)).le
        rw [← hmul] at hlt
        have := mul_lt_mul_right hlt (streamPrefix val α (f k))⁻¹
        simpa [mul_assoc] using this
    · rintro ⟨f, hf, hP⟩
      refine ⟨f, hf, strictAnti_nat_of_succ_lt fun k => ?_⟩
      have hmul := streamPrefix_append_slice val α (hf (Nat.lt_succ_self k)).le
      have hlt : ((slice α (f k) (f (k + 1))).map val).prod < 1 := (hP k).2
      rw [← hmul]
      simpa using mul_lt_mul_right hlt (streamPrefix val α (f k))
  rw [hEq]
  obtain ⟨hpi, _, hfm⟩ := part2_prop7 C P hP_ne hP_concat hP_concat_not hP_shift
  exact ⟨hpi, hfm, part3_gz C (wordOmega P) hpi hfm⟩

/-! ### Part 5: Explicit non-abelian bi-ordered group U and refutation of Kopczynski's conjecture -/

private structure U where
  coeff : List Bool → ℤ
  coeff_nil : coeff [] = 1

private lemma U.ext' {f g : U} (h : ∀ w, f.coeff w = g.coeff w) : f = g := by
  cases f; cases g; simp only [U.mk.injEq]; exact funext h

private def uMul (f g : U) : U :=
  { coeff := fun w => ∑ i ∈ Finset.range (w.length + 1), f.coeff (w.take i) * g.coeff (w.drop i)
    coeff_nil := by simp [f.coeff_nil, g.coeff_nil] }

private def uOne : U :=
  { coeff := fun w => if w = [] then 1 else 0
    coeff_nil := by simp }

private def uInvAux (f : List Bool → ℤ) : ℕ → List Bool → ℤ
  | 0, _ => 1
  | n + 1, w =>
    if w = [] then 1
    else - ∑ i ∈ Finset.Icc 1 w.length, f (w.take i) * uInvAux f n (w.drop i)

private lemma uInvAux_congr (f : List Bool → ℤ) :
    ∀ (m n : ℕ) (w : List Bool), w.length ≤ m → w.length ≤ n → uInvAux f m w = uInvAux f n w := by
  intro m
  induction m with
  | zero =>
    intro n w hm hn
    have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hm)
    subst hw
    cases n <;> simp [uInvAux]
  | succ m ih =>
    intro n w hm hn
    cases n with
    | zero =>
      have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn)
      subst hw; simp [uInvAux]
    | succ n =>
      by_cases hw : w = []
      · simp [uInvAux, hw]
      · simp only [uInvAux, if_neg hw]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        congr 1
        exact ih n (w.drop i) (by simp; omega) (by simp; omega)

private def uInv (f : U) : U :=
  { coeff := fun w => uInvAux f.coeff w.length w
    coeff_nil := by simp [uInvAux] }

private lemma uMul_assoc (f g h : U) : uMul (uMul f g) h = uMul f (uMul g h) := by
  apply U.ext'; intro w
  -- Both sides equal sum over triples (i, j) with i + j ≤ w.length
  have hL : (uMul (uMul f g) h).coeff w =
      ∑ p ∈ (Finset.range (w.length + 1)).sigma (fun k => Finset.range (k + 1)),
        f.coeff (w.take p.2) * g.coeff ((w.take p.1).drop p.2) * h.coeff (w.drop p.1) := by
    simp only [uMul, Finset.sum_mul, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ w.length := by have := Finset.mem_range.mp hk; omega
    have hlen : (w.take k).length = k := List.length_take_of_le hk_le
    rw [hlen]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ k := by have := Finset.mem_range.mp hj; omega
    rw [List.take_take, Nat.min_eq_left hj_le]
  have hR : (uMul f (uMul g h)).coeff w =
      ∑ q ∈ (Finset.range (w.length + 1)).sigma (fun i => Finset.range (w.length - i + 1)),
        f.coeff (w.take q.1) * g.coeff ((w.drop q.1).take q.2) * h.coeff (w.drop (q.1 + q.2)) := by
    simp only [uMul, Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ w.length := by have := Finset.mem_range.mp hi; omega
    rw [List.length_drop]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.drop_drop, mul_assoc]
  rw [hL, hR]
  refine Finset.sum_nbij (fun p => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · rintro ⟨k1, j1⟩ hp1 ⟨k2, j2⟩ hp2 heq
    have h1 : k1 < w.length + 1 ∧ j1 < k1 + 1 := by simpa [Finset.mem_sigma, Finset.mem_range] using hp1
    have h2 : k2 < w.length + 1 ∧ j2 < k2 + 1 := by simpa [Finset.mem_sigma, Finset.mem_range] using hp2
    have hfst : j1 = j2 := congrArg Sigma.fst heq
    subst hfst
    have hsnd : k1 - j1 = k2 - j1 := by
      have := congrArg Sigma.snd heq; simpa using this
    have hk_eq : k1 = k2 := by omega
    subst hk_eq; rfl
  · rintro ⟨i, j⟩ hq
    have hq' : i < w.length + 1 ∧ j < w.length - i + 1 := by simpa [Finset.mem_sigma, Finset.mem_range] using hq
    refine ⟨⟨i + j, i⟩, ?_, by simp⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩
  · rintro ⟨k, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hdrop : (w.take k).drop j = (w.drop j).take (k - j) := by
      rw [List.drop_take]
    rw [hdrop, show j + (k - j) = k by omega]

private lemma uOne_mul (f : U) : uMul uOne f = f := by
  apply U.ext'; intro w
  simp only [uMul, uOne]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    have : w.take i ≠ [] := fun h => by
      have := congrArg List.length h
      simp at this
      have hmin : min i w.length = 0 := by simpa using this
      have hi1 : 1 ≤ i := Nat.pos_of_ne_zero (by omega)
      have hwl : i ≤ w.length := by have := Finset.mem_range.mp ‹i ∈ Finset.range (w.length + 1)›; omega
      omega
    simp [this]
  · intro h; simp at h

private lemma uMul_one (f : U) : uMul f uOne = f := by
  apply U.ext'; intro w
  simp only [uMul, uOne]
  rw [Finset.sum_eq_single w.length]
  · simp
  · intro i hi hne
    have hlt : i < w.length := by have := Finset.mem_range.mp hi; omega
    have : w.drop i ≠ [] := fun h => by
      have := congrArg List.length h
      simp at this; omega
    simp [this]
  · intro h; simp at h

private lemma uMul_inv (f : U) : uMul f (uInv f) = uOne := by
  apply U.ext'; intro w
  by_cases hw : w = []
  · subst hw; simp [uMul, uOne, f.coeff_nil, (uInv f).coeff_nil]
  · simp only [uMul, uOne, if_neg hw]
    have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
    rw [show Finset.range (w.length + 1) = insert 0 (Finset.Icc 1 w.length) by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp)]
    simp only [List.take_zero, f.coeff_nil, one_mul, List.drop_zero]
    have hinv_w : (uInv f).coeff w =
        - ∑ i ∈ Finset.Icc 1 w.length, f.coeff (w.take i) * (uInv f).coeff (w.drop i) := by
      have hw_len : w.length = (w.length - 1) + 1 := by omega
      change uInvAux f.coeff w.length w = _
      conv_lhs => rw [hw_len]
      simp only [uInvAux, if_neg hw]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      congr 1
      exact uInvAux_congr f.coeff (w.length - 1) (w.drop i).length (w.drop i)
        (by simp; omega) le_rfl
    rw [hinv_w, neg_add_cancel]

private instance : Group U :=
  { mul := uMul
    one := uOne
    inv := uInv
    mul_assoc := uMul_assoc
    one_mul := uOne_mul
    mul_one := uMul_one
    inv_mul_cancel := fun f => by
      have h1 : uMul f (uInv f) = uOne := uMul_inv f
      have h2 : uMul (uInv f) (uInv (uInv f)) = uOne := uMul_inv (uInv f)
      calc uMul (uInv f) f
          = uMul (uInv f) (uMul f uOne) := by rw [uMul_one]
        _ = uMul (uInv f) (uMul f (uMul (uInv f) (uInv (uInv f)))) := by rw [h2]
        _ = uMul (uInv f) (uMul (uMul f (uInv f)) (uInv (uInv f))) := by rw [← uMul_assoc f]
        _ = uMul (uInv f) (uMul uOne (uInv (uInv f))) := by rw [h1]
        _ = uMul (uInv f) (uInv (uInv f)) := by rw [uOne_mul]
        _ = uOne := h2 }

-- Shortlex encoding of List Bool into ℕ
private def binVal : List Bool → ℕ
  | [] => 0
  | b :: t => (if b then 1 else 0) * 2 ^ t.length + binVal t

private lemma binVal_lt (w : List Bool) : binVal w < 2 ^ w.length := by
  induction w with
  | nil => simp [binVal]
  | cons b t ih =>
    simp only [binVal, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private def wordCode (w : List Bool) : ℕ := 2 ^ w.length - 1 + binVal w

private lemma wordCode_lt_of_len_lt {u v : List Bool} (h : u.length < v.length) :
    wordCode u < wordCode v := by
  simp only [wordCode]
  have h1 := binVal_lt u
  have h2 : 2 ^ u.length ≤ 2 ^ (v.length - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ v.length = 2 * 2 ^ (v.length - 1) := by
    have hv : v.length = (v.length - 1) + 1 := by omega
    calc 2 ^ v.length = 2 ^ ((v.length - 1) + 1) := congrArg (2 ^ ·) hv
      _ = 2 ^ (v.length - 1) * 2 := pow_succ 2 _
      _ = 2 * 2 ^ (v.length - 1) := mul_comm _ _
  have hpos : 0 < 2 ^ u.length := Nat.pos_of_ne_zero (by positivity)
  omega

private lemma binVal_inj_of_len_eq : ∀ (u v : List Bool),
    u.length = v.length → binVal u = binVal v → u = v
  | [], [], _, _ => rfl
  | a :: ta, b :: tb, hlen, hbin => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [binVal, hlen] at hbin
    have ha := binVal_lt ta
    have hb := binVal_lt tb
    rw [hlen] at ha
    have hab : a = b := by
      cases a <;> cases b <;> simp at hbin
      · rfl
      · exfalso; linarith
      · exfalso; linarith
      · rfl
    subst hab
    have ht : binVal ta = binVal tb := by
      cases a <;> simp at hbin <;> linarith
    exact congrArg (List.cons _) (binVal_inj_of_len_eq ta tb hlen ht)

private lemma wordCode_inj : Function.Injective wordCode := by
  intro u v h
  have hlen : u.length = v.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd h (wordCode_lt_of_len_lt hlt).ne
    · exact absurd h (wordCode_lt_of_len_lt hgt).ne'
  have hbin : binVal u = binVal v := by simp only [wordCode, hlen] at h; omega
  exact binVal_inj_of_len_eq u v hlen hbin

private noncomputable def wordDecode : ℕ → List Bool := fun n =>
  if h : ∃ w : List Bool, wordCode w = n then Classical.choose h else []

private lemma wordCode_wordDecode {n : ℕ} (h : ∃ w : List Bool, wordCode w = n) :
    wordCode (wordDecode n) = n := by
  simp only [wordDecode, dif_pos h]
  exact Classical.choose_spec h

private lemma wordCode_exists (n : ℕ) : ∃ w : List Bool, wordCode w = n := by
  have hlen_ex : ∃ L : ℕ, n < 2 ^ (L + 1) - 1 := by
    refine ⟨n, ?_⟩
    have : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    omega
  let L := Nat.find hlen_ex
  have hlt : n < 2 ^ (L + 1) - 1 := Nat.find_spec hlen_ex
  have hge : 2 ^ L - 1 ≤ n := by
    cases hL : L with
    | zero => simp
    | succ m =>
      have := Nat.find_min hlen_ex (by omega : m < L)
      omega
  have hmake : ∀ (k r : ℕ), r < 2 ^ k → ∃ w : List Bool, w.length = k ∧ binVal w = r := by
    intro k
    induction k with
    | zero =>
      intro r hr; refine ⟨[], rfl, ?_⟩; simp [binVal]; omega
    | succ k ih =>
      intro r hr
      by_cases hhi : r < 2 ^ k
      · obtain ⟨t, htl, htb⟩ := ih r hhi
        exact ⟨false :: t, by simp [htl], by simp [binVal, htb]⟩
      · obtain ⟨t, htl, htb⟩ := ih (r - 2 ^ k) (by rw [pow_succ] at hr; omega)
        exact ⟨true :: t, by simp [htl], by simp [binVal, htl, htb]; omega⟩
  have hrem_lt : n - (2 ^ L - 1) < 2 ^ L := by
    rw [pow_succ] at hlt; omega
  obtain ⟨w, hwl, hwb⟩ := hmake L (n - (2 ^ L - 1)) hrem_lt
  exact ⟨w, by simp [wordCode, hwl, hwb]; omega⟩

private def uLt (f g : U) : Prop :=
  ∃ w : List Bool, f.coeff w < g.coeff w ∧ ∀ v : List Bool, wordCode v < wordCode w → f.coeff v = g.coeff v

private lemma uLt_first_diff {f g : U} (hne : f ≠ g) :
    uLt f g ∨ uLt g f := by
  have hex : ∃ n : ℕ, f.coeff (wordDecode n) ≠ g.coeff (wordDecode n) := by
    by_contra hall; push Not at hall
    apply hne; apply U.ext'; intro w
    have := hall (wordCode w)
    have hdec : wordDecode (wordCode w) = w := wordCode_inj (wordCode_wordDecode (wordCode_exists (wordCode w)))
    rwa [hdec] at this
  let n0 := Nat.find hex
  let w0 := wordDecode n0
  have hn0_ne : f.coeff w0 ≠ g.coeff w0 := Nat.find_spec hex
  have hn0_eq : ∀ v, wordCode v < wordCode w0 → f.coeff v = g.coeff v := by
    intro v hv
    have hw0_code : wordCode w0 = n0 := wordCode_wordDecode (wordCode_exists n0)
    rw [hw0_code] at hv
    have := not_not.mp (Nat.find_min hex hv)
    have hdec : wordDecode (wordCode v) = v := wordCode_inj (wordCode_wordDecode (wordCode_exists (wordCode v)))
    rwa [hdec] at this
  rcases lt_or_gt_of_ne hn0_ne with hlt | hgt
  · exact Or.inl ⟨w0, hlt, hn0_eq⟩
  · exact Or.inr ⟨w0, hgt, fun v hv => (hn0_eq v hv).symm⟩

private lemma uLt_irrefl (f : U) : ¬ uLt f f := fun ⟨_, h, _⟩ => lt_irrefl _ h

private lemma uLt_trans {f g h : U} (h1 : uLt f g) (h2 : uLt g h) : uLt f h := by
  rcases h1 with ⟨w1, hlt1, heq1⟩
  rcases h2 with ⟨w2, hlt2, heq2⟩
  rcases lt_trichotomy (wordCode w1) (wordCode w2) with hlt | heq | hgt
  · refine ⟨w1, by rw [← heq2 w1 hlt]; exact hlt1,
      fun v hv => (heq1 v hv).trans (heq2 v (hv.trans hlt))⟩
  · have hw : w1 = w2 := wordCode_inj heq
    subst hw
    exact ⟨w1, hlt1.trans hlt2, fun v hv => (heq1 v hv).trans (heq2 v hv)⟩
  · refine ⟨w2, by rw [heq1 w2 hgt]; exact hlt2,
      fun v hv => (heq1 v (hv.trans hgt)).trans (heq2 v hv)⟩

private noncomputable instance : LinearOrder U :=
  { le := fun f g => f = g ∨ uLt f g
    lt := uLt
    le_refl := fun _ => Or.inl rfl
    le_trans := fun a b c h1 h2 => by
      rcases h1 with rfl | h1
      · exact h2
      · rcases h2 with rfl | h2
        · exact Or.inr h1
        · exact Or.inr (uLt_trans h1 h2)
    lt_iff_le_not_ge := fun a b => by
      constructor
      · intro h
        refine ⟨Or.inr h, ?_⟩
        rintro (rfl | hba)
        · exact uLt_irrefl _ h
        · exact uLt_irrefl _ (uLt_trans h hba)
      · rintro ⟨rfl | hab, hn⟩
        · exact absurd (Or.inl rfl) hn
        · exact hab
    le_antisymm := fun a b h1 h2 => by
      rcases h1 with rfl | h1
      · rfl
      · rcases h2 with rfl | h2
        · rfl
        · exact absurd (uLt_trans h1 h2) (uLt_irrefl a)
    le_total := fun a b => by
      by_cases h : a = b
      · exact Or.inl (Or.inl h)
      · rcases uLt_first_diff h with hab | hba
        · exact Or.inl (Or.inr hab)
        · exact Or.inr (Or.inr hba)
    toDecidableLE := Classical.decRel _ }

private instance : MulLeftStrictMono U where
  elim c a b hab := by
    rcases hab with ⟨w, hlt, heq⟩
    refine ⟨w, ?_, ?_⟩
    · show (uMul c a).coeff w < (uMul c b).coeff w
      simp only [uMul]
      rw [show Finset.range (w.length + 1) = insert 0 (Finset.Icc 1 w.length) by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [List.take_zero, c.coeff_nil, one_mul, List.drop_zero]
      have hrest : (∑ i ∈ Finset.Icc 1 w.length, c.coeff (w.take i) * a.coeff (w.drop i)) =
          ∑ i ∈ Finset.Icc 1 w.length, c.coeff (w.take i) * b.coeff (w.drop i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hpos : 0 < w.length := by have := (Finset.mem_Icc.mp hi).2; omega
        rw [heq (w.drop i) (wordCode_lt_of_len_lt (by simp; omega))]
      rw [hrest]; linarith
    · intro v hv
      show (uMul c a).coeff v = (uMul c b).coeff v
      simp only [uMul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      by_cases hi : i = 0
      · subst hi; simp [heq v hv]
      · exact heq (v.drop i) (by
          by_cases hlen : v.length < w.length
          · exact wordCode_lt_of_len_lt (by simp; omega)
          · have hvl : v.length = w.length := by
              by_contra hne
              have : w.length < v.length := by omega
              exact not_lt_of_ge (wordCode_lt_of_len_lt this).le hv
            exact wordCode_lt_of_len_lt (by
              rw [List.length_drop]; have hpos : 0 < i := Nat.pos_of_ne_zero hi
              have : v.length = w.length := hvl
              rw [this]
              by_cases hw0 : w.length = 0
              · exfalso; have hwl0 : w.length = 0 := hw0
                have hvl0 : v.length = 0 := hvl.trans hwl0
                have hw_nil : w = [] := List.eq_nil_of_length_eq_zero hwl0
                have hv_nil : v = [] := List.eq_nil_of_length_eq_zero hvl0
                rw [hw_nil, hv_nil] at hv; exact lt_irrefl _ hv
              · omega))

private lemma u_mul_right_strict {a b c : U} (hab : a < b) : a * c < b * c := by
  rcases hab with ⟨w, hlt, heq⟩
  refine ⟨w, ?_, ?_⟩
  · show (uMul a c).coeff w < (uMul b c).coeff w
    simp only [uMul]
    rw [show Finset.range (w.length + 1) = insert w.length (Finset.range w.length) by
      ext i; simp only [Finset.mem_range, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [List.take_length, List.drop_length, c.coeff_nil, mul_one]
    have hrest : (∑ i ∈ Finset.range w.length, a.coeff (w.take i) * c.coeff (w.drop i)) =
        ∑ i ∈ Finset.range w.length, b.coeff (w.take i) * c.coeff (w.drop i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < w.length := Finset.mem_range.mp hi
      rw [heq (w.take i) (wordCode_lt_of_len_lt (by simp [hilt]))]
    rw [hrest]; linarith
  · intro v hv
    show (uMul a c).coeff v = (uMul b c).coeff v
    simp only [uMul]
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    have hile : i ≤ v.length := by have := Finset.mem_range.mp hi; omega
    by_cases hlen : i = v.length
    · subst hlen; simp [heq v hv]
    · have hvl_le : v.length ≤ w.length := by
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge (wordCode_lt_of_len_lt hgt).le hv
      exact heq (v.take i) (wordCode_lt_of_len_lt (by simp; omega))

private instance : MulRightMono U where
  elim c a b hab := by
    rcases lt_or_eq_of_le hab with h | rfl
    · exact (u_mul_right_strict h).le
    · exact le_rfl

-- Generators a = 1 + X, b = 1 + Y and their inverses
private def genA : U :=
  { coeff := fun w => if w = [] then 1 else if w = [false] then 1 else 0
    coeff_nil := by simp }

private def genB : U :=
  { coeff := fun w => if w = [] then 1 else if w = [true] then 1 else 0
    coeff_nil := by simp }

private def genAinv : U :=
  { coeff := fun w => if w.all (fun b => !b) then (-1 : ℤ) ^ w.length else 0
    coeff_nil := by simp }

private def genBinv : U :=
  { coeff := fun w => if w.all (fun b => b) then (-1 : ℤ) ^ w.length else 0
    coeff_nil := by simp }

private lemma genA_mul_inv : genA * genAinv = 1 := by
  apply U.ext'; intro w
  change (uMul genA genAinv).coeff w = uOne.coeff w
  by_cases hw : w = []
  · subst hw; simp [uMul, genA, genAinv, uOne]
  · simp only [uMul, uOne, if_neg hw]
    have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
    rw [show Finset.range (w.length + 1) = insert 0 (insert 1 (Finset.Icc 2 w.length)) by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hrest : ∑ i ∈ Finset.Icc 2 w.length, genA.coeff (w.take i) * genAinv.coeff (w.drop i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have hlen : (w.take i).length ≥ 2 := by have := (Finset.mem_Icc.mp hi).2; simp; omega
      have hne0 : w.take i ≠ [] := fun h => by rw [h] at hlen; simp at hlen
      have hne1 : w.take i ≠ [false] := fun h => by rw [h] at hlen; simp at hlen
      simp [genA, hne0, hne1]
    rw [hrest, add_zero]
    cases w with
    | nil => exact absurd rfl hw
    | cons b t =>
      cases b with
      | false =>
        simp only [List.take_zero, List.drop_zero, genA, genAinv, List.take_succ_cons,
          List.drop_succ_cons, List.all_cons, Bool.not_false, Bool.true_and, List.length_cons,
          ↓reduceIte, one_mul, pow_succ, List.cons_ne_self]
        split_ifs <;> ring
      | true =>
        simp [genA, genAinv]

private lemma genB_mul_inv : genB * genBinv = 1 := by
  apply U.ext'; intro w
  change (uMul genB genBinv).coeff w = uOne.coeff w
  by_cases hw : w = []
  · subst hw; simp [uMul, genB, genBinv, uOne]
  · simp only [uMul, uOne, if_neg hw]
    have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
    rw [show Finset.range (w.length + 1) = insert 0 (insert 1 (Finset.Icc 2 w.length)) by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hrest : ∑ i ∈ Finset.Icc 2 w.length, genB.coeff (w.take i) * genBinv.coeff (w.drop i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have hlen : (w.take i).length ≥ 2 := by have := (Finset.mem_Icc.mp hi).2; simp; omega
      have hne0 : w.take i ≠ [] := fun h => by rw [h] at hlen; simp at hlen
      have hne1 : w.take i ≠ [true] := fun h => by rw [h] at hlen; simp at hlen
      simp [genB, hne0, hne1]
    rw [hrest, add_zero]
    cases w with
    | nil => exact absurd rfl hw
    | cons b t =>
      cases b with
      | true =>
        simp only [List.take_zero, List.drop_zero, genB, genBinv, List.take_succ_cons,
          List.drop_succ_cons, List.all_cons, Bool.true_and, List.length_cons,
          ↓reduceIte, one_mul, pow_succ]
        split_ifs <;> ring
      | false =>
        simp [genB, genBinv]

private lemma genA_inv_eq : genA⁻¹ = genAinv := (eq_inv_of_mul_eq_one_right genA_mul_inv).symm
private lemma genB_inv_eq : genB⁻¹ = genBinv := (eq_inv_of_mul_eq_one_right genB_mul_inv).symm

-- Alternating-run count for proving prefixes a^{±1} b^{±1} a^{±1} b^{±1} ... are pairwise distinct!
private def blocks : List Bool → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: t => (if a = b then 0 else 1) + blocks (b :: t)

private def altWord : Bool → ℕ → List Bool
  | _, 0 => []
  | b, n + 1 => b :: altWord (!b) n

private lemma altWord_concat (b : Bool) (k : ℕ) :
    altWord b (k + 1) = altWord b k ++ [if k % 2 = 0 then b else !b] := by
  induction k generalizing b with
  | zero => simp [altWord]
  | succ k ih =>
    change b :: altWord (!b) (k + 1) = b :: altWord (!b) k ++ [if (k + 1) % 2 = 0 then b else !b]
    rw [ih (!b), List.cons_append]
    congr 2
    by_cases h : k % 2 = 0
    · have : (k + 1) % 2 ≠ 0 := by omega
      simp [h, this]
    · have : (k + 1) % 2 = 0 := by omega
      simp [h, this]

private lemma blocks_altWord (b : Bool) (k : ℕ) : blocks (altWord b k) = k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simp [altWord, blocks]
    | succ k =>
      simp only [altWord, blocks, show b ≠ !b by cases b <;> decide, ↓reduceIte]
      have := ih (!b); simp only [altWord] at this; omega

private lemma blocks_append_le (u v : List Bool) : blocks (u ++ v) ≤ blocks u + blocks v := by
  induction u with
  | nil => simp [blocks]
  | cons a t ih =>
    cases t with
    | nil =>
      cases v with
      | nil => simp [blocks]
      | cons b s =>
        simp only [List.singleton_append, blocks]
        split_ifs <;> omega
    | cons b s =>
      simp only [List.cons_append, blocks] at ih ⊢
      omega

private lemma blocks_all_const (c : Bool) (v : List Bool) (h : v.all (fun b => b == c) = true) :
    blocks v ≤ 1 := by
  induction v with
  | nil => simp [blocks]
  | cons a t ih =>
    cases t with
    | nil => simp [blocks]
    | cons b s =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      simp only [blocks, h.1, h.2.1, ↓reduceIte, zero_add]
      have h2 : (b :: s).all (fun x => x == c) = true := by
        simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq]; exact h.2
      have hres := ih h2
      rw [h.2.1] at hres
      exact hres

private lemma altWord_length (b : Bool) (m : ℕ) : (altWord b m).length = m := by
  induction m generalizing b with | zero => rfl | succ m ih => simp [altWord, ih]

private lemma altWord_getElem (b : Bool) (m j : ℕ) (hj : j < m) :
    (altWord b m)[j]'(by rw [altWord_length]; exact hj) = if j % 2 = 0 then b else !b := by
  induction m generalizing b j with
  | zero => omega
  | succ m ih =>
    cases j with
    | zero => simp [altWord]
    | succ j =>
      simp only [altWord, List.getElem_cons_succ]
      rw [ih (!b) j (by omega)]
      by_cases h : j % 2 = 0
      · have : (j + 1) % 2 ≠ 0 := by omega
        simp [h, this]
      · have : (j + 1) % 2 = 0 := by omega
        simp [h, this]

private lemma altWord_unique_last_split (b : Bool) (k : ℕ) :
    let c := if k % 2 = 0 then b else !b
    ∀ i ≤ k + 1,
      ((altWord b (k + 1)).drop i).all (fun x => x == c) = true →
      i = k ∨ i = k + 1 := by
  intro c i hi hall
  by_contra hlt
  have hle : i ≤ k - 1 := by omega
  have hpos : k ≥ 1 := by omega
  have hlen : (altWord b (k + 1)).length = k + 1 := altWord_length b (k + 1)
  have hget : ∀ j (hj : j < k + 1), (altWord b (k + 1))[j]'(by rw [hlen]; exact hj) =
      if j % 2 = 0 then b else !b := fun j hj => altWord_getElem b (k + 1) j hj
  have hmem : (altWord b (k + 1))[k - 1]'(by omega) ∈ (altWord b (k + 1)).drop i := by
    rw [List.mem_iff_getElem]
    exact ⟨k - 1 - i, by simp [hlen]; omega, by simp [List.getElem_drop]; congr 1; omega⟩
  have h1 := List.all_eq_true.mp hall _ hmem
  rw [beq_iff_eq, hget (k - 1) (by omega)] at h1
  dsimp only [c] at h1
  by_cases hpar : k % 2 = 0
  · have : (k - 1) % 2 ≠ 0 := by omega
    simp [hpar, this] at h1
  · have : (k - 1) % 2 = 0 := by omega
    simp [hpar, this] at h1

private lemma step_alt_support (f g : U) (k : ℕ) (c : Bool) (s : ℤ)
    (hsupp : ∀ u, k < blocks u → f.coeff u = 0)
    (hg_supp : ∀ v, v.all (fun x => x == c) = false → g.coeff v = 0)
    (hg_one : g.coeff [c] = s)
    (hcf : c = if k % 2 = 0 then false else true) :
    (∀ u, k + 1 < blocks u → (f * g).coeff u = 0) ∧
    (f * g).coeff (altWord false (k + 1)) = f.coeff (altWord false k) * s := by
  constructor
  · intro u hu
    change (uMul f g).coeff u = 0
    simp only [uMul]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hconst : (u.drop i).all (fun x => x == c) = true
    · have hb_v : blocks (u.drop i) ≤ 1 := blocks_all_const c _ hconst
      have hb_sum : blocks u ≤ blocks (u.take i) + blocks (u.drop i) := by
        simpa [List.take_append_drop] using blocks_append_le (u.take i) (u.drop i)
      have hfu : f.coeff (u.take i) = 0 := hsupp _ (by omega)
      rw [hfu, zero_mul]
    · have hgv : g.coeff (u.drop i) = 0 := hg_supp _ (Bool.eq_false_iff.mpr hconst)
      rw [hgv, mul_zero]
  · change (uMul f g).coeff (altWord false (k + 1)) = _
    simp only [uMul]
    have hlen : (altWord false (k + 1)).length = k + 1 := by
      clear hsupp hg_supp hg_one hcf
      induction k + 1 with
      | zero => rfl
      | succ m ih =>
        have : ∀ b m, (altWord b m).length = m := fun b m => by
          induction m generalizing b with | zero => rfl | succ m ih => simp [altWord, ih]
        exact this false (m + 1)
    rw [hlen, Finset.sum_eq_single k]
    · have htake : (altWord false (k + 1)).take k = altWord false k := by
        rw [altWord_concat, List.take_append_of_le_length (by
          have : ∀ b m, (altWord b m).length = m := fun b m => by
            induction m generalizing b with | zero => rfl | succ m ih => simp [altWord, ih]
          rw [this])]
        have : ∀ b m, (altWord b m).length = m := fun b m => by
          induction m generalizing b with | zero => rfl | succ m ih => simp [altWord, ih]
        simp [this]
      have hdrop : (altWord false (k + 1)).drop k = [c] := by
        rw [altWord_concat]
        have : ∀ b m, (altWord b m).length = m := fun b m => by
          induction m generalizing b with | zero => rfl | succ m ih => simp [altWord, ih]
        rw [List.drop_append_of_le_length (by rw [this])]
        simp [this, hcf]
      rw [htake, hdrop, hg_one]
    · intro i hi hne
      have hile : i ≤ k + 1 := by have := Finset.mem_range.mp hi; omega
      by_cases hconst : ((altWord false (k + 1)).drop i).all (fun x => x == c) = true
      · have hcases := altWord_unique_last_split false k i hile
          (by have : (if k % 2 = 0 then false else !false) = c := by rw [hcf]; simp
              rwa [this])
        have hi_eq : i = k + 1 := hcases.resolve_left hne
        subst hi_eq
        rw [List.take_of_length_le (by omega), hsupp _ (by rw [blocks_altWord]; omega), zero_mul]
      · rw [hg_supp _ (Bool.eq_false_iff.mpr hconst), mul_zero]
    · intro hk; simp at hk

-- Infinite Ramsey for injective sequences in a LinearOrder
private noncomputable def ramseyBuild {α : Type} [LinearOrder α] (g : ℕ → α)
    (hinj : Function.Injective g) : ℕ → { S : Set ℕ // S.Infinite }
  | 0 => ⟨Set.univ, Set.infinite_univ⟩
  | k + 1 =>
    let S := (ramseyBuild g hinj k).1
    let hS := (ramseyBuild g hinj k).2
    let ak := Nat.find (show ∃ m, m ∈ S from hS.nonempty)
    let S_lt := { m ∈ S | g ak < g m }
    let S_gt := { m ∈ S | g m < g ak }
    if h : S_lt.Infinite then ⟨S_lt, h⟩
    else ⟨S_gt, by
      have hsub : S \ {ak} ⊆ S_lt ∪ S_gt := by
        intro m ⟨hm, hne⟩
        have hne_g : g m ≠ g ak := fun heq => hne (hinj heq)
        rcases lt_or_gt_of_ne hne_g with h1 | h2
        · exact Or.inr ⟨hm, h1⟩
        · exact Or.inl ⟨hm, h2⟩
      have hinf : (S \ {ak}).Infinite := hS.sdiff (Set.finite_singleton ak)
      have hU : (S_lt ∪ S_gt).Infinite := hinf.mono hsub
      exact (Set.infinite_union.mp hU).resolve_left h⟩

private lemma infinite_ramsey_seq {α : Type} [LinearOrder α] (g : ℕ → α)
    (hinj : Function.Injective g) :
    (∃ f : ℕ → ℕ, StrictMono f ∧ StrictAnti (g ∘ f)) ∨
    (∃ f : ℕ → ℕ, StrictMono f ∧ StrictMono (g ∘ f)) := by
  let build := ramseyBuild g hinj
  let a : ℕ → ℕ := fun k => Nat.find (show ∃ m, m ∈ (build k).1 from (build k).2.nonempty)
  let col : ℕ → Bool := fun k => decide ({ m ∈ (build k).1 | g (a k) < g m }.Infinite)
  have hbuild_succ : ∀ k, (build (k + 1)).1 =
      if { m ∈ (build k).1 | g (a k) < g m }.Infinite
      then { m ∈ (build k).1 | g (a k) < g m }
      else { m ∈ (build k).1 | g m < g (a k) } := fun k => by
    change (ramseyBuild g hinj (k + 1)).1 = _
    simp only [ramseyBuild]
    split_ifs <;> rfl
  have hS_sub : ∀ k, (build (k + 1)).1 ⊆ (build k).1 := by
    intro k; rw [hbuild_succ k]
    split_ifs <;> exact fun _ h => h.1
  have hS_mono : ∀ {i j}, i ≤ j → (build j).1 ⊆ (build i).1 := fun {i j} hij => by
    induction j, hij using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ j _ ih => exact (hS_sub j).trans ih
  have ha_mem : ∀ k, a k ∈ (build k).1 := fun k => Nat.find_spec _
  have ha_gt : ∀ k, ∀ m ∈ (build (k + 1)).1, a k < m := by
    intro k m hm
    have hm_in : m ∈ (build k).1 := hS_sub k hm
    have hle : a k ≤ m := Nat.find_min' _ hm_in
    refine lt_of_le_of_ne hle fun heq => ?_
    subst heq
    rw [hbuild_succ k] at hm
    split_ifs at hm <;> exact lt_irrefl _ hm.2
  have ha_mono : StrictMono a := strictMono_nat_of_lt_succ fun k =>
    ha_gt k (a (k + 1)) (ha_mem (k + 1))
  have hrel : ∀ i j, i < j → (col i = true → g (a i) < g (a j)) ∧ (col i = false → g (a j) < g (a i)) := by
    intro i j hij
    have hj_in : a j ∈ (build (i + 1)).1 := hS_mono (by omega) (ha_mem j)
    rw [hbuild_succ i] at hj_in
    constructor
    · intro ht
      rw [if_pos (of_decide_eq_true ht)] at hj_in
      exact hj_in.2
    · intro hf
      rw [if_neg (of_decide_eq_false hf)] at hj_in
      exact hj_in.2
  have hinf_col : (∀ M, ∃ k ≥ M, col k = false) ∨ (∀ M, ∃ k ≥ M, col k = true) := by
    by_contra h; push Not at h
    rcases h with ⟨⟨M1, hM1⟩, ⟨M2, hM2⟩⟩
    have h1 := hM1 (max M1 M2) (le_max_left _ _)
    have h2 := hM2 (max M1 M2) (le_max_right _ _)
    cases hc : col (max M1 M2) <;> simp_all
  rcases hinf_col with hfalse | htrue
  · left
    let r : ℕ → ℕ := Nat.rec (Classical.choose (hfalse 0))
      (fun _ prev => Classical.choose (hfalse (prev + 1)))
    have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun k => by
      exact Nat.lt_of_succ_le (Classical.choose_spec (hfalse (r k + 1))).1
    have hr_col : ∀ k, col (r k) = false := fun k => by
      cases k with
      | zero => exact (Classical.choose_spec (hfalse 0)).2
      | succ k => exact (Classical.choose_spec (hfalse (r k + 1))).2
    exact ⟨a ∘ r, ha_mono.comp hr_mono, fun i j hij => (hrel (r i) (r j) (hr_mono hij)).2 (hr_col i)⟩
  · right
    let r : ℕ → ℕ := Nat.rec (Classical.choose (htrue 0))
      (fun _ prev => Classical.choose (htrue (prev + 1)))
    have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun k => by
      exact Nat.lt_of_succ_le (Classical.choose_spec (htrue (r k + 1))).1
    have hr_col : ∀ k, col (r k) = true := fun k => by
      cases k with
      | zero => exact (Classical.choose_spec (htrue 0)).2
      | succ k => exact (Classical.choose_spec (htrue (r k + 1))).2
    exact ⟨a ∘ r, ha_mono.comp hr_mono, fun i j hij => (hrel (r i) (r j) (hr_mono hij)).1 (hr_col i)⟩

private theorem part5_kopczynski_ce :
    ∃ (W₁ W₂ : Set (ℕ → Fin 5)),
      prefixIndep W₁ ∧ prefixIndep W₂ ∧
      biPositional W₁ ∧ biPositional W₂ ∧
      ¬ halfPositional (W₁ ∪ W₂) ∧
      ∃ (u v : List (Fin 5)) (hu : u ≠ []) (hv : v ≠ []),
        u.Perm v ∧ repeatWord u hu ∈ W₁ ∧ repeatWord v hv ∉ W₁ := by
  let val1 : Fin 5 → U
    | 0 => 1
    | 1 => genA
    | 2 => genA⁻¹
    | 3 => genB
    | 4 => genB⁻¹
  let val2 : Fin 5 → OrderDual U := fun c => OrderDual.toDual (val1 c)
  let W₁ : Set (ℕ → Fin 5) := energyCond val1
  let W₂ : Set (ℕ → Fin 5) := energyCond val2
  have h1 := part4_etog (Fin 5) U val1
  have h2 := part4_etog (Fin 5) (OrderDual U) val2
  refine ⟨W₁, W₂, h1.1, h2.1, h1.2.2, h2.2.2, ?_, ?_⟩
  · -- Refute halfPositional (W₁ ∪ W₂) on the 3-node, 6-edge arena!
    let edges : Finset (Fin 3 × Fin 5 × Fin 3) :=
      {(0, 0, 1), (0, 0, 2), (1, 1, 0), (1, 2, 0), (2, 3, 0), (2, 4, 0)}
    let A : Arena (Fin 5) :=
      { V := Fin 3
        fintypeV := inferInstance
        decEqV := inferInstance
        isAlice := fun u => u == 0
        edges := edges
        hasOut := fun u => by
          fin_cases u
          · exact ⟨(0, 0, 1), by decide, rfl⟩
          · exact ⟨(1, 1, 0), by decide, rfl⟩
          · exact ⟨(2, 3, 0), by decide, rfl⟩ }
    intro hhp
    obtain ⟨σ, hσ_val, hσ_dich⟩ := hhp A
    have hσ0 := hσ_val 0 (by decide)
    have hσ0_cases : σ 0 = (0, 0, 1) ∨ σ 0 = (0, 0, 2) := by
      have hm := hσ0.1; have hs := hσ0.2
      simp only [A, edges, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h <;> rw [h] at hs ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hs (by decide)
    rcases hσ_dich 0 with hwin | ⟨τ, hτ_val, hτ_win⟩
    · -- Alice's positional strategy loses to Bob alternating a / a⁻¹ (or b / b⁻¹)!
      have hpos_lose : ∀ (target : Fin 3) (c_pos c_neg : Fin 5),
          σ 0 = (0, 0, target) →
          (target, c_pos, 0) ∈ edges →
          (target, c_neg, 0) ∈ edges →
          val1 c_pos * val1 c_neg = 1 →
          False := by
        intro target c_pos c_neg hσ_eq hp1 hp2 hinv
        let p : ℕ → Fin 3 × Fin 5 × Fin 3 := fun n =>
          if n % 2 = 0 then (0, 0, target)
          else if n % 4 = 1 then (target, c_pos, 0)
          else (target, c_neg, 0)
        have hp_play : isPlay A 0 p := by
          refine ⟨fun n => ?_, by simp [p], fun n => ?_⟩
          · dsimp only [p]
            split_ifs
            · rw [← hσ_eq]; exact hσ0.1
            · exact hp1
            · exact hp2
          · dsimp only [p]
            by_cases h0 : n % 2 = 0
            · have h1 : (n + 1) % 2 ≠ 0 := by omega
              simp [h0, h1]
              split_ifs <;> rfl
            · have h1 : (n + 1) % 2 = 0 := by omega
              simp [h0, h1]
              split_ifs <;> rfl
        have hp_fol : followsPos A true σ p := by
          intro n hA
          have h0 : n % 2 = 0 := by
            by_contra hne
            dsimp only [p, A] at hA
            rw [if_neg hne] at hA
            split_ifs at hA <;> {
              have ht_ne : target ≠ 0 := by
                rcases hσ0_cases with h | h <;> rw [h] at hσ_eq <;>
                · have := congrArg (fun e => e.2.2) hσ_eq; simp at this; rw [← this]; decide
              simp [ht_ne] at hA }
          simp [p, h0, hσ_eq]
        have hpref_two : ∀ n, streamPrefix val1 (fun i => (p i).2.1) n = 1 ∨
            streamPrefix val1 (fun i => (p i).2.1) n = val1 c_pos := by
          have h4 : ∀ q r, r < 4 →
              streamPrefix val1 (fun i => (p i).2.1) (4 * q + r) =
                match r with | 0 => 1 | 1 => 1 | 2 => val1 c_pos | _ => val1 c_pos := by
            intro q
            induction q with
            | zero =>
              intro r hr
              interval_cases r
              · simp [streamPrefix]
              · simp [streamPrefix, p, val1]
              · simp [streamPrefix, List.range_succ, p, val1]
              · simp [streamPrefix, List.range_succ, p, val1]
            | succ q ih =>
              intro r hr
              have hstep_succ : ∀ k, streamPrefix val1 (fun i => (p i).2.1) (k + 1) =
                  streamPrefix val1 (fun i => (p i).2.1) k * val1 (p k).2.1 := fun k => by
                simp only [streamPrefix, List.range_succ, List.map_append, List.map_singleton,
                  List.prod_append, List.prod_singleton]
              have hstep : streamPrefix val1 (fun i => (p i).2.1) (4 * (q + 1)) = 1 := by
                rw [show 4 * (q + 1) = (4 * q + 3) + 1 by omega, hstep_succ, ih 3 (by omega)]
                have h3 : (4 * q + 3) % 2 ≠ 0 := by omega
                have h34 : (4 * q + 3) % 4 ≠ 1 := by omega
                simp [p, h3, hinv]
              have hstep1 : streamPrefix val1 (fun i => (p i).2.1) (4 * (q + 1) + 1) = 1 := by
                rw [hstep_succ, hstep]; simp [p, show (4 * (q + 1)) % 2 = 0 by omega, val1]
              have hstep2 : streamPrefix val1 (fun i => (p i).2.1) (4 * (q + 1) + 2) = val1 c_pos := by
                rw [show 4 * (q + 1) + 2 = (4 * (q + 1) + 1) + 1 by omega, hstep_succ, hstep1]
                simp [p, show (4 * (q + 1) + 1) % 2 ≠ 0 by omega, show (4 * (q + 1) + 1) % 4 = 1 by omega]
              have hstep3 : streamPrefix val1 (fun i => (p i).2.1) (4 * (q + 1) + 3) = val1 c_pos := by
                rw [show 4 * (q + 1) + 3 = (4 * (q + 1) + 2) + 1 by omega, hstep_succ, hstep2]
                simp [p, show (4 * (q + 1) + 2) % 2 = 0 by omega, val1]
              interval_cases r
              · exact hstep
              · exact hstep1
              · exact hstep2
              · exact hstep3
          intro n
          have h := h4 (n / 4) (n % 4) (Nat.mod_lt n (by norm_num))
          rw [show 4 * (n / 4) + n % 4 = n by omega] at h
          rw [h]
          have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
          rcases this with hr | hr | hr | hr <;> simp [hr]
        have hno_anti : ∀ (g : ℕ → U), (∀ n, g n = 1 ∨ g n = val1 c_pos) →
            ∀ f : ℕ → ℕ, StrictAnti (fun n => g (f n)) → False := by
          intro g hg f hf
          have h01 : g (f 1) < g (f 0) := hf (by norm_num : 0 < 1)
          have h12 : g (f 2) < g (f 1) := hf (by norm_num : 1 < 2)
          rcases hg (f 0) with h0 | h0 <;> rcases hg (f 1) with h1 | h1 <;> rcases hg (f 2) with h2 | h2
          all_goals rw [h0] at h01; rw [h1] at h01 h12; rw [h2] at h12
          all_goals try exact lt_irrefl _ h01
          all_goals try exact lt_irrefl _ h12
          all_goals exact lt_irrefl _ (h01.trans h12)
        rcases hwin p hp_play hp_fol with ⟨f, _, hanti⟩ | ⟨f, _, hanti⟩
        · exact hno_anti _ hpref_two f hanti
        · have hdual : ∀ n, OrderDual.toDual (streamPrefix val1 (fun i => (p i).2.1) n) =
              streamPrefix val2 (fun i => (p i).2.1) n := fun n => by
            simp only [streamPrefix, val2]
            induction n with
            | zero => rfl
            | succ n ih =>
              simp only [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
                List.prod_singleton]
              exact congrArg (· * OrderDual.toDual (val1 (p n).2.1)) ih
          have hanti' : StrictAnti (fun n => OrderDual.toDual (streamPrefix val1 (fun i => (p i).2.1) (f n))) := by
            intro a b hab
            change OrderDual.toDual (streamPrefix val1 (fun i => (p i).2.1) (f b)) <
              OrderDual.toDual (streamPrefix val1 (fun i => (p i).2.1) (f a))
            rw [hdual (f b), hdual (f a)]; exact hanti hab
          have hmono' : StrictMono (fun n => streamPrefix val1 (fun i => (p i).2.1) (f n)) :=
            fun a b hab => hanti' hab
          have h01 : streamPrefix val1 (fun i => (p i).2.1) (f 0) < streamPrefix val1 (fun i => (p i).2.1) (f 1) :=
            hmono' (by norm_num : 0 < 1)
          have h12 : streamPrefix val1 (fun i => (p i).2.1) (f 1) < streamPrefix val1 (fun i => (p i).2.1) (f 2) :=
            hmono' (by norm_num : 1 < 2)
          rcases hpref_two (f 0) with ha | ha <;> rcases hpref_two (f 1) with hb | hb <;> rcases hpref_two (f 2) with hc | hc
          all_goals rw [ha] at h01; rw [hb] at h01 h12; rw [hc] at h12
          all_goals try exact lt_irrefl _ h01
          all_goals try exact lt_irrefl _ h12
          all_goals exact lt_irrefl _ (h01.trans h12)
      rcases hσ0_cases with h | h
      · exact hpos_lose 1 1 2 h (by decide) (by decide) (by simp [val1])
      · exact hpos_lose 2 3 4 h (by decide) (by decide) (by simp [val1])
    · -- Alice's alternating strategy beats τ using Infinite Ramsey + alternating-run uniqueness!
      let σalt : List (Fin 3 × Fin 5 × Fin 3) → Fin 3 × Fin 5 × Fin 3 := fun h =>
        if (h.length / 2) % 2 = 0 then (0, 0, 1) else (0, 0, 2)
      have hσalt_val : ∀ (h : List (Fin 3 × Fin 5 × Fin 3)) (u : Fin 3),
          (h = [] → u = 0) → (∀ e, h.getLast? = some e → u = e.2.2) →
          A.isAlice u = true → σalt h ∈ A.edges ∧ (σalt h).1 = u := by
        intro h u _ _ hA
        have hu0 : u = 0 := by simp [A] at hA; exact hA
        subst hu0
        dsimp only [σalt]
        split_ifs <;> exact ⟨by decide, rfl⟩
      let p := buildPlay A 0 σalt τ
      obtain ⟨hp, hfs, hft⟩ := buildPlay_spec A 0 σalt τ hσalt_val hτ_val
      have hparity_node : ∀ n, (n % 2 = 0 → (p n).1 = 0 ∧ p n = (if (n / 2) % 2 = 0 then (0, 0, 1) else (0, 0, 2))) ∧
          (n % 2 = 1 → (p n).1 = (if ((n - 1) / 2) % 2 = 0 then 1 else 2)) := by
        intro n
        induction n with
        | zero =>
          have h0 : (p 0).1 = 0 := hp.2.1
          have hf0 := hfs 0 (by dsimp only [A]; rw [h0]; rfl)
          exact ⟨fun _ => ⟨h0, by simpa [σalt] using hf0⟩, fun h => by omega⟩
        | succ n ih =>
          constructor
          · intro he
            have ho : n % 2 = 1 := by omega
            have hsrc_prev := (ih.2 ho)
            have he_mem := hp.1 n
            have hnext : (p (n + 1)).1 = 0 := by
              rw [hp.2.2 n]
              dsimp only [A, edges] at he_mem
              simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem
              have hhe : ∀ e ∈ edges, e.1 = 1 ∨ e.1 = 2 → e.2.2 = 0 := by
                intro e he hs
                simp only [edges, Finset.mem_insert, Finset.mem_singleton] at he
                rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  first | rfl | (exfalso; rcases hs with hs | hs <;> exact absurd hs (by decide))
              exact hhe (p n) (hp.1 n) (by split_ifs at hsrc_prev <;> simp [hsrc_prev])
            have hf := hfs (n + 1) (by dsimp only [A]; rw [hnext]; rfl)
            exact ⟨hnext, by simpa [σalt] using hf⟩
          · intro ho
            have he : n % 2 = 0 := by omega
            have hp_eq := (ih.1 he).2
            have hnext : (p (n + 1)).1 = (p n).2.2 := hp.2.2 n
            rw [hnext, hp_eq]
            simp only [show (n + 1 - 1) = n by omega]
            split_ifs <;> rfl
      -- Even-index prefixes g k := streamPrefix val1 colorSeq (2 * k) are pairwise distinct!
      let g : ℕ → U := fun k => streamPrefix val1 (fun i => (p i).2.1) (2 * k)
      have hg_step : ∀ k,
          (k % 2 = 0 → (p (2 * k + 1)).2.1 = 1 ∨ (p (2 * k + 1)).2.1 = 2) ∧
          (k % 2 = 1 → (p (2 * k + 1)).2.1 = 3 ∨ (p (2 * k + 1)).2.1 = 4) := by
        intro k
        have hsrc := (hparity_node (2 * k + 1)).2 (by omega)
        have hmem := hp.1 (2 * k + 1)
        simp only [show 2 * k + 1 - 1 = 2 * k by omega, show 2 * k / 2 = k by omega] at hsrc
        dsimp only [A, edges] at hmem
        constructor
        · intro he; rw [if_pos he] at hsrc
          have hhe : ∀ e ∈ edges, e.1 = 1 → e.2.1 = 1 ∨ e.2.1 = 2 := by
            intro e he hs
            simp only [edges, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hs (by decide)
          exact hhe (p (2 * k + 1)) (hp.1 (2 * k + 1)) hsrc
        · intro ho; rw [if_neg (by omega)] at hsrc
          have hhe : ∀ e ∈ edges, e.1 = 2 → e.2.1 = 3 ∨ e.2.1 = 4 := by
            intro e he hs
            simp only [edges, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hs (by decide)
          exact hhe (p (2 * k + 1)) (hp.1 (2 * k + 1)) hsrc
      have hg_supp : ∀ k,
          (∀ u, k < blocks u → (g k).coeff u = 0) ∧
          ((g k).coeff (altWord false k) = 1 ∨ (g k).coeff (altWord false k) = -1) := by
        intro k
        induction k with
        | zero =>
          refine ⟨fun u hu => ?_, Or.inl (by change uOne.coeff [] = 1; simp [uOne])⟩
          have hne : u ≠ [] := fun h => by rw [h] at hu; simp [blocks] at hu
          change uOne.coeff u = 0; simp [uOne, hne]
        | succ k ih =>
          have hcol0 : (p (2 * k)).2.1 = 0 := by
            have := (hparity_node (2 * k)).1 (by omega)
            rw [this.2]; split_ifs <;> rfl
          have hgk_eq : g (k + 1) = g k * val1 (p (2 * k + 1)).2.1 := by
            dsimp only [g]
            rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
            simp only [streamPrefix, List.range_succ, List.map_append, List.map_singleton,
              List.prod_append, List.prod_singleton]
            rw [hcol0]; change _ * (1 : U) * _ = _
            rw [mul_one]
          rw [hgk_eq]
          by_cases hk_par : k % 2 = 0
          · rcases (hg_step k).1 hk_par with h1 | h2
            · rw [h1]
              have hs := step_alt_support (g k) genA k false 1 ih.1
                (fun v hv => by
                  have hne0 : v ≠ [] := fun h => by subst h; simp at hv
                  have hne1 : v ≠ [false] := fun h => by subst h; simp at hv
                  simp [genA, hne0, hne1])
                (by simp [genA]) (by simp [hk_par])
              exact ⟨hs.1, by rcases ih.2 with h | h <;> rw [hs.2, h] <;> simp⟩
            · rw [h2]; simp only [val1, genA_inv_eq]
              have hs := step_alt_support (g k) genAinv k false (-1) ih.1
                (fun v hv => by
                  have hmem_t : true ∈ v := by
                    by_contra hnt
                    have h' : v.all (fun x => x == false) = true := by
                      rw [List.all_eq_true]; intro x hx; cases x
                      · rfl
                      · exact absurd hx hnt
                    rw [h'] at hv; cases hv
                  simp [genAinv, hmem_t])
                (by simp [genAinv]) (by simp [hk_par])
              exact ⟨hs.1, by rcases ih.2 with h | h <;> rw [hs.2, h] <;> simp⟩
          · rcases (hg_step k).2 (by omega) with h3 | h4
            · rw [h3]
              have hs := step_alt_support (g k) genB k true 1 ih.1
                (fun v hv => by
                  have hne0 : v ≠ [] := fun h => by subst h; simp at hv
                  have hne1 : v ≠ [true] := fun h => by subst h; simp at hv
                  simp [genB, hne0, hne1])
                (by simp [genB]) (by simp [hk_par])
              exact ⟨hs.1, by rcases ih.2 with h | h <;> rw [hs.2, h] <;> simp⟩
            · rw [h4]; simp only [val1, genB_inv_eq]
              have hs := step_alt_support (g k) genBinv k true (-1) ih.1
                (fun v hv => by
                  have hmem_f : false ∈ v := by
                    by_contra hnf
                    have h' : v.all (fun x => x == true) = true := by
                      rw [List.all_eq_true]; intro x hx; cases x
                      · exact absurd hx hnf
                      · rfl
                    rw [h'] at hv; cases hv
                  simp [genBinv, hmem_f])
                (by simp [genBinv]) (by simp [show k % 2 ≠ 0 by omega])
              exact ⟨hs.1, by rcases ih.2 with h | h <;> rw [hs.2, h] <;> simp⟩
      have hg_inj : Function.Injective g := by
        intro i j hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h0 := (hg_supp i).1 (altWord false j) (by rw [blocks_altWord]; exact hlt)
          rw [hij] at h0
          rcases (hg_supp j).2 with h1 | h1 <;> rw [h0] at h1 <;> norm_num at h1
        · have h0 := (hg_supp j).1 (altWord false i) (by rw [blocks_altWord]; exact hgt)
          rw [← hij] at h0
          rcases (hg_supp i).2 with h1 | h1 <;> rw [h0] at h1 <;> norm_num at h1
      rcases infinite_ramsey_seq g hg_inj with ⟨f, hf, hanti⟩ | ⟨f, hf, hmono⟩
      · exact hτ_win p hp hft (Or.inl ⟨fun k => 2 * f k, fun a b hab => by dsimp only; have := hf hab; omega, hanti⟩)
      · refine hτ_win p hp hft (Or.inr ⟨fun k => 2 * f k, fun a b hab => by dsimp only; have := hf hab; omega, ?_⟩)
        intro a b hab
        have hdual : ∀ n, streamPrefix val2 (fun i => (p i).2.1) n =
            OrderDual.toDual (streamPrefix val1 (fun i => (p i).2.1) n) := fun n => by
          simp only [streamPrefix, val2]
          induction n with
          | zero => rfl
          | succ n ih =>
            simp only [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
              List.prod_singleton]
            rw [ih]; rfl
        change streamPrefix val2 _ (2 * f b) < streamPrefix val2 _ (2 * f a)
        rw [hdual, hdual]
        exact hmono hab
  · -- Non-permuting witness for W₁: commutator [a, b] ≠ 1!
    let c_ab : U := genA * genB * genAinv * genBinv
    have hcomm_ne : c_ab ≠ 1 := by
      intro heq
      have hc := congrArg (fun x : U => x.coeff [false, true]) heq
      have h1 : (1 : U).coeff [false, true] = 0 := by change uOne.coeff [false, true] = 0; simp [uOne]
      have h2 : c_ab.coeff [false, true] = 1 := by
        have h_ab : (genA * genB).coeff = fun w =>
            if w = [] then 1 else if w = [false] then 1 else if w = [true] then 1
            else if w = [false, true] then 1 else 0 := by
          funext w
          change (uMul genA genB).coeff w = _
          cases w with
          | nil => simp [uMul, genA, genB]
          | cons x xs =>
            cases xs with
            | nil => cases x <;> simp [uMul, Finset.sum_range_succ, genA, genB]
            | cons y ys =>
              cases ys with
              | nil => cases x <;> cases y <;> simp [uMul, Finset.sum_range_succ, genA, genB]
              | cons z zs =>
                simp only [List.cons.injEq, and_false, ↓reduceIte, reduceCtorEq]
                change ∑ i ∈ Finset.range ((x :: y :: z :: zs).length + 1),
                  genA.coeff ((x :: y :: z :: zs).take i) * genB.coeff ((x :: y :: z :: zs).drop i) = 0
                refine Finset.sum_eq_zero fun i hi => ?_
                by_cases h0 : i = 0
                · subst h0; simp [genB]
                · by_cases h1' : i = 1
                  · subst h1'; simp [genB]
                  · have hlen : ( (x :: y :: z :: zs).take i).length ≥ 2 := by
                      have := Finset.mem_range.mp hi; simp; omega
                    have hne0 : (x :: y :: z :: zs).take i ≠ [] := fun h => by rw [h] at hlen; simp at hlen
                    have hne1 : (x :: y :: z :: zs).take i ≠ [false] := fun h => by rw [h] at hlen; simp at hlen
                    simp [genA, hne0, hne1]
        have h_aba : (genA * genB * genAinv).coeff [false, true] = 1 := by
          change (uMul (genA * genB) genAinv).coeff [false, true] = 1
          simp [uMul, Finset.sum_range_succ, h_ab, genAinv]
        have h_aba_f : (genA * genB * genAinv).coeff [false] = 0 := by
          change (uMul (genA * genB) genAinv).coeff [false] = 0
          simp [uMul, Finset.sum_range_succ, h_ab, genAinv]
        have h_aba_t : (genA * genB * genAinv).coeff [true] = 1 := by
          change (uMul (genA * genB) genAinv).coeff [true] = 1
          simp [uMul, Finset.sum_range_succ, h_ab, genAinv]
        change (uMul (genA * genB * genAinv) genBinv).coeff [false, true] = 1
        simp [uMul, Finset.sum_range_succ, h_aba, h_aba_f, genBinv]
      rw [h1, h2] at hc; norm_num at hc
    have hper_W1 : ∀ (w : List (Fin 5)) (hw : w ≠ []),
        repeatWord w hw ∈ W₁ ↔ (w.map val1).prod < 1 := by
      intro w hw
      have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
      have hEq_pref : ∀ n, streamPrefix val1 (repeatWord w hw) n = prefixValue val1 w n := by
        intro n
        simp only [streamPrefix, prefixValue]
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
              List.prod_singleton, ih]
          by_cases hwrap : n % w.length + 1 = w.length
          · have hd : (n + 1) / w.length = n / w.length + 1 := by
              have := Nat.div_add_mod n w.length
              have hmul : (n / w.length + 1) * w.length = w.length * (n / w.length) + w.length := by ring
              have hEq : n + 1 = (n / w.length + 1) * w.length := by omega
              rw [hEq, Nat.mul_div_cancel _ hlen]
            have hm : (n + 1) % w.length = 0 := by
              have := Nat.div_add_mod n w.length
              have hmul : (n / w.length + 1) * w.length = w.length * (n / w.length) + w.length := by ring
              have hEq : n + 1 = (n / w.length + 1) * w.length := by omega
              rw [hEq, Nat.mul_mod_left]
            rw [hd, hm, List.take_zero, List.map_nil, List.prod_nil, mul_one, pow_succ, mul_assoc]
            congr 1
            have htk : w.take (n % w.length) ++ [w[n % w.length]'(Nat.mod_lt n hlen)] = w := by
              rw [← List.take_succ_eq_append_getElem (Nat.mod_lt n hlen), hwrap, List.take_length]
            rw [show ((w.take (n % w.length)).map val1).prod * val1 (repeatWord w hw n) =
              ((w.take (n % w.length) ++ [repeatWord w hw n]).map val1).prod by
              simp [List.map_append, List.prod_append]]
            simp only [repeatWord, htk]
          · have hlt_m : n % w.length + 1 < w.length := by
              have := Nat.mod_lt n hlen; omega
            have hmul : n / w.length * w.length = w.length * (n / w.length) := by ring
            have hEq : n + 1 = n / w.length * w.length + (n % w.length + 1) := by
              have := Nat.div_add_mod n w.length; omega
            have hd : (n + 1) / w.length = n / w.length := by
              rw [hEq, Nat.add_comm, Nat.add_mul_div_right _ _ hlen, Nat.div_eq_of_lt hlt_m, zero_add]
            have hm : (n + 1) % w.length = n % w.length + 1 := by
              rw [hEq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_m]
            rw [hd, hm, mul_assoc]
            congr 1
            rw [List.take_succ_eq_append_getElem (Nat.mod_lt n hlen), List.map_append,
                List.map_singleton, List.prod_append, List.prod_singleton]
            simp [repeatWord]
      simp only [W₁, energyCond, Set.mem_ofPred_eq, hEq_pref]
      exact part1_prop5 (Fin 5) U val1 w hw
    have hv_val : (([1, 2, 3, 4] : List (Fin 5)).map val1).prod = 1 := by simp [val1]
    have hu_val : (([1, 3, 2, 4] : List (Fin 5)).map val1).prod = c_ab := by
      simp [val1, c_ab, genA_inv_eq, genB_inv_eq, mul_assoc]
    have hu'_val : (([3, 1, 4, 2] : List (Fin 5)).map val1).prod = c_ab⁻¹ := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        val1, c_ab, mul_inv_rev, genA_inv_eq, genB_inv_eq, mul_assoc]
      rw [← genA_inv_eq, ← genB_inv_eq, inv_inv, inv_inv]
    rcases lt_or_gt_of_ne hcomm_ne with hlt | hgt
    · exact ⟨[1, 3, 2, 4], [1, 2, 3, 4], by decide, by decide, by decide,
        (hper_W1 _ _).mpr (by rw [hu_val]; exact hlt),
        by rw [hper_W1, hv_val]; exact lt_irrefl 1⟩
    · have hinv_lt : c_ab⁻¹ < 1 := by
        have := mul_lt_mul_right hgt c_ab⁻¹
        simpa using this
      exact ⟨[3, 1, 4, 2], [1, 2, 3, 4], by decide, by decide, by decide,
        (hper_W1 _ _).mpr (by rw [hu'_val]; exact hinv_lt),
        by rw [hper_W1, hv_val]; exact lt_irrefl 1⟩

end LP5_2205

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_04508_c2.main :=
  ⟨LP5_2205.part1_prop5,
   LP5_2205.part2_prop7,
   LP5_2205.part3_gz,
   LP5_2205.part4_etog,
   LP5_2205.part5_kopczynski_ce⟩
