import OMAStatements.S_mo_199381_c2
import Mathlib

/-!
Proof of mo-199381-c2. Source of the argument: the author of this edition (the page
https://mathoverflow.net/questions/199381 has no posted answer).

The group is G = F x C, F free on a, b and C = {1, t} of order two; S = {a, at, b, t}. The word length of
(w, c) is |w|, plus one when c = t and w has no letter a^{+-1}. So the word metric is at bounded distance
from the one of F, and the boundary is the set of infinite reduced words. Near the ray b b b ... the function
z -> d(z, 1) - d(z, t) takes the value -1, and it is 0 near every ray that contains the letter a: the
Busemann function of (t, 1) is discontinuous at b b b .... But the elements whose free part has no letter
a have a convergent Poincare series at the critical exponent log 3, while the full series diverges there, so
they do not count in the weak limit; for all other elements z and gz the length changes under g exactly by
|gw| - |w|, which is a continuous function of z on the compact space G + boundary. Hence nu(gA) is the integral over
A of 3^(-(|gw| - |w|)) for every Patterson-Sullivan measure nu. Existence of such a measure: compactness.
-/

open Filter Topology MeasureTheory OMA.S_mo_199381_c2

namespace PSProof

abbrev Lt := Fin 2 × Bool
abbrev F := FreeGroup (Fin 2)
abbrev C2 := Multiplicative (ZMod 2)
abbrev G := F × C2

def cw : List Lt → (ℕ → Option Lt) → ℕ
  | [], _ => 0
  | a :: l, p => if p 0 = some a then cw l (fun i => p (i + 1)) + 1 else 0

def pd (w : F) : ℕ → Option Lt := fun i => w.toWord[i]?

lemma cw_le (l : List Lt) : ∀ p, cw l p ≤ l.length := by
  induction l with
  | nil => intro p; simp [cw]
  | cons a l ih =>
    intro p
    simp only [cw]
    split_ifs
    · simpa using ih _
    · simp

lemma cw_agree (l : List Lt) : ∀ p i, i < cw l p → p i = l[i]? := by
  induction l with
  | nil => intro p i h; simp [cw] at h
  | cons a l ih =>
    intro p i h
    simp only [cw] at h
    split_ifs at h with h0
    · cases i with
      | zero => simpa using h0
      | succ i =>
        have := ih (fun i => p (i + 1)) i (by omega)
        simpa using this
    · omega

lemma le_cw (l : List Lt) : ∀ p n, n ≤ l.length → (∀ i < n, p i = l[i]?) → n ≤ cw l p := by
  induction l with
  | nil =>
    intro p n h _
    have h0 : n = 0 := by simpa using h
    subst h0
    exact Nat.zero_le _
  | cons a l ih =>
    intro p n hn h
    cases n with
    | zero => simp
    | succ n =>
      have h0 := h 0 (by omega)
      simp only [List.getElem?_cons_zero] at h0
      simp only [cw, h0, if_true]
      have := ih (fun i => p (i + 1)) n (by simpa using hn) (fun i hi => by
        have := h (i + 1) (by omega)
        simpa using this)
      omega

lemma red_tail {x : Lt} {u : List Lt} (h : FreeGroup.IsReduced (x :: u)) :
    FreeGroup.IsReduced u := by
  unfold FreeGroup.IsReduced at h ⊢
  exact (List.isChain_cons.1 h).2

lemma red_invRev {u : List Lt} (h : FreeGroup.IsReduced u) :
    FreeGroup.IsReduced (FreeGroup.invRev u) := by
  rw [FreeGroup.isReduced_iff_reduce_eq] at h ⊢
  rw [FreeGroup.reduce_invRev, h]

lemma cw_reduce (u : List Lt) : ∀ v : List Lt, FreeGroup.IsReduced u → FreeGroup.IsReduced v →
    (FreeGroup.reduce (FreeGroup.invRev u ++ v)).length + 2 * cw u (fun i => v[i]?)
      = u.length + v.length := by
  induction u with
  | nil => intro v _ hv; simp [cw, hv.reduce_eq]
  | cons x u ih =>
    intro v hu hv
    cases v with
    | nil => simp [cw, (red_invRev hu).reduce_eq]
    | cons y v =>
      by_cases hxy : x = y
      · subst hxy
        have hstep : FreeGroup.Red.Step (FreeGroup.invRev (x :: u) ++ x :: v)
            (FreeGroup.invRev u ++ v) := by
          have : FreeGroup.invRev (x :: u) ++ x :: v
              = FreeGroup.invRev u ++ (x.1, !x.2) :: (x.1, x.2) :: v := by
            simp [FreeGroup.invRev]
          rw [this]
          exact FreeGroup.Red.Step.not_rev
        rw [FreeGroup.reduce.Step.eq hstep]
        have hu' : FreeGroup.IsReduced u := red_tail hu
        have hv' : FreeGroup.IsReduced v := red_tail hv
        have := ih v hu' hv'
        simp only [cw, List.getElem?_cons_zero, if_true, List.getElem?_cons_succ, List.length_cons]
        omega
      · have hr : FreeGroup.IsReduced (FreeGroup.invRev (x :: u) ++ y :: v) := by
          unfold FreeGroup.IsReduced
          rw [List.isChain_append]
          refine ⟨red_invRev hu, hv, ?_⟩
          intro a ha b hb
          simp [FreeGroup.invRev] at ha hb
          subst ha; subst hb
          intro h1
          simp only at h1 ⊢
          by_contra h2
          apply hxy
          ext1
          · exact h1
          · cases hx : x.2 <;> cases hy : y.2 <;> simp_all
        rw [hr.reduce_eq]
        have : y ≠ x := fun h => hxy h.symm
        simp [cw, this]

lemma norm_eq (u v : F) :
    (u⁻¹ * v).norm + 2 * cw u.toWord (pd v) = u.norm + v.norm := by
  have := cw_reduce u.toWord v.toWord FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  unfold FreeGroup.norm
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_inv]
  exact this

lemma c_agree {u v : F} {i : ℕ} (h : i < cw u.toWord (pd v)) :
    pd u i = pd v i ∧ (pd u i).isSome := by
  refine ⟨(cw_agree _ _ _ h).symm, ?_⟩
  have := cw_le u.toWord (pd v)
  simp [pd]; omega

lemma le_c {u v : F} {n : ℕ} (hn : n ≤ u.norm) (h : ∀ i < n, pd u i = pd v i) :
    n ≤ cw u.toWord (pd v) :=
  le_cw _ _ _ hn fun i hi => (h i hi).symm

lemma c_ultra (x y z : F) :
    min (cw x.toWord (pd y)) (cw y.toWord (pd z)) ≤ cw x.toWord (pd z) := by
  apply le_c
  · exact (min_le_left _ _).trans (cw_le _ _)
  · intro i hi
    rw [lt_min_iff] at hi
    exact (c_agree hi.1).1.trans (c_agree hi.2).1

/-! word length -/

abbrev noA (w : F) : Prop := ∀ l ∈ w.toWord, l.1 = 1

def ee (z : G) : ℕ := if z.2 ≠ 1 ∧ noA z.1 then 1 else 0

lemma ee_le (z : G) : ee z ≤ 1 := by unfold ee; split_ifs <;> simp

def tt : C2 := Multiplicative.ofAdd 1

lemma C2_cases (c : C2) : c = 1 ∨ c = tt := by revert c; decide
lemma tt_ne : tt ≠ 1 := by decide
lemma tt_inv : tt⁻¹ = tt := by decide
lemma tt_mul : tt * tt = 1 := by decide

def S0 : Set G := {(FreeGroup.of 0, 1), (FreeGroup.of 0, tt), (FreeGroup.of 1, 1), (1, tt)}

lemma exists_word (L : List Lt) : ∀ c : C2, ∃ l : List G, (∀ s ∈ l, s ∈ S0 ∨ s⁻¹ ∈ S0) ∧
    l.prod = (FreeGroup.mk L, c) ∧
    l.length = L.length + (if c ≠ 1 ∧ (∀ x ∈ L, x.1 = 1) then 1 else 0) := by
  induction L with
  | nil =>
    intro c
    rcases C2_cases c with rfl | rfl
    · exact ⟨[], by simp, by rfl, by simp⟩
    · exact ⟨[(1, tt)], by simp [S0], by simp [FreeGroup.one_eq_mk], by simp [tt_ne]⟩
  | cons x L ih =>
    intro c
    obtain ⟨i, β⟩ := x
    have hmk : ∀ β : Bool, FreeGroup.mk ((i, β) :: L) = FreeGroup.mk [(i, β)] * FreeGroup.mk L := by
      intro β; simp
    have hinv : (FreeGroup.mk [(i, false)] : F)⁻¹ = FreeGroup.of i := by
      simp [FreeGroup.invRev, FreeGroup.of]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · obtain ⟨l, h1, h2, h3⟩ := ih 1
      refine ⟨(FreeGroup.mk [(0, β)], c) :: l, ?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · cases β
          · right
            rw [Prod.inv_mk, hinv]
            rcases C2_cases c with rfl | rfl
            · simp [S0]
            · rw [tt_inv]; simp [S0]
          · left
            rcases C2_cases c with rfl | rfl
            · left; rfl
            · right; left; rfl
        · exact h1 s hs
      · rw [List.prod_cons, h2, hmk]; simp
      · simp [h3]
    · obtain ⟨l, h1, h2, h3⟩ := ih c
      refine ⟨(FreeGroup.mk [(1, β)], 1) :: l, ?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · cases β
          · right
            rw [Prod.inv_mk, hinv]
            simp [S0]
          · left
            right; right; left; rfl
        · exact h1 s hs
      · rw [List.prod_cons, h2, hmk]; simp
      · simp [h3]; omega

lemma toWord_letter (x : Lt) (w : F) :
    (w.toWord = (x.1, !x.2) :: (FreeGroup.mk [x] * w).toWord) ∨
    ((FreeGroup.mk [x] * w).toWord = x :: w.toWord ∧ ∀ y, w.toWord[0]? = some y → y ≠ (x.1, !x.2)) := by
  have h : (FreeGroup.mk [x] * w).toWord = FreeGroup.reduce (x :: w.toWord) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
    rw [FreeGroup.mul_mk, FreeGroup.toWord_mk]; rfl
  rw [h, FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  rcases hw : w.toWord with _ | ⟨y, L⟩
  · right; simp
  · by_cases hc : x.1 = y.1 ∧ x.2 = !y.2
    · left
      simp only [hc, and_self, if_true]
      congr 1
      ext1 <;> simp
    · right
      simp only [hc, if_false]
      refine ⟨trivial, ?_⟩
      intro z hz
      simp at hz
      subst hz
      rintro rfl
      simp at hc

lemma ell_step (s z : G) (hs : s ∈ S0 ∨ s⁻¹ ∈ S0) :
    (s * z).1.norm + ee (s * z) ≤ z.1.norm + ee z + 1 := by
  have key : (∃ β c, s = (FreeGroup.mk [(0, β)], c)) ∨ (∃ β, s = (FreeGroup.mk [(1, β)], 1)) ∨
      s = (1, tt) := by
    have hinv : ∀ i : Fin 2, (FreeGroup.of i : F)⁻¹ = FreeGroup.mk [(i, false)] := by
      intro i; simp [FreeGroup.invRev, FreeGroup.of]
    rcases hs with hs | hs
    · rcases hs with rfl | rfl | rfl | rfl
      · left; exact ⟨true, _, rfl⟩
      · left; exact ⟨true, _, rfl⟩
      · right; left; exact ⟨true, rfl⟩
      · right; right; rfl
    · have : s = s⁻¹⁻¹ := (inv_inv s).symm
      rcases hs with h | h | h | h <;> rw [h] at this
      · left; exact ⟨false, _, by rw [this, Prod.inv_mk, hinv]⟩
      · left; exact ⟨false, _, by rw [this, Prod.inv_mk, hinv]⟩
      · right; left; exact ⟨false, by rw [this, Prod.inv_mk, hinv]; simp⟩
      · right; right; rw [this, Prod.inv_mk, tt_inv]; simp
  rcases key with ⟨β, c, rfl⟩ | ⟨β, rfl⟩ | rfl
  · rcases toWord_letter (0, β) z.1 with h | ⟨h, _⟩
    · have h1 := congrArg List.length h
      simp only [List.length_cons] at h1
      have := ee_le ((FreeGroup.mk [((0 : Fin 2), β)], c) * z)
      simp only [FreeGroup.norm, Prod.fst_mul] at h1 ⊢
      omega
    · have : ee ((FreeGroup.mk [((0 : Fin 2), β)], c) * z) = 0 := by
        unfold ee noA
        rw [Prod.fst_mul, h]
        simp
      rw [this]
      simp only [FreeGroup.norm, Prod.fst_mul, h, List.length_cons]
      omega
  · rcases toWord_letter (1, β) z.1 with h | ⟨h, _⟩
    · have h1 := congrArg List.length h
      have : ee ((FreeGroup.mk [((1 : Fin 2), β)], 1) * z) = ee z := by
        unfold ee noA
        rw [Prod.fst_mul, h]
        simp
      rw [this]
      simp only [FreeGroup.norm, Prod.fst_mul, List.length_cons] at h1 ⊢
      omega
    · have : ee ((FreeGroup.mk [((1 : Fin 2), β)], 1) * z) = ee z := by
        unfold ee noA
        rw [Prod.fst_mul, h]
        simp
      rw [this]
      simp only [FreeGroup.norm, Prod.fst_mul, h, List.length_cons]
      omega
  · have := ee_le ((1, tt) * z)
    simp only [Prod.fst_mul, one_mul]
    omega

lemma wl (z : G) : wordLength S0 z = z.1.norm + ee z := by
  obtain ⟨l, h1, h2, h3⟩ := exists_word z.1.toWord z.2
  have hmem : z.1.norm + ee z ∈
      {n | ∃ l : List G, (∀ s ∈ l, s ∈ S0 ∨ s⁻¹ ∈ S0) ∧ l.prod = z ∧ l.length = n} := by
    refine ⟨l, h1, ?_, h3⟩
    rw [h2, FreeGroup.mk_toWord]
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨_, hmem⟩
    rintro n ⟨l, hl, rfl, rfl⟩
    clear h1 h2 h3 hmem
    induction l with
    | nil => simp [ee]
    | cons s l ih =>
      have h1 := ell_step s l.prod (hl s (by simp))
      have h2 := ih (fun s hs => hl s (by simp [hs]))
      rw [List.prod_cons, List.length_cons]
      omega

lemma wd_le (x y : G) : (x.1⁻¹ * y.1).norm ≤ wordDist S0 x y ∧
    wordDist S0 x y ≤ (x.1⁻¹ * y.1).norm + 1 := by
  unfold wordDist
  rw [wl]
  have := ee_le (x⁻¹ * y)
  simp only [Prod.fst_mul, Prod.fst_inv]
  omega

lemma gp_bounds (x y : G) :
    (cw x.1.toWord (pd y.1) : ℝ) - 1 ≤ gromovProduct S0 x y ∧
    gromovProduct S0 x y ≤ cw x.1.toWord (pd y.1) + 1 := by
  have h := norm_eq x.1 y.1
  have h1 := wd_le x y
  have h2 := wd_le 1 x
  have h3 := wd_le 1 y
  simp only [Prod.fst_one, inv_one, one_mul] at h2 h3
  unfold gromovProduct
  have e : ((x.1⁻¹ * y.1).norm : ℝ) + 2 * cw x.1.toWord (pd y.1) = x.1.norm + y.1.norm := by
    exact_mod_cast h
  have a1 : ((x.1⁻¹ * y.1).norm : ℝ) ≤ wordDist S0 x y := by exact_mod_cast h1.1
  have a2 : (wordDist S0 x y : ℝ) ≤ (x.1⁻¹ * y.1).norm + 1 := by exact_mod_cast h1.2
  have b1 : (x.1.norm : ℝ) ≤ wordDist S0 1 x := by exact_mod_cast h2.1
  have b2 : (wordDist S0 1 x : ℝ) ≤ x.1.norm + 1 := by exact_mod_cast h2.2
  have c1 : (y.1.norm : ℝ) ≤ wordDist S0 1 y := by exact_mod_cast h3.1
  have c2 : (wordDist S0 1 y : ℝ) ≤ y.1.norm + 1 := by exact_mod_cast h3.2
  constructor <;> linarith

lemma hyp : IsGromovHyperbolic S0 := by
  refine ⟨2, fun x y z => ?_⟩
  have h1 := gp_bounds x y
  have h2 := gp_bounds y z
  have h3 := gp_bounds x z
  have h4 : min (cw x.1.toWord (pd y.1) : ℝ) (cw y.1.toWord (pd z.1)) ≤ cw x.1.toWord (pd z.1) := by
    exact_mod_cast c_ultra x.1 y.1 z.1
  rcases min_le_iff.1 h4 with h | h
  · linarith [min_le_left (gromovProduct S0 x y) (gromovProduct S0 y z)]
  · linarith [min_le_right (gromovProduct S0 x y) (gromovProduct S0 y z)]

lemma gen : Subgroup.closure S0 = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨l, h1, h2, h3⟩ := exists_word z.1.toWord z.2
  have : z = l.prod := by rw [h2, FreeGroup.mk_toWord]
  rw [this]
  apply Subgroup.list_prod_mem
  intro s hs
  rcases h1 s hs with h | h
  · exact Subgroup.subset_closure h
  · exact (Subgroup.inv_mem_iff _).1 (Subgroup.subset_closure h)

lemma notfree : ¬ IsFreeGroup G := by
  intro h
  let e := IsFreeGroup.toFreeGroup G
  have h1 : ((1, tt) : G) ^ 2 = 1 := by
    rw [pow_two, Prod.mk_mul_mk, tt_mul]; simp
  have h2 : (e (1, tt)) ^ 2 = 1 := by rw [← map_pow, h1, map_one]
  have h3 : e (1, tt) = 1 := by
    have := (pow_left_injective (M := FreeGroup (IsFreeGroup.Generators G)) (n := 2) (by norm_num))
    exact this (by simpa using h2)
  have h4 : ((1, tt) : G) = 1 := by simpa using h3
  exact tt_ne (congrArg Prod.snd h4)

lemma S0_fin : S0.Finite := by unfold S0; exact Set.toFinite _

end PSProof

namespace PSProof

lemma ev_all {α : Type*} {l : Filter α} {p : ℕ → α → Prop} (h : ∀ i, ∀ᶠ m in l, p i m) (n : ℕ) :
    ∀ᶠ m in l, ∀ i < n, p i m := by
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [ih, h n] with m h1 h2 i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact h1 i h
    · exact h2

lemma norm_ge {u : F} {n : ℕ} (h : ∀ i < n, (pd u i).isSome) : n ≤ u.norm := by
  by_contra hc
  have := h u.norm (by omega)
  simp [pd, FreeGroup.norm] at this

def D (r : GeodesicRay S0) : ℕ := (r.1 0).1.norm + 1

lemma ray_bounds (r : GeodesicRay S0) (n : ℕ) :
    (r.1 n).1.norm ≤ n + D r ∧ n ≤ (r.1 n).1.norm + D r := by
  have h := r.2 0 n
  rw [zero_add] at h
  have h1 := wd_le (r.1 0) (r.1 n)
  rw [h] at h1
  have h2 := FreeGroup.norm_mul_le ((r.1 0).1⁻¹) (r.1 n).1
  have h3 := FreeGroup.norm_mul_le (r.1 0).1 ((r.1 0).1⁻¹ * (r.1 n).1)
  rw [mul_inv_cancel_left] at h3
  rw [FreeGroup.norm_inv_eq] at h2
  unfold D
  omega

lemma ray_c (r : GeodesicRay S0) {m n : ℕ} (h : m ≤ n) :
    m ≤ cw (r.1 m).1.toWord (pd (r.1 n).1) + D r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 := wd_le (r.1 m) (r.1 (m + k))
  rw [r.2 m k] at h1
  have h2 := norm_eq (r.1 m).1 (r.1 (m + k)).1
  have h3 := ray_bounds r m
  have h4 := ray_bounds r (m + k)
  omega

def rayWord (r : GeodesicRay S0) : ℕ → Option Lt := fun i => pd (r.1 (i + D r + 1)).1 i

lemma rayw {r : GeodesicRay S0} {i n : ℕ} (h : i + D r + 1 ≤ n) :
    pd (r.1 n).1 i = rayWord r i ∧ (rayWord r i).isSome := by
  have h1 := ray_c r h
  have h2 := c_agree (u := (r.1 (i + D r + 1)).1) (v := (r.1 n).1) (i := i) (by omega)
  exact ⟨h2.1.symm, h2.2⟩

lemma rayw_ev (r : GeodesicRay S0) (i : ℕ) : ∀ᶠ n in atTop, pd (r.1 n).1 i = rayWord r i := by
  filter_upwards [eventually_ge_atTop (i + D r + 1)] with n hn
  exact (rayw hn).1

lemma asymp_iff (r r' : GeodesicRay S0) : Asymptotic S0 r r' ↔ rayWord r = rayWord r' := by
  constructor
  · rintro ⟨C, hC⟩
    funext i
    let n := i + D r + D r' + C + 1
    have h1 := rayw (r := r) (i := i) (n := n) (by omega)
    have h2 := rayw (r := r') (i := i) (n := n) (by omega)
    rw [← h1.1, ← h2.1]
    have h3 := norm_eq (r.1 n).1 (r'.1 n).1
    have h4 := ray_bounds r n
    have h5 := ray_bounds r' n
    have h6 := wd_le (r.1 n) (r'.1 n)
    have h7 := hC n
    exact (c_agree (by omega)).1
  · intro h
    refine ⟨3 * (D r + D r') + 3, fun n => ?_⟩
    have h3 := norm_eq (r.1 n).1 (r'.1 n).1
    have h4 := ray_bounds r n
    have h5 := ray_bounds r' n
    have h6 := wd_le (r.1 n) (r'.1 n)
    have h7 : n - (D r + D r' + 1) ≤ cw (r.1 n).1.toWord (pd (r'.1 n).1) := by
      apply le_c (by omega)
      intro i hi
      rw [(rayw (r := r) (i := i) (n := n) (by omega)).1,
        (rayw (r := r') (i := i) (n := n) (by omega)).1, h]
    omega

def bw : Boundary S0 → ℕ → Option Lt := Quot.lift rayWord fun r r' h => (asymp_iff r r').1 h

lemma bw_mk (r : GeodesicRay S0) : bw (Quot.mk _ r) = rayWord r := rfl

lemma bw_inj {ζ η : Boundary S0} (h : bw ζ = bw η) : ζ = η := by
  induction ζ using Quot.ind with | _ r
  induction η using Quot.ind with | _ r'
  exact Quot.sound ((asymp_iff r r').2 h)

lemma bw_some (ζ : Boundary S0) (i : ℕ) : (bw ζ i).isSome := by
  induction ζ using Quot.ind with | _ r
  exact (rayw (r := r) (i := i) le_rfl).2

lemma pd_chain (w : F) (i : ℕ) (x y : Lt) (hx : pd w i = some x) (hy : pd w (i + 1) = some y) :
    x.1 = y.1 → x.2 = y.2 := by
  have h : FreeGroup.IsReduced w.toWord := FreeGroup.isReduced_toWord
  unfold FreeGroup.IsReduced at h
  rw [List.isChain_iff_getElem] at h
  unfold pd at hx hy
  rw [List.getElem?_eq_some_iff] at hx hy
  obtain ⟨h1, rfl⟩ := hx
  obtain ⟨h2, rfl⟩ := hy
  exact h i h2

lemma bw_chain (ζ : Boundary S0) (i : ℕ) (x y : Lt) (hx : bw ζ i = some x)
    (hy : bw ζ (i + 1) = some y) : x.1 = y.1 → x.2 = y.2 := by
  induction ζ using Quot.ind with | _ r
  rw [bw_mk] at hx hy
  rw [← (rayw (r := r) (i := i) (n := i + 1 + D r + 1) (by omega)).1] at hx
  rw [← (rayw (r := r) (i := i + 1) (n := i + 1 + D r + 1) (by omega)).1] at hy
  exact pd_chain _ i x y hx hy

lemma range_red (ω : ℕ → Lt) (h : ∀ i, (ω i).1 = (ω (i + 1)).1 → (ω i).2 = (ω (i + 1)).2) (k : ℕ) :
    FreeGroup.IsReduced ((List.range k).map ω) := by
  unfold FreeGroup.IsReduced
  rw [List.isChain_iff_getElem]
  intro i hi
  simpa using h i

lemma bw_surj (ω : ℕ → Lt) (h : ∀ i, (ω i).1 = (ω (i + 1)).1 → (ω i).2 = (ω (i + 1)).2) :
    ∃ ζ, ∀ i, bw ζ i = some (ω i) := by
  let u : ℕ → F := fun n => FreeGroup.mk ((List.range n).map ω)
  have hu : ∀ m k, (u m)⁻¹ * u (m + k) = FreeGroup.mk ((List.range k).map fun i => ω (m + i)) := by
    intro m k
    have : u (m + k) = u m * FreeGroup.mk ((List.range k).map fun i => ω (m + i)) := by
      simp only [u]
      rw [List.range_add, List.map_append, List.map_map, FreeGroup.mul_mk]; rfl
    rw [this, inv_mul_cancel_left]
  let r : GeodesicRay S0 := ⟨fun n => (u n, 1), fun m k => by
    unfold wordDist
    rw [wl]
    have h1 : (((u m, 1) : G)⁻¹ * (u (m + k), 1)) = ((u m)⁻¹ * u (m + k), 1) := by simp
    rw [h1, hu]
    have h2 := (range_red (fun i => ω (m + i)) (fun i => h (m + i)) k).reduce_eq
    simp only [FreeGroup.norm, FreeGroup.toWord_mk, h2]
    simp [ee]⟩
  refine ⟨Quot.mk _ r, fun i => ?_⟩
  rw [bw_mk]
  have h2 := (range_red ω h (i + D r + 1)).reduce_eq
  simp only [rayWord, r, u, pd, FreeGroup.toWord_mk] at h2 ⊢
  rw [h2]
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  rfl

def W : Bordification S0 → ℕ → Option Lt
  | .point z => pd z.1
  | .ideal ζ => bw ζ

lemma nearPoint_imp {R : ℝ} {z : G} {ζ : Boundary S0} (h : NearPoint S0 R z ζ) (i : ℕ)
    (hi : (i : ℝ) + 1 < R) : pd z.1 i = bw ζ i := by
  obtain ⟨r, rfl, h⟩ := h
  obtain ⟨m, hm, hm'⟩ := (h.and (rayw_ev r i)).exists
  rw [bw_mk, ← hm']
  have := (gp_bounds z (r.1 m)).2
  have h3 : (i : ℝ) < cw z.1.toWord (pd (r.1 m).1) := by linarith
  exact (c_agree (by exact_mod_cast h3)).1

lemma nearPoint_of {R : ℝ} {n : ℕ} {z : G} {ζ : Boundary S0} (h : ∀ i < n, pd z.1 i = bw ζ i)
    (hR : R ≤ n - 1) : NearPoint S0 R z ζ := by
  induction ζ using Quot.ind with | _ r
  refine ⟨r, rfl, ?_⟩
  filter_upwards [ev_all (rayw_ev r) n] with m hm
  have h1 : n ≤ cw z.1.toWord (pd (r.1 m).1) := by
    apply le_c
    · apply norm_ge
      intro i hi
      rw [h i hi]
      exact bw_some _ _
    · intro i hi
      rw [hm i hi, h i hi, bw_mk]
  have h2 : (n : ℝ) ≤ cw z.1.toWord (pd (r.1 m).1) := by exact_mod_cast h1
  have := (gp_bounds z (r.1 m)).1
  linarith

lemma nearIdeal_imp {R : ℝ} {η ζ : Boundary S0} (h : NearIdeal S0 R η ζ) (i : ℕ)
    (hi : (i : ℝ) + 1 < R) : bw η i = bw ζ i := by
  obtain ⟨r, r', rfl, rfl, h⟩ := h
  rw [← prod_atTop_atTop_eq] at h
  have h1 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, pd (r.1 p.1).1 i = rayWord r i :=
    tendsto_fst.eventually (rayw_ev r i)
  have h2 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, pd (r'.1 p.2).1 i = rayWord r' i :=
    tendsto_snd.eventually (rayw_ev r' i)
  obtain ⟨p, ⟨hp, hp1⟩, hp2⟩ := ((h.and h1).and h2).exists
  rw [bw_mk, bw_mk, ← hp1, ← hp2]
  have := (gp_bounds (r.1 p.1) (r'.1 p.2)).2
  have h3 : (i : ℝ) < cw (r.1 p.1).1.toWord (pd (r'.1 p.2).1) := by linarith
  exact (c_agree (by exact_mod_cast h3)).1

lemma nearIdeal_of {R : ℝ} {n : ℕ} {η ζ : Boundary S0} (h : ∀ i < n, bw η i = bw ζ i)
    (hR : R ≤ n - 1) : NearIdeal S0 R η ζ := by
  induction ζ using Quot.ind with | _ r'
  induction η using Quot.ind with | _ r
  refine ⟨r, r', rfl, rfl, ?_⟩
  rw [← prod_atTop_atTop_eq]
  have h1 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, ∀ i < n, pd (r.1 p.1).1 i = rayWord r i :=
    tendsto_fst.eventually (ev_all (rayw_ev r) n)
  have h2 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, ∀ i < n, pd (r'.1 p.2).1 i = rayWord r' i :=
    tendsto_snd.eventually (ev_all (rayw_ev r') n)
  filter_upwards [h1, h2] with p hp1 hp2
  have h1 : n ≤ cw (r.1 p.1).1.toWord (pd (r'.1 p.2).1) := by
    apply le_c
    · apply norm_ge
      intro i hi
      rw [hp1 i hi]
      exact bw_some (Quot.mk _ r) _
    · intro i hi
      rw [hp1 i hi, hp2 i hi]
      exact h i hi
  have h2 : (n : ℝ) ≤ cw (r.1 p.1).1.toWord (pd (r'.1 p.2).1) := by exact_mod_cast h1
  have := (gp_bounds (r.1 p.1) (r'.1 p.2)).1
  linarith

lemma open_iff (U : Set (Bordification S0)) : IsOpen U ↔
    ∀ ζ, Bordification.ideal ζ ∈ U → ∃ n : ℕ, ∀ x, (∀ i < n, W x i = bw ζ i) → x ∈ U := by
  constructor
  · intro h ζ hζ
    obtain ⟨R, h1, h2⟩ := h ζ hζ
    refine ⟨⌈R⌉₊ + 1, ?_⟩
    have hR : R ≤ ((⌈R⌉₊ + 1 : ℕ) : ℝ) - 1 := by
      push_cast
      linarith [Nat.le_ceil R]
    rintro (z | η) hx
    · exact h1 z (nearPoint_of hx hR)
    · exact h2 η (nearIdeal_of hx hR)
  · intro h ζ hζ
    obtain ⟨n, hn⟩ := h ζ hζ
    refine ⟨n + 1, fun z hz => ?_, fun η hη => ?_⟩
    · apply hn
      intro i hi
      apply nearPoint_imp hz
      have : (i : ℝ) < n := by exact_mod_cast hi
      linarith
    · apply hn
      intro i hi
      apply nearIdeal_imp hη
      have : (i : ℝ) < n := by exact_mod_cast hi
      linarith

lemma mem_nhds_ideal (ζ : Boundary S0) (s : Set (Bordification S0)) :
    s ∈ 𝓝 (Bordification.ideal ζ) ↔ ∃ n : ℕ, ∀ x, (∀ i < n, W x i = bw ζ i) → x ∈ s := by
  constructor
  · intro h
    obtain ⟨t, ht, ho, hm⟩ := mem_nhds_iff.1 h
    obtain ⟨n, hn⟩ := (open_iff t).1 ho ζ hm
    exact ⟨n, fun x hx => ht (hn x hx)⟩
  · rintro ⟨n, hn⟩
    refine mem_nhds_iff.2 ⟨{x | ∀ i < n, W x i = bw ζ i}, hn, ?_, fun i _ => rfl⟩
    rw [open_iff]
    intro η hη
    exact ⟨n, fun x hx i hi => (hx i hi).trans (hη i hi)⟩

instance : TopologicalSpace (Option Lt) := ⊥
instance : DiscreteTopology (Option Lt) := ⟨rfl⟩
instance : Countable G := by
  have : Countable F := FreeGroup.toWord_injective.countable
  infer_instance

lemma W_cont : Continuous W := by
  refine continuous_pi fun i => ?_
  rw [continuous_discrete_rng]
  intro b
  rw [open_iff]
  intro ζ hζ
  refine ⟨i + 1, fun x hx => ?_⟩
  have := hx i (by omega)
  exact this.trans hζ

lemma point_open (z : G) : IsOpen {x : Bordification S0 | x = .point z} := by
  rw [open_iff]
  intro ζ hζ
  cases hζ

lemma point_closed (z : G) : IsOpen {x : Bordification S0 | x ≠ .point z} := by
  rw [open_iff]
  intro ζ _
  refine ⟨z.1.norm + 1, fun x hx => ?_⟩
  rintro rfl
  have h1 := hx z.1.norm (by omega)
  have h2 := bw_some ζ z.1.norm
  rw [← h1] at h2
  simp [W, pd, FreeGroup.norm] at h2

open Classical in
noncomputable def Psi (x : Bordification S0) : (ℕ → Option Lt) × (G → Bool) :=
  (W x, fun z => decide (x = .point z))

lemma Psi_cont : Continuous Psi := by
  refine W_cont.prodMk (continuous_pi fun z => ?_)
  rw [continuous_discrete_rng]
  intro b
  cases b
  · convert point_closed z using 1
    ext x; simp
  · convert point_open z using 1
    ext x; simp

lemma Psi_inj : Function.Injective Psi := by
  intro x y h
  have h1 : W x = W y := congrArg Prod.fst h
  have h2 : ∀ z, (x = .point z ↔ y = .point z) := by
    intro z
    have := congrFun (congrArg Prod.snd h) z
    simpa [Psi] using this
  rcases x with z | ζ
  · exact ((h2 z).1 rfl).symm
  · rcases y with z | η
    · exact (h2 z).2 rfl
    · rw [bw_inj h1]

instance : T2Space (Bordification S0) := T2Space.of_injective_continuous Psi_inj Psi_cont

lemma fin_norm (i : ℕ) : {z : G | z.1.norm ≤ i}.Finite := by
  have h1 : {w : F | w.norm ≤ i}.Finite := by
    have := (List.finite_length_le Lt i).preimage
      (f := (FreeGroup.toWord : F → List Lt)) FreeGroup.toWord_injective.injOn
    exact this
  have := h1.prod (Set.finite_univ (α := C2))
  refine this.subset ?_
  rintro ⟨w, c⟩ h
  exact ⟨h, trivial⟩

instance : CompactSpace (Bordification S0) := by
  constructor
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro u _
  obtain ⟨ω, -, hω⟩ := isCompact_iff_ultrafilter_le_nhds.1
    (isCompact_univ (X := ℕ → Option Lt)) (u.map W) (by simp)
  have hev : ∀ i, ∀ᶠ x in (u : Filter (Bordification S0)), W x i = ω i := by
    intro i
    have h1 : {p : ℕ → Option Lt | p i = ω i} ∈ 𝓝 ω := by
      have hc : Continuous fun p : ℕ → Option Lt => p i := continuous_apply i
      exact (hc.isOpen_preimage {ω i} (isOpen_discrete _)).mem_nhds rfl
    exact hω h1
  by_cases hs : ∀ i, (ω i).isSome
  · choose ω' hω' using fun i => Option.isSome_iff_exists.1 (hs i)
    have hch : ∀ i, (ω' i).1 = (ω' (i + 1)).1 → (ω' i).2 = (ω' (i + 1)).2 := by
      intro i
      obtain ⟨x, hx1, hx2⟩ := ((hev i).and (hev (i + 1))).exists
      rw [hω'] at hx1 hx2
      rcases x with z | ζ
      · exact pd_chain z.1 i _ _ hx1 hx2
      · exact bw_chain ζ i _ _ hx1 hx2
    obtain ⟨ζ, hζ⟩ := bw_surj ω' hch
    refine ⟨.ideal ζ, trivial, ?_⟩
    intro s hs
    obtain ⟨n, hn⟩ := (mem_nhds_ideal ζ s).1 hs
    filter_upwards [ev_all hev n] with x hx
    apply hn
    intro i hi
    rw [hx i hi, hζ, hω']
  · push Not at hs
    obtain ⟨i, hi⟩ := hs
    have hi' : ω i = none := by simpa using hi
    have h1 : (Bordification.point '' {z : G | z.1.norm ≤ i} : Set (Bordification S0)) ∈ u := by
      filter_upwards [hev i] with x hx
      rw [hi'] at hx
      rcases x with z | ζ
      · refine ⟨z, ?_, rfl⟩
        simpa [W, pd, FreeGroup.norm] using hx
      · have := bw_some ζ i
        simp only [W] at hx
        rw [hx] at this
        simp at this
    obtain ⟨x, _, hx⟩ := Ultrafilter.eq_pure_of_finite_mem ((fin_norm i).image _) h1
    refine ⟨x, trivial, ?_⟩
    rw [hx]
    exact pure_le_nhds x

instance : TopologicalSpace.MetrizableSpace (Bordification S0) :=
  (Psi_cont.isClosedEmbedding Psi_inj).isEmbedding.metrizableSpace

/-! the action -/

def act (g : G) : Bordification S0 → Bordification S0
  | .point z => .point (g * z)
  | .ideal ζ => .ideal (translate S0 g ζ)

lemma appr (x : Bordification S0) : ∃ u : ℕ → F, (∀ i, ∀ᶠ m in atTop, pd (u m) i = W x i) ∧
    ∀ (g : G) (i : ℕ), ∀ᶠ m in atTop, pd (g.1 * u m) i = W (act g x) i := by
  rcases x with z | ζ
  · exact ⟨fun _ => z.1, fun i => Eventually.of_forall fun _ => rfl,
      fun g i => Eventually.of_forall fun _ => rfl⟩
  · induction ζ using Quot.ind with | _ r
    exact ⟨fun m => (r.1 m).1, fun i => rayw_ev r i, fun g i => rayw_ev ⟨fun n => g * r.1 n, _⟩ i⟩

lemma c_shift (g u v : F) : cw u.toWord (pd v) ≤ cw (g * u).toWord (pd (g * v)) + g.norm := by
  have h1 := norm_eq u v
  have h2 := norm_eq (g * u) (g * v)
  have h3 : (g * u)⁻¹ * (g * v) = u⁻¹ * v := by group
  rw [h3] at h2
  have h4 := FreeGroup.norm_mul_le g⁻¹ (g * u)
  have h5 := FreeGroup.norm_mul_le g⁻¹ (g * v)
  rw [inv_mul_cancel_left, FreeGroup.norm_inv_eq] at h4 h5
  omega

lemma act_cont (g : G) : Continuous (act g) := by
  rw [continuous_def]
  intro U hU
  rw [open_iff] at hU ⊢
  intro ζ hζ
  obtain ⟨n, hn⟩ := hU _ hζ
  refine ⟨n + g.1.norm, fun x hx => ?_⟩
  apply hn
  obtain ⟨u, hu1, hu2⟩ := appr x
  obtain ⟨v, hv1, hv2⟩ := appr (.ideal ζ)
  obtain ⟨m, ⟨h1, h2⟩, h3, h4⟩ := (((ev_all hu1 (n + g.1.norm)).and
    (ev_all hv1 (n + g.1.norm))).and ((ev_all (hu2 g) n).and (ev_all (hv2 g) n))).exists
  intro i hi
  rw [← h3 i hi]
  refine Eq.trans ?_ (h4 i hi)
  have hc : n + g.1.norm ≤ cw (u m).toWord (pd (v m)) := by
    apply le_c
    · apply norm_ge
      intro j hj
      rw [h1 j hj, hx j hj]
      exact bw_some _ _
    · intro j hj
      rw [h1 j hj, hx j hj, h2 j hj]; rfl
  have := c_shift g.1 (u m) (v m)
  exact (c_agree (by omega)).1

lemma cw_cont (l : List Lt) : Continuous fun p : ℕ → Option Lt => cw l p := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    have h1 : Continuous fun p : ℕ → Option Lt => (p 0, cw l (fun i => p (i + 1))) :=
      (continuous_apply 0).prodMk (ih.comp (continuous_pi fun i => continuous_apply (i + 1)))
    have h2 : Continuous fun q : Option Lt × ℕ => if q.1 = some a then q.2 + 1 else 0 :=
      continuous_of_discreteTopology
    exact h2.comp h1

/-- the cocycle -/
def kk (g : G) (x : Bordification S0) : ℝ := (g.1.norm : ℝ) - 2 * cw (g.1⁻¹).toWord (W x)

lemma kk_cont (g : G) : Continuous (kk g) := by
  unfold kk
  refine continuous_const.sub (continuous_const.mul ?_)
  exact continuous_of_discreteTopology.comp ((cw_cont _).comp W_cont)

lemma kk_point (g z : G) : kk g (.point z) = ((g * z).1.norm : ℝ) - z.1.norm := by
  have h := norm_eq g.1⁻¹ z.1
  rw [inv_inv, FreeGroup.norm_inv_eq] at h
  have h' : ((g.1 * z.1).norm : ℝ) + 2 * cw (g.1⁻¹).toWord (pd z.1) = g.1.norm + z.1.norm := by
    exact_mod_cast h
  simp only [kk, W, Prod.fst_mul]
  linarith

end PSProof

namespace PSProof

def hd (l : Lt) (w : F) : ℝ := if pd w 0 = some l then 1 else 0

lemma hd_nonneg (l : Lt) (w : F) : 0 ≤ hd l w := by unfold hd; split_ifs <;> norm_num
lemma hd_le (l : Lt) (w : F) : hd l w ≤ 1 := by unfold hd; split_ifs <;> norm_num

lemma letter_rel (l : Lt) (w : F) :
    (hd l (FreeGroup.mk [l] * w) = 0 ∧ hd (l.1, !l.2) w = 1) ∨
    (hd l (FreeGroup.mk [l] * w) = 1 ∧ hd (l.1, !l.2) w = 0 ∧
      (FreeGroup.mk [l] * w).norm = w.norm + 1) := by
  rcases toWord_letter l w with h | ⟨h, h2⟩
  · left
    have h0 : pd w 0 = some (l.1, !l.2) := by unfold pd; rw [h]; rfl
    have h1 : pd w 1 = pd (FreeGroup.mk [l] * w) 0 := by unfold pd; rw [h]; rfl
    refine ⟨?_, by simp [hd, h0]⟩
    unfold hd
    rw [if_neg]
    intro h3
    rw [← h1] at h3
    have := pd_chain w 0 _ _ h0 h3 rfl
    simp at this
  · right
    refine ⟨?_, ?_, ?_⟩
    · unfold hd pd; rw [h]; simp
    · unfold hd
      rw [if_neg]
      intro h3
      exact h2 _ h3 rfl
    · simp [FreeGroup.norm, h]

lemma shift_sum (r : ℝ) (l : Lt) (f f' : F → ℝ) (hf' : Summable f')
    (h : ∀ w, (FreeGroup.mk [l] * w).norm = w.norm + 1 → f (FreeGroup.mk [l] * w) = r * f' w) :
    ∑' w, hd l w * f w = r * (∑' w, f' w - ∑' w, hd (l.1, !l.2) w * f' w) := by
  have h1 : Summable fun w => hd (l.1, !l.2) w * f' w := by
    refine Summable.of_norm_bounded hf'.norm fun w => ?_
    rw [norm_mul, Real.norm_of_nonneg (hd_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hd_le _ _)
  rw [← (Equiv.mulLeft (FreeGroup.mk [l] : F)).tsum_eq, ← hf'.tsum_sub h1, ← tsum_mul_left]
  congr 1
  funext w
  simp only [Equiv.coe_mulLeft]
  rcases letter_rel l w with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩
  · rw [h2, h3]; ring
  · rw [h2, h3, h w h4]; ring

lemma total_sum (f : F → ℝ) (hf : Summable f) :
    ∑' w, f w = f 1 + ∑ l : Lt, ∑' w, hd l w * f w := by
  have h1 : ∀ l : Lt, Summable fun w => hd l w * f w := by
    intro l
    refine Summable.of_norm_bounded hf.norm fun w => ?_
    rw [norm_mul, Real.norm_of_nonneg (hd_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hd_le _ _)
  rw [← Summable.tsum_finsetSum (fun l _ => h1 l)]
  have h2 : Summable fun w : F => if w = 1 then f 1 else 0 := by
    apply summable_of_hasFiniteSupport
    exact (Set.finite_singleton (1 : F)).subset fun w hw => by
      by_contra h; simp at h; simp [h] at hw
  have h3 : f 1 = ∑' w : F, if w = 1 then f 1 else 0 := by
    rw [tsum_ite_eq]
  conv_rhs => rw [h3]
  rw [← h2.tsum_add (summable_sum fun l _ => h1 l)]
  congr 1
  funext w
  rcases hw : pd w 0 with _ | l
  · have : w = 1 := by
      rw [← FreeGroup.toWord_eq_nil_iff]
      simpa [pd] using hw
    subst this
    simp [hd, hw]
  · have : w ≠ 1 := by
      rintro rfl
      simp [pd] at hw
    simp [hd, hw, this]

lemma summable_lt {r : ℝ} (hr : 0 < r) (h : Summable fun w : F => r ^ w.norm) : r < 1 / 3 := by
  have h1 := total_sum _ h
  have h2 := fun l => shift_sum r l (fun w => r ^ w.norm) (fun w => r ^ w.norm) h (fun w hw => by
    rw [hw, pow_succ]; ring)
  have h3 : 0 ≤ ∑' w : F, r ^ w.norm := tsum_nonneg fun w => by positivity
  set T := ∑' w : F, r ^ w.norm
  rw [Fintype.sum_prod_type] at h1
  simp only [Fin.sum_univ_two, Fintype.sum_bool, FreeGroup.norm_one, pow_zero] at h1
  have a1 := h2 (0, true)
  have a2 := h2 (0, false)
  have a3 := h2 (1, true)
  have a4 := h2 (1, false)
  simp only [Bool.not_true, Bool.not_false] at a1 a2 a3 a4
  set x1 := ∑' w : F, hd (0, true) w * r ^ w.norm
  set x2 := ∑' w : F, hd (0, false) w * r ^ w.norm
  set x3 := ∑' w : F, hd (1, true) w * r ^ w.norm
  set x4 := ∑' w : F, hd (1, false) w * r ^ w.norm
  have key : T * (1 - 3 * r) = 1 + r := by linear_combination (1 + r) * h1 + a1 + a2 + a3 + a4
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg h3 (by linarith : (0 : ℝ) ≤ 3 * r - 1)]

lemma lt_summable {r : ℝ} (hr : 0 < r) (h3 : r < 1 / 3) : Summable fun w : F => r ^ w.norm := by
  let a : ℕ → F → ℝ := fun n w => if w.norm ≤ n then r ^ w.norm else 0
  have ha0 : ∀ n w, 0 ≤ a n w := by
    intro n w; simp only [a]; split_ifs <;> positivity
  have hfin : ∀ n, {w : F | w.norm ≤ n}.Finite := fun n =>
    (List.finite_length_le Lt n).preimage
      (f := (FreeGroup.toWord : F → List Lt)) FreeGroup.toWord_injective.injOn
  have ha : ∀ n, Summable (a n) := by
    intro n
    apply summable_of_hasFiniteSupport
    refine (hfin n).subset fun w hw => ?_
    by_contra hc
    simp only [Set.mem_ofPred_eq] at hc
    simp [a, hc] at hw
  have hp : 0 < 1 - 3 * r := by linarith
  set M := r / (1 - 3 * r) with hM
  have hM0 : 0 < M := by positivity
  have hMe : r * (1 + 3 * M) = M := by
    have h0 : M * (1 - 3 * r) = r := div_mul_cancel₀ _ hp.ne'
    linear_combination -h0
  have ha1 : ∀ n, a n 1 = 1 := by intro n; simp [a]
  have hnn : ∀ n l, 0 ≤ ∑' w, hd l w * a n w := fun n l =>
    tsum_nonneg fun w => mul_nonneg (hd_nonneg _ _) (ha0 _ _)
  have hb : ∀ n, ∀ l, ∑' w, hd l w * a n w ≤ M := by
    intro n
    induction n with
    | zero =>
      intro l
      have : ∀ w, hd l w * a 0 w = 0 := by
        intro w
        by_cases hw : w.norm ≤ 0
        · have : w = 1 := FreeGroup.norm_eq_zero.1 (by omega)
          subst this
          simp [hd, pd]
        · simp only [a, if_neg hw, mul_zero]
      simp only [this, tsum_zero]
      exact hM0.le
    | succ n ih =>
      intro l
      rw [shift_sum r l (a (n + 1)) (a n) (ha n) (fun w hw => by
        simp only [a, hw, add_le_add_iff_right]
        split_ifs
        · rw [pow_succ]; ring
        · simp)]
      rw [total_sum _ (ha n), ha1, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, Fintype.sum_bool]
      have b1 := ih (0, true)
      have b2 := ih (0, false)
      have b3 := ih (1, true)
      have b4 := ih (1, false)
      rw [← hMe]
      apply mul_le_mul_of_nonneg_left _ hr.le
      obtain ⟨i, β⟩ := l
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> cases β <;> simp only [Bool.not_true, Bool.not_false] <;> linarith
  refine summable_of_sum_le (c := 1 + 4 * M) (fun w => by positivity) fun u => ?_
  let n := u.sup FreeGroup.norm
  have h1 : ∑ w ∈ u, r ^ w.norm = ∑ w ∈ u, a n w := by
    apply Finset.sum_congr rfl
    intro w hw
    have : w.norm ≤ n := Finset.le_sup (f := FreeGroup.norm) hw
    simp [a, this]
  rw [h1]
  refine ((ha n).sum_le_tsum u fun w _ => ha0 _ _).trans ?_
  rw [total_sum _ (ha n), ha1, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fintype.sum_bool]
  linarith [hb n (0, true), hb n (0, false), hb n (1, true), hb n (1, false)]

/-! the group -/

noncomputable def E (s : ℝ) (z : G) : ℝ := Real.exp (-s * wordLength S0 z)

lemma E_pos (s : ℝ) (z : G) : 0 < E s z := Real.exp_pos _

lemma exp_pow (s : ℝ) (n : ℕ) : Real.exp (-s * n) = Real.exp (-s) ^ n := by
  rw [← Real.exp_nat_mul]; ring_nf

lemma prod_summable (f : F → ℝ) (hf : Summable f) (h0 : ∀ w, 0 ≤ f w) :
    Summable fun z : G => f z.1 := by
  have hg : Summable fun _ : C2 => (1 : ℝ) := Summable.of_finite
  have := hf.mul_of_nonneg hg h0 (fun _ => by norm_num)
  simpa using this

lemma E_summable_iff (s : ℝ) : Summable (E s) ↔ Real.log 3 < s := by
  have hlog : Real.exp (-s) < 1 / 3 ↔ Real.log 3 < s := by
    rw [← Real.lt_log_iff_exp_lt (by norm_num), one_div, Real.log_inv, neg_lt_neg_iff]
  constructor
  · intro h
    rw [← hlog]
    apply summable_lt (Real.exp_pos _)
    have h1 := h.comp_injective (i := fun w : F => ((w, 1) : G)) (fun a b h => congrArg Prod.fst h)
    have h2 : (fun w : F => Real.exp (-s) ^ w.norm) = E s ∘ fun w => ((w, 1) : G) := by
      funext w
      simp only [Function.comp, E]
      rw [wl, exp_pow]
      simp [ee]
    rw [h2]
    exact h1
  · intro h
    have h1 := lt_summable (Real.exp_pos _) (hlog.2 h)
    have h2 := prod_summable _ h1 fun w => by positivity
    have hs : 0 < s := lt_trans (Real.log_pos (by norm_num)) h
    refine Summable.of_nonneg_of_le (fun z => (E_pos s z).le) (fun z => ?_) h2
    rw [← exp_pow]
    unfold E
    apply Real.exp_le_exp.2
    have : (z.1.norm : ℝ) ≤ wordLength S0 z := by
      rw [wl]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (ee z)]
    nlinarith

lemma crit : criticalExponent S0 = Real.log 3 := by
  have : {s : ℝ | Summable fun g : G => Real.exp (-s * wordLength S0 g)} = Set.Ioi (Real.log 3) := by
    ext s
    exact E_summable_iff s
  unfold criticalExponent
  rw [this, csInf_Ioi]

lemma h_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

/-! elements without the letter a -/

lemma noA_replicate (L : List Lt) : FreeGroup.IsReduced L → (∀ l ∈ L, l.1 = 1) →
    ∃ β, L = List.replicate L.length (1, β) := by
  induction L with
  | nil => intro _ _; exact ⟨true, rfl⟩
  | cons x L ih =>
    intro hr h
    obtain ⟨β, hβ⟩ := ih (red_tail hr) (fun l hl => h l (by simp [hl]))
    refine ⟨x.2, ?_⟩
    have hx : x = (1, x.2) := by
      ext1
      · exact h x (by simp)
      · rfl
    rcases L with _ | ⟨y, L⟩
    · simp [← hx]
    · have h1 := (FreeGroup.isReduced_cons_cons.1 hr).1
      have hy : y = (1, β) := by
        rw [List.length_cons, List.replicate_succ] at hβ
        exact (List.cons.inj hβ).1
      have h2 : x.2 = β := by
        have := h1 (by rw [h x (by simp), hy])
        rw [this, hy]
      rw [List.length_cons, List.replicate_succ, h2, ← hβ, ← h2, ← hx]

lemma noA_summable {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    Summable fun w : F => if noA w then r ^ w.norm else 0 := by
  have hex : ∀ w : {w : F | noA w}, ∃ β, w.1.toWord = List.replicate w.1.toWord.length (1, β) :=
    fun w => noA_replicate _ FreeGroup.isReduced_toWord w.2
  choose β hβ using hex
  have hinj : Function.Injective fun w : {w : F | noA w} => (β w, w.1.norm) := by
    intro w w' h
    have h1 : β w = β w' := congrArg Prod.fst h
    have h2 : w.1.toWord.length = w'.1.toWord.length := congrArg Prod.snd h
    apply Subtype.ext
    apply FreeGroup.toWord_injective
    rw [hβ w, hβ w', h1, h2]
  have hs : Summable fun q : Bool × ℕ => (1 : ℝ) * r ^ q.2 :=
    (Summable.of_finite (f := fun _ : Bool => (1 : ℝ))).mul_of_nonneg
      (summable_geometric_of_lt_one hr.le h1) (fun _ => by norm_num) (fun n => by positivity)
  have h3 := hs.comp_injective hinj
  have h4 : Summable ((fun w : F => r ^ w.norm) ∘ ((↑) : {w : F | noA w} → F)) := by
    have h5 : ((fun w : F => r ^ w.norm) ∘ ((↑) : {w : F | noA w} → F)) =
        ((fun q : Bool × ℕ => (1 : ℝ) * r ^ q.2) ∘ fun w : {w : F | noA w} => (β w, w.1.norm)) := by
      funext w
      simp
    rw [h5]
    exact h3
  rw [summable_subtype_iff_indicator] at h4
  have h6 : (fun w : F => if noA w then r ^ w.norm else 0) =
      Set.indicator {w : F | noA w} (fun w : F => r ^ w.norm) := by
    funext w
    by_cases h : noA w
    · rw [if_pos h, Set.indicator_of_mem (by exact h)]
    · rw [if_neg h, Set.indicator_of_notMem (by exact h)]
  rw [h6]
  exact h4

noncomputable def B0 (z : G) : ℝ := if noA z.1 then E (Real.log 3) z else 0

lemma B0_nonneg (z : G) : 0 ≤ B0 z := by
  unfold B0; split_ifs
  · exact (E_pos _ _).le
  · exact le_rfl

lemma B0_summable : Summable B0 := by
  have h1 := prod_summable _ (noA_summable (r := 1 / 3) (by norm_num) (by norm_num)) fun w => by
    split_ifs <;> positivity
  refine Summable.of_nonneg_of_le B0_nonneg (fun z => ?_) h1
  unfold B0
  split_ifs
  · have he : (1 / 3 : ℝ) = Real.exp (-Real.log 3) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [he, ← exp_pow]
    unfold E
    apply Real.exp_le_exp.2
    have : (z.1.norm : ℝ) ≤ wordLength S0 z := by
      rw [wl]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (ee z)]
    nlinarith [h_pos]
  · exact le_rfl

/-! divergence of the normalisation -/

lemma Z_tendsto {s : ℕ → ℝ} (hs : ∀ n, Real.log 3 < s n) (hl : Tendsto s atTop (𝓝 (Real.log 3))) :
    Tendsto (fun n => ∑' z, E (s n) z) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have h1 : ¬ Summable (E (Real.log 3)) := fun h => lt_irrefl _ ((E_summable_iff _).1 h)
  have h2 : ∃ T : Finset G, M < ∑ z ∈ T, E (Real.log 3) z := by
    by_contra hc
    push Not at hc
    exact h1 (summable_of_sum_le (fun z => (E_pos _ z).le) hc)
  obtain ⟨T, hT⟩ := h2
  have h3 : Tendsto (fun n => ∑ z ∈ T, E (s n) z) atTop (𝓝 (∑ z ∈ T, E (Real.log 3) z)) := by
    apply tendsto_finsetSum
    intro z _
    unfold E
    exact (Real.continuous_exp.tendsto _).comp ((hl.neg).mul_const _)
  filter_upwards [h3.eventually (lt_mem_nhds hT)] with n hn
  exact hn.le.trans (((E_summable_iff _).2 (hs n)).sum_le_tsum T fun z _ => (E_pos _ z).le)

end PSProof

namespace PSProof

lemma wl_shift (g z : G) : wordLength S0 (g * z) ≤ wordLength S0 z + (g.1.norm + 1) ∧
    wordLength S0 z ≤ wordLength S0 (g * z) + (g.1.norm + 1) := by
  rw [wl, wl]
  have h1 := ee_le z
  have h2 := ee_le (g * z)
  have h3 := FreeGroup.norm_mul_le g.1 z.1
  have h4 := FreeGroup.norm_mul_le g.1⁻¹ (g.1 * z.1)
  rw [inv_mul_cancel_left, FreeGroup.norm_inv_eq] at h4
  simp only [Prod.fst_mul]
  omega

lemma E_mono {s s' : ℝ} (h : s ≤ s') (z : G) : E s' z ≤ E s z := by
  unfold E
  apply Real.exp_le_exp.2
  have : (0 : ℝ) ≤ wordLength S0 z := Nat.cast_nonneg _
  nlinarith

noncomputable def KK (g : G) (x : Bordification S0) : ℝ := Real.exp (-Real.log 3 * kk g x)

lemma KK_pos (g : G) (x : Bordification S0) : 0 < KK g x := Real.exp_pos _

lemma ee_zero {z : G} (h : ¬ noA z.1) : ee z = 0 := by
  unfold ee; rw [if_neg]; rintro ⟨_, h2⟩; exact h h2

lemma KK_cont (g : G) : Continuous (KK g) :=
  Real.continuous_exp.comp (continuous_const.mul (kk_cont g))

lemma kk_abs (g : G) (x : Bordification S0) : |kk g x| ≤ g.1.norm := by
  unfold kk
  have h := cw_le (g.1⁻¹).toWord (W x)
  have h2 : (g.1⁻¹).toWord.length = g.1.norm := FreeGroup.norm_inv_eq
  rw [h2] at h
  have h3 : (cw (g.1⁻¹).toWord (W x) : ℝ) ≤ g.1.norm := by exact_mod_cast h
  have h4 : (0 : ℝ) ≤ cw (g.1⁻¹).toWord (W x) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

noncomputable def QQ (g : G) : ℝ := Real.exp (Real.log 3 * (g.1.norm + 1))

lemma KK_le (g : G) (x : Bordification S0) : KK g x ≤ QQ g := by
  unfold KK QQ
  apply Real.exp_le_exp.2
  have := (abs_le.1 (kk_abs g x)).1
  nlinarith [h_pos]

noncomputable def dd (g : G) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(g.1.norm : ℤ)) g.1.norm, |Real.exp (-s * k) - Real.exp (-Real.log 3 * k)|

lemma dd_nonneg (g : G) (s : ℝ) : 0 ≤ dd g s := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma dd_tendsto (g : G) {s : ℕ → ℝ} (hl : Tendsto s atTop (𝓝 (Real.log 3))) :
    Tendsto (fun n => dd g (s n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => dd g (s n)) atTop (𝓝 (∑ k ∈ Finset.Icc (-(g.1.norm : ℤ)) g.1.norm,
      |Real.exp (-Real.log 3 * k) - Real.exp (-Real.log 3 * k)|)) := by
    apply tendsto_finsetSum
    intro k _
    apply Tendsto.abs
    apply Tendsto.sub_const
    exact (Real.continuous_exp.tendsto _).comp ((hl.neg).mul_const _)
  simpa using h

noncomputable def CC (g : G) : ℝ := 2 * QQ g + 1 + QQ g * QQ g

lemma term_bound (g z : G) {s : ℝ} (hs : Real.log 3 < s) :
    |E s (g * z) - E s z * KK g (.point z)| ≤ dd g s * E s z + CC g * (B0 z + B0 (g * z)) := by
  have hQ : 0 < QQ g := Real.exp_pos _
  have hC : 0 < CC g := by unfold CC; positivity
  have hE := E_pos s z
  have hE' := E_pos s (g * z)
  have hK : 0 < KK g (.point z) := Real.exp_pos _
  have hKQ := KK_le g (.point z)
  have hd := dd_nonneg g s
  have hb := B0_nonneg z
  have hb' := B0_nonneg (g * z)
  have m1 := E_mono hs.le z
  have m2 := E_mono hs.le (g * z)
  have hw := wl_shift g z
  have w1 : (wordLength S0 (g * z) : ℝ) ≤ wordLength S0 z + (g.1.norm + 1) := by
    exact_mod_cast hw.1
  have w2 : (wordLength S0 z : ℝ) ≤ wordLength S0 (g * z) + (g.1.norm + 1) := by
    exact_mod_cast hw.2
  have q1 : E (Real.log 3) (g * z) ≤ QQ g * E (Real.log 3) z := by
    unfold E QQ
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [h_pos]
  have q2 : E (Real.log 3) z ≤ QQ g * E (Real.log 3) (g * z) := by
    unfold E QQ
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [h_pos]
  have hE0 := E_pos (Real.log 3) z
  have hE0' := E_pos (Real.log 3) (g * z)
  have tri : |E s (g * z) - E s z * KK g (.point z)| ≤
      E (Real.log 3) (g * z) + E (Real.log 3) z * QQ g := by
    rw [abs_le]
    have := mul_le_mul m1 hKQ hK.le hE0.le
    have h0 : 0 < E s z * KK g (.point z) := by positivity
    constructor <;> linarith
  by_cases h1 : noA z.1
  · have e1 : B0 z = E (Real.log 3) z := if_pos h1
    refine tri.trans ?_
    have h5 : 0 ≤ dd g s * E s z := by positivity
    have h6 : CC g * (B0 z + B0 (g * z)) = 2 * QQ g * B0 z + (1 + QQ g * QQ g) * B0 z +
      CC g * B0 (g * z) := by unfold CC; ring
    have h7 : 0 ≤ (1 + QQ g * QQ g) * B0 z := by positivity
    have h8 : 0 ≤ CC g * B0 (g * z) := by positivity
    rw [h6, e1] at *
    linarith
  · by_cases h2 : noA (g * z).1
    · have e1 : B0 (g * z) = E (Real.log 3) (g * z) := if_pos h2
      refine tri.trans ?_
      have h5 : 0 ≤ dd g s * E s z := by positivity
      have h6 : CC g * (B0 z + B0 (g * z)) = 2 * QQ g * B0 (g * z) +
        (1 + QQ g * QQ g) * B0 (g * z) + CC g * B0 z := by unfold CC; ring
      have h7 : 0 ≤ 2 * QQ g * B0 (g * z) := by positivity
      have h8 : 0 ≤ CC g * B0 z := by positivity
      have h9 := mul_le_mul_of_nonneg_right q2 hQ.le
      rw [h6, e1] at *
      linarith
    · have e1 : wordLength S0 z = z.1.norm := by rw [wl, ee_zero h1, add_zero]
      have e2 : wordLength S0 (g * z) = (g * z).1.norm := by rw [wl, ee_zero h2, add_zero]
      have hk := kk_abs g (.point z)
      have hkp := kk_point g z
      set k : ℤ := ((g * z).1.norm : ℤ) - z.1.norm with hkdef
      have hkk : kk g (.point z) = (k : ℝ) := by rw [hkp, hkdef]; push_cast; rfl
      have h3 : E s (g * z) = E s z * Real.exp (-s * k) := by
        unfold E
        rw [← Real.exp_add, e1, e2, hkdef]
        congr 1; push_cast; ring
      have h4 : |Real.exp (-s * k) - KK g (.point z)| ≤ dd g s := by
        unfold dd KK
        rw [hkk]
        apply Finset.single_le_sum
          (f := fun k : ℤ => |Real.exp (-s * k) - Real.exp (-Real.log 3 * k)|)
          (fun _ _ => abs_nonneg _)
        rw [Finset.mem_Icc]
        rw [hkk, abs_le] at hk
        exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
      rw [h3, ← mul_sub, abs_mul, abs_of_pos hE]
      have h8 : 0 ≤ CC g * (B0 z + B0 (g * z)) := by positivity
      have := mul_le_mul_of_nonneg_left h4 hE.le
      linarith

lemma diff_tendsto (g : G) {s : ℕ → ℝ} (hs : ∀ n, Real.log 3 < s n)
    (hl : Tendsto s atTop (𝓝 (Real.log 3))) (φ : Bordification S0 → ℝ) (M : ℝ)
    (hM : ∀ x, |φ x| ≤ M) :
    Tendsto (fun n => (∑' z, E (s n) z * φ (act g⁻¹ (.point z))) / (∑' z, E (s n) z) -
      (∑' z, E (s n) z * (φ (.point z) * KK g (.point z))) / ∑' z, E (s n) z) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (.point 1))
  have hBg : Summable fun z => B0 (g * z) := B0_summable.comp_injective (mul_right_injective g)
  set B : ℝ := ∑' z, (B0 z + B0 (g * z))
  have hZ := Z_tendsto hs hl
  have hlim : Tendsto (fun n => M * (dd g (s n) + CC g * B / ∑' z, E (s n) z)) atTop (𝓝 0) := by
    have := ((dd_tendsto g hl).add (hZ.const_div_atTop (CC g * B))).const_mul M
    simpa using this
  refine squeeze_zero_norm (fun n => ?_) hlim
  have hsum := (E_summable_iff _).2 (hs n)
  have hZ0 : 0 < ∑' z, E (s n) z := hsum.tsum_pos (fun z => (E_pos _ z).le) 1 (E_pos _ _)
  have hsg : Summable fun z => E (s n) (g * z) := hsum.comp_injective (mul_right_injective g)
  have e1 : ∑' z, E (s n) z * φ (act g⁻¹ (.point z)) = ∑' z, E (s n) (g * z) * φ (.point z) := by
    rw [← (Equiv.mulLeft g).tsum_eq]
    congr 1
    funext z
    simp [act]
  have s1 : Summable fun z => E (s n) (g * z) * φ (.point z) := by
    refine Summable.of_norm_bounded (hsg.mul_right M) fun z => ?_
    rw [norm_mul, Real.norm_of_nonneg (E_pos _ _).le]
    exact mul_le_mul_of_nonneg_left (hM _) (E_pos _ _).le
  have s2 : Summable fun z => E (s n) z * (φ (.point z) * KK g (.point z)) := by
    refine Summable.of_norm_bounded (hsum.mul_right (M * QQ g)) fun z => ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (E_pos _ _).le]
    refine mul_le_mul_of_nonneg_left ?_ (E_pos _ _).le
    rw [Real.norm_of_nonneg (KK_pos _ _).le]
    exact mul_le_mul (hM _) (KK_le _ _) (KK_pos _ _).le hM0
  rw [e1, ← sub_div, ← s1.tsum_sub s2, norm_div, Real.norm_of_nonneg hZ0.le, div_le_iff₀ hZ0]
  have hsb : Summable fun z => M * (dd g (s n) * E (s n) z + CC g * (B0 z + B0 (g * z))) :=
    ((hsum.mul_left _).add ((B0_summable.add hBg).mul_left _)).mul_left _
  have hb : ∀ z, ‖E (s n) (g * z) * φ (.point z) - E (s n) z * (φ (.point z) * KK g (.point z))‖ ≤
      M * (dd g (s n) * E (s n) z + CC g * (B0 z + B0 (g * z))) := by
    intro z
    have h1 := term_bound g z (hs n)
    have h2 : E (s n) (g * z) * φ (.point z) - E (s n) z * (φ (.point z) * KK g (.point z)) =
      φ (.point z) * (E (s n) (g * z) - E (s n) z * KK g (.point z)) := by ring
    rw [h2, norm_mul]
    exact mul_le_mul (hM _) h1 (abs_nonneg _) hM0
  refine (tsum_of_norm_bounded hsb.hasSum hb).trans (le_of_eq ?_)
  have t1 : ∑' z, M * (dd g (s n) * E (s n) z + CC g * (B0 z + B0 (g * z))) =
      M * (dd g (s n) * (∑' z, E (s n) z) + CC g * B) := by
    rw [tsum_mul_left, (hsum.mul_left _).tsum_add ((B0_summable.add hBg).mul_left _), tsum_mul_left,
      tsum_mul_left]
  rw [t1, mul_assoc, add_mul, div_mul_cancel₀ _ hZ0.ne']

instance : MeasurableSpace (Bordification S0) := borel _
instance : BorelSpace (Bordification S0) := ⟨rfl⟩

lemma ideal_inj : Function.Injective (Bordification.ideal : Boundary S0 → Bordification S0) := by
  intro a b h; cases h; rfl

lemma ideal_emb : IsClosedEmbedding (Bordification.ideal : Boundary S0 → Bordification S0) := by
  refine ⟨⟨⟨rfl⟩, ideal_inj⟩, ?_⟩
  rw [← isOpen_compl_iff, open_iff]
  intro ζ hζ
  exact absurd ⟨ζ, rfl⟩ hζ

lemma translate_cont (g : G) : Continuous (translate S0 g) := by
  rw [ideal_emb.isInducing.continuous_iff]
  exact (act_cont g).comp ideal_emb.continuous

lemma rn_main (ν : Measure (Boundary S0)) (hν : IsPattersonSullivan S0 ν) (g : G) :
    compMeasure S0 ν g = ν.withDensity (fun ζ => ENNReal.ofReal (KK g (.ideal ζ))) := by
  obtain ⟨hp, s, hs, hl, hφ⟩ := hν
  rw [crit] at hl
  simp only [crit] at hs
  have hcont : Continuous fun ζ : Boundary S0 => KK g (.ideal ζ) :=
    (KK_cont g).comp ideal_emb.continuous
  have hint : Integrable (fun ζ : Boundary S0 => KK g (.ideal ζ)) ν := by
    refine Integrable.of_bound hcont.measurable.aestronglyMeasurable (QQ g)
      (Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_of_nonneg (KK_pos _ _).le]
    exact KK_le _ _
  have hfin : IsFiniteMeasure (ν.withDensity (fun ζ => ENNReal.ofReal (KK g (.ideal ζ)))) :=
    isFiniteMeasure_withDensity_ofReal hint.2
  have htm : Measurable (translate S0 g⁻¹) := (translate_cont g⁻¹).measurable
  have hfin' : IsFiniteMeasure (compMeasure S0 ν g) := by unfold compMeasure; infer_instance
  have him : Measurable (Bordification.ideal : Boundary S0 → Bordification S0) :=
    ideal_emb.continuous.measurable
  have key : (compMeasure S0 ν g).map Bordification.ideal =
      (ν.withDensity (fun ζ => ENNReal.ofReal (KK g (.ideal ζ)))).map Bordification.ideal := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    rw [integral_map him.aemeasurable φ.continuous.measurable.aestronglyMeasurable,
      integral_map him.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
    unfold compMeasure
    have hφi : Continuous fun ζ : Boundary S0 => φ (.ideal ζ) :=
      φ.continuous.comp ideal_emb.continuous
    rw [integral_map htm.aemeasurable hφi.measurable.aestronglyMeasurable]
    rw [integral_withDensity_eq_integral_toReal_smul (hcont.measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    let φ1 : BoundedContinuousFunction (Bordification S0) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun x => φ (act g⁻¹ x), φ.continuous.comp (act_cont _)⟩
    let φ2 : BoundedContinuousFunction (Bordification S0) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun x => φ x * KK g x, φ.continuous.mul (KK_cont g)⟩
    have h1 := hφ φ1
    have h2 := hφ φ2
    have h3 := diff_tendsto g hs hl φ ‖φ‖ (fun x => φ.norm_coe_le_norm x)
    have h4 := tendsto_nhds_unique (h1.sub h2) h3
    have h5 : ∫ ζ, φ1 (.ideal ζ) ∂ν = ∫ ζ, φ2 (.ideal ζ) ∂ν := sub_eq_zero.1 h4
    have h6 : (fun ζ : Boundary S0 => (ENNReal.ofReal (KK g (.ideal ζ))).toReal • φ (.ideal ζ)) =
        fun ζ => φ2 (.ideal ζ) := by
      funext ζ
      rw [ENNReal.toReal_ofReal (KK_pos _ _).le, smul_eq_mul, mul_comm]
      rfl
    rw [h6]
    exact h5
  have hme := ideal_emb.measurableEmbedding
  rw [← hme.comap_map (compMeasure S0 ν g), key, hme.comap_map]

end PSProof

namespace PSProof

instance : SecondCountableTopology (Bordification S0) :=
  (Psi_cont.isClosedEmbedding Psi_inj).isEmbedding.secondCountableTopology

instance : MeasurableSpace G := ⊤
instance : DiscreteMeasurableSpace G := ⟨fun _ => trivial⟩

noncomputable def pm (s : ℝ) (hs : Real.log 3 < s) : PMF G :=
  ⟨fun z => ENNReal.ofReal (E s z / ∑' z, E s z), by
    have hsum := (E_summable_iff _).2 hs
    have hZ0 : 0 < ∑' z, E s z := hsum.tsum_pos (fun z => (E_pos _ z).le) 1 (E_pos _ _)
    rw [ENNReal.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg
      (fun z => (div_pos (E_pos s z) hZ0).le) (hsum.div_const _), tsum_div_const,
      div_self hZ0.ne', ENNReal.ofReal_one]⟩

noncomputable def mm (s : ℝ) (hs : Real.log 3 < s) : ProbabilityMeasure (Bordification S0) :=
  ⟨(pm s hs).toMeasure.map Bordification.point,
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

lemma mm_int (s : ℝ) (hs : Real.log 3 < s) (φ : BoundedContinuousFunction (Bordification S0) ℝ) :
    ∫ x, φ x ∂(mm s hs : Measure (Bordification S0)) =
      (∑' z, E s z * φ (.point z)) / ∑' z, E s z := by
  have hm : Measurable (Bordification.point : G → Bordification S0) := measurable_of_countable _
  have hsum := (E_summable_iff _).2 hs
  have hZ0 : 0 < ∑' z, E s z := hsum.tsum_pos (fun z => (E_pos _ z).le) 1 (E_pos _ _)
  change ∫ x, φ x ∂((pm s hs).toMeasure.map Bordification.point) = _
  rw [integral_map hm.aemeasurable φ.continuous.measurable.aestronglyMeasurable,
    PMF.integral_eq_tsum]
  · rw [← tsum_div_const]
    congr 1
    funext z
    change (ENNReal.ofReal (E s z / ∑' z, E s z)).toReal • φ (.point z) = _
    rw [ENNReal.toReal_ofReal (div_pos (E_pos s z) hZ0).le, smul_eq_mul]
    ring
  · refine Integrable.of_bound (φ.continuous.measurable.comp hm).aestronglyMeasurable ‖φ‖
      (Eventually.of_forall fun z => φ.norm_coe_le_norm _)

open Classical in
noncomputable def ind (z : G) : BoundedContinuousFunction (Bordification S0) ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => if (Psi x).2 z = true then 1 else 0, by
    have h2 : Continuous fun b : Bool => if b = true then (1 : ℝ) else 0 :=
      continuous_of_discreteTopology
    exact h2.comp ((continuous_apply z).comp (continuous_snd.comp Psi_cont))⟩

open Classical in
lemma ind_apply (z : G) (x : Bordification S0) : ind z x = if x = .point z then 1 else 0 := by
  simp [ind, Psi]

lemma exists_PS : ∃ ν : Measure (Boundary S0), IsPattersonSullivan S0 ν := by
  classical
  let s : ℕ → ℝ := fun n => Real.log 3 + 1 / ((n : ℝ) + 1)
  have hs : ∀ n, Real.log 3 < s n := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [s]; linarith
  have hl : Tendsto s atTop (𝓝 (Real.log 3)) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (Real.log 3)
    rw [add_zero] at this
    exact this
  obtain ⟨μ, ψ, hψ, hlim⟩ := CompactSpace.tendsto_subseq fun n => mm (s n) (hs n)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlim
  have hl' : Tendsto (s ∘ ψ) atTop (𝓝 (Real.log 3)) := hl.comp hψ.tendsto_atTop
  have hs' : ∀ n, Real.log 3 < (s ∘ ψ) n := fun n => hs _
  have hpt : ∀ z : G, (μ : Measure (Bordification S0)) {Bordification.point z} = 0 := by
    intro z
    have h1 := hlim (ind z)
    have h2 : Tendsto (fun n => E ((s ∘ ψ) n) z / ∑' z, E ((s ∘ ψ) n) z) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => div_nonneg (E_pos _ _).le (tsum_nonneg fun z => (E_pos _ _).le))
        (fun n => ?_) ((Z_tendsto hs' hl').const_div_atTop (E (Real.log 3) z))
      exact div_le_div_of_nonneg_right (E_mono (hs' n).le z) (tsum_nonneg fun z => (E_pos _ _).le)
    have h3 : ∫ x, ind z x ∂(μ : Measure (Bordification S0)) = 0 := by
      refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
      change _ = ∫ x, ind z x ∂(mm (s (ψ n)) (hs (ψ n)) : Measure (Bordification S0))
      rw [mm_int]
      congr 1
      rw [tsum_eq_single z]
      · simp [ind_apply]
      · intro z' hz'
        rw [ind_apply, if_neg, mul_zero]
        intro h; exact hz' (by cases h; rfl)
    have h4 : (fun x => ind z x) = Set.indicator {Bordification.point z} (1 : Bordification S0 → ℝ) := by
      funext x
      rw [ind_apply]
      simp [Set.indicator]
    have hms : MeasurableSet ({Bordification.point z} : Set (Bordification S0)) :=
      measurableSet_singleton _
    rw [h4, integral_indicator_one hms] at h3
    rwa [measureReal_eq_zero_iff] at h3
  have hme := ideal_emb.measurableEmbedding
  have hmap : ((μ : Measure (Bordification S0)).comap Bordification.ideal).map Bordification.ideal =
      (μ : Measure (Bordification S0)) := by
    rw [hme.map_comap]
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    refine measure_mono_null (t := ⋃ z : G, {Bordification.point z}) ?_ (measure_iUnion_null hpt)
    rintro (z | ζ) hx
    · exact Set.mem_iUnion.2 ⟨z, rfl⟩
    · exact absurd ⟨ζ, rfl⟩ hx
  refine ⟨(μ : Measure (Bordification S0)).comap Bordification.ideal, ⟨?_⟩, s ∘ ψ, ?_, ?_, ?_⟩
  · have h1 : (((μ : Measure (Bordification S0)).comap Bordification.ideal).map
        Bordification.ideal) Set.univ = 1 := by rw [hmap]; exact measure_univ
    rwa [hme.map_apply, Set.preimage_univ] at h1
  · rw [crit]; exact hs'
  · rw [crit]; exact hl'
  · intro φ
    have h1 := hlim φ
    have h2 : ∫ ζ, φ (.ideal ζ) ∂((μ : Measure (Bordification S0)).comap Bordification.ideal) =
        ∫ x, φ x ∂(μ : Measure (Bordification S0)) := by
      conv_rhs => rw [← hmap]
      rw [hme.integral_map]
    rw [h2]
    refine h1.congr fun n => ?_
    exact mm_int _ _ φ

/-! the Busemann function -/

lemma noA_inv (w : F) : noA w⁻¹ ↔ noA w := by
  have h : ∀ w : F, noA w → noA w⁻¹ := by
    intro w h l hl
    rw [FreeGroup.toWord_inv, FreeGroup.invRev] at hl
    simp only [List.mem_reverse, List.mem_map] at hl
    obtain ⟨a, ha, rfl⟩ := hl
    exact h a ha
  exact ⟨fun h1 => by simpa using h _ h1, h w⟩

noncomputable def qq (z : G) : ℝ := (wordDist S0 z 1 : ℝ) - wordDist S0 z (1, tt)

lemma qq_eq (z : G) : qq z = (ee z⁻¹ : ℝ) - ee (z⁻¹ * (1, tt)) := by
  unfold qq wordDist
  rw [wl, wl]
  simp

lemma qq_zero {z : G} (h : ¬ noA z.1) : qq z = 0 := by
  have h' : ¬ noA z.1⁻¹ := fun h1 => h ((noA_inv _).1 h1)
  have h1 : ee z⁻¹ = 0 := by
    unfold ee; rw [if_neg]; rintro ⟨_, h2⟩; exact h' h2
  have h2 : ee (z⁻¹ * (1, tt)) = 0 := by
    unfold ee; rw [if_neg]; rintro ⟨_, h2⟩; exact h' (by simpa using h2)
  rw [qq_eq, h1, h2]; simp

lemma qq_neg {w : F} (h : noA w) : qq (w, 1) = -1 := by
  have h' : noA w⁻¹ := (noA_inv _).2 h
  have h1 : ee ((w, 1) : G)⁻¹ = 0 := by simp [ee]
  have h2 : ee (((w, 1) : G)⁻¹ * (1, tt)) = 1 := by
    unfold ee; rw [if_pos]
    refine ⟨by simpa using tt_ne, ?_⟩
    simpa using h'
  rw [qq_eq, h1, h2]; simp

lemma qq_ge (z : G) : -1 ≤ qq z := by
  rw [qq_eq]
  have h1 : (ee (z⁻¹ * (1, tt)) : ℝ) ≤ 1 := by exact_mod_cast ee_le _
  have h2 : (0 : ℝ) ≤ ee z⁻¹ := Nat.cast_nonneg _
  linarith

abbrev fl (ζ : Boundary S0) : Filter G := comap Bordification.point (𝓝 (Bordification.ideal ζ))

lemma fl_neBot (ζ : Boundary S0) : (fl ζ).NeBot := by
  rw [comap_neBot_iff]
  intro t ht
  obtain ⟨n, hn⟩ := (mem_nhds_ideal ζ t).1 ht
  induction ζ using Quot.ind with | _ r
  obtain ⟨m, hm⟩ := (ev_all (rayw_ev r) n).exists
  exact ⟨r.1 m, hn _ hm⟩

lemma bus_zero (ζ : Boundary S0) (i : ℕ) (β : Bool) (h : bw ζ i = some (0, β)) :
    busemann S0 ζ (1, tt) 1 = 0 := by
  have := fl_neBot ζ
  have h1 : ∀ᶠ z in fl ζ, qq z = 0 := by
    have h2 : ∀ᶠ x in 𝓝 (Bordification.ideal ζ), W x i = bw ζ i :=
      (mem_nhds_ideal ζ _).2 ⟨i + 1, fun x hx => hx i (by omega)⟩
    filter_upwards [tendsto_comap.eventually h2] with z hz
    apply qq_zero
    intro h3
    have h4 : pd z.1 i = some (0, β) := hz.trans h
    have := h3 _ (List.mem_of_getElem? h4)
    simp at this
  change liminf qq (fl ζ) = 0
  rw [liminf_congr h1, liminf_const]

lemma bus_neg (ζ : Boundary S0) (h : ∀ i, bw ζ i = some (1, true)) :
    busemann S0 ζ (1, tt) 1 ≤ -1 := by
  have := fl_neBot ζ
  change liminf qq (fl ζ) ≤ -1
  apply liminf_le_of_frequently_le
  · rw [frequently_iff]
    intro U hU
    obtain ⟨t, ht, htU⟩ := mem_comap.1 hU
    obtain ⟨n, hn⟩ := (mem_nhds_ideal ζ t).1 ht
    have hw : ((FreeGroup.of 1 : F) ^ n).toWord = List.replicate n (1, true) :=
      FreeGroup.toWord_of_pow 1 n
    refine ⟨((FreeGroup.of 1) ^ n, 1), htU ?_, ?_⟩
    · apply hn
      intro i hi
      rw [h]
      simp only [W, pd]
      rw [hw]
      simp [hi]
    · rw [qq_neg]
      intro l hl
      rw [hw] at hl
      rw [(List.mem_replicate.1 hl).2]
  · exact ⟨-1, eventually_map.2 (Eventually.of_forall qq_ge)⟩

lemma bus_disc : ¬ Continuous fun ζ : Boundary S0 => busemann S0 ζ (1, tt) 1 := by
  intro hc
  obtain ⟨ζ, hζ⟩ := bw_surj (fun _ => (1, true)) (fun i _ => rfl)
  have h1 : {η : Boundary S0 | busemann S0 η (1, tt) 1 < -1 / 2} ∈ 𝓝 ζ := by
    apply (isOpen_Iio.preimage hc).mem_nhds
    have := bus_neg ζ hζ
    change busemann S0 ζ (1, tt) 1 < -1 / 2
    linarith
  rw [ideal_emb.isInducing.nhds_eq_comap, mem_comap] at h1
  obtain ⟨t, ht, htU⟩ := h1
  obtain ⟨n, hn⟩ := (mem_nhds_ideal ζ t).1 ht
  obtain ⟨η, hη⟩ := bw_surj (fun i => if i < n then (1, true) else (0, true)) (fun i _ => by
    split_ifs <;> rfl)
  have h2 : η ∈ {η : Boundary S0 | busemann S0 η (1, tt) 1 < -1 / 2} := by
    apply htU
    apply hn
    intro i hi
    change bw η i = bw ζ i
    rw [hη, hζ, if_pos hi]
  have h3 := bus_zero η n true (by rw [hη]; simp)
  have h4 : busemann S0 η (1, tt) 1 < -1 / 2 := h2
  rw [h3] at h4
  norm_num at h4

end PSProof

theorem OMA.solution : type_of% @OMA.S_mo_199381_c2.main := by
  refine ⟨PSProof.G, inferInstance, PSProof.S0, PSProof.S0_fin, PSProof.gen, PSProof.hyp,
    PSProof.notfree, ⟨_, _, PSProof.bus_disc⟩, PSProof.exists_PS, fun ν hν g => ?_⟩
  have h1 := PSProof.rn_main ν hν g
  have hc : Continuous fun ζ : Boundary PSProof.S0 => PSProof.KK g (.ideal ζ) :=
    (PSProof.KK_cont g).comp PSProof.ideal_emb.continuous
  have : IsProbabilityMeasure ν := hν.1
  refine ⟨fun ζ => PSProof.KK g (.ideal ζ), hc, fun ζ => Real.exp_pos _, h1, ?_⟩
  rw [h1]
  exact Measure.rnDeriv_withDensity ν hc.measurable.ennreal_ofReal

