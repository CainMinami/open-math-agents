import OMAStatements.S_mo_10764_c2

namespace OMA.S_mo_10764_c2
open Function
noncomputable section

variable {X Y Z : Type} {f : X → X} {g : Y → Y}

private lemma mapped {u : X → Y} (hu : Semiconj u f g) {x : X}
    (hx : 0 < minimalPeriod f x) :
    0 < minimalPeriod g (u x) ∧ minimalPeriod g (u x) ≤ minimalPeriod f x := by
  have h := (isPeriodicPt_minimalPeriod f x).map hu
  exact ⟨h.minimalPeriod_pos hx, h.minimalPeriod_le hx⟩

private lemma project_top (d : ℕ) (x : Layer f d) (b : ℤ) :
    project f d (Finsupp.single (inclusion f d x) b) = Finsupp.single x b := by
  simp only [project, Finsupp.lcomapDomain_apply, Finsupp.comapDomain_single]

private lemma project_lower {d : ℕ} (x : Stage f d) (b : ℤ) (hx : degree f x.val < d) :
    project f d (Finsupp.single x b) = 0 := by
  classical
  ext y
  have h : x ≠ inclusion f d y := by
    rintro rfl
    exact hx.ne y.property.2
  simp [project, Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply,
    h]

private lemma relativeH : RelativeH0 := by
  classical
  constructor
  · intro X f d
    refine ⟨(Finsupp.leftInverse_lcomapDomain_mapDomain (R := ℤ) (M := ℤ)
      (inclusion f d) (inclusion f d).injective).surjective, ?_⟩
    intro z
    constructor
    · intro hz x hx
      refine lt_of_le_of_ne x.property.2 fun he => ?_
      have e := DFunLike.congr_fun hz (⟨x.val, x.property.1, he⟩ : Layer f d)
      exact Finsupp.mem_support_iff.mp hx e
    · intro hz
      ext x
      change z (inclusion f d x) = 0
      by_contra h
      exact (hz _ (Finsupp.mem_support_iff.mpr h)).ne x.property.2
  intro X Y f g u hu d
  have mono (x : Stage f d) : degree g (u x.val) ≤ degree f x.val := by
    have := mapped hu x.property.1
    unfold degree
    omega
  let v : Stage f d → Stage g d := fun x =>
    ⟨u x.val, (mapped hu x.property.1).1, (mono x).trans x.property.2⟩
  refine ⟨v, fun _ => rfl, ?_⟩
  apply Finsupp.lhom_ext
  intro x b
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  rcases lt_or_eq_of_le x.property.2 with hx | hx
  · rw [project_lower x b hx, map_zero, project_lower (v x) b ((mono x).trans_lt hx)]
  let y : Layer f d := ⟨x.val, x.property.1, hx⟩
  have eqx : project f d (Finsupp.single x b) = Finsupp.single y b := project_top d y b
  rw [eqx]
  have hp : 0 < minimalPeriod g (u y.val) := (v x).property.1
  rcases lt_or_eq_of_le (v x).property.2 with hv | hv
  · have hn : degree g (u y.val) ≠ d := hv.ne
    rw [project_lower _ b hv]
    simp [push, hn]
  · have he : degree g (u y.val) = d := hv
    have eqv : project g d (Finsupp.single (v x) b) =
        Finsupp.single (⟨u y.val, hp, he⟩ : Layer g d) b :=
      project_top d ⟨u y.val, hp, he⟩ b
    rw [eqv]
    simp [push, hp, he, Finsupp.smul_single]

private lemma functor_laws : Functorial := by
  classical
  constructor
  · intro X f d
    apply Finsupp.lhom_ext
    intro x b
    simp [push, x.property, Finsupp.smul_single]
  intro X Y Z f g h u v hu hv d
  apply Finsupp.lhom_ext
  intro x b
  have h₁ := mapped hu x.property.1
  have h₂ := mapped hv h₁.1
  by_cases he : degree g (u x.val) = d
  · simp [push, h₁.1, he]
  · have hn : degree h (v (u x.val)) ≠ d := by
      have hx := x.property.2
      unfold degree at *
      omega
    simp [push, he, hn]

private lemma layerFinite (hf : finiteFix f) (d : ℕ) : Finite (Layer f d) := by
  have := hf (d/2+1) (by omega)
  let u : Layer f d → ptsOfPeriod f (d/2+1) := fun x => ⟨x.val, by
    have hx := x.property
    unfold degree at hx
    rw [show d/2+1 = minimalPeriod f x.val by omega]
    exact isPeriodicPt_minimalPeriod f _⟩
  exact Finite.of_injective u fun _ _ e => Subtype.ext (congrArg (fun z : ptsOfPeriod f (d/2+1) => z.val) e)

private def advance (n : ℕ) {d : ℕ} (x : Layer f d) : Layer f d :=
  ⟨f^[n] x.val, by
    unfold degree
    rw [minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.mp x.property.1)]
    exact x.property⟩

private lemma action (n : ℕ) {d : ℕ} (x : Layer f d) :
    (push f f f (fun _ => rfl) d ^ n) (Finsupp.single x 1) =
      Finsupp.single (advance n x) 1 := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    unfold push
    rw [Finsupp.linearCombination_single, one_smul]
    have eq : f (advance n x).val = (advance (n+1) x).val :=
      (iterate_succ_apply' f n x.val).symm
    rw [dif_pos (show 0 < minimalPeriod f (f (advance n x).val) ∧
      degree f (f (advance n x).val) = d by rw [eq]; exact (advance (n+1) x).property)]
    exact congrArg (fun y : Layer f d => Finsupp.single y (1 : ℤ)) (Subtype.ext eq)

private abbrev Slice (f : X → X) (n d : ℕ) :=
  {x : Layer f d // IsPeriodicPt f n x.val}

/- 在周期层的标准基上，迭代的矩阵是置换矩阵。对角元为一恰好对应于该层的不动点。 -/
private lemma computeTerm (hf : finiteFix f) (n d : ℕ) :
    term f n d = (Nat.card (Slice f n d) : ℤ) := by
  classical
  have := layerFinite hf d
  let := Fintype.ofFinite (Layer f d)
  unfold term
  rw [LinearMap.trace_eq_matrix_trace ℤ (Finsupp.basisSingleOne (ι := Layer f d)),
    Matrix.trace, Finset.mul_sum, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro x _
  have sign : (-1 : ℤ)^d = 1 := by
    rw [← x.property.2, degree, pow_mul]
    simp
  have test : advance n x = x ↔ IsPeriodicPt f n x.val :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  simp [sign, Matrix.diag_apply, LinearMap.toMatrix_apply, action, Finsupp.single_apply, test]

private lemma deg_lt {n : ℕ} (hn : 0 < n) (x : ptsOfPeriod f n) :
    degree f x.val < 2*n := by
  have h := IsPeriodicPt.minimalPeriod_le hn (mem_ptsOfPeriod.mp x.property)
  unfold degree
  omega

private def partitionFix {n : ℕ} (hn : 0 < n) :
    (Σ d : Fin (2*n), Slice f n d.val) ≃ ptsOfPeriod f n where
  toFun x := ⟨x.2.val.val, x.2.property⟩
  invFun x := ⟨⟨degree f x.val, deg_lt hn x⟩,
    ⟨⟨x.val, (mem_ptsOfPeriod.mp x.property).minimalPeriod_pos hn, rfl⟩, x.property⟩⟩
  left_inv := by
    rintro ⟨⟨d, hd⟩, ⟨⟨x, hp, he⟩, hx⟩⟩
    change degree f x = d at he
    subst d
    rfl
  right_inv _ := rfl

private lemma formula (hf : finiteFix f) : Lefschetz f (counts f) := by
  intro n hn
  have zero : ∀ d ≥ 2*n, term f n d = 0 := by
    intro d hd
    have : IsEmpty (Slice f n d) := ⟨fun x =>
      (not_lt_of_ge hd) (x.val.property.2 ▸ deg_lt hn (⟨x.val.val, x.property⟩ : ptsOfPeriod f n))⟩
    rw [computeTerm hf]
    simp
  refine ⟨rfl, zero, ?_⟩
  have : ∀ d, Finite (Layer f d) := layerFinite hf
  have total : counts f n = ∑ d ∈ Finset.range (2*n), term f n d := by
    rw [counts, ← Nat.card_congr (partitionFix (f := f) hn), Nat.card_sigma,
      ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => (computeTerm hf n i.val).symm
  rw [total]
  exact hasSum_sum_of_ne_finset_zero fun d hd => zero d (by simpa using hd)

/- 次数有界时，所有周期点都被同一个阶乘次迭代固定。反向利用一个周期轨道
   已经给相应的迭代提供了至少一个周期长度那么多的不动点。 -/
private lemma bounded (hf : finiteFix f) : boundedH f ↔ boundedCounts (counts f) := by
  constructor
  · rintro ⟨D, hD⟩
    have := hf D.factorial (Nat.factorial_pos _)
    refine ⟨counts f D.factorial, fun n hn => ?_⟩
    have inc : ptsOfPeriod f n ⊆ ptsOfPeriod f D.factorial := by
      intro x hx
      have pos := (mem_ptsOfPeriod.mp hx).minimalPeriod_pos hn
      have lt : degree f x < D := by
        by_contra! h
        have := hD _ h
        let a : Layer f (degree f x) := ⟨x, pos, rfl⟩
        have he := Subsingleton.elim (Finsupp.single a (1 : ℤ)) (0 : H f (degree f x))
        simpa using DFunLike.congr_fun he a
      unfold degree at lt
      exact isPeriodicPt_iff_minimalPeriod_dvd.mpr (Nat.dvd_factorial pos (by omega))
    exact Int.ofNat_le.mpr (Nat.card_le_card_of_injective (Set.inclusion inc)
      (Set.inclusion_injective inc))
  · rintro ⟨C, hC⟩
    refine ⟨2*C.toNat+1, fun d hd => ?_⟩
    have : IsEmpty (Layer f d) := by
      constructor
      intro x
      have hx := x.property
      let m := minimalPeriod f x.val
      have := hf m hx.1
      let u : Fin m → ptsOfPeriod f m :=
        fun i => ⟨f^[i.val] x.val, (isPeriodicPt_minimalPeriod f x.val).apply_iterate i.val⟩
      have inj : Injective u := fun i j e => Fin.ext
        (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (congrArg Subtype.val e))
      have le := Nat.card_le_card_of_injective u inj
      rw [Nat.card_fin] at le
      have hi := hC m hx.1
      unfold counts at hi
      unfold degree at hx
      dsimp [m] at *
      omega
    infer_instance

variable {V E : Type} (G : Graph V E) (P : E → Prop)

private def valid : List E → V → V → Prop
  | [], i, j => i = j
  | e :: l, i, j => P e ∧ G.src e = i ∧ valid l (G.dst e) j

private abbrev Path (n : ℕ) (i j : V) :=
  {l : List E // l.length = n ∧ valid G P l i j}

private abbrev Edge (i j : V) := {e : E // P e ∧ G.src e = i ∧ G.dst e = j}

private def splitEdge (n : ℕ) (i j : V) :
    Path G P (n+1) i j ≃ Σ k, Edge G P i k × Path G P n k j where
  toFun
    | ⟨[], h, _⟩ => by simp at h
    | ⟨e :: l, h, hw⟩ =>
        ⟨G.dst e, ⟨e, hw.1, hw.2.1, rfl⟩, ⟨l, Nat.succ.inj h, hw.2.2⟩⟩
  invFun
    | ⟨k, ⟨e, hp, hs, ht⟩, ⟨l, h, hw⟩⟩ =>
        ⟨e :: l, by simp [h], hp, hs, ht.symm ▸ hw⟩
  left_inv := by
    rintro ⟨_ | ⟨e,l⟩, h, hw⟩
    · simp at h
    · rfl
  right_inv := by
    rintro ⟨k, ⟨e, hp, hs, ht⟩, ⟨l, h, hw⟩⟩
    subst k
    rfl

section
variable [Fintype V] [Finite E]

private lemma pathFinite (n : ℕ) (i j : V) : Finite (Path G P n i j) := by
  induction n generalizing i with
  | zero =>
    have : Subsingleton (Path G P 0 i j) := ⟨fun x y => Subtype.ext
      ((List.length_eq_zero_iff.mp x.property.1).trans
       (List.length_eq_zero_iff.mp y.property.1).symm)⟩
    infer_instance
  | succ n ih =>
    exact Finite.of_equiv _ (splitEdge G P n i j).symm

private lemma paths [DecidableEq V] (n : ℕ) (i j : V) :
    (Nat.card (Path G P n i j) : ℤ) = (G.adj P ^ n) i j := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split
    next h =>
      subst j
      have : Unique (Path G P 0 i i) :=
        ⟨⟨⟨[], rfl, rfl⟩⟩, fun x => Subtype.ext (List.length_eq_zero_iff.mp x.property.1)⟩
      simp
    next h =>
      have : IsEmpty (Path G P 0 i j) := ⟨by
        rintro ⟨l, hl, hw⟩
        rw [List.length_eq_zero_iff.mp hl] at hw
        exact h hw⟩
      simp
  | succ n ih =>
    have : ∀ k, Finite (Path G P n k j) := fun k => pathFinite G P n k j
    rw [Nat.card_congr (splitEdge G P n i j), Nat.card_sigma, Nat.cast_sum,
      pow_succ', Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.card_prod, Nat.cast_mul, ih]
    rfl

end

private def word (n : ℕ) (w : ℕ → E) : List E := List.ofFn fun k : Fin n => w k.val

private lemma word_valid (n : ℕ) (w : ℕ → E) (i : V) :
    valid G P (word n w) i (G.src (w n)) ↔ G.src (w 0) = i ∧
    ∀ k < n, P (w k) ∧ G.dst (w k) = G.src (w (k+1)) := by
  induction n generalizing i w with
  | zero => simp [word, valid, eq_comm]
  | succ n ih =>
    have step : word (n+1) w = w 0 :: word n (rot w) := by
      unfold word
      rw [List.ofFn_succ]
      rfl
    rw [step, valid, show w (n+1) = rot w n from rfl, ih]
    constructor
    · rintro ⟨hp, hs, he, ht⟩
      refine ⟨hs, ?_⟩
      rintro (_ | k) hk
      · exact ⟨hp, he.symm⟩
      · exact ht k (Nat.lt_of_succ_lt_succ hk)
    · rintro ⟨hs, ht⟩
      exact ⟨(ht 0 (Nat.succ_pos _)).1, hs, (ht 0 (Nat.succ_pos _)).2.symm,
        fun k hk => ht (k+1) (Nat.succ_lt_succ hk)⟩

private lemma rot_iter (w : ℕ → E) (n i : ℕ) : (rot^[n] w) i = w (i+n) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, ih]
    rfl

private lemma at_mod {n : ℕ} {w : ℕ → E} (hw : IsPeriodicPt rot n w) (i : ℕ) :
    w (i % n) = w i := by
  simpa only [rot_iter, zero_add] using congrFun (hw.iterate_mod_apply i) 0

private abbrev Raw (n : ℕ) :=
  {w : ℕ → E // IsPeriodicPt rot n w ∧ (∀ i, G.dst (w i) = G.src (w (i+1))) ∧
     ∀ i, P (w i)}

private def readWord (n : ℕ) (w : Raw G P n) : Σ i, Path G P n i i :=
  ⟨G.src (w.val 0), ⟨word n w.val, by simp [word], by
    have hw := (word_valid G P n w.val (G.src (w.val 0))).mpr
      ⟨rfl, fun k _ => ⟨w.property.2.2 k, w.property.2.1 k⟩⟩
    have e : w.val n = w.val 0 := by
      simpa only [rot_iter, zero_add] using congrFun (show rot^[n] w.val = w.val from w.property.1) 0
    rw [e] at hw
    exact hw⟩⟩

private def repeatWord {n : ℕ} (hn : 0 < n) (l : List E) (hl : l.length = n) (i : ℕ) : E :=
  l[i % n]'(hl.symm ▸ Nat.mod_lt i hn)

private lemma word_repeat {n : ℕ} (hn : 0 < n) (l : List E) (hl : l.length = n) :
    word n (repeatWord hn l hl) = l := by
  apply List.ext_getElem
  · simp [word, hl]
  · intro i _ hi
    have lt : i < n := hl ▸ hi
    simp [word, repeatWord, Nat.mod_eq_of_lt lt]

private def expandWord {n : ℕ} (hn : 0 < n) (x : Σ i, Path G P n i i) : Raw G P n := by
  let w := repeatWord hn x.2.val x.2.property.1
  have period : IsPeriodicPt rot n w := by
    change rot^[n] w = w
    funext i
    rw [rot_iter]
    simp [w, repeatWord]
  have validSrc : G.src (w 0) = x.1 := by
    have hv := x.2.property.2
    cases hl : x.2.val with
    | nil =>
      have len := x.2.property.1
      simp [hl] at len
      omega
    | cons e l =>
      rw [hl] at hv
      have eq : w 0 = e := by simp [w, repeatWord, hl]
      rw [eq]
      exact hv.2.1
  have h := (word_valid G P n w x.1).mp (by
    have endpt : w n = w 0 := by
      simpa only [rot_iter, zero_add] using congrFun (show rot^[n] w = w from period) 0
    rw [endpt, validSrc, show word n w = x.2.val from word_repeat hn _ _]
    exact x.2.property.2)
  have all : ∀ i, P (w i) ∧ G.dst (w i) = G.src (w (i+1)) := by
    intro i
    have a := h.2 (i % n) (Nat.mod_lt i hn)
    rw [at_mod period, ← at_mod period (i % n + 1), Nat.mod_add_mod, at_mod period] at a
    exact a
  exact ⟨w, period, fun i => (all i).2, fun i => (all i).1⟩

/- 读前 n 条边与周期延拓互逆。周期允许严格整除 n。 -/
private def circuits {n : ℕ} (hn : 0 < n) : Raw G P n ≃ Σ i, Path G P n i i where
  toFun := readWord G P n
  invFun := expandWord G P hn
  left_inv w := by
    apply Subtype.ext
    funext i
    change repeatWord hn (word n w.val) (by simp [word]) i = w.val i
    simpa [repeatWord, word] using at_mod w.property.1 i
  right_inv := by
    rintro ⟨i, ⟨l, hl, hv⟩⟩
    cases l with
    | nil => simp at hl; omega
    | cons e l =>
      have hs : G.src e = i := hv.2.1
      subst i
      apply Sigma.ext
      · change G.src (repeatWord hn (e :: l) hl 0) = G.src e
        simp [repeatWord]
      · have hh := word_repeat hn (e :: l) hl
        simp only [readWord, expandWord]
        simp [repeatWord] at hh ⊢
        exact Subtype.ext hh

private lemma shift_iter (n : ℕ) (w : Walks G P) :
    ((shift G P)^[n] w).val = rot^[n] w.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply' rot, ← ih]
    rfl

private abbrev AllWords (n : ℕ) := Raw G (fun _ => True) n

private def separate {n : ℕ} (hn : 0 < n) :
    Raw G P n ⊕ ptsOfPeriod (shift G P) n ≃ AllWords G n := by
  classical
  let inside := fun w : AllWords G n => ∀ i, P (w.val i)
  let a : Raw G P n ≃ {w : AllWords G n // inside w} :=
    { toFun := fun w => ⟨⟨w.val, w.property.1, w.property.2.1, fun _ => trivial⟩,
        w.property.2.2⟩
      invFun := fun w => ⟨w.val.val, w.val.property.1, w.val.property.2.1, w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let b : ptsOfPeriod (shift G P) n ≃ {w : AllWords G n // ¬ inside w} :=
    { toFun := fun w => ⟨⟨w.val.val, by
        change rot^[n] w.val.val = w.val.val
        rw [← shift_iter G P, show (shift G P)^[n] w.val = w.val from w.property],
        w.val.property.2.1, fun _ => trivial⟩, w.val.property.2.2⟩
      invFun := fun w => ⟨⟨w.val.val, mk_mem_periodicPts hn w.val.property.1,
        w.val.property.2.1, w.property⟩, by
          apply Subtype.ext
          rw [shift_iter]
          exact w.val.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sumCongr a b).trans (Equiv.sumCompl inside)

section
variable [Fintype V] [Finite E]

private lemma rawFinite {n : ℕ} (hn : 0 < n) : Finite (Raw G P n) := by
  have : ∀ i, Finite (Path G P n i i) := fun i => pathFinite G P n i i
  exact Finite.of_equiv _ (circuits G P hn).symm

private lemma graphFinite : finiteFix (shift G P) := by
  intro n hn
  have := rawFinite G (fun _ => True) hn
  have := Finite.of_equiv _ (separate G P hn).symm
  exact Finite.of_injective (Sum.inr (α := Raw G P n)) Sum.inr_injective

variable [DecidableEq V]

private lemma rawTrace {n : ℕ} (hn : 0 < n) :
    (Nat.card (Raw G P n) : ℤ) = (G.adj P ^ n).trace := by
  have : ∀ i, Finite (Path G P n i i) := fun i => pathFinite G P n i i
  rw [Nat.card_congr (circuits G P hn), Nat.card_sigma, Nat.cast_sum, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => paths G P n i i

private lemma relative {n : ℕ} (hn : 0 < n) :
    counts (shift G P) n = (G.full ^ n).trace - (G.adj P ^ n).trace := by
  have := rawFinite G P hn
  have := graphFinite G P n hn
  rw [Graph.full, ← rawTrace G _ hn, ← rawTrace G P hn,
    ← Nat.card_congr (separate G P hn), Nat.card_sum, Nat.cast_add, counts]
  ring

private lemma absolute {n : ℕ} (hn : 0 < n) :
    counts (shift G (fun _ => False)) n = (G.full ^ n).trace := by
  have : IsEmpty (Raw G (fun _ => False) n) := ⟨fun w => w.property.2.2 0⟩
  rw [relative G _ hn, ← rawTrace G _ hn]
  simp

end

private lemma conclude (hf : finiteFix f) {a : ℕ → ℤ}
    (he : ∀ n : ℕ, 0 < n → counts f n = a n) : graphConclusion f a := by
  refine ⟨hf, (bounded hf).trans ?_, ?_⟩
  · constructor
    · rintro ⟨C, h⟩
      exact ⟨C, fun n hn => (he n hn) ▸ h n hn⟩
    · rintro ⟨C, h⟩
      exact ⟨C, fun n hn => (he n hn).symm ▸ h n hn⟩
  · intro n hn
    rw [← he n hn]
    exact formula hf n hn

private lemma scalar_trace (A : Matrix Unit Unit ℤ) (n : ℕ) :
    (A ^ n).trace = A () () ^ n := by
  have h : (A ^ n) () () = A () () ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Matrix.mul_apply, pow_succ]; simp [ih]
  simpa [Matrix.trace] using h

private lemma full_growth (n : ℕ) : (twoLoops.full ^ n).trace = (2 : ℤ)^n := by
  rw [scalar_trace]
  have h : twoLoops.full () () = 2 := by
    simp [Graph.full, Graph.adj, twoLoops]
  rw [h]

private lemma sub_growth (n : ℕ) : (twoLoops.adj (fun e => e = false) ^ n).trace = 1 := by
  rw [scalar_trace]
  have h : twoLoops.adj (fun e => e = false) () () = 1 := by
    simp [Graph.adj, twoLoops]
  rw [h, one_pow]

private lemma large (C : ℤ) : ∃ n : ℕ, 0 < n ∧ C + 1 < (2 : ℤ)^n := by
  refine ⟨C.toNat + 2, by omega, ?_⟩
  have h := Nat.lt_two_pow_self (n := C.toNat + 2)
  have k : ((C.toNat + 2 : ℕ) : ℤ) < (2 : ℤ)^(C.toNat + 2) := by exact_mod_cast h
  omega

end
noncomputable section
open PowerSeries

variable {ι : Type} [DecidableEq ι]

/- 对行列式逐列求导，再将每个导数列写成原矩阵各列的线性组合。
   系数由 A + tA² + ⋯ 给出，整个计算不要求邻接矩阵可逆或可对角化。 -/
private lemma dprod (s : Finset ι) (a : ι → (PowerSeries ℚ)) :
    PowerSeries.derivative ℚ (∏ i ∈ s, a i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then PowerSeries.derivative ℚ (a i) else a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, Derivation.leibniz, ih, Finset.sum_insert hk, smul_eq_mul,
      smul_eq_mul, add_comm, Finset.mul_sum]
    congr 1
    · rw [Finset.prod_insert hk, if_pos rfl, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun i hi => (if_neg (show i ≠ k by grind)).symm
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.prod_insert hk, if_neg (show k ≠ j by grind)]

variable [Fintype ι]

private lemma ddet (M : Matrix ι ι (PowerSeries ℚ)) :
    PowerSeries.derivative ℚ M.det = ∑ j, (M.updateCol j (fun i => PowerSeries.derivative ℚ (M i j))).det := by
  classical
  simp only [Matrix.det_apply, map_sum, Units.smul_def, map_zsmul, dprod, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Matrix.updateCol_apply]
  split <;> simp_all

private def resolvent (A : Matrix ι ι ℤ) : Matrix ι ι (PowerSeries ℚ) :=
  Matrix.of fun i j => PowerSeries.mk fun n => ((A ^ (n+1)) i j : ℚ)

private lemma geom (A : Matrix ι ι ℤ) :
    pencil A * resolvent A = A.map (fun a => PowerSeries.C (a : ℚ)) := by
  rw [pencil, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  ext i j n
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, Matrix.map_apply]
  cases n with
  | zero => simp [resolvent, coeff_zero_X_mul]
  | succ n =>
    rw [coeff_succ_X_mul, Matrix.mul_apply, map_sum, coeff_C, if_neg (Nat.succ_ne_zero _)]
    simp only [Matrix.map_apply, coeff_C_mul, resolvent, Matrix.of_apply, coeff_mk]
    rw [pow_succ' A (n+1), Matrix.mul_apply, Int.cast_sum]
    simp

private lemma pencil_const (A : Matrix ι ι ℤ) : constantCoeff (pencil A).det = 1 := by
  rw [RingHom.map_det]
  have e : (pencil A).map constantCoeff = 1 := by
    ext i j
    simp [pencil, Matrix.one_apply, apply_ite]
  change ((pencil A).map constantCoeff).det = 1
  rw [e, Matrix.det_one]

private lemma pencil_deriv (A : Matrix ι ι ℤ) :
    PowerSeries.derivative ℚ (pencil A).det = -(resolvent A).trace * (pencil A).det := by
  rw [ddet, Matrix.trace, ← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have col : (fun i => PowerSeries.derivative ℚ (pencil A i j)) =
      fun i => ∑ k, (-(resolvent A k j)) • pencil A i k := by
    funext i
    simp only [smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
    simp_rw [mul_comm (resolvent A _ j)]
    rw [← Matrix.mul_apply, geom, Matrix.map_apply]
    simp [pencil, Matrix.one_apply, apply_ite, Derivation.leibniz]
  rw [col, Matrix.det_updateCol_sum]
  rfl

private lemma log_zero (a : ℕ → ℤ) : constantCoeff (logSeries a) = 0 := by
  simp [logSeries]

private def exponential (a : ℕ → ℤ) : (PowerSeries ℚ) :=
  PowerSeries.subst (logSeries a) (PowerSeries.exp ℚ)

private lemma exp_zero (a : ℕ → ℤ) : constantCoeff (exponential a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, exponential,
    coeff_subst' (.of_constantCoeff_zero' (log_zero a)), finsum_eq_single _ 0]
  · simp
  intro n hn
  simp [coeff_zero_eq_constantCoeff_apply, log_zero, zero_pow hn]

private lemma exp_deriv (a : ℕ → ℤ) :
    PowerSeries.derivative ℚ (exponential a) = exponential a * PowerSeries.derivative ℚ (logSeries a) := by
  rw [exponential, derivative_subst (.of_constantCoeff_zero' (log_zero a)), derivative_exp]

private lemma dlog (a : ℕ → ℤ) (n : ℕ) :
    coeff n (PowerSeries.derivative ℚ (logSeries a)) = (a (n+1) : ℚ) := by
  rw [coeff_derivative]
  simp [logSeries, show (n : ℚ) + 1 ≠ 0 by positivity]

private lemma trace_coeff (A : Matrix ι ι ℤ) (n : ℕ) :
    coeff n (resolvent A).trace = ((A^(n+1)).trace : ℚ) := by
  simp [resolvent, Matrix.trace]

private lemma zeta_abs (a : ℕ → ℤ) (A : Matrix ι ι ℤ)
    (h : ∀ n : ℕ, 0 < n → a n = (A ^ n).trace) :
    exponential a * (pencil A).det = 1 := by
  have hd : PowerSeries.derivative ℚ (logSeries a) = (resolvent A).trace := by
    ext n
    rw [dlog, trace_coeff, h (n+1) (by omega)]
  apply PowerSeries.derivative.ext
  · rw [Derivation.leibniz, exp_deriv, hd, pencil_deriv, derivative_one,
      smul_eq_mul, smul_eq_mul]
    ring
  · rw [map_mul, exp_zero, pencil_const, map_one, one_mul]

private lemma zeta_rel (a : ℕ → ℤ) (A B : Matrix ι ι ℤ)
    (h : ∀ n : ℕ, 0 < n → a n = (A ^ n).trace - (B ^ n).trace) :
    exponential a * (pencil A).det = (pencil B).det := by
  let b := fun n : ℕ => (B ^ n).trace
  have he := zeta_abs b B (fun _ _ => rfl)
  have hd : PowerSeries.derivative ℚ (logSeries a) + PowerSeries.derivative ℚ (logSeries b) = (resolvent A).trace := by
    ext n
    rw [map_add, dlog, dlog, trace_coeff, h (n+1) (by omega), Int.cast_sub]
    exact sub_add_cancel _ _
  have aux : (exponential a * (pencil A).det) * exponential b = 1 := by
    apply PowerSeries.derivative.ext
    · rw [Derivation.leibniz, Derivation.leibniz, exp_deriv, exp_deriv, pencil_deriv,
        ← hd, derivative_one]
      simp only [smul_eq_mul]
      ring
    · simp only [map_mul, exp_zero, pencil_const, map_one, one_mul]
  calc
    _ = (exponential a * (pencil A).det) * (exponential b * (pencil B).det) := by rw [he, mul_one]
    _ = (pencil B).det := by rw [← mul_assoc, aux, one_mul]

end
end OMA.S_mo_10764_c2

open OMA.S_mo_10764_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_10764_c2.main := by
  refine ⟨relativeH, functor_laws, ?_, ?_, ?_, ?_⟩
  · intro X f hf
    refine ⟨?_, bounded hf, formula hf⟩
    intro d
    have := layerFinite hf d
    infer_instance
  · intro V E _ _ _ G
    refine ⟨conclude (graphFinite G _) fun _ hn => absolute G hn,
      zeta_abs (counts (shift G (fun _ => False))) G.full (fun _ hn => absolute G hn), ?_⟩
    intro Q
    exact ⟨conclude (graphFinite G Q) fun _ hn => relative G Q hn,
      zeta_rel (counts (shift G Q)) G.full (G.adj Q) (fun _ hn => relative G Q hn)⟩
  · intro h
    obtain ⟨C, hc⟩ := (bounded (graphFinite twoLoops _)).mp h
    obtain ⟨n, hn, hbig⟩ := large C
    specialize hc n hn
    rw [absolute twoLoops hn, full_growth] at hc
    omega
  · intro h
    obtain ⟨C, hc⟩ := (bounded (graphFinite twoLoops _)).mp h
    obtain ⟨n, hn, hbig⟩ := large C
    specialize hc n hn
    rw [relative twoLoops _ hn, full_growth, sub_growth] at hc
    omega
