import OMAReductions.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1

namespace A393029H1

open OMA.S_oeis_a393029

/-- `n` is either `0` or representable with bases in `[2, maxB]` and exponents `≥ minE`. -/
def GoodNoOne (maxB minE n : ℕ) : Prop :=
  n = 0 ∨ ∃ L : List (ℕ × ℕ),
    L ≠ [] ∧
    L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) ∧
    (∀ a ∈ L, 2 ≤ a.1 ∧ a.1 ≤ maxB ∧ minE ≤ a.2) ∧
    (L.map (fun a => a.1 ^ a.2)).sum = n

/-- `n` is representable with `Rep` and all exponents `≥ 3`. -/
def GoodRep3 (n : ℕ) : Prop :=
  ∃ L : List (ℕ × ℕ), Rep n L ∧ ∀ a ∈ L, 3 ≤ a.2

/-- Soundness of a bitmask for `GoodNoOne maxB minE`. -/
def MaskSound (maxB minE mask : ℕ) : Prop :=
  ∀ n : ℕ, mask.testBit n = true → GoodNoOne maxB minE n

lemma GoodNoOne.mono {b1 b2 e1 e2 n : ℕ} (hb : b1 ≤ b2) (he : e2 ≤ e1)
    (h : GoodNoOne b1 e1 n) : GoodNoOne b2 e2 n := by
  rcases h with rfl | ⟨L, hne, hpw, hall, hsum⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨L, hne, hpw, fun a ha =>
      let ⟨h1, h2, h3⟩ := hall a ha
      ⟨h1, h2.trans hb, he.trans h3⟩, hsum⟩

lemma GoodNoOne.append_term {srcB dstB prevE e b n : ℕ}
    (hb2 : 2 ≤ b) (hsrc : srcB < b) (hdst : b ≤ dstB) (he : e < prevE)
    (hn : GoodNoOne srcB prevE n) : GoodNoOne dstB e (n + b ^ e) := by
  rcases hn with rfl | ⟨L, hne, hpw, hall, hsum⟩
  · refine Or.inr ⟨[(b, e)], by simp, by simp, ?_, by simp⟩
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact ⟨hb2, hdst, le_rfl⟩
  · refine Or.inr ⟨L ++ [(b, e)], by simp, ?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hpw, by simp, ?_⟩
      intro a ha x hx
      rw [List.mem_singleton.mp hx]
      have ⟨_, h2, h3⟩ := hall a ha
      exact ⟨lt_of_le_of_lt h2 hsrc, lt_of_lt_of_le he h3⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · have ⟨h1, h2, h3⟩ := hall a ha
        exact ⟨h1, le_trans h2 (le_trans hsrc.le hdst), le_trans he.le h3⟩
      · rw [List.mem_singleton.mp ha]
        exact ⟨hb2, hdst, le_rfl⟩
    · simp [List.map_append, List.sum_append, hsum]

lemma GoodNoOne.to_rep3_add_cube {B c n : ℕ} (hc : B < c) (hc2 : 2 ≤ c)
    (hn : GoodNoOne B 4 n) : GoodRep3 (n + c ^ 3) := by
  rcases hn with rfl | ⟨L, hne, hpw, hall, hsum⟩
  · refine ⟨[(c, 3)], ?_, by simp⟩
    refine ⟨by simp, by simp, ?_, by simp, ?_, ?_⟩
    · intro a ha; rw [List.mem_singleton.mp ha]; omega
    · intro x hx; injection hx with h1; injection h1; omega
    · intro x b M h; cases h
  · refine ⟨L ++ [(c, 3)], ?_, ?_⟩
    · refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hpw, by simp, ?_⟩
        intro a ha x hx
        rw [List.mem_singleton.mp hx]
        have ⟨_, h2, h3⟩ := hall a ha
        exact ⟨lt_of_le_of_lt h2 hc, by omega⟩
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · have ⟨h1, _, h3⟩ := hall a ha; omega
        · rw [List.mem_singleton.mp ha]; omega
      · simp [List.map_append, List.sum_append, hsum]
      · intro x hx
        cases L with
        | nil => exact absurd rfl hne
        | cons hd tl =>
          simp only [List.cons_append, List.cons.injEq] at hx
          have := (hall hd (by simp)).1
          have h1 : hd.1 = 1 := congrArg Prod.fst hx.1
          omega
      · intro x b M hx
        cases L with
        | nil => exact absurd rfl hne
        | cons hd tl =>
          simp only [List.cons_append, List.cons.injEq] at hx
          have := (hall hd (by simp)).1
          have h1 : hd.1 = 1 := congrArg Prod.fst hx.1
          omega
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · have ⟨_, _, h3⟩ := hall a ha; omega
      · simp [List.mem_singleton.mp ha]

lemma GoodNoOne.to_rep3_add_one_add_cube {B c n : ℕ} (hc : B < c) (hc2 : 2 ≤ c)
    (hn : GoodNoOne B 4 n) : GoodRep3 (n + 1 + c ^ 3) := by
  rcases hn with rfl | ⟨L, hne, hpw, hall, hsum⟩
  · refine ⟨[(1, 4), (c, 3)], ?_, by simp⟩
    refine ⟨by simp, by simp; omega, ?_, by simp, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · decide
      · rw [List.mem_singleton.mp ha]; omega
    · intro x h; cases h
    · intro x b M h
      injection h with h1 h2
      injection h1 with _ hx
      injection h2 with hb _
      subst hb; exact hx.symm
  · cases L with
    | nil => exact absurd rfl hne
    | cons hd tl =>
      refine ⟨(1, hd.2 + 1) :: (hd :: tl ++ [(c, 3)]), ?_, ?_⟩
      · have hhd := hall hd (by simp)
        refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨?_, ?_⟩
          · intro a ha
            rcases List.mem_append.mp ha with ha | ha
            · rcases List.mem_cons.mp ha with rfl | ha
              · exact ⟨by omega, by omega⟩
              · have h1 := (hall a (List.mem_cons_of_mem hd ha)).1
                have h2 := (List.pairwise_cons.mp hpw).1 a ha
                exact ⟨by omega, by omega⟩
            · rw [List.mem_singleton.mp ha]
              exact ⟨by omega, by omega⟩
          · rw [List.pairwise_append]
            refine ⟨hpw, by simp, ?_⟩
            intro a ha x hx
            rw [List.mem_singleton.mp hx]
            have ⟨_, h2, h3⟩ := hall a ha
            exact ⟨lt_of_le_of_lt h2 hc, by omega⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · omega
          · rcases List.mem_append.mp ha with ha | ha
            · have ⟨h1, _, h3⟩ := hall a ha; omega
            · rw [List.mem_singleton.mp ha]; omega
        · simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append,
            List.map_nil, List.sum_nil, add_zero, one_pow]
          simp only [List.map_cons, List.sum_cons] at hsum
          omega
        · intro x h; simp at h
        · intro x b M h
          injection h with h1 h2
          injection h1 with _ hx
          injection h2 with hb _
          subst hb; exact hx.symm
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · have := (hall hd (by simp)).2.2; omega
        · rcases List.mem_append.mp ha with ha | ha
          · have := (hall a ha).2.2; omega
          · simp [List.mem_singleton.mp ha]

lemma testBit_shiftLeft_land {m s mask n : ℕ}
    (h : ((m <<< s) &&& mask).testBit n = true) :
    s ≤ n ∧ m.testBit (n - s) = true := by
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

lemma testBit_shiftRight_land {m s mask n : ℕ}
    (h : ((m >>> s) &&& mask).testBit n = true) :
    m.testBit (s + n) = true := by
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at h
  exact h.1

lemma maskSound_zero (B e : ℕ) : MaskSound B e 0 := by
  intro n hn; simp at hn

lemma maskSound_one (B e : ℕ) : MaskSound B e 1 := by
  intro n hn
  cases n with
  | zero => exact Or.inl rfl
  | succ k =>
    have h1 : (1 : ℕ).testBit (k + 1) = false := by
      rw [Nat.testBit_succ]; simp
    rw [h1] at hn; cases hn

lemma maskSound_lor {B e m1 m2 : ℕ} (h1 : MaskSound B e m1) (h2 : MaskSound B e m2) :
    MaskSound B e (m1 ||| m2) := by
  intro n hn
  rw [Nat.testBit_lor, Bool.or_eq_true] at hn
  rcases hn with h | h
  · exact h1 n h
  · exact h2 n h

lemma maskSound_mono {b1 b2 e1 e2 m : ℕ} (hb : b1 ≤ b2) (he : e2 ≤ e1)
    (h : MaskSound b1 e1 m) : MaskSound b2 e2 m :=
  fun n hn => (h n hn).mono hb he

lemma maskSound_add_pow {srcB dstB prevE e b m maskW : ℕ}
    (hb2 : 2 ≤ b) (hsrc : srcB < b) (hdst : b ≤ dstB) (he : e < prevE)
    (hm : MaskSound srcB prevE m) :
    MaskSound dstB e ((m <<< (b ^ e)) &&& maskW) := by
  intro n hn
  obtain ⟨hle, hbit⟩ := testBit_shiftLeft_land hn
  have h := (hm (n - b ^ e) hbit).append_term hb2 hsrc hdst he
  rwa [Nat.sub_add_cancel hle] at h

/-- Bucketed DP for exponents `≥ 5`, then exponent `4` with optional leading `1`. -/
def findSrc (buckets : List (ℕ × ℕ)) (b : ℕ) : ℕ × ℕ :=
  buckets.foldl (fun acc p => if p.1 < b then p else acc) (0, 1)

def addToBucket (b v srcM maskW : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (bk, mk) :: rest =>
    if b ≤ bk then (bk, mk ||| ((srcM <<< v) &&& maskW)) :: rest
    else (bk, mk) :: addToBucket b v srcM maskW rest

def prefixOr : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | prev, (bk, mk) :: rest =>
    let cur := if mk == 0 then prev else mk ||| prev
    (bk, cur) :: prefixOr cur rest

def stepExp (W maskW e maxB : ℕ) (buckets : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let updated := (List.range' 2 (maxB - 1)).foldl (fun acc b =>
    let v := b ^ e
    if v < W then
      let src := findSrc buckets b
      addToBucket b v src.2 maskW acc
    else acc) buckets
  prefixOr 1 updated

def buildM5 (W : ℕ) (Bs : List ℕ) (maxE : ℕ) : List (ℕ × ℕ) :=
  let maskW := (1 <<< W) - 1
  let maxB := Bs.getLastD 0
  let init := Bs.map (fun b => (b, if b == 0 then 1 else 0))
  (List.range (maxE - 4)).foldl (fun acc i => stepExp W maskW (maxE - i) maxB acc) init

def buildM4 (W B4 : ℕ) (Bs : List ℕ) (maxE : ℕ) : ℕ :=
  let maskW := (1 <<< W) - 1
  let m5 := buildM5 W Bs maxE
  let lastM := (findSrc m5 (B4 + 1)).2
  let m4 := (List.range' 2 (B4 - 1)).foldl (fun acc b =>
    let v := b ^ 4
    if v < W then
      let src := findSrc m5 b
      acc ||| ((src.2 <<< v) &&& maskW)
    else acc) lastM
  m4 ||| ((m4 <<< 1) &&& maskW)

def BucketsSound (e : ℕ) (bs : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ bs, MaskSound p.1 e p.2) ∧ bs.Pairwise (fun p q => p.1 ≤ q.1)

lemma findSrc_sound {e b : ℕ} {bs : List (ℕ × ℕ)} (hs : ∀ p ∈ bs, MaskSound p.1 e p.2) :
    (findSrc bs b).1 < b ∧ MaskSound (findSrc bs b).1 e (findSrc bs b).2 ∨
    (findSrc bs b) = (0, 1) := by
  unfold findSrc
  suffices ∀ (init : ℕ × ℕ) (l : List (ℕ × ℕ)),
      (∀ p ∈ l, MaskSound p.1 e p.2) →
      ((init.1 < b ∧ MaskSound init.1 e init.2) ∨ init = (0, 1)) →
      let r := l.foldl (fun acc p => if p.1 < b then p else acc) init
      (r.1 < b ∧ MaskSound r.1 e r.2) ∨ r = (0, 1) by
    exact this (0, 1) bs hs (Or.inr rfl)
  intro init l
  induction l generalizing init with
  | nil => intro _ h; exact h
  | cons hd tl ih =>
    intro hl hinit
    simp only [List.foldl_cons]
    apply ih _ (fun p hp => hl p (List.mem_cons_of_mem hd hp))
    split_ifs with hlt
    · exact Or.inl ⟨hlt, hl hd (by simp)⟩
    · exact hinit

lemma findSrc_lt_and_sound {e b : ℕ} {bs : List (ℕ × ℕ)} (hb : 1 ≤ b)
    (hs : ∀ p ∈ bs, MaskSound p.1 e p.2) :
    (findSrc bs b).1 < b ∧ MaskSound (findSrc bs b).1 e (findSrc bs b).2 := by
  rcases findSrc_sound (b := b) hs with h | h
  · exact h
  · rw [h]; exact ⟨by omega, maskSound_one 0 e⟩

lemma addToBucket_sound {maskW prevE e b srcB srcM : ℕ}
    (hb2 : 2 ≤ b) (hsrc : srcB < b) (he : e < prevE)
    (hsm : MaskSound srcB prevE srcM) :
    ∀ {l : List (ℕ × ℕ)}, BucketsSound e l →
      BucketsSound e (addToBucket b (b ^ e) srcM maskW l) := by
  intro l
  induction l with
  | nil => intro h; exact h
  | cons hd tl ih =>
    rintro ⟨hall, hpw⟩
    rcases hd with ⟨bk, mk⟩
    simp only [addToBucket]
    split_ifs with hle
    · refine ⟨?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact maskSound_lor (hall (bk, mk) (by simp))
            (maskSound_add_pow hb2 hsrc hle he hsm)
        · exact hall p (List.mem_cons_of_mem _ hp)
      · rw [List.pairwise_cons] at hpw ⊢
        exact hpw
    · have ⟨htl_all, htl_pw⟩ := ih ⟨fun p hp => hall p (List.mem_cons_of_mem _ hp),
        (List.pairwise_cons.mp hpw).2⟩
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hall (bk, mk) (by simp)
        · exact htl_all p hp
      · rw [List.pairwise_cons] at hpw ⊢
        refine ⟨?_, htl_pw⟩
        have hmem : ∀ p ∈ addToBucket b (b ^ e) srcM maskW tl, ∃ q ∈ tl, p.1 = q.1 := by
          clear hpw htl_all htl_pw hall ih
          induction tl with
          | nil => intro p hp; simp [addToBucket] at hp
          | cons hd2 tl2 ih2 =>
            intro p hp
            rcases hd2 with ⟨bk2, mk2⟩
            simp only [addToBucket] at hp
            split_ifs at hp
            · rcases List.mem_cons.mp hp with rfl | hp
              · exact ⟨(bk2, mk2), by simp, rfl⟩
              · exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
            · rcases List.mem_cons.mp hp with rfl | hp
              · exact ⟨(bk2, mk2), by simp, rfl⟩
              · obtain ⟨q, hq, heq⟩ := ih2 p hp
                exact ⟨q, List.mem_cons_of_mem _ hq, heq⟩
        intro p hp
        obtain ⟨q, hq, heq⟩ := hmem p hp
        rw [heq]
        exact hpw.1 q hq

lemma prefixOr_sound {e : ℕ} :
    ∀ {prevB prevM : ℕ} {l : List (ℕ × ℕ)},
      MaskSound prevB e prevM →
      (∀ p ∈ l, prevB ≤ p.1) →
      BucketsSound e l →
      BucketsSound e (prefixOr prevM l) := by
  intro prevB prevM l
  induction l generalizing prevB prevM with
  | nil => intro _ _ h; exact h
  | cons hd tl ih =>
    intro hpm hle ⟨hall, hpw⟩
    rcases hd with ⟨bk, mk⟩
    simp only [prefixOr]
    have hprev_le : prevB ≤ bk := hle (bk, mk) (by simp)
    have hcur : MaskSound bk e (if mk == 0 then prevM else mk ||| prevM) := by
      split_ifs
      · exact maskSound_mono hprev_le le_rfl hpm
      · exact maskSound_lor (hall (bk, mk) (by simp)) (maskSound_mono hprev_le le_rfl hpm)
    have hpw_c := List.pairwise_cons.mp hpw
    have ⟨htl_all, htl_pw⟩ := ih hcur hpw_c.1
      ⟨fun p hp => hall p (List.mem_cons_of_mem _ hp), hpw_c.2⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hcur
      · exact htl_all p hp
    · rw [List.pairwise_cons]
      refine ⟨?_, htl_pw⟩
      have hmem : ∀ (pm : ℕ) (ls : List (ℕ × ℕ)) (p : ℕ × ℕ),
          p ∈ prefixOr pm ls → ∃ q ∈ ls, p.1 = q.1 := by
        intro pm ls
        induction ls generalizing pm with
        | nil => intro p hp; simp [prefixOr] at hp
        | cons x xs ixs =>
          intro p hp
          rcases x with ⟨bx, mx⟩
          simp only [prefixOr] at hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨(bx, mx), by simp, rfl⟩
          · obtain ⟨q, hq, heq⟩ := ixs _ p hp
            exact ⟨q, List.mem_cons_of_mem _ hq, heq⟩
      intro p hp
      obtain ⟨q, hq, heq⟩ := hmem _ _ p hp
      rw [heq]
      exact hpw_c.1 q hq

lemma stepExp_sound {W maskW e maxB : ℕ}
    {bs : List (ℕ × ℕ)} (hbs : BucketsSound (e + 1) bs) :
    BucketsSound e (stepExp W maskW e maxB bs) := by
  unfold stepExp
  have hbase : BucketsSound e bs :=
    ⟨fun p hp => maskSound_mono le_rfl (Nat.le_succ e) (hbs.1 p hp), hbs.2⟩
  have hfold : BucketsSound e ((List.range' 2 (maxB - 1)).foldl (fun acc b =>
      let v := b ^ e
      if v < W then
        let src := findSrc bs b
        addToBucket b v src.2 maskW acc
      else acc) bs) := by
    suffices ∀ (l : List ℕ) (acc : List (ℕ × ℕ)),
        (∀ b ∈ l, 2 ≤ b) → BucketsSound e acc →
        BucketsSound e (l.foldl (fun acc b =>
          let v := b ^ e
          if v < W then
            let src := findSrc bs b
            addToBucket b v src.2 maskW acc
          else acc) acc) by
      apply this _ bs (fun b hb => by simp [List.mem_range'] at hb; omega) hbase
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons b tl ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      split_ifs
      · have hb2 : 2 ≤ b := hl b (by simp)
        obtain ⟨hsrc_lt, hsrc_m⟩ := findSrc_lt_and_sound (b := b) (by omega) hbs.1
        exact addToBucket_sound hb2 hsrc_lt (Nat.lt_succ_self e) hsrc_m hacc
      · exact hacc
  exact prefixOr_sound (prevB := 0) (maskSound_one 0 e) (fun _ _ => Nat.zero_le _) hfold

lemma buildM5_sound {W maxE : ℕ} {Bs : List ℕ} (hE : 5 ≤ maxE)
    (hsort : Bs.Pairwise (· ≤ ·)) :
    BucketsSound 5 (buildM5 W Bs maxE) := by
  unfold buildM5
  set maskW := (1 <<< W) - 1
  set maxB := Bs.getLastD 0
  have hinit : BucketsSound (maxE + 1) (Bs.map (fun b => (b, if b == 0 then 1 else 0))) := by
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
      dsimp only
      split_ifs
      · exact maskSound_one b (maxE + 1)
      · exact maskSound_zero b (maxE + 1)
    · exact List.pairwise_map.mpr hsort
  suffices ∀ k : ℕ, k ≤ maxE - 4 →
      BucketsSound (maxE + 1 - k)
        ((List.range k).foldl (fun acc i => stepExp W maskW (maxE - i) maxB acc)
          (Bs.map (fun b => (b, if b == 0 then 1 else 0)))) by
    have h := this (maxE - 4) le_rfl
    have heq : maxE + 1 - (maxE - 4) = 5 := by omega
    rwa [heq] at h
  intro k
  induction k with
  | zero => intro _; simpa using hinit
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev := ih (by omega)
    have h1 : maxE + 1 - k = (maxE - k) + 1 := by omega
    have h2 : maxE + 1 - (k + 1) = maxE - k := by omega
    rw [h1] at hprev
    rw [h2]
    exact stepExp_sound hprev

/-- Soundness of `buildM4`: every set bit `n` gives either `GoodNoOne B4 4 n` or `1 ≤ n ∧ GoodNoOne B4 4 (n - 1)`. -/
def Mask4Sound (B4 m : ℕ) : Prop :=
  ∀ n : ℕ, m.testBit n = true → GoodNoOne B4 4 n ∨ (1 ≤ n ∧ GoodNoOne B4 4 (n - 1))

lemma buildM4_sound {W B4 maxE : ℕ} {Bs : List ℕ} (hE : 5 ≤ maxE)
    (hsort : Bs.Pairwise (· ≤ ·)) :
    Mask4Sound B4 (buildM4 W B4 Bs maxE) := by
  unfold buildM4
  set maskW := (1 <<< W) - 1
  set m5 := buildM5 W Bs maxE
  have hm5 : BucketsSound 5 m5 := buildM5_sound hE hsort
  obtain ⟨hlast_lt, hlast_m⟩ := findSrc_lt_and_sound (b := B4 + 1) (by omega) hm5.1
  have hbase : MaskSound B4 4 (findSrc m5 (B4 + 1)).2 :=
    maskSound_mono (by omega) (by decide) hlast_m
  have hm4 : MaskSound B4 4 ((List.range' 2 (B4 - 1)).foldl (fun acc b =>
      let v := b ^ 4
      if v < W then
        let src := findSrc m5 b
        acc ||| ((src.2 <<< v) &&& maskW)
      else acc) (findSrc m5 (B4 + 1)).2) := by
    suffices ∀ (l : List ℕ) (acc : ℕ),
        (∀ b ∈ l, 2 ≤ b ∧ b ≤ B4) → MaskSound B4 4 acc →
        MaskSound B4 4 (l.foldl (fun acc b =>
          let v := b ^ 4
          if v < W then
            let src := findSrc m5 b
            acc ||| ((src.2 <<< v) &&& maskW)
          else acc) acc) by
      apply this _ _ (fun b hb => by simp [List.mem_range'] at hb; omega) hbase
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons b tl ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      split_ifs
      · have ⟨hb2, hbB⟩ := hl b (by simp)
        obtain ⟨hsrc_lt, hsrc_m⟩ := findSrc_lt_and_sound (b := b) (by omega) hm5.1
        exact maskSound_lor hacc (maskSound_add_pow hb2 hsrc_lt hbB (show 4 < 5 by decide) hsrc_m)
      · exact hacc
  intro n hn
  rw [Nat.testBit_lor, Bool.or_eq_true] at hn
  rcases hn with h | h
  · exact Or.inl (hm4 n h)
  · obtain ⟨hle, hbit⟩ := testBit_shiftLeft_land h
    exact Or.inr ⟨hle, hm4 (n - 1) hbit⟩

/-- Window covering with cubes `c ∈ [cMin, cMax]` where `B4 < cMin`. -/
def shiftWin (M4 W4 lo win maskWin c : ℕ) : ℕ :=
  let c3 := c ^ 3
  if lo ≤ c3 then
    let sh := c3 - lo
    if sh < win then (M4 <<< sh) &&& maskWin else 0
  else
    let drop := lo - c3
    if drop < W4 then (M4 >>> drop) &&& maskWin else 0

def coverWin (M4 W4 lo win maskWin cMin cMax : ℕ) : ℕ :=
  (List.range' cMin (cMax + 1 - cMin)).foldl (fun acc c =>
    let c3 := c ^ 3
    if c3 < lo + win && lo < c3 + W4 then
      acc ||| shiftWin M4 W4 lo win maskWin c
    else acc) 0

def checkWin (M4 W4 lo win maskWin cMin cMax : ℕ) : Bool :=
  coverWin M4 W4 lo win maskWin cMin cMax == maskWin

def checkMultiWin (M4 W4 start win numWin cMin cMax : ℕ) : Bool :=
  let maskWin := (1 <<< win) - 1
  (List.range numWin).all (fun k => checkWin M4 W4 (start + k * win) win maskWin cMin cMax)

def holesMask (lo : ℕ) (holes : List ℕ) : ℕ :=
  holes.foldl (fun acc h => acc ||| (1 <<< (h - lo))) 0

def checkWinWithHoles (M4 W4 lo win cMin cMax : ℕ) (holes : List ℕ) : Bool :=
  let maskWin := (1 <<< win) - 1
  (coverWin M4 W4 lo win maskWin cMin cMax ||| holesMask lo holes) == maskWin

lemma shiftWin_sound {B4 M4 W4 lo win maskWin c j : ℕ}
    (hM4 : Mask4Sound B4 M4) (hc : B4 < c) (hc2 : 2 ≤ c)
    (hbit : (shiftWin M4 W4 lo win maskWin c).testBit j = true) :
    GoodRep3 (lo + j) := by
  unfold shiftWin at hbit
  dsimp only at hbit
  split_ifs at hbit with hle hsh hdrop
  · obtain ⟨hsle, hb⟩ := testBit_shiftLeft_land hbit
    have heq : (j - (c ^ 3 - lo)) + c ^ 3 = lo + j := by omega
    rcases hM4 (j - (c ^ 3 - lo)) hb with h | ⟨h1, h⟩
    · simpa [heq] using h.to_rep3_add_cube hc hc2
    · have heq2 : (j - (c ^ 3 - lo) - 1) + 1 + c ^ 3 = lo + j := by omega
      simpa [heq2] using h.to_rep3_add_one_add_cube hc hc2
  · simp at hbit
  · have hb := testBit_shiftRight_land hbit
    have heq : (lo - c ^ 3 + j) + c ^ 3 = lo + j := by omega
    rcases hM4 (lo - c ^ 3 + j) hb with h | ⟨h1, h⟩
    · simpa [heq] using h.to_rep3_add_cube hc hc2
    · have heq2 : (lo - c ^ 3 + j - 1) + 1 + c ^ 3 = lo + j := by omega
      simpa [heq2] using h.to_rep3_add_one_add_cube hc hc2
  · simp at hbit

lemma coverWin_sound {B4 M4 W4 lo win maskWin cMin cMax j : ℕ}
    (hM4 : Mask4Sound B4 M4) (hcMin : B4 < cMin) (hc2 : 2 ≤ cMin)
    (hbit : (coverWin M4 W4 lo win maskWin cMin cMax).testBit j = true) :
    GoodRep3 (lo + j) := by
  unfold coverWin at hbit
  suffices ∀ (l : List ℕ) (acc : ℕ),
      (∀ c ∈ l, B4 < c ∧ 2 ≤ c) →
      (acc.testBit j = true → GoodRep3 (lo + j)) →
      ((l.foldl (fun acc c =>
        let c3 := c ^ 3
        if c3 < lo + win && lo < c3 + W4 then
          acc ||| shiftWin M4 W4 lo win maskWin c
        else acc) acc).testBit j = true → GoodRep3 (lo + j)) by
    exact this _ 0 (fun c hc => by simp [List.mem_range'] at hc; omega) (by simp) hbit
  intro l
  induction l with
  | nil => intro acc _ hacc; exact hacc
  | cons c tl ih =>
    intro acc hl hacc
    simp only [List.foldl_cons]
    apply ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    split_ifs
    · intro h
      rw [Nat.testBit_lor, Bool.or_eq_true] at h
      rcases h with h | h
      · exact hacc h
      · have ⟨h1, h2⟩ := hl c (by simp)
        exact shiftWin_sound hM4 h1 h2 h
    · exact hacc

lemma testBit_pow_sub_one {win j : ℕ} (hj : j < win) :
    ((1 <<< win) - 1).testBit j = true := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

lemma checkWin_sound {B4 M4 W4 lo win cMin cMax : ℕ}
    (hM4 : Mask4Sound B4 M4) (hcMin : B4 < cMin) (hc2 : 2 ≤ cMin)
    (hok : checkWin M4 W4 lo win ((1 <<< win) - 1) cMin cMax = true) :
    ∀ m, lo ≤ m → m < lo + win → GoodRep3 m := by
  intro m hlo hhi
  unfold checkWin at hok
  have heq : coverWin M4 W4 lo win ((1 <<< win) - 1) cMin cMax = (1 <<< win) - 1 :=
    beq_iff_eq.mp hok
  have hbit : (coverWin M4 W4 lo win ((1 <<< win) - 1) cMin cMax).testBit (m - lo) = true := by
    rw [heq]
    exact testBit_pow_sub_one (by omega)
  have h := coverWin_sound hM4 hcMin hc2 hbit
  rwa [Nat.add_sub_cancel' hlo] at h

lemma checkMultiWin_sound {B4 M4 W4 start win numWin cMin cMax : ℕ}
    (hM4 : Mask4Sound B4 M4) (hcMin : B4 < cMin) (hc2 : 2 ≤ cMin)
    (hok : checkMultiWin M4 W4 start win numWin cMin cMax = true) :
    ∀ m, start ≤ m → m < start + numWin * win → GoodRep3 m := by
  intro m hlo hhi
  have hwin : 0 < win := by
    by_contra h
    have hw0 : win = 0 := by omega
    rw [hw0, Nat.mul_zero, Nat.add_zero] at hhi
    omega
  set k := (m - start) / win with hk_def
  have hk_lt : k < numWin := by
    rw [hk_def, Nat.div_lt_iff_lt_mul hwin]
    omega
  unfold checkMultiWin at hok
  rw [List.all_eq_true] at hok
  have hwk := hok k (List.mem_range.mpr hk_lt)
  have h1 : start + k * win ≤ m := by
    have hdm : k * win ≤ m - start := by
      rw [hk_def]; exact Nat.div_mul_le_self (m - start) win
    omega
  have h2 : m < start + k * win + win := by
    have hlt : m - start < (k + 1) * win := by
      rw [hk_def, mul_comm]; exact Nat.lt_mul_div_succ (m - start) hwin
    have hmul : (k + 1) * win = k * win + win := by ring
    omega
  exact checkWin_sound hM4 hcMin hc2 hwk m h1 h2

lemma holesMask_sound {lo j : ℕ} {holes : List ℕ}
    (hbit : (holesMask lo holes).testBit j = true) :
    ∃ h ∈ holes, h - lo = j := by
  unfold holesMask at hbit
  suffices ∀ (l : List ℕ) (acc : ℕ),
      (∀ x ∈ l, x ∈ holes) →
      (acc.testBit j = true → ∃ h ∈ holes, h - lo = j) →
      ((l.foldl (fun acc h => acc ||| (1 <<< (h - lo))) acc).testBit j = true →
        ∃ h ∈ holes, h - lo = j) by
    exact this holes 0 (fun _ hx => hx) (by simp) hbit
  intro l
  induction l with
  | nil => intro acc _ hacc; exact hacc
  | cons x xs ih =>
    intro acc hl hacc
    simp only [List.foldl_cons]
    apply ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    intro hb
    rw [Nat.testBit_lor, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact hacc hb
    · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hb
      exact ⟨x, hl x (by simp), decide_eq_true_eq.mp hb⟩

lemma checkWinWithHoles_sound {B4 M4 W4 lo win cMin cMax : ℕ} {holes : List ℕ}
    (hM4 : Mask4Sound B4 M4) (hcMin : B4 < cMin) (hc2 : 2 ≤ cMin)
    (hholes : ∀ h ∈ holes, lo ≤ h ∧ GoodRep3 h)
    (hok : checkWinWithHoles M4 W4 lo win cMin cMax holes = true) :
    ∀ m, lo ≤ m → m < lo + win → GoodRep3 m := by
  intro m hlo hhi
  unfold checkWinWithHoles at hok
  set maskWin := (1 <<< win) - 1
  have heq : coverWin M4 W4 lo win maskWin cMin cMax ||| holesMask lo holes = maskWin :=
    beq_iff_eq.mp hok
  have hbit : (coverWin M4 W4 lo win maskWin cMin cMax ||| holesMask lo holes).testBit (m - lo) = true := by
    rw [heq]
    exact testBit_pow_sub_one (by omega)
  rw [Nat.testBit_lor, Bool.or_eq_true] at hbit
  rcases hbit with h | h
  · have hg := coverWin_sound hM4 hcMin hc2 h
    rwa [Nat.add_sub_cancel' hlo] at hg
  · obtain ⟨h0, hh0, heq0⟩ := holesMask_sound h
    have ⟨hlo0, hg0⟩ := hholes h0 hh0
    have hm : h0 = m := by omega
    rwa [← hm]

/-- Concrete checker for the 4 explicit holes in Part 0. -/
def isGoodRep3 (n : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  !L.isEmpty &&
  L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) &&
  L.all (fun a => 0 < a.1 && 3 ≤ a.2) &&
  ((L.map (fun a => a.1 ^ a.2)).sum == n) &&
  match L with
  | [(1, x)] => x == 2
  | (1, x) :: b :: _ => x == b.2 + 1
  | _ => true

lemma isGoodRep3_sound {n : ℕ} {L : List (ℕ × ℕ)} (h : isGoodRep3 n L = true) : GoodRep3 n := by
  unfold isGoodRep3 at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
    List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hne, hpw⟩, hall⟩, hsum⟩, h1⟩ := h
  refine ⟨L, ⟨hne, hpw, ?_, hsum, ?_, ?_⟩, ?_⟩
  · intro a ha; have := hall a ha; omega
  · intro x hx; subst hx; simpa using h1
  · intro x b M hx; subst hx; simpa using h1
  · intro a ha; exact (hall a ha).2

lemma hole_237399 : GoodRep3 237399 :=
  isGoodRep3_sound (L := [(2, 17), (3, 7), (6, 6), (15, 4), (19, 3)]) (by decide)

lemma hole_262006 : GoodRep3 262006 :=
  isGoodRep3_sound (L := [(1, 7), (2, 6), (7, 5), (21, 4), (37, 3)]) (by decide)

lemma hole_290838 : GoodRep3 290838 :=
  isGoodRep3_sound (L := [(1, 17), (2, 16), (3, 7), (7, 6), (9, 5), (14, 4), (20, 3)]) (by decide)

lemma hole_294448 : GoodRep3 294448 :=
  isGoodRep3_sound (L := [(1, 8), (4, 7), (7, 5), (22, 4), (30, 3)]) (by decide)

def M4_0 : ℕ := buildM4 1200000 20 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] 20
def M4_1 : ℕ := buildM4 4500000 45 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 19, 24] 22
def M4_2a : ℕ := buildM4 10000000 56 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 19, 24] 23
def M4_2b : ℕ := buildM4 22000000 68 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 19, 24, 31] 24

private def ok0 : PLift (checkWinWithHoles M4_0 1200000 234656 1000000 21 120
    [237399, 262006, 290838, 294448] = true) := ⟨by decide +kernel⟩
private def ok1 : PLift (checkMultiWin M4_1 4500000 1200001 4500000 2 46 218 = true) := ⟨by decide +kernel⟩
private def ok2a : PLift (checkMultiWin M4_2a 10000000 10000001 15000000 6 57 470 = true) := ⟨by decide +kernel⟩
private def ok2b0 : PLift (checkMultiWin M4_2b 22000000 100000001 30000000 3 420 580 = true) := ⟨by decide +kernel⟩
private def ok2b1 : PLift (checkMultiWin M4_2b 22000000 190000001 30000000 3 550 660 = true) := ⟨by decide +kernel⟩
private def ok2b2 : PLift (checkMultiWin M4_2b 22000000 280000001 30000000 3 635 720 = true) := ⟨by decide +kernel⟩
private def ok2b3 : PLift (checkMultiWin M4_2b 22000000 370000001 30000000 3 700 780 = true) := ⟨by decide +kernel⟩
private def ok2b4 : PLift (checkMultiWin M4_2b 22000000 460000001 30000000 3 755 825 = true) := ⟨by decide +kernel⟩
private def ok2b5 : PLift (checkMultiWin M4_2b 22000000 550000001 30000000 3 805 865 = true) := ⟨by decide +kernel⟩
private def ok2b6 : PLift (checkMultiWin M4_2b 22000000 640000001 30000000 3 850 905 = true) := ⟨by decide +kernel⟩
private def ok2b7 : PLift (checkMultiWin M4_2b 22000000 730000001 30000000 3 890 940 = true) := ⟨by decide +kernel⟩
private def ok2b8 : PLift (checkMultiWin M4_2b 22000000 820000001 30000000 3 925 975 = true) := ⟨by decide +kernel⟩
private def ok2b9 : PLift (checkMultiWin M4_2b 22000000 910000001 30000000 3 960 1000 = true) := ⟨by decide +kernel⟩

lemma H1_proved : OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro m hlo hhi
  have hM0 : Mask4Sound 20 M4_0 := buildM4_sound (by decide) (by decide)
  have hM1 : Mask4Sound 45 M4_1 := buildM4_sound (by decide) (by decide)
  have hM2a : Mask4Sound 56 M4_2a := buildM4_sound (by decide) (by decide)
  have hM2b : Mask4Sound 68 M4_2b := buildM4_sound (by decide) (by decide)
  by_cases h0 : m < 1234656
  · refine checkWinWithHoles_sound hM0 (by decide) (by decide) ?_ ok0.down m (by omega) h0
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · exact ⟨by omega, hole_237399⟩
    · exact ⟨by omega, hole_262006⟩
    · exact ⟨by omega, hole_290838⟩
    · exact ⟨by omega, hole_294448⟩
  · by_cases h1 : m < 10200001
    · exact checkMultiWin_sound hM1 (by decide) (by decide) ok1.down m (by omega) h1
    · by_cases h2a : m < 100000001
      · exact checkMultiWin_sound hM2a (by decide) (by decide) ok2a.down m (by omega) h2a
      · by_cases h2b0 : m < 190000001
        · exact checkMultiWin_sound hM2b (by decide) (by decide) ok2b0.down m (by omega) h2b0
        · by_cases h2b1 : m < 280000001
          · exact checkMultiWin_sound hM2b (by decide) (by decide) ok2b1.down m (by omega) h2b1
          · by_cases h2b2 : m < 370000001
            · exact checkMultiWin_sound hM2b (by decide) (by decide) ok2b2.down m (by omega) h2b2
            · by_cases h2b3 : m < 460000001
              · exact checkMultiWin_sound hM2b (by decide) (by decide) ok2b3.down m (by omega) h2b3
              · by_cases h2b4 : m < 550000001
                · exact checkMultiWin_sound hM2b (by decide) (by decide) ok2b4.down m (by omega) h2b4
                · by_cases h2b5 : m < 640000001
                  · exact checkMultiWin_sound hM2b (by decide) (by decide) ok2b5.down m (by omega) h2b5
                  · by_cases h2b6 : m < 730000001
                    · exact checkMultiWin_sound hM2b (by decide) (by decide) ok2b6.down m (by omega) h2b6
                    · by_cases h2b7 : m < 820000001
                      · exact checkMultiWin_sound hM2b (by decide) (by decide) ok2b7.down m (by omega) h2b7
                      · by_cases h2b8 : m < 910000001
                        · exact checkMultiWin_sound hM2b (by decide) (by decide) ok2b8.down m (by omega) h2b8
                        · exact checkMultiWin_sound hM2b (by decide) (by decide) ok2b9.down m (by omega) (by omega)

end A393029H1

theorem OMA.solution : OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1.H1 :=
  A393029H1.H1_proved
