import OMAStatements.S_mo_288210_c2

open OMA.S_mo_288210_c2

private def width (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | n + 1 => 2 * width (n / 2)
termination_by n

private theorem width_pos (n : ℕ) : 0 < width n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [width]
    | succ n => rw [width]; have := ih (n / 2) (by omega); omega

private theorem width_mono : Monotone width := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    cases a with
    | zero => simpa only [width] using (Nat.succ_le_of_lt (width_pos b))
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [width, width]
        have := ih (b / 2) (by omega) (a := a / 2) (by omega)
        omega

private def shift (s : ℕ) (n : ℕ) := n + s * width n

private theorem shift_mono (s : ℕ) : StrictMono (shift s) := by
  intro a b h
  have hw := Nat.mul_le_mul_left s (width_mono h.le)
  unfold shift
  omega

private theorem shift_child (s n d : ℕ) (hd : d = 1 ∨ d = 2) :
    shift s (2*n+d) = 2*shift s n+d := by
  have hw : width (2*n+d) = 2*width n := by
    have he : 2*n+d = (2*n+d-1)+1 := by omega
    conv_lhs => rw [he, width]
    rw [show (2*n+d-1)/2 = n by omega]
  simp [shift, hw]
  ring

private theorem shift_cover (k : ℕ) (hk : k ≠ 0) :
    ∃ s n : ℕ, (s = 1 ∨ s = 2) ∧ k = shift s n := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k ≤ 2
    · exact ⟨k, 0, by omega, by simp [shift, width]⟩
    · let p := (k-1)/2
      have hp : p < k ∧ p ≠ 0 := by dsimp [p]; omega
      obtain ⟨s,n,hs,hn⟩ := ih p hp.1 hp.2
      have hd : k-2*p = 1 ∨ k-2*p = 2 := by dsimp [p]; omega
      refine ⟨s,2*n+(k-2*p),hs,?_⟩
      rw [shift_child _ _ _ hd, ← hn]
      omega

private def shear (d : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  if d = 1 then (p.1, p.1+p.2) else (p.1+p.2, p.2)

private theorem cw_child (n d : ℕ) (hd : d = 1 ∨ d = 2) :
    calkinWilf (2*n+d) = shear d (calkinWilf n) := by
  rcases hd with rfl | rfl
  · rw [calkinWilf]; congr 1 <;> simp [shear, Nat.mul_mod]
  · change calkinWilf (2*n+1+1) = _
    rw [calkinWilf]
    have h : (2*n+1)/2 = n ∧ (2*n+1)%2 = 1 := by omega
    simp [h, shear]

private theorem bounds_shift (s n : ℕ) (hs : s = 1 ∨ s = 2) :
    sternBrocotBounds (shift s n) =
      (shear s (sternBrocotBounds n).1, shear s (sternBrocotBounds n).2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rcases hs with rfl | rfl <;> norm_num [shift, width, sternBrocotBounds, shear, mediant]
    | succ n =>
      let p := n/2
      let d := n%2+1
      have hd : d = 1 ∨ d = 2 := by dsimp [d]; omega
      have hp : p < n+1 := by dsimp [p]; omega
      have hn : n+1 = 2*p+d := by dsimp [p,d]; omega
      have hh := ih p hp
      rw [hn, shift_child _ _ _ hd]
      have step (q e : ℕ) (he : e = 1 ∨ e = 2) :
          sternBrocotBounds (2*q+e) =
            if e = 1 then ((sternBrocotBounds q).1, sternBrocot q)
            else (sternBrocot q, (sternBrocotBounds q).2) := by
        rcases he with rfl | rfl
        · rw [sternBrocotBounds]
          have h : (2*q)/2 = q ∧ (2*q)%2 = 0 := by omega
          simp [h, sternBrocot]
        · change sternBrocotBounds (2*q+1+1) = _
          rw [sternBrocotBounds]
          have h : (2*q+1)/2 = q ∧ (2*q+1)%2 = 1 := by omega
          simp [h, sternBrocot]
      rw [step _ _ hd, step _ _ hd]
      rcases hd with hd | hd <;>
        rcases hs with rfl | rfl <;>
        simp [hd, sternBrocot, hh, shear, mediant] <;> ring

private theorem sb_shift (s n : ℕ) (hs : s = 1 ∨ s = 2) :
    sternBrocot (shift s n) = shear s (sternBrocot n) := by
  unfold sternBrocot
  rw [bounds_shift _ _ hs]
  rcases hs with rfl | rfl <;> simp [mediant, shear] <;> ring

private def det (a b c : ℤ × ℤ) : ℤ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

private theorem collinear_det (a b c : ℤ × ℤ) :
    Collinear ℝ ({toPlane a,toPlane b,toPlane c} : Set (ℝ × ℝ)) ↔ det a b c = 0 := by
  have aux (A B C : ℝ × ℝ) :
      Collinear ℝ ({A,B,C} : Set (ℝ × ℝ)) ↔
        (B.1-A.1)*(C.2-A.2) = (B.2-A.2)*(C.1-A.1) := by
    rw [collinear_iff_of_mem (Set.mem_insert A _)]
    constructor
    · rintro ⟨v,h⟩
      obtain ⟨r,hr⟩ := h B (by simp)
      obtain ⟨t,ht⟩ := h C (by simp)
      have h1 : B.1 = r*v.1+A.1 := congrArg Prod.fst hr
      have h2 : B.2 = r*v.2+A.2 := congrArg Prod.snd hr
      have h3 : C.1 = t*v.1+A.1 := congrArg Prod.fst ht
      have h4 : C.2 = t*v.2+A.2 := congrArg Prod.snd ht
      rw [h1,h2,h3,h4]
      ring
    · intro h
      by_cases hba : B = A
      · refine ⟨C-A, ?_⟩
        intro P hp
        rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hp :
          P = A ∨ P = B ∨ P = C) with hP | hP | hP
        all_goals subst P
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp [hba]⟩
        · exact ⟨1, by simp⟩
      · refine ⟨B-A, ?_⟩
        intro P hp
        rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hp :
          P = A ∨ P = B ∨ P = C) with hP | hP | hP
        all_goals subst P
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · by_cases hx : B.1-A.1 = 0
          · have hy : B.2-A.2 ≠ 0 := by
              intro hy
              apply hba
              exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy)
            have hc : C.1-A.1 = 0 := by
              rw [hx,zero_mul] at h
              exact (mul_eq_zero.mp h.symm).resolve_left hy
            refine ⟨(C.2-A.2)/(B.2-A.2), Prod.ext ?_ ?_⟩
            · change C.1 = _ * (B.1-A.1) + A.1
              rw [hx,mul_zero,zero_add]
              exact sub_eq_zero.mp hc
            · change C.2 = (C.2-A.2)/(B.2-A.2)*(B.2-A.2)+A.2
              field_simp
              <;> ring
          · refine ⟨(C.1-A.1)/(B.1-A.1), Prod.ext ?_ ?_⟩
            · change C.1 = (C.1-A.1)/(B.1-A.1)*(B.1-A.1)+A.1
              field_simp
              <;> ring
            · change C.2 = (C.1-A.1)/(B.1-A.1)*(B.2-A.2)+A.2
              field_simp
              linear_combination h
  rw [aux, det, sub_eq_zero]
  simp only [toPlane]
  norm_cast

private def good (P : ℕ → ℤ × ℤ) (k i j : ℕ) : Prop :=
  i < j ∧ j < k ∧ det (P i) (P j) (P k) = 0

private instance (P : ℕ → ℤ × ℤ) (k i j : ℕ) : Decidable (good P k i j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem earlier_good (P : ℕ → ℤ × ℤ) (k : ℕ) (q : ℕ × ℕ) :
    EarlierPair P k q ↔ good P k q.1 q.2 := by
  simp only [EarlierPair, good, collinear_det]

private def anyPair (P : ℕ → ℤ × ℤ) (k : ℕ) : Prop :=
  ∃ q : Fin k × Fin k, good P k q.1 q.2

private def twoPairs (P : ℕ → ℤ × ℤ) (k : ℕ) : Prop :=
  ∃ q : Fin k × Fin k, good P k q.1 q.2 ∧
    ∃ r : Fin k × Fin k, good P k r.1 r.2 ∧ q ≠ r

private instance (P : ℕ → ℤ × ℤ) (k : ℕ) : Decidable (anyPair P k) :=
  Fintype.decidableExistsFintype
private instance (P : ℕ → ℤ × ℤ) (k : ℕ) : Decidable (twoPairs P k) :=
  Fintype.decidableExistsFintype

private theorem any_iff (P : ℕ → ℤ × ℤ) (k : ℕ) :
    (∃ q, EarlierPair P k q) ↔ anyPair P k := by
  constructor
  · rintro ⟨⟨i,j⟩,h⟩
    have hh := (earlier_good P k (i,j)).mp h
    exact ⟨(⟨i,hh.1.trans hh.2.1⟩,⟨j,hh.2.1⟩), hh⟩
  · rintro ⟨q,h⟩
    exact ⟨(q.1.val,q.2.val), (earlier_good P k _).mpr h⟩

private theorem unique_iff (P : ℕ → ℤ × ℤ) (k : ℕ) :
    (∃! q, EarlierPair P k q) ↔ anyPair P k ∧ ¬ twoPairs P k := by
  constructor
  · rintro ⟨q,hq,hu⟩
    refine ⟨(any_iff P k).mp ⟨q,hq⟩, ?_⟩
    rintro ⟨a,ha,b,hb,hab⟩
    have ha' := hu (a.1.val,a.2.val) ((earlier_good P k _).mpr ha)
    have hb' := hu (b.1.val,b.2.val) ((earlier_good P k _).mpr hb)
    have he := ha'.trans hb'.symm
    exact hab (Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he)))
  · rintro ⟨⟨a,ha⟩,ht⟩
    refine ⟨(a.1.val,a.2.val), (earlier_good P k _).mpr ha, ?_⟩
    rintro ⟨i,j⟩ hij
    have h := (earlier_good P k _).mp hij
    let b : Fin k × Fin k := (⟨i,h.1.trans h.2.1⟩,⟨j,h.2.1⟩)
    have he : b = a := Classical.byContradiction fun hn => ht ⟨b,h,a,ha,hn⟩
    exact congrArg (fun c : Fin k × Fin k => (c.1.val,c.2.val)) he

private theorem two_transfer (P : ℕ → ℤ × ℤ) (f : ℕ → ℕ) (hf : StrictMono f)
    (d k : ℕ) (he : ∀ n, P (f n) = shear d (P n)) :
    twoPairs P k → twoPairs P (f k) := by
  let lift (i : Fin k) : Fin (f k) := ⟨f i, hf i.isLt⟩
  have lift_inj : Function.Injective lift := fun _ _ h =>
    Fin.ext (hf.injective (congrArg Fin.val h))
  have hg (q : Fin k × Fin k) (h : good P k q.1 q.2) :
      good P (f k) (lift q.1) (lift q.2) := by
    refine ⟨hf h.1, hf h.2.1, ?_⟩
    change det (P (f q.1)) (P (f q.2)) (P (f k)) = 0
    rw [he,he,he]
    convert h.2.2 using 1
    by_cases hd : d = 1 <;> simp [det, shear, hd] <;> ring
  rintro ⟨q,hq,r,hr,hn⟩
  refine ⟨(lift q.1,lift q.2),hg q hq,(lift r.1,lift r.2),hg r hr,?_⟩
  intro heq
  exact hn (Prod.ext (lift_inj (congrArg Prod.fst heq)) (lift_inj (congrArg Prod.snd heq)))

private def hasExpected (k : ℕ) : Prop := k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 4 ∧ k ≠ 5
private def twoExpected (u k : ℕ) : Prop := hasExpected k ∧ k ≠ 3 ∧ k ≠ 6 ∧ k ≠ u

private instance (k : ℕ) : Decidable (hasExpected k) := inferInstanceAs (Decidable (_ ∧ _))
private instance (u k : ℕ) : Decidable (twoExpected u k) := inferInstanceAs (Decidable (_ ∧ _))

private theorem pair_agree (P Q : ℕ → ℤ × ℤ) (k : ℕ)
    (h : ∀ n ≤ k, P n = Q n) :
    (anyPair P k ↔ anyPair Q k) ∧ (twoPairs P k ↔ twoPairs Q k) := by
  have hg (q : Fin k × Fin k) : good P k q.1 q.2 ↔ good Q k q.1 q.2 := by
    unfold good
    rw [h _ q.1.isLt.le, h _ q.2.isLt.le, h _ le_rfl]
  simp only [anyPair, twoPairs, hg, iff_self, and_self]

private def cwTable (k : ℕ) : ℤ × ℤ :=
  [(1,1), (1,2), (2,1), (1,3), (3,2), (2,3), (3,1), (1,4),
   (4,3), (3,5), (5,2), (2,5), (5,3), (3,4), (4,1), (1,5),
   (5,4), (4,7), (7,3), (3,8), (8,5), (5,7), (7,2), (2,7),
   (7,5)].getD k (0,0)

private theorem cw_table (k : ℕ) (h : k ≤ 24) : calkinWilf k = cwTable k := by
  interval_cases k <;> norm_num [cwTable, calkinWilf]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cw_small (k : ℕ) (h : k ≤ 24) :
    (anyPair calkinWilf k ↔ hasExpected k) ∧
      (twoPairs calkinWilf k ↔ twoExpected 10 k) := by
  obtain ⟨ha,ht⟩ := pair_agree calkinWilf cwTable k (fun n hn => cw_table n (hn.trans h))
  rw [ha,ht]
  interval_cases k <;> decide

private def sbTable (k : ℕ) : ℤ × ℤ :=
  [(1,1), (1,2), (2,1), (1,3), (2,3), (3,2), (3,1), (1,4),
   (2,5), (3,5), (3,4), (4,3), (5,3), (5,2), (4,1), (1,5),
   (2,7), (3,8), (3,7), (4,7), (5,8), (5,7), (4,5), (5,4),
   (7,5)].getD k (0,0)

private theorem sb_table (k : ℕ) (h : k ≤ 24) : sternBrocot k = sbTable k := by
  interval_cases k <;> norm_num [sbTable, sternBrocot, sternBrocotBounds, mediant]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem sb_small (k : ℕ) (h : k ≤ 24) :
    (anyPair sternBrocot k ↔ hasExpected k) ∧
      (twoPairs sternBrocot k ↔ twoExpected 8 k) := by
  obtain ⟨ha,ht⟩ := pair_agree sternBrocot sbTable k (fun n hn => sb_table n (hn.trans h))
  rw [ha,ht]
  interval_cases k <;> decide

private theorem cw_large (k : ℕ) (h : 24 < k) : twoPairs calkinWilf k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let p := (k-1)/2
    let d := (k-1)%2+1
    have hd : d = 1 ∨ d = 2 := by dsimp [d]; omega
    have hp : 11 < p ∧ p < k := by dsimp [p]; omega
    have hk : k = 2*p+d := by dsimp [p,d]; omega
    have ht : twoPairs calkinWilf p := by
      by_cases hb : p ≤ 24
      · exact (cw_small p hb).2.mpr (by unfold twoExpected hasExpected; omega)
      · exact ih p hp.2 (by omega)
    rw [hk]
    exact two_transfer calkinWilf (fun n => 2*n+d) (by intro a b h; dsimp; omega)
      d p (fun n => cw_child n d hd) ht

private theorem sb_large (k : ℕ) (h : 24 < k) : twoPairs sternBrocot k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨s,p,hs,hk⟩ := shift_cover k (by omega)
    have hp : p < k := by
      rw [hk]
      unfold shift
      have := Nat.mul_pos (by omega : 0 < s) (width_pos p)
      omega
    have ht : twoPairs sternBrocot p := by
      by_cases hb : p ≤ 24
      · apply (sb_small p hb).2.mpr
        have hp' : 8 < p := by
          by_contra! hle
          have hw : width p ≤ 8 := (width_mono hle).trans (by norm_num [width])
          have hm : s * width p ≤ 16 := Nat.mul_le_mul (show s ≤ 2 by omega) hw
          unfold shift at hk
          omega
        unfold twoExpected hasExpected
        omega
      · exact ih p hp (by omega)
    rw [hk]
    exact two_transfer sternBrocot (shift s) (shift_mono s) s p
      (fun n => sb_shift s n hs) ht

private theorem classify (P : ℕ → ℤ × ℤ) (u : ℕ) (hu : u = 8 ∨ u = 10)
    (small : ∀ k ≤ 24, (anyPair P k ↔ hasExpected k) ∧
      (twoPairs P k ↔ twoExpected u k))
    (large : ∀ k, 24 < k → twoPairs P k) :
    {k : ℕ | ∃ q, EarlierPair P k q} = {0,1,2,4,5}ᶜ ∧
    {k : ℕ | ∃! q, EarlierPair P k q} = {3,6,u} := by
  have facts (k : ℕ) : (anyPair P k ↔ hasExpected k) ∧
      (twoPairs P k ↔ twoExpected u k) := by
    by_cases hk : k ≤ 24
    · exact small k hk
    · have ht := large k (by omega)
      have ha : anyPair P k := by
        obtain ⟨q,hq,_,_,_⟩ := ht
        exact ⟨q,hq⟩
      have he : twoExpected u k := by unfold twoExpected hasExpected; omega
      exact ⟨iff_of_true ha he.1, iff_of_true ht he⟩
  constructor
  · ext k
    change (∃ q, EarlierPair P k q) ↔ k ∈ ({0,1,2,4,5} : Set ℕ)ᶜ
    rw [any_iff, (facts k).1]
    simp [hasExpected]
  · ext k
    change (∃! q, EarlierPair P k q) ↔ k ∈ ({3,6,u} : Set ℕ)
    rw [unique_iff, (facts k).1, (facts k).2]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, twoExpected, hasExpected]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_288210_c2.main := by
  exact ⟨classify _ 10 (Or.inr rfl) cw_small cw_large,
    classify _ 8 (Or.inl rfl) sb_small sb_large⟩
