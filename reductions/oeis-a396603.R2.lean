import OMAStatements.S_oeis_a396603
import Mathlib

/-
Source: https://oeis.org/A396603, Scott R. Shannon. Statement by @Alienchisel.
Credit: @djinyus. Adapted from the alternating templates in our A396836 reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/434186
The greedy recursion builds on @bjquinn and @sunidhiashtekar:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4529784da9c136bd276672e1afa1828f5c7881b0/reductions/oeis-a396836.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4e8dd2caccb7c13212931b79ee1427487892b3d1/reductions/oeis-a396836.R1.lean
The power of two extension was suggested by @vavo (desk note 1704290).

Adapted from my positive-start counting argument and spiral rank proof:
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/434230
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/434816
The initial zero has no marks. Probes include their mandatory next
leader in the attacked interval. The pattern hypotheses concern actual
bits only. With enough spare marks we only need to close the first
positive gap, and only if twice its index is below the pattern size.
-/

namespace OMA.R_oeis_a396603_R2
open OMA.S_oeis_a396603
open Finset
open scoped Classical

private theorem offset_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, a j = b j) :
    bitOffset a n = bitOffset b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bitOffset, ih (fun j hj => h j (by omega)), h n (by omega)]

private theorem eligible_congr {a b : ℕ → ℕ} {n v : ℕ} (h : ∀ j < n, a j = b j) :
    Eligible a n v ↔ Eligible b n v := by
  have hp : ∀ i, (∃ j < n, OneAt (bitOffset a j) (a j) i) ↔
      (∃ j < n, OneAt (bitOffset b j) (b j) i) := by
    intro i
    apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    rw [offset_congr (n := j) (fun k hk => h k (by omega)), h j hj]
  simp only [Eligible, Set.mem_ofPred_eq, hp, offset_congr h]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    forall_congr' fun j => forall_congr' fun hj => by rw [h j hj]

private theorem offsets (a : ℕ → ℕ) : StrictMono (bitOffset a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [bitOffset]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)


private theorem flip {x y : ℕ} (h : KnightMove (position x) (position y)) :
    KnightMove (position y) (position x) := by
  simp only [KnightMove] at *
  omega

private theorem self (i : ℕ) : ¬ KnightMove (position i) (position i) := by
  simp [KnightMove]

private theorem farAway (inj : Function.Injective position) (s m : ℕ) :
    ∃ k : ℕ, m < k ∧ ∀ y ≤ s, ¬ KnightMove (position (s+(k+1))) (position y) := by
  let box := fun y => (Icc ((position y).1-2) ((position y).1+2)) ×ˢ
    (Icc ((position y).2-2) ((position y).2+2))
  let D := ((range (s+1)).biUnion box).image (Function.invFun position)
  let k := D.sup id + m + 1
  refine ⟨k, by unfold k; omega, ?_⟩
  intro y hy h
  have hm : s+(k+1) ∈ D := by
    refine mem_image.mpr ⟨position (s+(k+1)), ?_, Function.leftInverse_invFun inj _⟩
    refine mem_biUnion.mpr ⟨y, mem_range.mpr (by omega), ?_⟩
    simp only [KnightMove] at h
    simp only [box, mem_product, mem_Icc]
    omega
  have : s+(k+1) ≤ D.sup id := le_sup (f := id) hm
  unfold k at this
  omega

private theorem power (inj : Function.Injective position) (a : ℕ → ℕ) (n : ℕ)
    (base : a 0 = 0) (prev : ∀ j < n, 0 < j → Eligible a j (a j)) : ∃ k, Eligible a n (2^k) := by
  let s := bitOffset a n
  let P := fun i => (∃ j < n, OneAt (bitOffset a j) (a j) i) ∨ i = s
  have safe : ∀ i, P i → ∀ j, P j → ¬ KnightMove (position i) (position j) := by
    unfold P s
    cases n with
    | zero =>
      simp only [Nat.not_lt_zero, false_and, exists_false, false_or]
      rintro i rfl j rfl
      exact self _
    | succ n =>
      have split (i) (h : (∃ j < n+1, OneAt (bitOffset a j) (a j) i) ∨ i = bitOffset a (n+1)) :
          (∃ j < n, OneAt (bitOffset a j) (a j) i) ∨ OneAt (bitOffset a n) (a n) i ∨
            i = bitOffset a n + bitLength (a n) := by
        rcases h with ⟨j,hj,h⟩ | he
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
          · exact Or.inl ⟨j,lt,h⟩
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr he)
      by_cases hn : 0 < n
      · exact fun i hi j hj => (prev n (by omega) hn).2.2 i (split i hi) j (split j hj)
      have eq : n = 0 := by omega
      subst n
      have only (i) (hi : (∃ j < 0+1, OneAt (bitOffset a j) (a j) i) ∨
          i = bitOffset a (0+1)) : i = bitOffset a (0+1) := by
        rcases hi with ⟨j,hj,k,_,_,hb⟩ | he
        · have : j = 0 := by omega
          simp [this,base] at hb
        · exact he
      intro i hi j hj
      rw [only i hi, only j hj]
      exact self _
  have old (i) (h : P i) : i ≤ s := by
    rcases h with ⟨j,hj,u,hu,rfl,_⟩ | h
    · have h := (offsets a).monotone (show j+1 ≤ n from hj)
      rw [bitOffset] at h
      unfold s
      omega
    · exact h.le
  obtain ⟨k, big, far⟩ := farAway inj s ((range n).sup a)
  refine ⟨k, Nat.two_pow_pos _, ?_, ?_⟩
  · intro j hj
    have := (le_sup (s := range n) (f := a) (mem_range.mpr hj)).trans_lt big
    exact (this.trans Nat.lt_two_pow_self).ne
  · have split (i) (h : (∃ j < n, OneAt (bitOffset a j) (a j) i) ∨
        OneAt s (2^k) i ∨ i = s + bitLength (2^k)) : P i ∨ i = s+(k+1) := by
      rcases h with h | ⟨u,hu,rfl,hb⟩ | h
      · exact Or.inl (Or.inl h)
      · simp only [bitLength, Nat.log2_two_pow, Nat.testBit_two_pow, decide_eq_true_eq] at hu hb
        exact Or.inl (Or.inr (by omega))
      · exact Or.inr (by simpa [bitLength] using h)
    intro i hi j hj
    rcases split i hi with a1 | rfl <;> rcases split j hj with a2 | rfl
    · exact safe _ a1 _ a2
    · exact fun h => far _ (old _ a1) (flip h)
    · exact far _ (old _ a2)
    · exact self _

private theorem construction (inj : Function.Injective position) : ∃ a : ℕ → ℕ, a 0 = 0 ∧
    ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n) := by
  classical
  let pick := fun (a : ℕ → ℕ) (n : ℕ) =>
    if n = 0 then 0 else if h : ∃ v, Eligible a n v then Nat.find h else 1
  let hist : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun n b => Function.update b n (pick b n))
  have step (n : ℕ) : hist (n+1) = Function.update (hist n) n (pick (hist n) n) := by
    rfl
  let a := fun n => hist (n+1) n
  have history_eq {j n : ℕ} (h : j < n) : hist n j = a j := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hj | rfl
      · rw [step, Function.update_of_ne (by omega : j ≠ n), ih hj]
      · rfl
  have base : a 0 = 0 := by simp only [a,step,Function.update_self,pick,if_true]
  have least : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro pos
      obtain ⟨k,he⟩ := power inj a n base (fun j hj p => (ih j hj p).1)
      have hc := fun v => eligible_congr (v := v) (a := hist n) (b := a)
        (n := n) (fun _ hj => history_eq hj)
      have hex := Exists.intro _ ((hc _).2 he)
      have heq : a n = Nat.find hex := by simp only [a,step,Function.update_self,pick,if_neg pos.ne',dif_pos hex]
      rw [heq]
      exact ⟨(hc _).1 (Nat.find_spec hex),fun w hw => Nat.find_min' hex ((hc _).2 hw)⟩
  exact ⟨a,base,least⟩

private theorem escape {a : ℕ → ℕ} (ha : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n))
    (v : ℕ) : ∃ N, ∀ n ≥ N, v < a n := by
  induction v with
  | zero => exact ⟨1,fun n hn => (ha n hn).1.1⟩
  | succ v ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases h : ∃ j, a j = v+1
    · obtain ⟨j,hj⟩ := h
      refine ⟨N+j+1,?_⟩
      intro n hn
      have hne := (ha n (by omega)).1.2.1 j (by omega)
      have := hN n (by omega)
      omega
    · refine ⟨N,?_⟩
      intro n hn
      have hne : a n ≠ v+1 := fun he => h ⟨n,he⟩
      have := hN n hn
      omega


theorem inject : Function.Injective position := by
  let rank := fun z : ℤ × ℤ =>
    let x := z.1
    let y := z.2
    if 0 < x ∧ -x < y ∧ y < x then (x,-y)
    else if y < 0 ∧ y < x ∧ x ≤ -y then (-y,-2*y-x)
    else if x < 0 ∧ x ≤ y ∧ y < -x then (-x,-4*x+y)
    else (y,6*y+x)
  let lt := fun a b : ℤ × ℤ => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)
  have step (i : ℕ) : lt (rank (position i)) (rank (position (i+1))) := by
    rw [position]
    generalize position i = z
    obtain ⟨x,y⟩ := z
    simp only [nextPosition, rank, lt]
    split_ifs <;> simp at * <;> omega
  have grow (i j : ℕ) (h : i < j) : lt (rank (position i)) (rank (position j)) := by
    induction j, h using Nat.le_induction with
    | base => exact step i
    | succ j _ ih =>
      have := step j
      unfold lt at *
      omega
  intro i j h
  rcases lt_trichotomy i j with l | e | l
  · have := grow i j l
    rw [h] at this
    simp [lt] at this
  · exact e
  · have := grow j i l
    rw [h] at this
    simp [lt] at this

theorem word (P : ℕ → Prop) (l : ℕ) :
    ∃ w : ℕ, 2^l ≤ w ∧ w < 2^(l+1) ∧
      ∀ j ≤ l, (w.testBit (l-j) = true ↔ j = 0 ∨ P j) := by
  induction l with
  | zero =>
    refine ⟨1, by decide, by decide, ?_⟩
    intro j h
    obtain rfl : j = 0 := by omega
    simp
  | succ l ih =>
    obtain ⟨w,lo,hi,bits⟩ := ih
    let b := decide (P (l+1))
    have bounds : 2*w ≤ Nat.bit b w ∧ Nat.bit b w ≤ 2*w+1 := by
      cases b <;> simp [Nat.bit]
    refine ⟨Nat.bit b w, by rw [pow_succ]; omega, by rw [pow_succ _ (l+1)]; omega, ?_⟩
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | lt
    · simp [b]
    · rw [show l+1-j = (l-j).succ by omega, Nat.testBit_bit_succ]
      exact bits _ (by omega)

theorem realize (P : ℕ → Prop) (l : ℕ) :
    ∃ w : ℕ, 0 < w ∧ w < 2^(l+1) ∧ bitLength w = l+1 ∧
      ∀ s i, OneAt s w i ↔ ∃ j ≤ l, (j = 0 ∨ P j) ∧ i = s+j := by
  obtain ⟨w,lo,hi,bits⟩ := word P l
  have pos := (Nat.two_pow_pos l).trans_le lo
  have len : bitLength w = l+1 := by
    have := (Nat.log2_lt pos.ne').mpr hi
    have : ¬ w.log2 < l := fun h => (not_lt.mpr lo) ((Nat.log2_lt pos.ne').mp h)
    unfold bitLength
    omega
  refine ⟨w, pos, hi, len, ?_⟩
  intro s i
  simp only [OneAt, len, Nat.add_sub_cancel]
  constructor
  · rintro ⟨j,hj,e,h⟩
    exact ⟨j, by omega, (bits j (by omega)).mp h, e⟩
  · rintro ⟨j,hj,h,e⟩
    exact ⟨j, by omega, e, (bits j hj).mpr h⟩

theorem color (i : ℕ) :
    ((position i).1 + (position i).2 - (i : ℤ)) % 2 = 0 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [position]
    push_cast
    simp only [nextPosition]
    split_ifs <;> simp only <;> omega

theorem sameColor (i j : ℕ) (h : i%2 = j%2) : ¬ KnightMove (position i) (position j) := by
  have hi := color i
  have hj := color j
  simp only [KnightMove]
  omega

theorem shift (s v i : ℕ) : OneAt s v (s+i) ↔ OneAt 0 v i := by
  simp [OneAt]

theorem blocked {a : ℕ → ℕ} (ha : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n))
    (k : ℕ) (bound : ∀ n (T : Finset ℕ), (∀ i ∈ T, OneAt 0 (a n) i) → T.card ≤ k)
    (n L t W : ℕ) (pos : 0 < n) (width : W = 2*k+6) (fit : (t+1)*W ≤ L) (late : 2^(L+1) < a n) :
    ∃ x, bitOffset a n + t*W ≤ x ∧ x < bitOffset a n + (t+1)*W ∧
      ∃ j < n, ∃ y, OneAt (bitOffset a j) (a j) y ∧
        KnightMove (position x) (position y) := by
  let T := (range (k+1)).image fun u => t*W+2+2*u
  let l := t*W+2*k+3
  have even : (t*W)%2 = 0 := by
    rw [Nat.mul_mod, show W%2 = 0 by omega]
    simp
  have lfit : l+1 < (t+1)*W := by rw [Nat.succ_mul t W]; unfold l; omega
  have loc (z) (hz : z ∈ T) : t*W < z ∧ z ≤ l ∧ z%2 = 0 := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    have := mem_range.mp hu
    unfold l
    omega
  obtain ⟨v,hv,small,len,marks⟩ := realize (fun z => z ∈ T) l
  have fresh (j : ℕ) (_ : j < n) : a j ≠ v := by
    intro e
    have hc : T.card = k+1 := by
      unfold T
      rw [card_image_of_injective _ (by intro i j h; dsimp at h; omega), card_range]
    have h := bound j T (by
      intro i hi
      have l := loc i hi
      rw [e]
      exact (marks 0 i).mpr ⟨i, by omega, Or.inr hi, by omega⟩)
    omega
  by_contra no
  let s := bitOffset a n
  let P := fun x => OneAt s v x ∨ x = s + bitLength v
  have whereMark (x) (hx : P x) :
      x%2 = s%2 ∧ (x = s ∨ (s+t*W ≤ x ∧ x < s+(t+1)*W)) := by
    rcases hx with hx | rfl
    · obtain ⟨z,_,hz,rfl⟩ := (marks _ _).mp hx
      rcases hz with rfl | hz
      · simp
      · have := loc z hz
        omega
    · unfold l at len
      omega
  have free (x y) (hx : P x) (hy : ∃ j < n, OneAt (bitOffset a j) (a j) y) :
      ¬ KnightMove (position x) (position y) := by
    rcases (whereMark _ hx).2 with rfl | ⟨lo,hi⟩
    · have h0 : OneAt (bitOffset a n) (a n) (bitOffset a n) := by
        exact ⟨0, Nat.succ_pos _, by omega, by simp [bitLength, Nat.testBit_log2 (ha n pos).1.1.ne']⟩
      exact (ha n pos).1.2.2 _ (Or.inr (Or.inl h0)) y (Or.inl hy)
    · obtain ⟨j,hj,hjy⟩ := hy
      exact fun h => no ⟨_, lo, hi, j, hj, y, hjy, h⟩
  have he : Eligible a n v := by
    refine ⟨hv, fresh, ?_⟩
    intro x hx y hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (ha n pos).1.2.2 x (Or.inl hx) y (Or.inl hy)
    · exact fun h => free y x hy hx (flip h)
    · exact free x y hx hy
    · exact sameColor x y ((whereMark x hx).1.trans (whereMark y hy).1.symm)
  have := small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (show l+1 ≤ L+1 by omega))
  exact (not_lt.mpr ((ha n pos).2 he)) (this.trans late)

theorem many (inj : Function.Injective position) {a : ℕ → ℕ} (ha : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n))
    (k : ℕ) : ∃ T : Finset ℕ, k < T.card ∧ ∃ n, ∀ i ∈ T, OneAt 0 (a n) i := by
  by_contra no
  have bound (n) (T : Finset ℕ) (h : ∀ i ∈ T, OneAt 0 (a n) i) : T.card ≤ k :=
    le_of_not_gt fun gt => no ⟨T, gt, n, h⟩
  let W := 2*k+6
  let B := 50*k+1
  let L := B*W
  obtain ⟨N₀,late⟩ := escape ha (2^(L+1))
  let N := N₀+1
  let Z := fun j => ((range (bitLength (a j))).filter fun i => OneAt 0 (a j) i).image
    (fun i => bitOffset a j+i)
  let Y := (range (2*N)).biUnion Z
  have cy : Y.card ≤ 2*N*k := by
    have := card_biUnion_le_card_mul (range (2*N)) Z k (fun j _ =>
      card_image_le.trans (bound j _ fun _ h => (mem_filter.mp h).2))
    simpa only [card_range] using this
  let box := fun y => (Icc ((position y).1-2) ((position y).1+2)) ×ˢ
    (Icc ((position y).2-2) ((position y).2+2))
  have cb : (Y.biUnion box).card ≤ 2*N*k*25 := by
    apply le_trans (card_biUnion_le_card_mul Y box 25 ?_) (Nat.mul_le_mul_right _ cy)
    intro y _
    simp only [box, card_product, Int.card_Icc]
    ring_nf
    decide
  let D := Ico N (2*N) ×ˢ range B
  have hit : ∀ u ∈ D, ∃ x, bitOffset a u.1 + u.2*W ≤ x ∧
      x < bitOffset a u.1 + (u.2+1)*W ∧ position x ∈ Y.biUnion box := by
    rintro ⟨n,t⟩ hu
    obtain ⟨hn,ht⟩ := mem_product.mp hu
    obtain ⟨hl,hh⟩ := mem_Ico.mp hn
    have fit : (t+1)*W ≤ L := Nat.mul_le_mul_right _ (mem_range.mp ht)
    obtain ⟨x,lo,hi,j,hj,y,hy,kn⟩ := blocked ha k bound n L t W (by unfold N at hl; omega) rfl fit
      (late n (by unfold N at hl; omega))
    have ym : y ∈ Y := by
      refine mem_biUnion.mpr ⟨j,mem_range.mpr (hj.trans hh),?_⟩
      obtain ⟨i,hi,rfl,hb⟩ := hy
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi, ⟨i,hi,by omega,hb⟩⟩,rfl⟩
    refine ⟨x,lo,hi,mem_biUnion.mpr ⟨y,ym,?_⟩⟩
    simp only [KnightMove] at kn
    simp only [box, mem_product, mem_Icc]
    omega
  choose! f lo hi hits using hit
  have inside (u) (hu : u ∈ D) : bitOffset a u.1 ≤ f u ∧ f u < bitOffset a (u.1+1) := by
    obtain ⟨hn,ht⟩ := mem_product.mp hu
    have fit : (u.2+1)*W ≤ L := Nat.mul_le_mul_right _ (mem_range.mp ht)
    have late' := late u.1 (le_trans (Nat.le_succ _) (mem_Ico.mp hn).1)
    have len : L+1 ≤ (a u.1).log2 :=
      le_of_not_gt fun h => (not_lt.mpr late'.le) ((Nat.log2_lt (ha u.1 (by unfold N at hn; have := (mem_Ico.mp hn).1; omega)).1.1.ne').mp h)
    rw [bitOffset]
    have := lo u hu
    have := hi u hu
    unfold bitLength
    omega
  have distinct : Set.InjOn (fun u => position (f u)) (D : Set (ℕ × ℕ)) := by
    intro u hu v hv e
    have eq : f u = f v := inj e
    have first : u.1 = v.1 := by
      obtain ⟨u1,u2⟩ := inside u hu
      obtain ⟨v1,v2⟩ := inside v hv
      rcases lt_trichotomy u.1 v.1 with h|h|h
      · have := (offsets a).monotone (show u.1+1 ≤ v.1 from h)
        omega
      · exact h
      · have := (offsets a).monotone (show v.1+1 ≤ u.1 from h)
        omega
    refine Prod.ext first ?_
    have l := lo u hu
    have r := hi u hu
    rw [first] at l r
    have := lo v hv
    have := hi v hv
    rcases lt_trichotomy u.2 v.2 with h|h|h
    · have := Nat.mul_le_mul_right W (show u.2+1 ≤ v.2 from h)
      omega
    · exact h
    · have := Nat.mul_le_mul_right W (show v.2+1 ≤ u.2 from h)
      omega
  have count := (card_le_card_of_injOn (fun u => position (f u)) hits distinct).trans cb
  simp only [D, card_product, Nat.card_Ico, card_range, show 2*N-N=N by omega, B] at count
  have pos : 0 < N := Nat.succ_pos _
  nlinarith

/-- Across a gap of at least two cells, move the following mark two
places left, preserving its color relative to the leading bit. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 → (∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ (T : Finset ℕ) (i j : ℕ), 0 < i → 2*i < T.card →
    (∀ b, 0 < b → b < i → b ∈ T) → (∀ b, i ≤ b → b < j → b ∉ T) →
    j ∈ T → i+1 < j → (∃ n, ∀ r ∈ T, OneAt 0 (a n) r) →
    ∃ m, ∀ r ∈ insert (j-2) (T.erase j), OneAt 0 (a m) r

/-- For a single missing cell, move the following mark into it.
In both steps the witnessing word and all unprescribed bits may change. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 → (∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ (T : Finset ℕ) (i j : ℕ), 0 < i → 2*i < T.card →
    (∀ b, 0 < b → b < i → b ∈ T) → (∀ b, i ≤ b → b < j → b ∉ T) →
    j ∈ T → i+1 = j → (∃ n, ∀ r ∈ T, OneAt 0 (a n) r) →
    ∃ m, ∀ r ∈ insert (j-1) (T.erase j), OneAt 0 (a m) r

theorem initial (wide : H1) (single : H2) {a : ℕ → ℕ} (base : a 0 = 0)
    (ha : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n)) (k : ℕ) :
    ∃ n, ∀ i, 0 < i → i ≤ k → OneAt 0 (a n) i := by
  let P := fun s : ℕ => ∃ T : Finset ℕ, 2*k < T.card ∧ (∑ i ∈ T, i) = s ∧
    ∃ n, ∀ i ∈ T, OneAt 0 (a n) i
  have ex : ∃ s, P s := by
    obtain ⟨T,ht,h⟩ := many inject ha (2*k)
    exact ⟨_,T,ht,rfl,h⟩
  obtain ⟨T,ht,eq,n,hn⟩ := Nat.find_spec ex
  refine ⟨n, fun i hi le => hn i ?_⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_contra miss
    have pref (b) (p : 0 < b) (h : b < i) : b ∈ T := ih b h p (by omega)
    have later : ∃ j, j ∈ T ∧ i ≤ j := by
      by_contra! h
      have sub : T ⊆ range i := fun j hj => mem_range.mpr (h j hj)
      have := card_le_card sub
      rw [card_range] at this
      omega
    let j := Nat.find later
    obtain ⟨hj,ge⟩ : j ∈ T ∧ i ≤ j := Nat.find_spec later
    have gap (b) (h : i ≤ b) (b' : b < j) : b ∉ T :=
      fun hb => b'.not_ge (Nat.find_min' later ⟨hb,h⟩)
    have strict : i+1 ≤ j := Nat.succ_le_of_lt (lt_of_le_of_ne ge (fun e => miss (e.symm ▸ hj)))
    have noMove (r) (low : i ≤ r) (high : r < j)
        (moved : ∃ m, ∀ b ∈ insert r (T.erase j), OneAt 0 (a m) b) : False := by
      have outside : r ∉ T.erase j := fun h => gap r low high (mem_of_mem_erase h)
      have card : (insert r (T.erase j)).card = T.card := by
        rw [card_insert_of_notMem outside]
        exact card_erase_add_one hj
      have minimal := Nat.find_min' ex (show P (∑ b ∈ insert r (T.erase j), b) from
        ⟨_,by rwa [card],rfl,moved⟩)
      have total : (∑ b ∈ T, b) = j + ∑ b ∈ T.erase j, b := (add_sum_erase T id hj).symm
      rw [sum_insert outside] at minimal
      omega
    rcases eq_or_lt_of_le strict with e|e
    · exact noMove (j-1) (by omega) (by omega)
        (single a base ha T i j hi (by omega) pref gap hj e ⟨n,hn⟩)
    · exact noMove (j-2) (by omega) (by omega)
        (wide a base ha T i j hi (by omega) pref gap hj e ⟨n,hn⟩)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396603.main := by
  intro wide single
  obtain ⟨a, base, ha⟩ := construction inject
  refine ⟨a, base, ha, ?_⟩
  intro v
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · exact ⟨0,base⟩
  obtain ⟨n, hn⟩ := initial wide single base ha (bitLength v+1)
  have last := hn (bitLength v+1) (by omega) le_rfl
  have pos : 0 < n := by
    by_contra! h
    obtain rfl : n = 0 := by omega
    obtain ⟨_,_,_,hb⟩ := last
    simp [base] at hb
  have longer : bitLength v < bitLength (a n) := by
    obtain ⟨j,hj,e,_⟩ := last
    omega
  have lt : v < a n := by
    by_contra! h
    unfold bitLength at longer
    have low : 2^(v.log2+1) ≤ a n := le_of_not_gt fun h' => by
      have := (Nat.log2_lt (ha n pos).1.1.ne').mpr h'
      omega
    exact (not_lt.mpr (low.trans h)) ((Nat.log2_lt hv.ne').mp (Nat.lt_succ_self _))
  have incl (s i) (h : OneAt s v i ∨ i = s+bitLength v) :
      OneAt s (a n) i ∨ i = s+bitLength (a n) := by
    have help (r) (hr : r ≤ bitLength v) :
        OneAt s (a n) (s+r) ∨ s+r = s+bitLength (a n) := by
      by_cases rp : 0 < r
      · exact Or.inl ((shift _ _ _).mpr (hn r rp (by omega)))
      · obtain rfl : r = 0 := by omega
        exact Or.inl ⟨0, Nat.succ_pos _, rfl, by simp [bitLength, Nat.testBit_log2 (ha n pos).1.1.ne']⟩
    rcases h with ⟨r, hr, rfl, _⟩ | rfl
    · exact help _ hr.le
    · exact help _ le_rfl
  by_contra! miss
  have elig : Eligible a n v := by
    refine ⟨hv, fun j _ => miss j, ?_⟩
    intro x hx y hy
    exact (ha n pos).1.2.2 x (hx.imp_right (incl _ _)) y (hy.imp_right (incl _ _))
  exact (not_lt.mpr ((ha n pos).2 elig)) lt

end OMA.R_oeis_a396603_R2
