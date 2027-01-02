import OMAStatements.S_oeis_a396836
import Mathlib

/-
Source: https://oeis.org/A396836, Scott R. Shannon.
Credit: @djinyus. Statement by @Alienchisel.
The greedy construction below adapts @bjquinn's R2, in turn based on @sunidhiashtekar's R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4529784da9c136bd276672e1afa1828f5c7881b0/reductions/oeis-a396836.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4e8dd2caccb7c13212931b79ee1427487892b3d1/reductions/oeis-a396836.R1.lean

If all words have at most k zeros, each late word boundary has 50k+1
disjoint tests with k+1 same-color zeros. Each test must be blocked by
an earlier zero. In a block of N late boundaries with at most 2N words
so far, the 5-by-5 neighborhoods of earlier zeros cover at most 50kN cells.

H1 is spiral injectivity. H2 asks to move a single prescribed zero one
place towards the leading bit while keeping the other prescribed zeros.
No assertion about the unprescribed bits or the new word length is needed.
-/

namespace OMA.R_oeis_a396836_R3
open OMA.S_oeis_a396836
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
  have hp : ∀ i, (∃ j < n, ZeroAt (bitOffset a j) (a j) i) ↔
      (∃ j < n, ZeroAt (bitOffset b j) (b j) i) := by
    intro i
    apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    rw [offset_congr (n := j) (fun k hk => h k (by omega)), h j hj]
  simp only [Eligible, Set.mem_ofPred_eq, hp, offset_congr h]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    forall_congr' fun j => forall_congr' fun hj => by rw [h j hj]

private theorem no_mersenne_zero {e : ℕ} (he : 0 < e) (s i : ℕ) :
    ¬ ZeroAt s (2^e - 1) i := by
  rintro ⟨k, hk, _, hb⟩
  have hp : 1 < 2^e := Nat.one_lt_two_pow (by omega)
  have hl : (2^e-1).log2 < e := (Nat.log2_lt (by omega)).2 (by omega)
  unfold bitLength at *
  rw [Nat.testBit_two_pow_sub_one] at hb
  simp at hb
  omega

private theorem construction : ∃ a : ℕ → ℕ, a 0 = 1 ∧
    ∀ n, IsLeast {v | Eligible a n v} (a n) := by
  classical
  let pick := fun (a : ℕ → ℕ) (n : ℕ) =>
    if h : ∃ v, Eligible a n v then Nat.find h else 1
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
  have least : ∀ n, IsLeast {v | Eligible a n v} (a n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have safe : ∀ i, (∃ j < n, ZeroAt (bitOffset a j) (a j) i) →
          ∀ l, (∃ j < n, ZeroAt (bitOffset a j) (a j) l) →
          ¬ KnightMove (position i) (position l) := by
        cases n with
        | zero => rintro i ⟨j,hj,_⟩; omega
        | succ n =>
          have split (i : ℕ) (hi : ∃ j < n+1, ZeroAt (bitOffset a j) (a j) i) :
              (∃ j < n, ZeroAt (bitOffset a j) (a j) i) ∨ ZeroAt (bitOffset a n) (a n) i := by
            obtain ⟨j,hj,hz⟩ := hi
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
            · exact Or.inl ⟨j,h,hz⟩
            · exact Or.inr hz
          exact fun i hi l hl => (ih n (by omega)).1.2.2 i (split i hi) l (split l hl)
      let m := (Finset.range n).sup a
      have hbig : m < 2^(m+2)-1 := by
        have hpow := Nat.lt_two_pow_self (n := m+2)
        omega
      have he : Eligible a n (2^(m+2)-1) := by
        refine ⟨by omega, ?_, ?_⟩
        · intro j hj
          have hm : a j ≤ m := Finset.le_sup (f := a) (Finset.mem_range.mpr hj)
          omega
        · intro i hi j hj
          exact safe i (hi.resolve_right (no_mersenne_zero (e := m+2) (by omega) _ _))
            j (hj.resolve_right (no_mersenne_zero (e := m+2) (by omega) _ _))
      have hc := fun v => eligible_congr (v := v) (a := hist n) (b := a)
        (n := n) (fun _ hj => history_eq hj)
      have hex := Exists.intro _ ((hc _).2 he)
      have heq : a n = Nat.find hex := by simp only [a,step,Function.update_self,pick,dif_pos hex]
      rw [heq]
      exact ⟨(hc _).1 (Nat.find_spec hex),fun w hw => Nat.find_min' hex ((hc _).2 hw)⟩
  refine ⟨a,?_,least⟩
  have h := least 0
  have he : Eligible a 0 1 := by
    refine ⟨by decide, by simp, ?_⟩
    intro i hi
    rcases hi with ⟨j,hj,_⟩ | hz
    · omega
    · exact False.elim (no_mersenne_zero (e := 1) (by decide) _ _ hz)
  exact le_antisymm (h.2 he) h.1.1

private theorem offsets (a : ℕ → ℕ) : StrictMono (bitOffset a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [bitOffset]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

private theorem escape {a : ℕ → ℕ} (ha : ∀ n, IsLeast {v | Eligible a n v} (a n))
    (v : ℕ) : ∃ N, ∀ n ≥ N, v < a n := by
  induction v with
  | zero => exact ⟨0,fun n _ => (ha n).1.1⟩
  | succ v ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases h : ∃ j, a j = v+1
    · obtain ⟨j,hj⟩ := h
      refine ⟨N+j+1,?_⟩
      intro n hn
      have hne := (ha n).1.2.1 j (by omega)
      have := hN n (by omega)
      omega
    · refine ⟨N,?_⟩
      intro n hn
      have hne : a n ≠ v+1 := fun he => h ⟨n,he⟩
      have := hN n hn
      omega


def H1 : Prop := Function.Injective position

def H2 : Prop :=
  ∀ a : ℕ → ℕ, (∀ n, IsLeast {v | Eligible a n v} (a n)) →
    ∀ (T : Finset ℕ) (i : ℕ), 0 < i → i ∉ T →
    (∃ n, ∀ j ∈ insert (i+1) T, ZeroAt 0 (a n) j) →
    ∃ m, ∀ j ∈ insert i T, ZeroAt 0 (a m) j

theorem word (P : ℕ → Prop) (l : ℕ) :
    ∃ w : ℕ, 2^l ≤ w ∧ w < 2^(l+1) ∧
      ∀ j ≤ l, (w.testBit (l-j) = false ↔ 0 < j ∧ P j) := by
  induction l with
  | zero =>
    refine ⟨1, by decide, by decide, ?_⟩
    intro j h
    obtain rfl : j = 0 := by omega
    simp
  | succ l ih =>
    obtain ⟨w,lo,hi,bits⟩ := ih
    let b := !decide (P (l+1))
    have bounds : 2*w ≤ Nat.bit b w ∧ Nat.bit b w ≤ 2*w+1 := by
      cases b <;> simp [Nat.bit]
    refine ⟨Nat.bit b w, by rw [pow_succ]; omega, by rw [pow_succ _ (l+1)]; omega, ?_⟩
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | lt
    · simp [b]
    · rw [show l+1-j = (l-j).succ by omega, Nat.testBit_bit_succ]
      exact bits _ (by omega)

theorem realize (P : ℕ → Prop) (l : ℕ) :
    ∃ w : ℕ, 0 < w ∧ w < 2^(l+1) ∧
      ∀ s i, ZeroAt s w i ↔ ∃ j ≤ l, 0 < j ∧ P j ∧ i = s+j := by
  obtain ⟨w,lo,hi,bits⟩ := word P l
  have pos := (Nat.two_pow_pos l).trans_le lo
  have len : bitLength w = l+1 := by
    have := (Nat.log2_lt pos.ne').mpr hi
    have : ¬ w.log2 < l := fun h => (not_lt.mpr lo) ((Nat.log2_lt pos.ne').mp h)
    unfold bitLength
    omega
  refine ⟨w, pos, hi, ?_⟩
  intro s i
  simp only [ZeroAt, len, Nat.add_sub_cancel]
  constructor
  · rintro ⟨j,hj,e,h⟩
    exact ⟨j, by omega, ((bits j (by omega)).mp h).1, ((bits j (by omega)).mp h).2, e⟩
  · rintro ⟨j,hj,h0,h,e⟩
    exact ⟨j, by omega, e, (bits j hj).mpr ⟨h0,h⟩⟩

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

theorem shift (s v i : ℕ) : ZeroAt s v (s+i) ↔ ZeroAt 0 v i := by
  simp [ZeroAt]

theorem blocked {a : ℕ → ℕ} (ha : ∀ n, IsLeast {v | Eligible a n v} (a n))
    (k : ℕ) (bound : ∀ n (T : Finset ℕ), (∀ i ∈ T, ZeroAt 0 (a n) i) → T.card ≤ k)
    (n L t W : ℕ) (width : W = 2*k+2) (fit : (t+1)*W ≤ L) (late : 2^(L+1) < a n) :
    ∃ x, bitOffset a n + t*W ≤ x ∧ x < bitOffset a n + (t+1)*W ∧
      ∃ j < n, ∃ y, ZeroAt (bitOffset a j) (a j) y ∧
        KnightMove (position x) (position y) := by
  let T := (range (k+1)).image fun u => t*W+1+2*u
  have loc (z) (hz : z ∈ T) : t*W < z ∧ z < (t+1)*W ∧ z%2 = (t*W+1)%2 := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    rw [Nat.succ_mul t W]
    have := mem_range.mp hu
    omega
  obtain ⟨v,hv,small,zeros⟩ := realize (fun z => z ∈ T) L
  have fresh (j : ℕ) (_ : j < n) : a j ≠ v := by
    intro e
    have hc : T.card = k+1 := by
      unfold T
      rw [card_image_of_injective _ (by intro i j h; dsimp at h; omega), card_range]
    have h := bound j T (by
      intro i hi
      have l := loc i hi
      rw [e]
      exact (zeros 0 i).mpr ⟨i, by omega, by omega, hi, by omega⟩)
    omega
  by_contra no
  have free (x y) (hx : ZeroAt (bitOffset a n) v x)
      (hy : ∃ j < n, ZeroAt (bitOffset a j) (a j) y) :
      ¬ KnightMove (position x) (position y) := by
    obtain ⟨z,_,_,hz,rfl⟩ := (zeros _ _).mp hx
    obtain ⟨j,hj,hjy⟩ := hy
    have l := loc z hz
    exact fun h => no ⟨_, by omega, by omega, j, hj, y, hjy, h⟩
  have he : Eligible a n v := by
    refine ⟨hv, fresh, ?_⟩
    intro x hx y hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (ha n).1.2.2 x (Or.inl hx) y (Or.inl hy)
    · intro h
      apply free y x hy hx
      simp only [KnightMove] at h ⊢
      omega
    · exact free x y hx hy
    · obtain ⟨z,_,_,hz,rfl⟩ := (zeros _ _).mp hx
      obtain ⟨w,_,_,hw,rfl⟩ := (zeros _ _).mp hy
      have := loc z hz
      have := loc w hw
      apply sameColor
      omega
  exact (not_lt.mpr ((ha n).2 he)) (small.trans late)

theorem many (inj : H1) {a : ℕ → ℕ} (ha : ∀ n, IsLeast {v | Eligible a n v} (a n))
    (k : ℕ) : ∃ T : Finset ℕ, k < T.card ∧ ∃ n, ∀ i ∈ T, ZeroAt 0 (a n) i := by
  by_contra no
  have bound (n) (T : Finset ℕ) (h : ∀ i ∈ T, ZeroAt 0 (a n) i) : T.card ≤ k :=
    le_of_not_gt fun gt => no ⟨T, gt, n, h⟩
  let W := 2*k+2
  let B := 50*k+1
  let L := B*W
  obtain ⟨N₀,late⟩ := escape ha (2^(L+1))
  let N := N₀+1
  let Z := fun j => ((range (bitLength (a j))).filter fun i => ZeroAt 0 (a j) i).image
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
    obtain ⟨x,lo,hi,j,hj,y,hy,kn⟩ := blocked ha k bound n L t W rfl fit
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
      le_of_not_gt fun h => (not_lt.mpr late'.le) ((Nat.log2_lt (ha _).1.1.ne').mp h)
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

theorem initial (inj : H1) (move : H2) {a : ℕ → ℕ}
    (ha : ∀ n, IsLeast {v | Eligible a n v} (a n)) (k : ℕ) :
    ∃ n, ∀ i, 0 < i → i ≤ k → ZeroAt 0 (a n) i := by
  let P := fun s : ℕ => ∃ T : Finset ℕ, k < T.card ∧ (∑ i ∈ T, i) = s ∧
    ∃ n, ∀ i ∈ T, ZeroAt 0 (a n) i
  have ex : ∃ s, P s := by
    obtain ⟨T,ht,h⟩ := many inj ha k
    exact ⟨_,T,ht,rfl,h⟩
  obtain ⟨T,ht,eq,n,hn⟩ := Nat.find_spec ex
  have closed (i : ℕ) (hi : 0 < i) (hs : i+1 ∈ T) : i ∈ T := by
    by_contra miss
    let U := T.erase (i+1)
    have hU : i ∉ U := fun h => miss (mem_of_mem_erase h)
    have moved := move a ha U i hi hU ⟨n, by simpa only [U, insert_erase hs] using hn⟩
    have card : (insert i U).card = T.card := by
      rw [card_insert_of_notMem hU]
      exact card_erase_add_one hs
    have minimal := Nat.find_min' ex (show P (∑ j ∈ insert i U, j) from
      ⟨_, by rwa [card], rfl, moved⟩)
    have total : (∑ j ∈ T, j) = i+1 + ∑ j ∈ U, j := (add_sum_erase T id hs).symm
    rw [sum_insert hU] at minimal
    omega
  refine ⟨n, ?_⟩
  intro i hi le
  apply hn
  by_contra miss
  have none (j) (hj : i ≤ j) : j ∉ T := by
    induction j, hj using Nat.le_induction with
    | base => exact miss
    | succ j _ ih => exact fun hm => ih (closed j (by omega) hm)
  have sub : T ⊆ range i := fun j hj => mem_range.mpr (lt_of_not_ge fun h => none j h hj)
  have := card_le_card sub
  rw [card_range] at this
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396836.main := by
  intro inj move
  obtain ⟨a, first, ha⟩ := construction
  refine ⟨a, first, fun n _ => ha n, ?_⟩
  intro v hv
  obtain ⟨n, hn⟩ := initial inj move ha (bitLength v)
  have bl : 0 < bitLength v := Nat.succ_pos _
  obtain ⟨j,hj,e,_⟩ := hn _ bl le_rfl
  have longer : bitLength v < bitLength (a n) := by omega
  have lt : v < a n := by
    by_contra! h
    unfold bitLength at longer
    have low : 2^(v.log2+1) ≤ a n := le_of_not_gt fun h' => by
      have := (Nat.log2_lt (ha n).1.1.ne').mpr h'
      omega
    exact (not_lt.mpr (low.trans h)) ((Nat.log2_lt hv.ne').mp (Nat.lt_succ_self _))
  have incl (s i) (h : ZeroAt s v i) : ZeroAt s (a n) i := by
    obtain ⟨r, hr, rfl, hb⟩ := h
    have pos : 0 < r := by
      by_contra! hz
      obtain rfl : r = 0 := by omega
      simp [bitLength, Nat.testBit_log2 hv.ne'] at hb
    exact (shift s (a n) r).mpr (hn r pos hr.le)
  by_contra! miss
  have elig : Eligible a n v := by
    refine ⟨hv, fun j _ => miss j, ?_⟩
    intro x hx y hy
    exact (ha n).1.2.2 x (hx.imp_right (incl _ _)) y (hy.imp_right (incl _ _))
  exact (not_lt.mpr ((ha n).2 elig)) lt

end OMA.R_oeis_a396836_R3
