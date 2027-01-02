import OMAStatements.S_oeis_a160850_c2
import Mathlib

namespace OMA.A160850proof
open OMA.S_oeis_a160850_c2 Finset PowerSeries

/- 对负斜率作行反射。反射后的两个坐标沿同一直线同向增长。 -/
def reflectRow (d : Dir) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1, if d.2.2 then 9 - p.2 else p.2)

def level (d : Dir) (p : ℕ × ℕ) : ℤ :=
  (d.2.1 : ℤ) * p.1 - (d.1 : ℤ) * p.2 + (if d.2.2 then (d.1 : ℤ) * 9 else 0)

variable {n : ℕ} {d : Dir} {p q : ℕ × ℕ}

lemma reflection (d : Dir) (hp : p ∈ grid n) :
    reflectRow d p ∈ grid n ∧ reflectRow d (reflectRow d p) = p ∧
    level d (reflectRow d p) = intercept d p ∧ intercept d (reflectRow d p) = level d p := by
  simp only [grid, mem_product, mem_range] at hp
  rcases d with ⟨u,v,b⟩
  cases b <;> simp [reflectRow, grid, level, intercept, hp.1, hp.2,
    show 9 - p.2 < 10 by omega, show 9 - (9 - p.2) = p.2 by omega,
    Int.natCast_sub (show p.2 ≤ 9 by omega)]
  constructor <;> ring

lemma posDir (hd : normalized d) : 0 < d.1 + d.2.1 := by
  by_contra h
  have hc := hd.1
  rw [show d.1 = 0 by omega, Nat.coprime_zero_right] at hc
  omega

lemma distance_bound {x y u v : ℕ} (hc : Nat.Coprime u v) (h : v*x = u*y)
    (hxy : 0 < x+y) : u ≤ x := by
  by_cases hx : 0 < x
  · exact Nat.le_of_dvd hx (hc.dvd_of_dvd_mul_left ⟨y,h⟩)
  · rw [show x = 0 by omega, mul_zero] at h
    rcases Nat.mul_eq_zero.mp h.symm with h|h <;> omega

lemma separated (hd : normalized d) (he : level d p = level d q)
    (hne : p ≠ q) (hord : p.1 + p.2 ≤ q.1 + q.2) :
    p.1 + d.1 ≤ q.1 ∧ p.2 + d.2.1 ≤ q.2 := by
  unfold level at he
  have eq : d.2.1*p.1 + d.1*q.2 = d.2.1*q.1 + d.1*p.2 := by
    exact_mod_cast (show (d.2.1 : ℤ)*p.1 + (d.1 : ℤ)*q.2 =
      (d.2.1 : ℤ)*q.1 + (d.1 : ℤ)*p.2 by linarith)
  have hpos := posDir hd
  have hx : p.1 ≤ q.1 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left d.1 hord, Nat.mul_lt_mul_of_pos_left h hpos]
  have hy : p.2 ≤ q.2 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left d.2.1 hord, Nat.mul_lt_mul_of_pos_left h hpos]
  have hdiff : d.2.1*(q.1-p.1) = d.1*(q.2-p.2) := by
    rw [Nat.mul_sub, Nat.mul_sub]
    omega
  have hn : 0 < q.1-p.1 + (q.2-p.2) := by
    by_contra h
    exact hne (Prod.ext (by omega) (by omega))
  have h₁ := distance_bound hd.1.symm hdiff hn
  have h₂ := distance_bound hd.1 hdiff.symm (by omega)
  omega

def box (n u v : ℕ) := range (n-u) ×ˢ range (10-v)

def advance (d : Dir) (p : ℕ × ℕ) := (p.1+d.1, p.2+d.2.1)

def firsts (n : ℕ) (d : Dir) :=
  box n d.1 d.2.1 \ (box n (2*d.1) (2*d.2.1)).image (advance d)

lemma mem_firsts : p ∈ firsts n d ↔
    p.1 + d.1 < n ∧ p.2 + d.2.1 < 10 ∧ (p.1 < d.1 ∨ p.2 < d.2.1) := by
  simp only [firsts, mem_sdiff, box, mem_product, mem_range, mem_image, advance]
  constructor
  · rintro ⟨⟨h,k⟩,hm⟩
    refine ⟨by omega, by omega, ?_⟩
    by_contra! hh
    apply hm
    exact ⟨(p.1-d.1,p.2-d.2.1), ⟨by dsimp; omega, by dsimp; omega⟩,
      Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
  · rintro ⟨h,k,hk⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rintro ⟨q,_,hq⟩
    have hx := congrArg Prod.fst hq
    have hy := congrArg Prod.snd hq
    dsimp at hx hy
    omega

lemma advance_level (d : Dir) (p : ℕ × ℕ) : level d (advance d p) = level d p := by
  simp [level, advance]
  ring

lemma first_inj (hd : normalized d) : Set.InjOn (level d) ↑(firsts n d) := by
  intro p hp q hq he
  have hp' := mem_firsts.mp hp
  have hq' := mem_firsts.mp hq
  by_contra hne
  rcases le_total (p.1+p.2) (q.1+q.2) with h|h
  · have := separated hd he hne h
    omega
  · have := separated hd he.symm (Ne.symm hne) h
    omega

lemma first_exists (hd : normalized d) (hp : p ∈ grid n) (hq : q ∈ grid n)
    (hne : p ≠ q) (he : level d p = level d q) :
    ∃ r ∈ firsts n d, level d r = level d p := by
  obtain ⟨r, hr, hmin⟩ := exists_min_image
    ((grid n).filter fun r => level d r = level d p)
    (fun r => r.1+r.2) ⟨p, mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨hrg,hre⟩ := mem_filter.mp hr
  refine ⟨r, mem_firsts.mpr ?_, hre⟩
  have hstep : ∃ s ∈ grid n, r.1 + d.1 ≤ s.1 ∧ r.2 + d.2.1 ≤ s.2 := by
    by_cases h : r = p
    · subst r
      exact ⟨q,hq,separated hd he hne (hmin q (mem_filter.mpr ⟨hq,he.symm⟩))⟩
    · exact ⟨p,hp,separated hd hre h (hmin p (mem_filter.mpr ⟨hp,rfl⟩))⟩
  obtain ⟨s, hs, hx, hy⟩ := hstep
  simp only [grid, mem_product, mem_range] at hs hrg
  refine ⟨by omega, by omega, ?_⟩
  by_contra! h
  let t := (r.1-d.1,r.2-d.2.1)
  have ht : advance d t = r := Prod.ext (by dsimp [advance,t]; omega) (by dsimp [advance,t]; omega)
  have htg : t ∈ grid n := by simp only [grid, mem_product, mem_range,t]; omega
  have hte : level d t = level d p := by rw [← advance_level d t, ht, hre]
  have hle := hmin t (mem_filter.mpr ⟨htg,hte⟩)
  have := posDir hd
  dsimp [t] at hle
  omega

def pool (n : ℕ) : Finset Dir := range n ×ˢ (range 10 ×ˢ univ)

def slice (n : ℕ) (d : Dir) : Finset (Dir × ℤ) :=
  (firsts n d).image fun p => (d, level d p)

open scoped Classical in
lemma lines_eq (n : ℕ) : lines n =
    ((↑(((pool n).filter normalized).biUnion (slice n))) : Set (Dir × ℤ)) := by
  ext ⟨d,c⟩
  simp only [lines, Set.mem_ofPred_eq, mem_coe, mem_biUnion, mem_filter]
  constructor
  · rintro ⟨hd,p,hp,q,hq,hne,hpc,hqc⟩
    obtain ⟨hp',ip,ep,_⟩ := reflection d hp
    obtain ⟨hq',iq,eq,_⟩ := reflection d hq
    have hne' : reflectRow d p ≠ reflectRow d q := by
      intro h
      rw [h, iq] at ip
      exact hne ip.symm
    obtain ⟨r,hr,er⟩ := first_exists hd hp' hq' hne' (by rw [ep, eq, hpc, hqc])
    have hb := mem_firsts.mp hr
    have hm : d ∈ pool n := by simp only [pool,mem_product,mem_range,mem_univ]; exact
      ⟨by omega, by omega, trivial⟩
    refine ⟨d,⟨hm,hd⟩,mem_image.mpr ⟨r,hr,?_⟩⟩
    simp only [er,ep,hpc]
  · rintro ⟨e,⟨_,hd⟩,hm⟩
    obtain ⟨p,hp,he⟩ := mem_image.mp hm
    change (e,level e p) = (d,c) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have h := mem_firsts.mp hp
    have hpg : p ∈ grid n := by simp only [grid,mem_product,mem_range]; omega
    have hqg : advance e p ∈ grid n := by simp only [grid,mem_product,mem_range,advance]; omega
    obtain ⟨hp',ip,_,ep⟩ := reflection e hpg
    obtain ⟨hq',iq,_,eq⟩ := reflection e hqg
    refine ⟨hd,_,hp',_,hq',?_,ep,eq.trans (advance_level e p)⟩
    intro hh
    rw [hh, iq] at ip
    have hx := congrArg Prod.fst ip
    have hy := congrArg Prod.snd ip
    dsimp [advance] at hx hy
    have := posDir hd
    omega

def weight (n u v : ℕ) : ℤ :=
  ((n-u : ℕ) : ℤ) * ((10-v : ℕ) : ℤ) - ((n-2*u : ℕ) : ℤ) * ((10-2*v : ℕ) : ℤ)

lemma slice_card (n : ℕ) (hd : normalized d) :
    ((slice n d).card : ℤ) = weight n d.1 d.2.1 := by
  have hi : Function.Injective (advance d) := by
    intro p q h
    simpa [advance, Prod.ext_iff] using h
  have hs : (box n (2*d.1) (2*d.2.1)).image (advance d) ⊆ box n d.1 d.2.1 := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    simp only [box, mem_product, mem_range, advance] at hq ⊢
    omega
  unfold slice
  rw [card_image_iff.mpr (by
    intro p hp q hq h
    exact first_inj hd hp hq (congrArg Prod.snd h))]
  unfold firsts
  rw [card_sdiff_of_subset hs, Int.natCast_sub (card_le_card hs), card_image_of_injective _ hi]
  simp [box, weight]

open scoped Classical in
lemma count_grid (n : ℕ) :
    a n = ∑ u ∈ range n, ∑ v ∈ range 10, ∑ b : Bool,
      if normalized (u,v,b) then weight n u v else 0 := by
  unfold a
  rw [lines_eq, Set.ncard_coe_finset, card_biUnion]
  · push_cast
    rw [sum_filter]
    unfold pool
    rw [sum_product]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun v _ => sum_congr rfl fun b _ => ?_
    split_ifs with hd
    · exact slice_card n hd
    · rfl
  · intro d _ e _ hne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    obtain ⟨q,_,hq⟩ := mem_image.mp hy
    exact hne (congrArg Prod.fst hq.symm)

def secondDiff (t : ℕ) : ℤ :=
  2 * ∑ i : Fin 9, (let y := i.val + 1
    (if Nat.Coprime y (t % y) then ((10-y : ℕ) : ℤ) else 0) -
    (if t % 2 = 0 ∧ Nat.Coprime y ((t/2) % y) then ((10-2*y : ℕ) : ℤ) else 0))


def multiplicity (u v : ℕ) : ℤ :=
  if Nat.Coprime v u then (if 0 < u ∧ 0 < v then 2 else 1) else 0

def rowCount (n N v : ℕ) : ℤ :=
  ∑ u ∈ range N, multiplicity u v * weight n u v

lemma total (n N : ℕ) (h : n ≤ N) :
    a n = ∑ v ∈ range 10, rowCount n N v := by
  rw [count_grid, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  unfold rowCount
  rw [← sum_subset (range_mono h) (f := fun u => multiplicity u v * weight n u v) (by
    intro u _ hu
    rw [mem_range] at hu
    simp [weight, show n-u = 0 by omega, show n-2*u = 0 by omega])]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_bool]
  simp only [normalized, Bool.false_eq_true, false_implies, true_implies, and_true,
    multiplicity]
  split_ifs <;> first | ring1 | tauto

lemma ramp (k u : ℕ) :
    ((k+2-u : ℕ) : ℤ) - 2 * ((k+1-u : ℕ) : ℤ) + ((k-u : ℕ) : ℤ) =
      if u = k+1 then 1 else 0 := by
  split <;> omega

lemma delta_term (k u v : ℕ) :
    multiplicity u v * weight (k+2) u v - 2 * (multiplicity u v * weight (k+1) u v) +
    multiplicity u v * weight k u v =
    (if u = k+1 then multiplicity u v * ((10-v : ℕ) : ℤ) else 0) -
    (if u = (k+1)/2 then
      (if (k+1)%2 = 0 then multiplicity u v * ((10-2*v : ℕ) : ℤ) else 0) else 0) := by
  have hd : (if 2*u = k+1 then (1 : ℤ) else 0) =
      if u = (k+1)/2 then (if (k+1)%2 = 0 then 1 else 0) else 0 := by
    split_ifs <;> omega
  have hh := ramp k (2*u)
  rw [hd] at hh
  unfold weight
  have hh₁ := ramp k u
  split_ifs at hh₁ hh ⊢ <;>
    linear_combination (multiplicity u v * ((10-v : ℕ) : ℤ)) * hh₁ -
    (multiplicity u v * ((10-2*v : ℕ) : ℤ)) * hh

lemma delta_row (k v : ℕ) :
    rowCount (k+2) (k+2) v - 2 * rowCount (k+1) (k+2) v + rowCount k (k+2) v =
    multiplicity (k+1) v * ((10-v : ℕ) : ℤ) -
      (if (k+1)%2 = 0 then multiplicity ((k+1)/2) v * ((10-2*v : ℕ) : ℤ) else 0) := by
  unfold rowCount
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  simp only [delta_term, sum_sub_distrib, sum_ite_eq', mem_range,
    show k+1 < k+2 by omega, show (k+1)/2 < k+2 by omega, if_true]

lemma cop_mod (v u : ℕ) : Nat.Coprime v (u % v) ↔ Nat.Coprime v u := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm v (u % v), ← Nat.gcd_rec]

lemma v0 : a 0 = 0 := by rw [total 0 0 le_rfl]; decide
lemma v1 : a 1 = 1 := by rw [total 1 1 le_rfl]; decide
lemma v2 : a 2 = 102 := by rw [total 2 2 le_rfl]; decide
lemma v3 : a 3 = 203 := by rw [total 3 3 le_rfl]; decide

lemma axis_zero (k : ℕ) :
    rowCount (k+4) (k+4) 0 - 2 * rowCount (k+3) (k+4) 0 + rowCount (k+2) (k+4) 0 = 0 := by
  rw [delta_row (k+2)]
  simp only [multiplicity, Nat.coprime_zero_left]
  split_ifs <;> omega

lemma rel (k : ℕ) : a (k + 4) = 2 * a (k + 3) - a (k + 2) + secondDiff (k + 3) := by
  suffices h : a (k+4) - 2*a (k+3) + a (k+2) = secondDiff (k+3) by linarith
  rw [total _ (k+4) le_rfl, total (k+3) (k+4) (by omega), total (k+2) (k+4) (by omega),
    mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_range_succ' _ 9, axis_zero, add_zero,
    secondDiff, ← Fin.sum_univ_eq_sum_range, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [delta_row (k+2)]
  simp only [multiplicity, cop_mod, Nat.succ_pos, show 0 < (k+3)/2 by omega,
    and_self, if_true]
  split_ifs <;> first | ring1 | tauto


/- 以下周期性、消去二阶差分和形式幂级数的证明改编自
   @Aijy0264561 的 proofs/oeis-a160850.lean（Apache-2.0）。
   secondDiff 沿用 @physbuzz 的定义，此处已从几何计数证明 rel。
   周期 840 只需检查一轮。 -/
def DQ (m : ℕ) : ℤ := (1) * secondDiff (m + 21) + (2) * secondDiff (m + 20) + (4) * secondDiff (m + 19) + (6) * secondDiff (m + 18) + (8) * secondDiff (m + 17) + (9) * secondDiff (m + 16) + (9) * secondDiff (m + 15) + (7) * secondDiff (m + 14) + (4) * secondDiff (m + 13) + (0) * secondDiff (m + 12) + (-4) * secondDiff (m + 11) + (-7) * secondDiff (m + 10) + (-9) * secondDiff (m + 9) + (-9) * secondDiff (m + 8) + (-8) * secondDiff (m + 7) + (-6) * secondDiff (m + 6) + (-4) * secondDiff (m + 5) + (-2) * secondDiff (m + 4) + (-1) * secondDiff (m + 3)

lemma sd_per (t : ℕ) : secondDiff (t + 840) = secondDiff t := by
  have h2 : (t + 840) % 2 = t % 2 := by omega
  have hd : (t + 840) / 2 = t / 2 + 420 := by omega
  have h9 : Nat.Coprime 9 ((t + 840) % 9) ↔ Nat.Coprime 9 (t % 9) := by
    rw [show (t + 840) % 9 = (t % 9 + 3) % 9 by omega]
    have : t % 9 < 9 := Nat.mod_lt _ (by norm_num)
    generalize t % 9 = r at this ⊢
    interval_cases r <;> decide
  simp only [secondDiff, Fin.sum_univ_succ, Fin.isValue, Fin.val_zero]
  simp only [show (t + 840) % 1 = t % 1 by omega, show (t + 840) % 2 = t % 2 by omega, hd, show (t / 2 + 420) % 1 = t / 2 % 1 by omega]
  norm_num
  simp only [show (t + 840) % 2 = t % 2 by omega, show (t + 840) % 3 = t % 3 by omega, show (t + 840) % 4 = t % 4 by omega, show (t + 840) % 5 = t % 5 by omega, show (t + 840) % 6 = t % 6 by omega, show (t + 840) % 7 = t % 7 by omega, show (t + 840) % 8 = t % 8 by omega, h9, show (t / 2 + 420) % 2 = t / 2 % 2 by omega, show (t / 2 + 420) % 3 = t / 2 % 3 by omega, show (t / 2 + 420) % 4 = t / 2 % 4 by omega]
  try norm_num

lemma DQ_per (m : ℕ) : DQ (m + 840) = DQ m := by
  unfold DQ
  simp only [show ∀ c : ℕ, m + 840 + c = (m + c) + 840 from fun c => by ring, sd_per]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma DQ_small : ∀ m < 840, DQ m = 0 := by unfold DQ; decide

lemma DQ_zero (m : ℕ) : DQ m = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 840 with h | h
    · exact DQ_small m h
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 840 := ⟨m - 840, by omega⟩
      rw [DQ_per]; exact ih k (by omega)

lemma rec0 (m : ℕ) :
    a (m + 22) + a (m + 20) - a (m + 17) - a (m + 16) - 2 * a (m + 15) - a (m + 14) - a (m + 13) +
      a (m + 11) + a (m + 10) + 2 * a (m + 9) + a (m + 8) + a (m + 7) - a (m + 4) - a (m + 2) = 0 := by
  have r0 : a (m + 22) = 2 * a (m + 21) - a (m + 20) + secondDiff (m + 21) := rel (m + 18)
  have r1 : a (m + 21) = 2 * a (m + 20) - a (m + 19) + secondDiff (m + 20) := rel (m + 17)
  have r2 : a (m + 20) = 2 * a (m + 19) - a (m + 18) + secondDiff (m + 19) := rel (m + 16)
  have r3 : a (m + 19) = 2 * a (m + 18) - a (m + 17) + secondDiff (m + 18) := rel (m + 15)
  have r4 : a (m + 18) = 2 * a (m + 17) - a (m + 16) + secondDiff (m + 17) := rel (m + 14)
  have r5 : a (m + 17) = 2 * a (m + 16) - a (m + 15) + secondDiff (m + 16) := rel (m + 13)
  have r6 : a (m + 16) = 2 * a (m + 15) - a (m + 14) + secondDiff (m + 15) := rel (m + 12)
  have r7 : a (m + 15) = 2 * a (m + 14) - a (m + 13) + secondDiff (m + 14) := rel (m + 11)
  have r8 : a (m + 14) = 2 * a (m + 13) - a (m + 12) + secondDiff (m + 13) := rel (m + 10)
  have r9 : a (m + 13) = 2 * a (m + 12) - a (m + 11) + secondDiff (m + 12) := rel (m + 9)
  have r10 : a (m + 12) = 2 * a (m + 11) - a (m + 10) + secondDiff (m + 11) := rel (m + 8)
  have r11 : a (m + 11) = 2 * a (m + 10) - a (m + 9) + secondDiff (m + 10) := rel (m + 7)
  have r12 : a (m + 10) = 2 * a (m + 9) - a (m + 8) + secondDiff (m + 9) := rel (m + 6)
  have r13 : a (m + 9) = 2 * a (m + 8) - a (m + 7) + secondDiff (m + 8) := rel (m + 5)
  have r14 : a (m + 8) = 2 * a (m + 7) - a (m + 6) + secondDiff (m + 7) := rel (m + 4)
  have r15 : a (m + 7) = 2 * a (m + 6) - a (m + 5) + secondDiff (m + 6) := rel (m + 3)
  have r16 : a (m + 6) = 2 * a (m + 5) - a (m + 4) + secondDiff (m + 5) := rel (m + 2)
  have r17 : a (m + 5) = 2 * a (m + 4) - a (m + 3) + secondDiff (m + 4) := rel (m + 1)
  have r18 : a (m + 4) = 2 * a (m + 3) - a (m + 2) + secondDiff (m + 3) := rel (m + 0)
  have hq := DQ_zero m
  unfold DQ at hq
  linear_combination (1) * r0 + (2) * r1 + (4) * r2 + (6) * r3 + (8) * r4 + (9) * r5 + (9) * r6 + (7) * r7 + (4) * r8 + (0) * r9 + (-4) * r10 + (-7) * r11 + (-9) * r12 + (-9) * r13 + (-8) * r14 + (-6) * r15 + (-4) * r16 + (-2) * r17 + (-1) * r18 + hq

set_option maxHeartbeats 2000000 in
lemma v4 : a 4 = 370 := by rw [total 4 4 le_rfl]; decide
set_option maxHeartbeats 2000000 in
lemma v5 : a 5 = 563 := by rw [total 5 5 le_rfl]; decide
set_option maxHeartbeats 2000000 in
lemma v6 : a 6 = 836 := by rw [total 6 6 le_rfl]; decide
set_option maxHeartbeats 2000000 in
lemma v7 : a 7 = 1111 := by rw [total 7 7 le_rfl]; decide
set_option maxHeartbeats 2000000 in
lemma v8 : a 8 = 1470 := by rw [total 8 8 le_rfl]; decide
set_option maxHeartbeats 2000000 in
lemma v9 : a 9 = 1855 := by rw [total 9 9 le_rfl]; decide
set_option maxHeartbeats 2000000 in
lemma v10 : a 10 = 2306 := by rw [total 10 10 le_rfl]; decide
set_option maxHeartbeats 2000000 in
lemma v11 : a 11 = 2757 := by rw [total 11 11 le_rfl]; decide
set_option maxHeartbeats 2000000 in
lemma v12 : a 12 = 3298 := by rw [total 12 12 le_rfl]; decide
set_option maxHeartbeats 2000000 in
lemma v13 : a 13 = 3857 := by rw [total 13 13 le_rfl]; decide
set_option maxHeartbeats 2000000 in
lemma v14 : a 14 = 4506 := by rw [total 14 14 le_rfl]; decide
set_option maxHeartbeats 2000000 in
lemma v15 : a 15 = 5159 := by rw [total 15 15 le_rfl]; decide
set_option maxHeartbeats 2000000 in
lemma v16 : a 16 = 5868 := by rw [total 16 16 le_rfl]; decide
set_option maxHeartbeats 2000000 in
lemma v17 : a 17 = 6603 := by rw [total 17 17 le_rfl]; decide
set_option maxHeartbeats 2000000 in
lemma v18 : a 18 = 7428 := by rw [total 18 18 le_rfl]; decide
set_option maxHeartbeats 2000000 in
lemma v19 : a 19 = 8255 := by rw [total 19 19 le_rfl]; decide
set_option maxHeartbeats 2000000 in
lemma v20 : a 20 = 9172 := by rw [total 20 20 le_rfl]; decide
set_option maxHeartbeats 2000000 in
lemma v21 : a 21 = 10105 := by rw [total 21 21 le_rfl]; decide

lemma denom_eq : ((1-X)^3*(1+X)*(1-X+X^2)*(1+X^2)*(1+X+X^2)*(1+X+X^2+X^3+X^4)*
    (1+X+X^2+X^3+X^4+X^5+X^6) : PowerSeries ℤ) =
    1 + X^2 - X^5 - X^6 - C 2 * X^7 - X^8 - X^9 + X^11 + X^12 + C 2 * X^13 + X^14 + X^15 - X^18 - X^20 := by
  simp only [map_ofNat]; ring

lemma numer_eq : (X*(1 + 102*X + 204*X^2 + 472*X^3 + 766*X^4 + 1205*X^5 + 1571*X^6 + 1999*X^7 + 2188*X^8 + 2334*X^9 + 2168*X^10 + 1959*X^11 + 1531*X^12 + 1165*X^13 + 746*X^14 + 462*X^15 + 214*X^16 + 112*X^17 + 21*X^18 + 10*X^19 + 10*X^20) : PowerSeries ℤ) =
    X^1 + C 102 * X^2 + C 204 * X^3 + C 472 * X^4 + C 766 * X^5 + C 1205 * X^6 + C 1571 * X^7 + C 1999 * X^8 + C 2188 * X^9 + C 2334 * X^10 + C 2168 * X^11 + C 1959 * X^12 + C 1531 * X^13 + C 1165 * X^14 + C 746 * X^15 + C 462 * X^16 + C 214 * X^17 + C 112 * X^18 + C 21 * X^19 + C 10 * X^20 + C 10 * X^21 := by
  simp only [map_ofNat]; ring

theorem a160850 : type_of% @OMA.S_oeis_a160850_c2.main := by
  have hrec : ∀ n : ℕ, 21 < n → a n = - a (n-2) + a (n-5) + a (n-6) + 2*a (n-7) + a (n-8) + a (n-9) - a (n-11) - a (n-12) - 2*a (n-13) - a (n-14) - a (n-15) + a (n-18) + a (n-20) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 22 := ⟨n - 22, by omega⟩
    have := rec0 m
    simp only [show m + 22 - 2 = m + 20 by omega, show m + 22 - 5 = m + 17 by omega, show m + 22 - 6 = m + 16 by omega, show m + 22 - 7 = m + 15 by omega, show m + 22 - 8 = m + 14 by omega, show m + 22 - 9 = m + 13 by omega, show m + 22 - 11 = m + 11 by omega, show m + 22 - 12 = m + 10 by omega, show m + 22 - 13 = m + 9 by omega, show m + 22 - 14 = m + 8 by omega, show m + 22 - 15 = m + 7 by omega, show m + 22 - 18 = m + 4 by omega, show m + 22 - 20 = m + 2 by omega]
    linarith
  refine ⟨?_, hrec⟩
  rw [denom_eq, numer_eq]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, mul_left_comm (PowerSeries.mk _) (C _),
    coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_C]
  rcases Nat.lt_or_ge n 22 with h | h
  · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21]
  · have := hrec n (by omega)
    simp only [show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega, show 8 ≤ n by omega, show 9 ≤ n by omega, show 10 ≤ n by omega, show 11 ≤ n by omega, show 12 ≤ n by omega, show 13 ≤ n by omega, show 14 ≤ n by omega, show 15 ≤ n by omega, show 16 ≤ n by omega, show 17 ≤ n by omega, show 18 ≤ n by omega, show 19 ≤ n by omega, show 20 ≤ n by omega, if_true, show n ≠ 1 by omega, if_false, Nat.sub_eq_zero_iff_le, show ¬ n ≤ 2 by omega, show ¬ n ≤ 3 by omega, show ¬ n ≤ 4 by omega, show ¬ n ≤ 5 by omega, show ¬ n ≤ 6 by omega, show ¬ n ≤ 7 by omega, show ¬ n ≤ 8 by omega, show ¬ n ≤ 9 by omega, show ¬ n ≤ 10 by omega, show ¬ n ≤ 11 by omega, show ¬ n ≤ 12 by omega, show ¬ n ≤ 13 by omega, show ¬ n ≤ 14 by omega, show ¬ n ≤ 15 by omega, show ¬ n ≤ 16 by omega, show ¬ n ≤ 17 by omega, show ¬ n ≤ 18 by omega, show ¬ n ≤ 19 by omega, show ¬ n ≤ 20 by omega, show ¬ n ≤ 21 by omega, ite_self]
    linarith

end OMA.A160850proof

theorem OMA.solution : type_of% @OMA.S_oeis_a160850_c2.main := OMA.A160850proof.a160850
