import OMAReductions.R_oeis_a331042_R1_H2_R1_H2_R1
import Mathlib

/-!
# Uniform small-slope bounds for A331042

For each first length x, count low odd perimeter quotients first.
For the other triangles, count the second lengths compatible with
the lower bound on the perimeter. Even lengths force the quotient
to be a multiple of eight. For small denominators solve for the third
length directly, scanning only the possible interval of second lengths.
-/

open OMA.R_oeis_a331042_R1_H2_R1_H2_R1

namespace Multi331

def choices (a b : ℕ) : Finset ((_ : ℕ) × ℕ) :=
  (Finset.Icc 1 (Nat.sqrt (3 * a / b))).sigma fun x =>
    (a * (a + b * x * x)).divisors.filter fun d =>
      let e := a * (a + b * x * x) / d
      let y := (a + d) / (b * x)
      let z := (a + e) / (b * x)
      b * x * y = a + d ∧ b * x * z = a + e ∧ x ≤ y ∧ y ≤ z ∧
        x % 2 = y % 2 ∧ x % 2 = z % 2


def good (a b x y z : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2 ∧
  b*(x*y)*z = a*(x+y+z)


def cap (K x : ℕ) : ℕ :=
  if K < 8 then 0 else if K < 16 then (if x=1 then 1 else 0)
  else if x=1 then 3 else if x=3 ∨ x=5 then 1 else 0

def floorK (K x : ℕ) := if x % 2 = 0 then 8 else 2*cap K x + 1

def score (K x y : ℕ) : ℕ :=
  let p := x*y
  if K ≤ p ∧ x ≤ y ∧ x%2=y%2 ∧ p*y < K*(x+2*y) ∧
    43*(p-K)*floorK K x < p*(x+y) then 1 else 0

def row (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => row f j + f (j+1)

def bound (K : ℕ) := row (fun x => cap K x + row (score K x) (108/x)) 10

def lim (K : ℕ) := if K ≤ 3 then 2 else if K ≤ 7 then 3 else
    if K ≤ 12 then 5 else if K ≤ 15 then 6 else 13

def hit (a b x y : ℕ) : ℕ :=
  let d := b*x*y-a
  let w := a*(x+y)
  if Nat.ble 1 d && Nat.beq (w % (2*d)) (d*(x%2)) && Nat.ble (y*d) w then 1 else 0

def start (K x : ℕ) := max ((x-1+x%2)/2) (((K-1)/x+x%2)/2)

def total (K a b : ℕ) := row (fun x =>
  let s := start K x
  row (fun i => hit a b x (2*(i+s) - x%2)) (((3*K/x+1)/2)-s)) (Nat.sqrt (3*K))

def allB (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | j+1 => f j && allB f j

def check (n b : ℕ) := allB (fun r =>
  let a := n*b+r
  (a%2 == 0) || (a.gcd b != 1) || decide (total (n+1) a b ≤ lim (n+1))) b

def test (i : ℕ) := allB (fun n => check n (2*i+3)) 36

lemma row_eq (f : ℕ → ℕ) (n : ℕ) : row f n = ∑ j ∈ Finset.Ico 1 (n+1), f j := by
  induction n with
  | zero => simp [row]
  | succ n ih => rw [row, ih, Finset.sum_Ico_succ_top (show 1 ≤ n+1 by omega)]

def ticks (f : ℕ → ℕ) (n : ℕ) :=
  (Finset.Ico 1 (n+1)).filter fun j => f j = 1

lemma ticks_card (f : ℕ → ℕ) (n : ℕ) : (ticks f n).card ≤ row f n := by
  rw [ticks, Finset.card_filter, row_eq]
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> omega

def pool (S : ℕ → Finset ℕ) (n : ℕ) :=
  (Finset.Ico 1 (n+1)).sigma S

lemma pool_card {S : ℕ → Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (h : ∀ x, (S x).card ≤ f x) : (pool S n).card ≤ row f n := by
  rw [pool, Finset.card_sigma, row_eq]
  exact Finset.sum_le_sum fun x _ => h x

lemma all_ok {f : ℕ → Bool} {n i : ℕ} (h : allB f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allB,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (by omega : i ≤ n) with rfl|hlt
    · exact h.1
    exact ih h.2 hlt


lemma hit_of_good {a b x y z : ℕ} (ha : 0 < a) (h : good a b x y z) :
    hit a b x y = 1 := by
  have hl := (limits ha h).1
  obtain ⟨_,_,hy,_,hz,he⟩ := h
  let d := b*x*y-a
  rw [← mul_assoc] at hl he
  have hpos : 0 < d := Nat.sub_pos_of_lt hl
  have hdz : d*z = a*(x+y) := by
    dsimp [d]
    rw [Nat.sub_mul,he,Nat.mul_add,Nat.add_sub_cancel]
  have hm : a*(x+y) % (2*d) = d*(x%2) := by
    rw [← hdz, hz, mul_comm 2, Nat.mul_mod_mul_left]
  have hy' : y*d ≤ a*(x+y) := by rw [← hdz,mul_comm y]; exact Nat.mul_le_mul_left d hy
  simp only [hit, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  exact if_pos ⟨⟨hpos,hm⟩,hy'⟩

lemma low_count {a b K : ℕ} (ha : 0 < a) (hb : 0 < b) (hK : K = a/b+1) :
    (choices a b).card ≤ total K a b := by
  let f := fun x i => hit a b x (2*(i+start K x)-x%2)
  let n := fun x => ((3*K/x+1)/2)-start K x
  let S := pool (fun x => ticks (f x) (n x)) (Nat.sqrt (3*K))
  let g := fun t : (_ : ℕ) × ℕ => (t.1,2*(t.2+start K t.1)-t.1%2)
  have card : S.card ≤ total K a b :=
    pool_card (f := fun x => row (f x) (n x)) (fun x => ticks_card ..)
  refine (coverBy ha hb (S.image g) ?_).trans (Finset.card_image_le.trans card)
  intro x y z h
  obtain ⟨hk,hxy,hx',_⟩ := sizes ha hb hK h
  have hv := hit_of_good ha h
  obtain ⟨hx,hy,_,he,_⟩ := h
  have hk0 : 0 < K := by rw [hK]; exact Nat.succ_pos _
  have hlo : (K-1)/x < y := (Nat.div_lt_iff_lt_mul hx).mpr (by
    rw [mul_comm y x]
    exact (Nat.sub_lt hk0 (by decide : 0 < 1)).trans_le hk)
  have hup : y ≤ 3*K/x := (Nat.le_div_iff_mul_le hx).mpr (by rw [mul_comm]; exact hxy)
  let j := (y+x%2)/2
  have hs : start K x < j := by unfold start j; omega
  have hy' : 2*(j-start K x+start K x)-x%2 = y := by unfold j at *; omega
  refine Finset.mem_image.mpr ⟨⟨x,j-start K x⟩,?_,?_⟩
  · unfold S pool
    rw [Finset.mem_sigma]
    change x ∈ Finset.Ico 1 (Nat.sqrt (3*K)+1) ∧ j-start K x ∈ ticks (f x) (n x)
    refine ⟨Finset.mem_Ico.mpr ⟨hx,by omega⟩,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · apply Finset.mem_Ico.mpr
      dsimp only [n,j] at *
      omega
    · dsimp only [f]
      rwa [hy']
  · exact Prod.ext rfl hy'

lemma low_ok {a b K : ℕ} (ha : 0 < a) (hb : 1 < b)
    (hc : a.Coprime b) (ho : a%2=1) (ho' : b%2=1)
    (hK : K = a/b+1) (h36 : K ≤ 36) (hb' : b < 43)
    (cert : ∀ i, i < 20 → test i = true) :
    (choices a b).card ≤ lim K := by
  have t := cert ((b-3)/2) (by omega)
  unfold test at t
  rw [show 2*((b-3)/2)+3=b by omega] at t
  have t' := all_ok t (by omega : a/b < 36)
  unfold check at t'
  have q := all_ok t' (Nat.mod_lt a (by omega : 0 < b))
  rw [Nat.mul_comm (a/b) b, Nat.div_add_mod, ← hK] at q
  exact (low_count ha (by omega : 0 < b) hK).trans (by simpa [ho,hc.gcd_eq_one] using q)

def slot (K x y k : ℕ) := if k/2 < cap K x then k/2+1 else cap K x+y

def shelf (K x : ℕ) :=
  Finset.Ico 1 (cap K x + 1) ∪
    (ticks (score K x) (108/x)).image (fun y => cap K x + y)

lemma shelf_card (K : ℕ) :
    (pool (shelf K) 10).card ≤ bound K := by
  apply pool_card
  intro x
  apply (Finset.card_union_le ..).trans
  rw [Nat.card_Ico, Nat.add_sub_cancel]
  exact Nat.add_le_add le_rfl (Finset.card_image_le.trans (ticks_card ..))

lemma multiplier {a b x y z : ℕ} (hb : 0 < b) (hc : a.Coprime b)
    (ho : a%2=1) (h : good a b x y z) :
    ∃ k : ℕ, x+y+z=b*k ∧ (x%2=0 → 8 ≤ k) ∧ (x%2=1 → k%2=1) := by
  obtain ⟨hx,hy,hz,hxy,hxz,he⟩ := h
  have hd : b ∣ x+y+z :=
    hc.symm.dvd_of_dvd_mul_left ⟨x*y*z, by rw [← he]; ring⟩
  obtain ⟨k,hk⟩ := hd
  have heq : x*y*z = a*k := by
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [hk] at he
    linarith only [he]
  refine ⟨k,hk,?_,?_⟩
  · intro h0
    have hd8 : 8 ∣ x*y*z := by
      obtain ⟨r,hr⟩ := Nat.dvd_of_mod_eq_zero h0
      obtain ⟨s,hs⟩ := Nat.dvd_of_mod_eq_zero (hxy.symm.trans h0)
      obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero (hxz.symm.trans h0)
      exact ⟨r*s*t,by rw [hr,hs,ht]; ring⟩
    have hcp : Nat.Coprime 2 a := Nat.coprime_two_left.mpr ⟨a/2,by omega⟩
    have hcp' : Nat.Coprime 8 a := hcp.pow_left 3
    rw [heq] at hd8
    have hkpos : 0 < k := by
      by_contra! h
      rw [show k=0 by omega,mul_zero] at hk
      omega
    exact Nat.le_of_dvd hkpos (hcp'.dvd_of_dvd_mul_left hd8)
  · intro h1
    have hpar : (x*y*z)%2=1 := by
      rw [Nat.mul_mod (x*y) z, Nat.mul_mod x y, ← hxy, ← hxz,h1]
    rw [heq,Nat.mul_mod,ho,one_mul,Nat.mod_mod] at hpar
    exact hpar

lemma cap_even {K x : ℕ} (h : x%2=0) : cap K x=0 := by
  unfold cap
  split_ifs <;> omega

lemma shelf_hit {a b K x y z k : ℕ} (ha : 0 < a) (hb : 43 ≤ b)
    (hK : K = a/b+1) (h36 : K ≤ 36)
    (h : good a b x y z) (hs : x+y+z=b*k)
    (he : x%2=0 → 8 ≤ k) (ho : x%2=1 → k%2=1) :
    (⟨x,slot K x y k⟩ : (_ : ℕ) × ℕ) ∈ pool (shelf K) 10 := by
  have hb0 : 0 < b := by omega
  have hl := (limits ha h).1
  obtain ⟨hkl,hku,hx',hu⟩ := sizes ha hb0 hK h
  obtain ⟨hx,hy,hz,hxy,_,hf⟩ := h
  have hxu : x ≤ 10 := by
    by_contra! hl'
    have := Nat.mul_le_mul (by omega : 11 ≤ x) (by omega : 11 ≤ y)
    omega
  rw [pool,Finset.mem_sigma]
  change x ∈ Finset.Ico 1 11 ∧ slot K x y k ∈ shelf K x
  refine ⟨Finset.mem_Ico.mpr ⟨hx,by omega⟩,?_⟩
  unfold slot shelf
  rw [Finset.mem_union]
  split_ifs with htest
  · exact Or.inl (Finset.mem_Ico.mpr (by omega))
  refine Or.inr (Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨?_,?_⟩,rfl⟩)
  · have uy : y ≤ 108/x := (Nat.le_div_iff_mul_le hx).mpr (by rw [mul_comm]; omega)
    exact Finset.mem_Ico.mpr (by omega)
  have hflo : floorK K x ≤ k := by
    unfold floorK
    split_ifs with h0
    · exact he h0
    have := ho (by omega)
    omega
  have hk : 0 < k := by
    rcases Nat.mod_two_eq_zero_or_one x with he'|ho'
    · have := he he'; omega
    · have := ho ho'; omega
  have eq : (b*(x*y)-a)*k = x*y*(x+y) := by
    apply Nat.eq_of_mul_eq_mul_left hb0
    rw [show b*((b*(x*y)-a)*k) = (b*(x*y)-a)*(b*k) by ring,← hs,
      Nat.sub_mul,← hf,Nat.mul_add _ (x+y) z,Nat.add_sub_cancel,mul_assoc]
  have lt : a < K*b := (Nat.div_lt_iff_lt_mul hb0).mp (by omega)
  have hm : 43*(x*y-K) < b*(x*y)-a := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ hb) ?_
    rw [Nat.mul_sub]
    rw [mul_comm K b] at lt
    omega
  have hlt : 43*(x*y-K)*floorK K x < x*y*(x+y) := by
    rw [← eq]
    exact (Nat.mul_le_mul_left _ hflo).trans_lt (Nat.mul_lt_mul_of_pos_right hm hk)
  simp [score,hkl,hy,hxy,hu,hlt]

def tag (K a b : ℕ) (p : (_ : ℕ) × ℕ) : (_ : ℕ) × ℕ :=
  let x := p.1
  let y := (a+p.2)/(b*x)
  let z := a*(x+y)/p.2
  ⟨x,slot K x y ((x+y+z)/b)⟩

lemma unpack {a b K x d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (ho : a%2=1) (h : (⟨x,d⟩ : (_ : ℕ) × ℕ) ∈ choices a b) :
    ∃ y z k, good a b x y z ∧ b*x*y=a+d ∧ x+y+z=b*k ∧
      (x%2=0 → 8 ≤ k) ∧ (x%2=1 → k%2=1) ∧
      tag K a b ⟨x,d⟩ = ⟨x,slot K x y k⟩ := by
  obtain ⟨y,z,hg,hd⟩ := decode ha hb h
  obtain ⟨k,hs,he,hodd⟩ := multiplier hb hc ho hg
  refine ⟨y,z,k,hg,hd,hs,he,hodd,?_⟩
  have hl := (limits ha hg).1
  have hx := hg.1
  have hf := hg.2.2.2.2.2
  rw [← mul_assoc,hd] at hf hl
  have hdz : d*z = a*(x+y) := by
    rw [Nat.add_mul,Nat.mul_add a (x+y) z] at hf
    omega
  have h1 : (a+d)/(b*x)=y := Nat.div_eq_of_eq_mul_right (by positivity) hd.symm
  have h2 : a*(x+y)/d=z := Nat.div_eq_of_eq_mul_right (by omega) hdz.symm
  have h3 : (x+y+z)/b=k := Nat.div_eq_of_eq_mul_right hb hs
  simp only [tag,h1,h2,h3]

lemma large_count {a b K : ℕ} (ha : 0 < a) (hb : 43 ≤ b) (hc : a.Coprime b)
    (ho : a%2=1) (hK : K = a/b+1) (h36 : K ≤ 36) :
    (choices a b).card ≤ bound K := by
  have hb0 : 0 < b := by omega
  refine le_trans (Finset.card_le_card_of_injOn (tag K a b) ?_ ?_) (shelf_card K)
  · rintro ⟨x,d⟩ h
    obtain ⟨y,z,k,hg,_,hs,he,ho',ht⟩ := unpack (K := K) ha hb0 hc ho h
    rw [ht]
    exact shelf_hit ha hb hK h36 hg hs he ho'
  · rintro ⟨x,d⟩ h ⟨r,e⟩ h' hf
    have ex : x=r := congrArg Sigma.fst hf
    subst r
    obtain ⟨y,z,k,hg,hd,hs,_,ho',ht⟩ := unpack (K := K) ha hb0 hc ho h
    obtain ⟨u,v,j,hg',he,hs',_,ho'',ht'⟩ := unpack (K := K) ha hb0 hc ho h'
    rw [ht,ht'] at hf
    have eq : slot K x y k = slot K x u j :=
      congrArg (fun p : (_ : ℕ) × ℕ => p.2) hf
    obtain ⟨hx,hy,hz,_,_,h₁⟩ := hg
    obtain ⟨_,hu,hv,_,_,h₂⟩ := hg'
    have ey : y=u := by
      unfold slot at eq
      split_ifs at eq with h1 h2
      · have hx' : x%2=1 := by
          by_contra ee
          have := cap_even (K := K) (by omega : x%2=0)
          omega
        have ek := ho' hx'
        have ej := ho'' hx'
        have : k=j := by omega
        rw [this] at hs
        exact same_sum hx hb0 hz hv (by omega) h₁ h₂
      all_goals omega
    subst u
    rw [show d=e by omega]

lemma control {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (hc : a.Coprime b)
    (ho : a%2=1) (ho' : b%2=1) (h36 : a/b+1 ≤ 36)
    (cert : ∀ i, i < 20 → test i = true)
    (table : allB (fun i => decide (bound (i+1) ≤ lim (i+1))) 36 = true) :
    (choices a b).card ≤ lim (a/b+1) := by
  by_cases h : b < 43
  · exact low_ok ha hb hc ho ho' rfl h36 h cert
  have ht := all_ok table (by omega : a/b < 36)
  exact (large_count ha (by omega) hc ho rfl h36).trans (of_decide_eq_true ht)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private def check0 : PLift (test 0 = true ∧ test 1 = true ∧ test 2 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private def check1 : PLift (test 3 = true ∧ test 4 = true ∧ test 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private def check2 : PLift (test 6 = true ∧ test 7 = true ∧ test 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private def check3 : PLift (test 9 = true ∧ test 10 = true ∧ test 11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private def check4 : PLift (test 12 = true ∧ test 13 = true ∧ test 14 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private def check5 : PLift (test 15 = true ∧ test 16 = true ∧ test 17 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private def check6 : PLift (test 18 = true ∧ test 19 = true) := ⟨by decide +kernel⟩

lemma tests {i : ℕ} (hi : i < 20) : test i = true := by
  interval_cases i
  · exact check0.down.1
  · exact check0.down.2.1
  · exact check0.down.2.2
  · exact check1.down.1
  · exact check1.down.2.1
  · exact check1.down.2.2
  · exact check2.down.1
  · exact check2.down.2.1
  · exact check2.down.2.2
  · exact check3.down.1
  · exact check3.down.2.1
  · exact check3.down.2.2
  · exact check4.down.1
  · exact check4.down.2.1
  · exact check4.down.2.2
  · exact check5.down.1
  · exact check5.down.2.1
  · exact check5.down.2.2
  · exact check6.down.1
  · exact check6.down.2


set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma boundtable : allB (fun i => decide (bound (i+1) ≤ lim (i+1))) 36 := by decide +kernel


end Multi331

open Multi331

theorem OMA.solution : OMA.R_oeis_a331042_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a331042_R1_H2_R1_H2_R1.H1
  intro D a b ha hb hc ho ho' h36
  exact control ha hb hc ho ho' h36 (fun _ hi => tests hi) boundtable

