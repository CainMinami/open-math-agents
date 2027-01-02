import OMAReductions.R_oeis_a331042_R1_H1_R1_H2_R1
import Mathlib

/-!
# Low multiplicities of rational squared inradii

The perimeter eliminates all denominators at least 19 from the
computational part. The remaining checker solves for the third length
by exact division. Between slopes 20 and 24 there are fifteen possible
pairs. Three of them force three distinct slopes, leaving at most thirteen
solutions at any one slope.
-/

open OMA.R_oeis_a331042_R1_H1_R1_H2_R1

namespace TriCountB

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



def grid (l u : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 8) ×ˢ (Finset.Icc 1 35)).filter fun p =>
    let x := p.1
    let y := p.2
    x ≤ y ∧ x%2=0 ∧ y%2=0 ∧ l < x*y ∧ x*y*y < u*(x+2*y)

def corners : Finset (ℕ × ℕ) := {(2,24),(6,10),(8,8)}

set_option maxRecDepth 4096 in
lemma grid_sizes : (grid 15 20).card ≤ 13 ∧ (grid 20 24 \ corners).card ≤ 12 := by
  decide +kernel

lemma in_grid {a b x y z l u : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hp : a%2=0 ∨ b%2=0)
    (hl : l ≤ a/b) (hu : a/b < u) (hu' : u ≤ 24) (h : good a b x y z) :
    (x,y) ∈ grid l u := by
  obtain ⟨lo,hi,hy'⟩ := limits ha h
  obtain ⟨hx,hy,hz,hxy,hxz,he⟩ := h
  have ev := (OMA.R_oeis_a331042_R1_H1_R1.scaled hb hc hp hxy hxz he).1
  have hlo := (Nat.le_div_iff_mul_le hb).mp hl
  have hhi := (Nat.div_lt_iff_lt_mul hb).mp hu
  have h1 : l < x*y := by
    apply Nat.lt_of_mul_lt_mul_left (a := b)
    rw [mul_comm b l]
    omega
  have h2 : x*y*y < u*(x+2*y) := by
    apply Nat.lt_of_mul_lt_mul_left (a := b)
    rw [← mul_assoc b (x*y) y, ← mul_assoc b u, mul_comm b u]
    exact hy'.trans_lt (Nat.mul_lt_mul_of_pos_right hhi (by omega))
  have hu24 : a < 24*b := hhi.trans_le (Nat.mul_le_mul_right _ hu')
  have p : x*y < 72 := Nat.lt_of_mul_lt_mul_left (by omega : b*(x*y) < b*72)
  have xp : x ≤ 8 := by
    by_contra! e
    have := Nat.mul_le_mul (by omega : 9 ≤ x) (by omega : 9 ≤ y)
    omega
  have yp : y ≤ 35 := by
    have := Nat.mul_le_mul_right y (by omega : 2 ≤ x)
    omega
  simp only [grid, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨⟨hx,xp⟩,by omega,yp⟩,hy,ev,by omega,h1,h2⟩

lemma corner_unique {a b x y z : ℕ} (ha : 0 < a) (hu : a < 24*b)
    (h : good a b x y z) (hs : (x,y) ∈ corners) :
    (x,y) = (if 25*a = 576*b then (2,24) else if 13*a = 300*b then (6,10) else (8,8)) := by
  simp [corners] at hs
  obtain ⟨_,_,hz,_,hxz,he⟩ := h
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hlt : z < 26 := by nlinarith [Nat.mul_lt_mul_of_pos_right hu (by omega : 0 < z+26)]
    have hz' : z=24 := by omega
    subst z
    norm_num at he
    split_ifs <;> first | rfl | omega
  · have hlt : z < 12 := by nlinarith [Nat.mul_lt_mul_of_pos_right hu (by omega : 0 < z+16)]
    have hz' : z=10 := by omega
    subst z
    norm_num at he
    split_ifs <;> first | rfl | omega
  · have hlt : z < 10 := by nlinarith [Nat.mul_lt_mul_of_pos_right hu (by omega : 0 < z+16)]
    have hz' : z=8 := by omega
    subst z
    norm_num at he
    split_ifs <;> first | rfl | omega

lemma middle {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hp : a%2=0 ∨ b%2=0) (hl : 15 ≤ a/b) (hu : a/b < 24) :
    (choices a b).card ≤ 13 := by
  by_cases h : a/b < 20
  · exact (coverBy ha hb (grid 15 20) (fun _ _ _ => in_grid ha hb hc hp hl h (by omega))).trans
      grid_sizes.1
  let p : ℕ × ℕ := if 25*a=576*b then (2,24) else if 13*a=300*b then (6,10) else (8,8)
  refine (coverBy ha hb (insert p (grid 20 24 \ corners)) ?_).trans
    ((Finset.card_insert_le ..).trans (Nat.add_le_add_right grid_sizes.2 1))
  intro x y z hg
  rw [Finset.mem_insert, Finset.mem_sdiff]
  by_cases e : (x,y) ∈ corners
  · exact Or.inl (corner_unique ha ((Nat.div_lt_iff_lt_mul hb).mp hu) hg e)
  exact Or.inr ⟨in_grid ha hb hc hp (by omega) hu le_rfl hg,e⟩

/-- The perimeter is at least twice the denominator. This bounds the
distance of the product from the required slope without computing z. -/
lemma slack {a b x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hp : a%2=0 ∨ b%2=0) (h : good a b x y z) :
    2*(b*(x*y)-a) ≤ x*y*(x+y) := by
  have hl := (limits ha h).1
  obtain ⟨hx,hy,hz,hxy,hxz,he⟩ := h
  have hd := (OMA.R_oeis_a331042_R1_H1_R1.scaled hb hc hp hxy hxz he).2
  have hp' := Nat.le_of_dvd (by omega : 0 < x+y+z) hd
  have h2 : 2*b ≤ x+y+z := by split_ifs at hp' <;> omega
  have hid : (b*(x*y)-a)*(x+y+z) = b*(x*y*(x+y)) := by
    rw [Nat.sub_mul, ← he, Nat.mul_add, Nat.add_sub_cancel, mul_assoc]
  apply Nat.le_of_mul_le_mul_left _ hb
  rw [← hid, show b*(2*(b*(x*y)-a)) = (b*(x*y)-a)*(2*b) by ring]
  exact Nat.mul_le_mul_left _ h2

def reducedGrid (l u : ℕ) :=
  (grid l u).filter fun p => 38*(p.1*p.2-u) < p.1*p.2*(p.1+p.2)

set_option maxRecDepth 4096 in
lemma reduced_sizes :
    (reducedGrid 0 7).card ≤ 2 ∧ (reducedGrid 7 15).card ≤ 5 := by decide +kernel

lemma large_den {a b l u : ℕ} (ha : 0 < a) (hb : 19 ≤ b)
    (hc : a.Coprime b) (hp : a%2=0 ∨ b%2=0)
    (hl : l ≤ a/b) (hu : a/b < u) (hu' : u ≤ 24) :
    (choices a b).card ≤ (reducedGrid l u).card := by
  have hb0 : 0 < b := by omega
  apply coverBy ha hb0
  intro x y z hg
  refine Finset.mem_filter.mpr ⟨in_grid ha hb0 hc hp hl hu hu' hg,?_⟩
  have hs := slack ha hb0 hc hp hg
  have hlt := (Nat.div_lt_iff_lt_mul hb0).mp hu
  rw [mul_comm u b] at hlt
  have h1 := Nat.mul_le_mul_right (x*y-u) hb
  rw [Nat.mul_sub b] at h1
  have h2 := (limits ha hg).1
  change 38*(x*y-u) < x*y*(x+y)
  omega
def point (a b x y : ℕ) : ℕ :=
  let d := b*x*y-a
  let w := a*(x+y)
  if 0 < d ∧ x ≤ y ∧ w % d = 0 ∧ y ≤ w/d ∧ w/d % 2 = 0 then 1 else 0

def row (a b x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => row a b x k + point a b x (2*(k+1))

def score (a b : ℕ) := row a b 2 11 + row a b 4 5 + row a b 6 3

def test (a b : ℕ) : Bool :=
  (a.gcd b != 1) || (score a b ≤ if a < 7*b then 2 else 5)

def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && scan f i

def band (k : ℕ) : Bool := scan (fun i => scan (fun j => test (k*(i+2)+j) (i+2)) (i+2)) 17
def box (a b x : ℕ) : ℕ → Finset ((_ : ℕ) × ℕ)
  | 0 => ∅
  | i+1 =>
    let S := box a b x i
    if point a b x (2*(i+1)) = 1 then insert ⟨x,b*x*(2*(i+1))-a⟩ S else S

lemma size (a b x k : ℕ) : (box a b x k).card ≤ row a b x k := by
  induction k with
  | zero => simp [box, row]
  | succ k ih =>
    simp only [box, row]
    split_ifs with h
    · rw [h]
      exact (Finset.card_insert_le ..).trans (by omega)
    · omega

lemma inside {a b x y d k : ℕ} (hy : 0 < y) (hy' : y % 2 = 0)
    (hk : y ≤ 2*k) (hd : b*x*y = a+d) (hp : point a b x y = 1) :
    (⟨x,d⟩ : (_ : ℕ) × ℕ) ∈ box a b x k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hl : y ≤ 2*k
    · have hi := ih hl
      simp only [box]
      split_ifs
      · exact Finset.mem_insert_of_mem hi
      · exact hi
    · have ey : y = 2*(k+1) := by omega
      subst y
      simp only [box, hp, if_true, hd, Nat.add_sub_cancel_left, Finset.mem_insert]
      exact Or.inl trivial

lemma cover {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hp : a%2=0 ∨ b%2=0) (hsmall : a < 15*b) : (choices a b).card ≤ score a b := by
  let S := box a b 2 11 ∪ box a b 4 5 ∪ box a b 6 3
  have hsub : choices a b ⊆ S := by
    rintro ⟨x,d⟩ h
    simp only [choices, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
      Nat.mem_divisors] at h
    let e := a * (a+b*x*x) / d
    let y := (a+d)/(b*x)
    let z := (a+e)/(b*x)
    obtain ⟨⟨hx,_⟩,⟨hd,_⟩,h₁,h₂,hy,hz,hxy,hxz⟩ := h
    change b*x*y = a+d at h₁
    change b*x*z = a+e at h₂
    change x ≤ y at hy
    change y ≤ z at hz
    change x%2 = y%2 at hxy
    change x%2 = z%2 at hxz
    have hde : d*e = a*(a+b*x*x) := Nat.mul_div_cancel' hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by positivity)
    have hdz : d*z = a*(x+y) := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < b*x)
      linarith only [congrArg (fun n : ℕ => n*d) h₂, congrArg (fun n : ℕ => n*a) h₁, hde]
    have he : b*(x*y)*z = a*(x+y+z) := by
      rw [← mul_assoc, h₁, Nat.add_mul, hdz]
      ring
    have ev := (OMA.R_oeis_a331042_R1_H1_R1.scaled hb hc hp hxy hxz he).1
    have hu : x*y < 45 := by
      have hu' : b*(x*y) ≤ 3*a := by
        apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < z)
        rw [he, show 3*a*z = a*(3*z) by ring]
        exact Nat.mul_le_mul_left a (by omega)
      exact Nat.lt_of_mul_lt_mul_left (by omega : b*(x*y) < b*45)
    have px : point a b x y = 1 := by
      have hv := Nat.div_eq_of_eq_mul_right hd0 hdz.symm
      have hm := Nat.mod_eq_zero_of_dvd (show d ∣ a*(x+y) from ⟨z,hdz.symm⟩)
      have hd' : b*x*y-a = d := by omega
      simp [point, hd', hd0, hy, hm, hv, hz, ← hxz, ev]
    have lx : x ≤ 6 := by nlinarith
    simp only [S, Finset.mem_union]
    rcases (by omega : x=2 ∨ x=4 ∨ x=6) with rfl|rfl|rfl
    · exact Or.inl (Or.inl (inside (by omega) (by omega) (by omega) h₁ px))
    · exact Or.inl (Or.inr (inside (by omega) (by omega) (by omega) h₁ px))
    · exact Or.inr (inside (by omega) (by omega) (by omega) h₁ px)
  apply (Finset.card_le_card hsub).trans
  exact (Finset.card_union_le ..).trans (Nat.add_le_add ((Finset.card_union_le ..).trans
    (Nat.add_le_add (size ..) (size ..))) (size ..))

lemma scan_ok {f : ℕ → Bool} {n : ℕ} (h : scan f n = true) {i : ℕ} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

lemma small_counts {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (hc : a.Coprime b)
    (hp : a%2=0 ∨ b%2=0) (hm : b < 19) (ht : a/b < 15)
    (h : scan band 15 = true) : (choices a b).card ≤ if a < 7*b then 2 else 5 := by
  have h0 : 0 < b := by omega
  have i := scan_ok h ht
  unfold band at i
  have j := scan_ok i (show b-2 < 17 by omega)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ b)] at j
  have q := scan_ok j (Nat.mod_lt a h0)
  rw [Nat.mul_comm (a / b) b, Nat.div_add_mod] at q
  have hs := cover ha h0 hc hp ((Nat.div_lt_iff_lt_mul h0).mp ht)
  apply hs.trans
  simpa [test, hc.gcd_eq_one] using q


set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma bands : scan band 15 = true := by decide +kernel


end TriCountB

open TriCountB

theorem OMA.solution : OMA.R_oeis_a331042_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a331042_R1_H1_R1_H2_R1.H1
  intro D a b ha hb hc hp h3
  change 3 ≤ (choices a b).card at h3
  change 7 ≤ a/b ∧ (a/b < 15 → (choices a b).card ≤ 5) ∧ (a/b < 24 → (choices a b).card ≤ 13)
  have h0 : 0 < b := by omega
  have low : ∀ _ : a/b < 15, (choices a b).card ≤ if a < 7*b then 2 else 5 := by
    intro ht
    by_cases hm : b < 19
    · exact small_counts ha hb hc hp hm ht bands
    split_ifs with hu
    · have lt := (Nat.div_lt_iff_lt_mul h0).mpr hu
      exact (large_den ha (by omega) hc hp (Nat.zero_le _) lt (by omega)).trans reduced_sizes.1
    · have le : 7 ≤ a/b := le_of_not_gt (fun h => hu ((Nat.div_lt_iff_lt_mul h0).mp h))
      exact (large_den ha (by omega) hc hp le ht (by omega)).trans reduced_sizes.2
  refine ⟨?_,?_,?_⟩
  · by_contra! lt
    have hh := low (by omega)
    rw [if_pos ((Nat.div_lt_iff_lt_mul h0).mp lt)] at hh
    omega
  · intro ht
    have hh := low ht
    split_ifs at hh <;> omega
  · intro ht
    by_cases hl : 15 ≤ a/b
    · exact middle ha h0 hc hp hl ht
    have hh := low (by omega)
    split_ifs at hh <;> omega

