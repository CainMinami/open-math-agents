import OMAReductions.R_mse_100293_c2_R2_H2_R1_H2_R1

-- Reduction mse-100293-c2.R2.H2.R1.H2.R1.H1.R1
-- Credit: @Dirac-sea1
-- Source: https://math.stackexchange.com/questions/100293/tiling-with-polyominos
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4de567c4f4d34092af50a5d6591f098258a9a85d/reductions/mse-100293-c2.R2.H2.R1.H2.R1.lean
-- Original formalization by @Genbox. PolyPatch lemmas in R2 credited
-- there to @minimumnz. Apache-2.0.

/-!
# The arithmetic of a clean cut

The first open step is a geometric classification under central symmetry.
It asks for a periodic alternative or a description by two perpendicular
rectangles in integral normal and tangent coordinates. The second step
concerns the remaining nonsymmetric tiles. Neither step is assumed solved.

Here is the classification's notation. F increases into the tiled half-plane.
Write j = G x + t for the column. The cell lattice has congruence
j = u + k F x modulo d. On levels 0 through H the given row consists of
translates of the lattice points in the rectangle of columns -N through c,
where N+d is the row spacing. Each vertical tile covers H+1 columns.
L and R are the horizontal tile's two endpoint levels, r the first
unoccupied level in its gap, and B the vertical mark at its first cell.

The proof below takes the rectangle data and studies the first positive
starting level Z of another horizontal copy. Earlier vertical placements
inherit the row period because they are determined by their unique first
cells. A new horizontal copy must avoid them under every shift by this
period. This is a packing test and requires no periodic completion.

The first strip gives 2*(H+1) <= d by inspecting the intervals of initial
verticals. An intermediate return violates the two bounds forced by a
cell in each of two gaps. In the late case the two neighboring intervals
are forced. Their heights yield a short lattice vector with impossible
parity unless d = 2*(H+1), which would repeat an initial interval in the
same gap. Thus Z = H+1. The offset then gives empty margins, hence
a tiling by lattice bands and the requested enlargement.
-/

open OMA.S_mse_100293_c2 Finset Function Relation
open OMA.R_mse_100293_c2_R2 hiding H1 H2 main
open OMA.R_mse_100293_c2_R2_H2_R1 hiding H1 H2 main
open OMA.R_mse_100293_c2_R2_H2_R1_H2_R1 hiding H1 H2 main

namespace OMA.R_mse_100293_c2_R2_H2_R1_H2_R1_H1_R1

/-! Numeric facts about normal and tangent coordinates. -/

namespace Stair

lemma mod_eq_of_small {d x y : ℤ} (h : x ≡ y [ZMOD d])
    (l : x < y+d) (r : y < x+d) : x = y := by
  obtain ⟨k,e⟩ := Int.modEq_iff_dvd.mp h
  have pos : 0 < d := by omega
  rcases lt_trichotomy k 0 with neg|zero|gt
  · have s := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) pos.le
    rw [mul_neg_one] at s
    omega
  · rw [zero,mul_zero] at e
    omega
  · have s := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) pos.le
    rw [mul_one] at s
    omega

lemma mod_eq_interval {d x y : ℤ} (h : x ≡ y [ZMOD d])
    (l : 0 ≤ x) (ll : x < d) (r : 0 ≤ y) (rr : y < d) : x = y :=
  mod_eq_of_small h (by omega) (by omega)

lemma mod_multiple {d x y : ℤ} (e : x ≡ y [ZMOD d]) (l : x < y) (r : y < x+2*d) :
    y = x+d := by
  apply mod_eq_of_small (e.symm.trans (by simp [Int.ModEq])) <;> omega

lemma mod_shift {d x y z : ℤ} (e : x ≡ y [ZMOD d]) (v : d ∣ z) : x+z ≡ y [ZMOD d] := by
  obtain ⟨i,rfl⟩ := v
  simpa [Int.ModEq] using e

lemma growth (b d : ℤ) (bound : b^2+1 ≤ d) :
    2*b ≤ d ∧ 4*b-8 < d ∧ 8*b-18 < d := by
  refine ⟨?_,?_,?_⟩
  · nlinarith [sq_nonneg (b-1)]
  · nlinarith [sq_nonneg (b-2)]
  · nlinarith [sq_nonneg (b-4)]

lemma sign_flip {d k u : ℤ} (kk : k*k ≡ -1 [ZMOD d]) (x y : ℤ) :
    y ≡ u+k*x [ZMOD d] ↔ x ≡ k*(u-y) [ZMOD d] := by
  constructor
  · intro e
    have t := ((Int.ModEq.refl u).sub e).mul_left k
    rw [show k*(u-(u+k*x)) = -(k*k*x) by ring] at t
    exact ((by simpa using (kk.mul_right x).neg : -(k*k*x) ≡ x [ZMOD d]).symm.trans t.symm)
  · intro e
    have t := (e.mul_left k).add_left u
    rw [← mul_assoc] at t
    exact ((t.trans ((kk.mul_right (u-y)).add_left u)).trans
      (by rw [show u+ -1*(u-y)=y by ring])).symm

lemma turn_site {S : ℤ → ℤ → Prop} {d k u : ℤ}
    (lin : ∀ i j, S i j ↔ j ≡ u+k*i [ZMOD d])
    (inv : ∀ i j, S i j ↔ i ≡ k*(u-j) [ZMOD d])
    {x y z w : ℤ} (p : S x y) (q : S z w) :
    S (x-(w-y)) (y+(z-x)) ∧ S (x+(w-y)) (y-(z-x)) := by
  have t := ((inv _ _).mp q).sub ((inv _ _).mp p)
  rw [show k*(u-w)-k*(u-y) = -(k*(w-y)) by ring] at t
  have e := (lin _ _).mp p
  rw [lin,lin]
  constructor
  · convert e.add t using 1
    ring
  · convert e.sub t using 1
    ring

/-! On level t the sites have column congruent to u+k*t. A starts at
level zero and covers the intervals [d-D,c] modulo D in every level 0
through H. An entry B y j is a vertical tile with levels y through y+W
and columns j through j+H. The first site of this tile is (y,j+R). -/

lemma same_entry {B : ℤ → ℤ → Prop} {H N u s : ℤ}
    (pos : 0 ≤ u ∧ 0 ≤ s)
    (dis : ∀ x i, B x i → ∀ y j, B y j → i ≤ j → j ≤ i+H →
      (x=y ∧ i=j) ∨ y+N+s < x ∨ x+N+u < y)
    {x i y j : ℤ} (m : B x i) (n : B y j)
    (a : x ≤ y+N) (b : y ≤ x+N) (l : i ≤ j+H) (r : j ≤ i+H) :
    x=y ∧ i=j := by
  rcases le_total i j with le|ge
  · have := dis _ _ m _ _ n le r
    omega
  · have := dis _ _ n _ _ m ge l
    omega

lemma corner_clear {S B : ℤ → ℤ → Prop} {H W N u s c d r L R : ℤ}
    (size : 0 ≤ H ∧ H < d ∧ d ≤ N ∧ N ≤ W ∧ 0 ≤ u ∧ 0 ≤ s ∧
      0 ≤ L ∧ 0 ≤ R ∧ L+R=H)
    (a : S R c) (b : S L d)
    (turn : ∀ x y z w, S x y → S z w →
      S (x-(w-y)) (y+(z-x)) ∧ S (x+(w-y)) (y-(z-x)))
    (dis : ∀ x i, B x i → ∀ y j, B y j → i ≤ j → j ≤ i+H →
      (x=y ∧ i=j) ∨ y+N+s < x ∨ x+N+u < y)
    (earlier : ∀ y j, B y j → r ≤ y ∧ S y (j+R))
    (noC : ∀ y j, B y j → y ≤ H → j ≤ c → c ≤ j+H → R < y-r)
    (noD : ∀ y j, B y j → y ≤ H → j ≤ d → d ≤ j+H → L < y-r)
    (fill : ∀ t g, 0 ≤ t → t ≤ H → S t g → c < g → g < d →
      ∃ y j, B y j ∧ y ≤ t ∧ j ≤ g ∧ g ≤ j+H)
    (rp : 0 < r ∧ r ≤ H) (seed : ∃ j, B r j ∧ c < j+R ∧ j+R < d) :
    c+H+1 < d ∧
    ∀ y j, B y j → y ≤ H → c < j+R → j+R < d → c < j ∧ j+H < d := by
  obtain ⟨j,t,p,q⟩ := seed
  have width : c+H+1 < d := by
    by_contra! le
    by_cases left : j ≤ c
    · have := noC _ _ t rp.2 left (by omega)
      omega
    · have := noD _ _ t rp.2 (by omega) (by omega)
      omega
  refine ⟨width,?_⟩
  intro y i m hi lo up
  obtain ⟨ry,z⟩ := earlier y i m
  constructor
  · by_contra! bad
    have t := noC y i m hi bad (by omega)
    have hit := (turn _ _ _ _ a z).1
    obtain ⟨v,j,mj,hv,l,rj⟩ := fill _ _ (by omega) (by omega) hit (by omega) (by omega)
    have ne := (earlier v j mj).1
    have eq := same_entry (u:=u) (s:=s) (by omega) dis m mj
      (by omega) (by omega) (by omega) (by omega)
    omega
  · by_contra! bad
    have t := noD y i m hi (by omega) bad
    have hit := (turn _ _ _ _ b z).2
    obtain ⟨v,j,mj,hv,l,rj⟩ := fill _ _ (by omega) (by omega) hit (by omega) (by omega)
    have ne := (earlier v j mj).1
    have eq := same_entry (u:=u) (s:=s) (by omega) dis m mj
      (by omega) (by omega) (by omega) (by omega)
    omega

lemma ends_sum {S : ℤ → ℤ → Prop} {d k H c u s : ℤ} (sizes : u+s=c ∧ 0 ≤ H ∧ H<d)
    (lin : ∀ i j, S i j ↔ j ≡ u+k*i [ZMOD d])
    (inv : ∀ i j, S i j ↔ i ≡ k*(u-j) [ZMOD d]) (endH : S H s)
    (x y i j : ℤ) (hx : S x i) (hy : S y j)
    (pos : 0 ≤ x ∧ x ≤ H ∧ 0 ≤ y ∧ y ≤ H ∧ c < i ∧ i < d ∧ c < j ∧ j < d)
    (minmax : ∀ t g, 0 ≤ t → t ≤ H → S t g → c < g → g < d → i ≤ g ∧ g ≤ j) :
    x+y=H ∧ i+j=c+d := by
  have refl (t g) (h : S t g) : S (H-t) (d+c-g) := by
    apply (lin _ _).mpr
    have a := ((lin _ _).mp endH).sub ((lin _ _).mp h)
    rw [show d+c-g=(s-g+u)+d by omega]
    apply mod_shift _ (dvd_refl d)
    convert a.add_right u using 1
    ring
  have l := (minmax _ _ (by omega) (by omega) (refl x i hx) (by omega) (by omega)).2
  have r := (minmax _ _ (by omega) (by omega) (refl y j hy) (by omega) (by omega)).1
  have eq : d+c-i = j := by omega
  have h := refl x i hx
  rw [eq] at h
  have m := mod_eq_interval (((inv _ _).mp h).trans ((inv _ _).mp hy).symm)
    (by omega) (by omega) (by omega) (by omega)
  omega

lemma first_residue {S : ℤ → ℤ → Prop} {d k r c u : ℤ}
    (sizes : 0 ≤ u ∧ u ≤ c ∧ 0 < k ∧ c+k < d ∧ 0 < r)
    (lin : ∀ i j, S i j ↔ j ≡ u+k*i [ZMOD d])
    (first : ∀ t g, 0 ≤ t → t < r → S t g → c < g → g < d → False)
    {z : ℤ} (hit : S r z) (bound : 0 ≤ z ∧ z < d) : z=u+k*r := by
  have stable (t : ℤ) (ht : 0 ≤ t) (tr : t ≤ r) : 0 ≤ u+k*t ∧ u+k*t < d := by
    induction t, ht using Int.leInduction with
    | base => simp only [mul_zero,add_zero];omega
    | succ t ht ih =>
      obtain ⟨l,m⟩ := ih (by omega)
      have close : u+k*t ≤ c := le_of_not_gt fun e =>
        first _ _ ht (by omega) ((lin _ _).mpr (Int.ModEq.refl _)) e m
      rw [mul_add,mul_one]
      omega
  obtain ⟨l,h⟩ := stable _ sizes.2.2.2.2.le le_rfl
  exact mod_eq_interval ((lin _ _).mp hit) bound.1 bound.2 l h

lemma first_height_bound {S : ℤ → ℤ → Prop} {d k r c u s H L R i : ℤ}
    (sizes : 0 ≤ u ∧ 0 ≤ s ∧ u+s=c ∧ 0 < k ∧ 2*k<d ∧ 0 < r ∧
      0 ≤ L ∧ 0 ≤ R ∧ L+R=H ∧ c+H+1<d ∧ c+2*r+1<d)
    (lin : ∀ x j, S x j ↔ j ≡ u+k*x [ZMOD d])
    (inv : ∀ x j, S x j ↔ x ≡ k*(u-j) [ZMOD d])
    (first : ∀ t g, 0 ≤ t → t < r → S t g → c < g → g < d → False)
    (slack : ∀ t g, 0 ≤ t → t ≤ H → S t g → c < g → g ≤ c+r → False)
    (low : S L 0) (high : S R c)
    (start : S r (i+R)) (l : c < i) (m : i+H<d)
    (big : d < 2*(H+1)) : r+s ≤ H ∧ r+u ≤ H := by
  have rk : R < k := by
    by_contra! le
    have z : S (R-k) (c+1) := by
      apply (inv _ _).mpr
      convert ((inv _ _).mp high).sub (Int.ModEq.refl k) using 1
      ring
    exact slack _ _ (by omega) (by omega) z (by omega) (by omega)
  have e := first_residue (by omega) lin first start (by omega)
  constructor
  · by_contra! bad
    have small : u ≤ r-2 := by omega
    have t := mul_le_mul_of_nonneg_left small (by omega : 0 ≤ k)
    rw [mul_sub] at t
    have exactL : L = k*u := by
      have h := (inv _ _).mp low
      rw [sub_zero] at h
      exact mod_eq_interval h (by omega) (by omega) (mul_nonneg (by omega) (by omega)) (by omega)
    omega
  · by_contra! bad
    have t := mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ k-1 by omega)
    rw [sub_mul,mul_sub,mul_one,one_mul,mul_comm r k] at t
    omega

lemma narrow_width {S I : ℤ → ℤ → Prop} {d k r c u s H L R : ℤ}
    (sizes : 0 ≤ u ∧ 0 ≤ s ∧ u+s=c ∧ 0 < k ∧ 2*k<d ∧ 0 < r ∧
      0 ≤ L ∧ 0 ≤ R ∧ L+R=H ∧ c+H+1<d ∧ c+2*r+1<d)
    (lin : ∀ x j, S x j ↔ j ≡ u+k*x [ZMOD d])
    (inv : ∀ x j, S x j ↔ x ≡ k*(u-j) [ZMOD d])
    (slack : ∀ t g, 0 ≤ t → t ≤ H → S t g → c < g → g ≤ c+r → False)
    (low : S L 0) (high : S R c) (endH : S H s)
    (data : ∀ y j, I y j → r ≤ y ∧ y ≤ H ∧ c < j ∧ j+H < d ∧
      S y (j+R) ∧ S (y+s) j ∧ S (y+u) (j+H))
    (dis : ∀ x i, I x i → ∀ y j, I y j → i ≤ j+H → j ≤ i+H → x=y ∧ i=j)
    (fill : ∀ t g, 0 ≤ t → t ≤ H → S t g → c < g → g < d →
      ∃ y j, I y j ∧ y ≤ t ∧ j ≤ g ∧ g ≤ j+H)
    (seed : ∃ i, I r i) : 2*(H+1) ≤ d := by
  by_contra! big
  obtain ⟨i,hi⟩ := seed
  obtain ⟨_,rh,l,m,start,one,two⟩ := data _ _ hi
  have first (t g) (p : 0 ≤ t) (q : t < r) (site : S t g) (left : c < g) (right : g < d) :
      False := by
    obtain ⟨v,j,hj,h,_⟩ := fill t g p (by omega) site left right
    have := (data _ _ hj).1
    omega
  obtain ⟨e,f⟩ := first_height_bound sizes lin inv first slack low high start l m big
  have all (t g) (p : 0 ≤ t) (q : t ≤ H) (site : S t g) (left : c < g) (right : g < d) :
      i ≤ g ∧ g ≤ i+H := by
    obtain ⟨v,j,hj,_,a,b⟩ := fill t g p q site left right
    have := data _ _ hj
    have := dis _ _ hi _ _ hj (by omega) (by omega)
    omega
  have eq := ends_sum (by omega) lin inv endH _ _ _ _ one two (by omega) all
  have br : c+r < i := lt_of_not_ge (slack _ _ (by omega) e one l)
  omega

lemma outside_edges {I : ℤ → ℤ → Prop} {b d c H : ℤ}
    (size : 0 ≤ H)
    (data : ∀ y j, I y j → 1 ≤ y ∧ y < b ∧ c < j ∧ j+H < d)
    (ne : ∃ y j, I y j) :
    ∃ l i t j, I l i ∧ I t j ∧ ∀ y z, I y z → i ≤ z ∧ z ≤ j := by
  obtain ⟨x,q,hq⟩ := ne
  have bd₁ : ∃ r, ∀ i, (∃ y, I y i) → r ≤ i :=
    ⟨c,by rintro i ⟨y,h⟩;have := data _ _ h;omega⟩
  have bd₂ : ∃ r, ∀ i, (∃ y, I y i) → i ≤ r :=
    ⟨d,by rintro i ⟨y,h⟩;have := data _ _ h;omega⟩
  obtain ⟨i,⟨l,il⟩,left⟩ := Int.exists_least_of_bdd bd₁ ⟨q,x,hq⟩
  obtain ⟨j,⟨t,jr⟩,right⟩ := Int.exists_greatest_of_bdd bd₂ ⟨q,x,hq⟩
  exact ⟨l,i,t,j,il,jr,fun y z h => ⟨left z ⟨y,h⟩,right z ⟨y,h⟩⟩⟩

/-! Obstruction to the first return between the two length scales. -/

lemma middle_exclusion {S I : ℤ → ℤ → Prop} {d k r c b u s H L Z : ℤ}
    (sizes : b^2+1 ≤ d ∧ 1 ≤ b ∧ b ≤ k ∧ 2*k < d ∧ 1 ≤ r ∧ 0 ≤ u ∧ 0 ≤ s ∧
      u+s=c ∧ 0 ≤ L ∧ L ≤ H ∧ b ≤ H ∧ 2*(H+1) ≤ d)
    (lin : ∀ x j, S x j ↔ j ≡ u+k*x [ZMOD d])
    (inv : ∀ x j, S x j ↔ x ≡ k*(u-j) [ZMOD d])
    (low : S L 0) (endH : S H s)
    (slack : ∀ t g, 0 ≤ t → t ≤ H → S t g → d-r ≤ g → g < d → False)
    (data : ∀ y j, I y j → r ≤ y ∧ y < b ∧ c < j ∧ j+H < d ∧
      S (y+s) j ∧ S (y+u) (j+H))
    (fill : ∀ t g, 0 ≤ t → t ≤ H → S t g → c < g → g < d →
      ∃ y j, I y j ∧ j ≤ g ∧ g ≤ j+H)
    (seed : ∃ y j, I y j)
    (band : ∀ t g, H < t → t < Z → S t g → 0 ≤ g → g < d →
      ∃ y j, I y j ∧ j ≤ g ∧ g ≤ j+H)
    (late : d+c-H+r+1 ≤ Z) : False := by
  have bounds := growth _ _ sizes.1
  obtain ⟨x,q,hq⟩ := seed
  have st := data _ _ hq
  have early : Z ≤ d-k := by
    by_contra! fail
    have hit : S (d-k) (u+1) := by
      apply (inv _ _).mpr
      rw [show k*(u-(u+1)) = -k by ring]
      simp [Int.ModEq,sub_eq_add_neg]
    obtain ⟨y,j,hj,le,_⟩ := band _ _ (by omega) fail hit (by omega) (by omega)
    obtain ⟨_,_,_,_,entry,_⟩ := data _ _ hj
    have e : j=u+1 := by omega
    rw [e] at entry
    have eq := mod_eq_interval (((inv _ _).mp hit).trans ((inv _ _).mp entry).symm)
      (by omega) (by omega) (by omega) (by omega)
    omega
  obtain ⟨l,i,t,j,il,jr,outer⟩ := outside_edges (H:=H) (b:=b) (d:=d) (c:=c)
    (by omega) (fun y w h => by have := data y w h;omega) ⟨x,q,hq⟩
  obtain ⟨lp,lb,lc,ld,start,_⟩ := data _ _ il
  obtain ⟨tp,tb,tc,td,_,stop⟩ := data _ _ jr
  have edge (n g) (p : 0 ≤ n) (a : n ≤ H) (site : S n g) (z : c < g) (v : g < d) :
      i ≤ g ∧ g ≤ j+H := by
    obtain ⟨y,w,hw,_,_⟩ := fill n g p a site z v
    have := outer _ _ hw
    omega
  have eq := ends_sum (by omega) lin inv endH _ _ _ _ start stop (by omega) edge
  have col : S (L+k) (d-1) := by
    apply (inv _ _).mpr
    have e := (inv _ _).mp low
    rw [sub_zero] at e
    rw [show k*(u-(d-1)) = k*u+k + d*(-k) by ring]
    exact (mod_shift (e.symm.add_right k) (dvd_mul_right d (-k))).symm
  have above : H < L+k := lt_of_not_ge fun h =>
    slack _ _ (by omega) h col (by omega) (by omega)
  have spare : j+H < d-1 := by
    by_contra! fail
    rw [show j+H=d-1 by omega] at stop
    exact slack _ _ (by omega) (by omega) stop (by omega) (by omega)
  have done : Z ≤ L+k := by
    by_contra! fail
    obtain ⟨y,w,hw,_,_⟩ := band _ _ above fail col (by omega) (by omega)
    have := outer _ _ hw
    omega
  omega

lemma front_left {S : ℤ → ℤ → Prop} {d k c H R u s y : ℤ}
    (num : 0 ≤ H ∧ 2*(H+1) ≤ d ∧ 0 < y ∧ y ≤ H ∧ 0 ≤ s ∧ c+H+1<d ∧
      s ≤ c ∧ 0 ≤ R ∧ R ≤ H ∧ 0 < k ∧ 2*k < d)
    (inv : ∀ i j, S i j ↔ i ≡ k*(u-j) [ZMOD d])
    (corner : S R c) (edge : S (y+s) (c+1))
    (slack : ∀ t, 0 ≤ t → t ≤ H → S t (c+1) → False) : R < s := by
  have col : S (R-k) (c+1) := by
    apply (inv _ _).mpr
    convert ((inv _ _).mp corner).sub (Int.ModEq.refl k) using 1
    ring
  have rk : R < k := lt_of_not_ge fun h => slack _ (by omega) (by omega) col
  have t := ((inv _ _).mp edge).trans ((inv _ _).mp col).symm
  have e := mod_multiple t.symm (by omega) (by omega)
  omega

lemma front_right {S : ℤ → ℤ → Prop} {d k c H L u y : ℤ}
    (num : 0 ≤ H ∧ 2*(H+1) ≤ d ∧ 0 < y ∧ y ≤ H ∧ 0 ≤ u ∧ c+H+1<d ∧
      u ≤ c ∧ 0 ≤ L ∧ L ≤ H ∧ y < k ∧ 2*k < d)
    (inv : ∀ i j, S i j ↔ i ≡ k*(u-j) [ZMOD d])
    (corner : S L d) (edge : S (y+u) (d-1)) : L < u := by
  have col : S (L+k) (d-1) := by
    apply (inv _ _).mpr
    convert ((inv _ _).mp corner).add (Int.ModEq.refl k) using 1
    ring
  have e := mod_eq_interval (((inv _ _).mp edge).trans ((inv _ _).mp col).symm)
    (by omega) (by omega) (by omega) (by omega)
  omega

lemma short_vector {b d k x y r H : ℤ}
    (num : 1 ≤ b ∧ b^2+1 ≤ d ∧ b ≤ H ∧ 2*(H+1) ≤ d ∧ 1 ≤ r ∧ r < b ∧
      H < x ∧ x ≤ H+b ∧ H < y ∧ y ≤ H+b)
    (small : ∀ i j, j ≡ k*i [ZMOD d] → 0 ≤ i → i+|j| < 2*b →
      i ≡ j [ZMOD 2] → i ≡ d [ZMOD 2] → i = 0)
    (l : r-x ≡ -k*(H+1) [ZMOD d]) (t : y-r ≡ -k*(H+1) [ZMOD d]) :
    d = 2*(H+1) := by
  have bd := growth _ _ num.2.1
  have s : 2*r ≡ x+y [ZMOD d] := by
    convert (l.trans t.symm).add (Int.ModEq.refl (x+r)) using 1 <;> ring
  have eq := mod_multiple s (by omega) (by omega)
  let i := d-2*(H+1)
  have lat : y-x ≡ k*i [ZMOD d] := by
    rw [show k*i = (-k*(H+1)+ -k*(H+1)) + d*k by unfold i;ring]
    apply Int.ModEq.trans _ (mod_shift (Int.ModEq.refl _) (dvd_mul_right d k)).symm
    convert t.add l using 1
    ring
  have z := small i (y-x) lat (by unfold i;omega)
    (by unfold i;rw [abs_eq_max_neg];omega)
    (by unfold i;change _ % 2 = _ % 2;omega)
    (by unfold i;change _ % 2 = _ % 2;omega)
  unfold i at z
  omega

set_option maxHeartbeats 1400000 in
lemma new_neighbors {B : ℤ → ℤ → Prop} {b d c N H u s R : ℤ}
    (num : 1 ≤ b ∧ b ≤ H ∧ 2*(H+1) ≤ d ∧ 0 ≤ u ∧ 0 ≤ s ∧ 0 ≤ R ∧ R ≤ H ∧ s ≤ c ∧ u ≤ c ∧ c < d ∧ d ≤ N ∧
      (N=d ∨ 2*d ≤ N))
    (pos : ∀ y j, B y j → 0 < y)
    (dis : ∀ x i, B x i → ∀ y j, B y j → i ≤ j → j ≤ i+H →
      (x=y ∧ i=j) ∨ y+N+s < x ∨ x+N+u < y)
    (old : ∀ y j, B y j → y ≤ H → d-(d+N) ≤ j+R → j+R ≤ d+N+c →
      c < j ∧ j+H < d)
    (witness : ∀ z, ∃ y j, B y j ∧ y ≤ H+b ∧ j ≤ z+H ∧ z ≤ j+H)
    (gap : ∀ z, c < z → z < d → ∃ y j, B y j ∧ y ≤ H+b ∧ j ≤ z ∧ z ≤ j+H)
    (before : ∀ z, c < z → z+H < d → ∃ y j, B y j ∧ y ≤ H ∧ j ≤ z+H ∧ z ≤ j+H)
    {l t i j : ℤ} (first : B l i) (last : B t j)
    (bounds : l < b ∧ t < b ∧ c < i ∧ i ≤ j ∧ j+H < d)
    (outer : ∀ y z, B y z → y ≤ H → c < z → z+H < d → i ≤ z ∧ z ≤ j)
    (prior : i = c+1 → ∃ y z, B y z ∧ y ≤ d+s ∧ y ≤ d+H ∧ z ≤ c ∧ c ≤ z+H)
    (after : j+H = d-1 → ∃ y z, B y z ∧ y ≤ d+u ∧ y ≤ d+H ∧ z ≤ d ∧ d ≤ z+H) :
    (∃ x, B x (i-(H+1)) ∧ H < x ∧ x ≤ H+b) ∧
    (∃ y, B y (j+(H+1)) ∧ H < y ∧ y ≤ H+b) ∧
    (i < j → ∃ v, B v (i+(H+1)) ∧ v ≤ H) := by
  have one (x p y q) (a : B x p) (e : B y q) (lx : x ≤ d) (ly : y ≤ d)
      (p1 : p ≤ q+H) (p2 : q ≤ p+H) : x=y ∧ p=q :=
    same_entry (by omega) dis a e (by have := pos _ _ e;omega)
      (by have := pos _ _ a;omega) p1 p2
  have early (y z) (a : B y z) (h : y ≤ d) : y ≤ H+b := by
    obtain ⟨v,k,m,hv,h1,h2⟩ := witness z
    have := one _ _ _ _ a m h (by omega) h2 h1
    omega
  have before' : ∃ y z, B y z ∧ y ≤ H+b ∧ z ≤ i-1 ∧ i-1 ≤ z+H := by
    by_cases atc : i=c+1
    · obtain ⟨y,z,e,yl,yh,left,right⟩ := prior atc
      have a : z+H ≤ c := by
        by_contra! no
        have := dis _ _ e _ _ first (by omega) (by omega)
        have := pos _ _ first
        have := pos _ _ e
        omega
      by_cases hy : y ≤ d
      · exact ⟨y,z,e,early _ _ e hy,by omega,by omega⟩
      obtain ⟨v,k,m,hv,h1,h2⟩ := witness z
      have nv : H < v := by
        by_contra! low
        have e' := old _ _ m low (by omega) (by omega)
        omega
      have := dis _ _ m _ _ e
      rcases le_total k z with le|ge
      · have := this le h2
        omega
      · have := dis _ _ e _ _ m ge h1
        omega
    exact gap _ (by omega) (by omega)
  have after' : ∃ y z, B y z ∧ y ≤ H+b ∧ z ≤ j+H+1 ∧ j+H+1 ≤ z+H := by
    by_cases atd : j+H=d-1
    · obtain ⟨y,z,e,yl,yh,left,right⟩ := after atd
      have a : d ≤ z := by
        by_contra! no
        have := dis _ _ last _ _ e (by omega) (by omega)
        have := pos _ _ last
        have := pos _ _ e
        omega
      by_cases hy : y ≤ d
      · exact ⟨y,z,e,early _ _ e hy,by omega,by omega⟩
      obtain ⟨v,k,m,hv,h1,h2⟩ := witness z
      have nv : H < v := by
        by_contra! low
        have e' := old _ _ m low (by omega) (by omega)
        omega
      rcases le_total k z with le|ge
      · have := dis _ _ m _ _ e le h2
        omega
      · have := dis _ _ e _ _ m ge h1
        omega
    exact gap _ (by omega) (by omega)
  obtain ⟨x,z,e,ex,z1,z2⟩ := before'
  obtain ⟨y,w,g,gy,w1,w2⟩ := after'
  have zi : z=i-(H+1) := by
    by_contra! no
    have := one _ _ _ _ e first (by omega) (by omega) (by omega) (by omega)
    omega
  have wj : w=j+(H+1) := by
    by_contra! no
    have := one _ _ _ _ g last (by omega) (by omega) (by omega) (by omega)
    omega
  subst z w
  refine ⟨⟨x,e,?_,ex⟩,⟨y,g,?_,gy⟩,?_⟩
  · by_contra! no
    obtain ⟨a,b'⟩ := old _ _ e no (by omega) (by omega)
    have := outer _ _ e no a b'
    omega
  · by_contra! no
    obtain ⟨a,b'⟩ := old _ _ g no (by omega) (by omega)
    have := outer _ _ g no a b'
    omega
  · intro ij
    have sep : i+H < j := by
      by_contra! overlap
      have := one _ _ _ _ first last (by omega) (by omega) (by omega) overlap
      omega
    obtain ⟨v,p,hp,hv,p1,p2⟩ := gap (i+H+1) (by omega) (by omega)
    have ni : p=i+(H+1) := by
      by_contra! no
      have := one _ _ _ _ hp first (by omega) (by omega) (by omega) (by omega)
      omega
    have bound : p ≤ j := by omega
    obtain ⟨r,q,hq,hr,a,b'⟩ := before p (by omega) (by omega)
    have := one _ _ _ _ hq hp (by omega) (by omega) a b'
    exact ⟨v,ni ▸ hp,by omega⟩

lemma forced_return {B : ℤ → ℤ → Prop} {b d c N H u s R k : ℤ}
    (num : 1 ≤ b ∧ b ≤ H ∧ b^2+1 ≤ d ∧ 2*(H+1) ≤ d ∧ 0 ≤ u ∧ 0 ≤ s ∧
      0 ≤ R ∧ R ≤ H ∧ s ≤ c ∧ u ≤ c ∧ c < d ∧ d ≤ N ∧ (N=d ∨ 2*d ≤ N))
    (pos : ∀ y j, B y j → 0 < y)
    (dis : ∀ x i, B x i → ∀ y j, B y j → i ≤ j → j ≤ i+H →
      (x=y ∧ i=j) ∨ y+N+s < x ∨ x+N+u < y)
    (old : ∀ y j, B y j → y ≤ H → -N ≤ j+R → j+R ≤ d+N+c →
      c < j ∧ j+H < d ∧ y < b)
    (witness : ∀ z, ∃ y j, B y j ∧ y ≤ H+b ∧ j ≤ z+H ∧ z ≤ j+H)
    (full : 2*d ≤ N → ∀ z, ∃ y j, B y j ∧ y ≤ H+b ∧ j ≤ z ∧ z ≤ j+H)
    (per : ∀ y j, B y j → B y (j+(N+d)))
    (lat : ∀ y j, B y j → y ≡ k*(u-(j+R)) [ZMOD d])
    (small : ∀ i j, j ≡ k*i [ZMOD d] → 0 ≤ i → i+|j| < 2*b →
      i ≡ j [ZMOD 2] → i ≡ d [ZMOD 2] → i = 0)
    {l t i j : ℤ} (first : B l i) (last : B t j)
    (bounds : l < b ∧ t < b ∧ c < i ∧ i ≤ j ∧ j+H < d)
    {x y : ℤ} (px : B x (i-(H+1))) (xb : H < x ∧ x ≤ H+b)
    (py : B y (j+(H+1))) (yb : H < y ∧ y ≤ H+b)
    (inner : i < j → ∃ v, B v (i+(H+1)) ∧ v ≤ H) : False := by
  have g := growth _ _ num.2.2.1
  have delta (r a v z) (h : B r a) (p : B v z) (e : z=a+(H+1)) :
      v-r ≡ -k*(H+1) [ZMOD d] := by
    convert (lat _ _ p).sub (lat _ _ h) using 1
    rw [e]
    ring
  have lp := pos _ _ first
  have tp := pos _ _ last
  have one := delta _ _ _ _ px first (by omega)
  have two := delta _ _ _ _ last py rfl
  have ij : i=j := by
    by_contra! no
    obtain ⟨v,hv,low⟩ := inner (by omega)
    have lt := (old _ _ hv low (by omega) (by omega)).2.2
    have p := pos _ _ hv
    have q := delta _ _ _ _ first hv rfl
    have e := mod_eq_of_small (one.trans q.symm) (by omega) (by omega)
    have f := mod_eq_of_small (two.trans q.symm) (by omega) (by omega)
    omega
  subst j
  have swap := same_entry (by omega) dis first last (by omega) (by omega) (by omega) (by omega)
  have e := swap.1
  subst t
  have half := short_vector (by omega) small one two (H:=H)
  have back := per _ _ px
  have next : ∃ v, B v (i+d) ∧ v ≤ H+b := by
    have meet (v z) (m : B v z) (h : v ≤ H+b) (a : z ≤ i+d+H) (b' : i+d ≤ z+H) :
        i+d ≤ z := by
      by_contra! fail
      have := pos _ _ m
      have := same_entry (by omega) dis py m (by omega) (by omega) (by omega) (by omega)
      omega
    by_cases dn : 2*d ≤ N
    · obtain ⟨v,z,hv,bd,lz,rz⟩ := full dn (i+d)
      have := meet v z hv bd (by omega) rz
      exact ⟨v,by rwa [show i+d=z by omega],bd⟩
    · obtain ⟨v,z,hv,bd,lz,rz⟩ := witness (i+d)
      have middle := meet v z hv bd lz rz
      have fixed : z=i+d := by
        by_contra! fail
        have := pos _ _ hv
        have := same_entry (by omega) dis hv back (by omega) (by omega) (by omega) (by omega)
        omega
      exact ⟨v,by rwa [fixed] at hv,bd⟩
  obtain ⟨v,hv,bd⟩ := next
  have p := pos _ _ hv
  have eq : v=l := by
    refine mod_eq_interval (((lat _ _ hv).trans ?_).trans (lat _ _ first).symm)
      (by omega) (by omega) (by omega) (by omega)
    rw [show k*(u-(i+d+R))=k*(u-(i+R))+d*(-k) by ring]
    exact mod_shift (Int.ModEq.refl _) (dvd_mul_right _ _)
  have bad := old _ _ hv (by omega) (by omega) (by omega)
  omega

set_option maxHeartbeats 1000000 in
lemma late_exclusion {S B : ℤ → ℤ → Prop} {b d c N H u s R L k Z : ℤ}
    (num : 1 ≤ b ∧ b ≤ H ∧ b^2+1 ≤ d ∧ 2*(H+1) ≤ d ∧ 0 ≤ u ∧ 0 ≤ s ∧
      0 ≤ R ∧ 0 ≤ L ∧ R+L=H ∧ u+s=c ∧ c+H+1 < d ∧
      d ≤ N ∧ (N=d ∨ 2*d ≤ N) ∧ b ≤ k ∧ 2*k<d ∧ N+c+1 < Z)
    (inv : ∀ i j, S i j ↔ i ≡ k*(u-j) [ZMOD d])
    (left : S R c) (right : S L d)
    (slack : ∀ t, 0 ≤ t → t ≤ H → S t (c+1) → False)
    (sight : ∀ g t, ∃ i j, S i j ∧ t ≤ i ∧ i < t+b ∧ g ≤ j ∧ j ≤ g+H)
    (small : ∀ i j, j ≡ k*i [ZMOD d] → 0 ≤ i → i+|j| < 2*b →
      i ≡ j [ZMOD 2] → i ≡ d [ZMOD 2] → i = 0)
    (data : ∀ y j, B y j → 0 < y ∧ S y (j+R) ∧ S (y+s) j ∧ S (y+u) (j+H))
    (dis : ∀ x i, B x i → ∀ y j, B y j → i ≤ j → j ≤ i+H →
      (x=y ∧ i=j) ∨ y+N+s < x ∨ x+N+u < y)
    (old : ∀ y j, B y j → y ≤ H → -N ≤ j+R → j+R ≤ d+N+c →
      c < j ∧ j+H < d ∧ y < b)
    (seed : ∃ y j, B y j ∧ y ≤ H ∧ c < j ∧ j+H < d)
    (per : ∀ y j, B y j → B y (j+(N+d)))
    (fill : ∀ t g, 0 ≤ t → t < Z → S t g → (H < t ∨ c < g ∧ g < d) →
      ∃ y j, B y j ∧ y ≤ t ∧ j ≤ g ∧ g ≤ j+H) :
    False := by
  have pos (y j) (p : B y j) := (data _ _ p).1
  have witness (z) : ∃ y j, B y j ∧ y ≤ H+b ∧ j ≤ z+H ∧ z ≤ j+H := by
    obtain ⟨a,g,site,x1,x2,g1,g2⟩ := sight z (H+1)
    obtain ⟨y,j,h,e,l,t⟩ := fill _ _ (by omega) (by omega) site (.inl (by omega))
    exact ⟨y,j,h,by omega,by omega,by omega⟩
  have prior (z) (hz : c < z) (endz : z+H < d) :
      ∃ y j, B y j ∧ y ≤ H ∧ j ≤ z+H ∧ z ≤ j+H := by
    obtain ⟨a,g,site,x1,x2,g1,g2⟩ := sight z 0
    obtain ⟨y,j,h,e,l,t⟩ := fill _ _ x1 (by omega) site (.inr (by omega))
    exact ⟨y,j,h,by omega,by omega,by omega⟩
  have early (y z) (p : B y z) (h : y ≤ N) : y ≤ H+b := by
    obtain ⟨v,j,hv,a,g,t⟩ := witness z
    have := pos _ _ p
    have := pos _ _ hv
    have := same_entry (by omega) dis p hv (by omega) (by omega) t g
    omega
  have column (z) : ∃ i, 0 ≤ i ∧ i < d ∧ S i z :=
    ⟨k*(u-z)%d,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega),
      (inv _ _).mpr (by simp [Int.ModEq])⟩
  have gap (z) (l : c < z) (r : z < d) : ∃ y j, B y j ∧ y ≤ H+b ∧ j ≤ z ∧ z ≤ j+H := by
    obtain ⟨i,a,q,t⟩ := column z
    obtain ⟨y,j,p,v,g,h⟩ := fill _ _ a (by omega) t (.inr ⟨l,r⟩)
    exact ⟨y,j,p,early _ _ p (by omega),g,h⟩
  have full (dn : 2*d ≤ N) (z) : ∃ y j, B y j ∧ y ≤ H+b ∧ j ≤ z ∧ z ≤ j+H := by
    obtain ⟨i,a,q,t⟩ := column z
    have pick : ∃ x, H < x ∧ x ≤ H+d ∧ S x z := by
      by_cases p : H < i
      · exact ⟨i,p,by omega,t⟩
      exact ⟨i+d,by omega,by omega,(inv _ _).mpr (mod_shift ((inv _ _).mp t) (dvd_refl _))⟩
    obtain ⟨x,x1,x2,hx⟩ := pick
    obtain ⟨y,j,p,v,g,h⟩ := fill _ _ (by omega) (by omega) hx (.inl x1)
    exact ⟨y,j,p,early _ _ p (by omega),g,h⟩
  let I := fun y j => B y j ∧ y ≤ H ∧ c < j ∧ j+H < d
  have old' (y j) (p : I y j) : 1 ≤ y ∧ y < b ∧ c < j ∧ j+H < d := by
    obtain ⟨m,hy,_,_⟩ := p
    have := pos y j m
    have := old _ _ m hy (by omega) (by omega)
    omega
  obtain ⟨l,i,t,j,a,q,outer⟩ := outside_edges (by omega) old' seed
  have ord := outer _ _ a
  have lb := old' _ _ a
  have tb := old' _ _ q
  have bounds : l < b ∧ t < b ∧ c < i ∧ i ≤ j ∧ j+H < d := by omega
  have extra (y z) (p : B y z) (h : y ≤ H) (l : c < z) (v : z+H < d) :
      i ≤ z ∧ z ≤ j := outer _ _ ⟨p,h,l,v⟩
  have sub (y z) (p : B y z) (h : y ≤ H) (l : d-(d+N) ≤ z+R) (v : z+R ≤ d+N+c) :
      c < z ∧ z+H < d := (old _ _ p h (by omega) v).imp_right And.left
  have inner := new_neighbors (by omega) pos dis sub witness gap prior a.1 q.1 bounds extra
  have lhit (eq : i = c+1) : ∃ y z, B y z ∧ y ≤ d+s ∧ y ≤ d+H ∧ z ≤ c ∧ c ≤ z+H := by
    have e := (data _ _ a.1).2.2.1
    rw [eq] at e
    have := front_left (by omega) inv left e slack
    have site := (inv _ _).mpr (mod_shift ((inv _ _).mp left) (dvd_refl d))
    rw [add_comm R d] at site
    obtain ⟨y,z,p,r,m,n⟩ := fill _ _ (by omega) (by omega) site (.inl (by omega))
    exact ⟨y,z,p,by omega,by omega,m,n⟩
  have rhit (eq : j+H = d-1) : ∃ y z, B y z ∧ y ≤ d+u ∧ y ≤ d+H ∧ z ≤ d ∧ d ≤ z+H := by
    have e := (data _ _ q.1).2.2.2
    rw [eq] at e
    have := front_right (c:=c) (H:=H) (by omega) inv right e
    have site := (inv _ _).mpr (mod_shift ((inv _ _).mp right) (dvd_refl d))
    rw [add_comm L d] at site
    obtain ⟨y,z,p,r,m,n⟩ := fill _ _ (by omega) (by omega) site (.inl (by omega))
    exact ⟨y,z,p,by omega,by omega,m,n⟩
  obtain ⟨⟨x,hx,bx⟩,⟨y,hy,by'⟩,middle⟩ := inner lhit rhit
  exact forced_return (b:=b) (d:=d) (c:=c) (N:=N) (H:=H) (u:=u) (s:=s) (R:=R) (k:=k)
    (by
      obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,_⟩ := num
      exact ⟨a1,a2,a3,a4,a5,a6,a7,by omega,by omega,by omega,by omega,a12,a13⟩)
    pos dis old witness full per
    (fun y z h => (inv _ _).mp (data _ _ h).2.1)
    small a.1 q.1 bounds hx bx hy by' middle

lemma skip_gap {d N c δ g : ℤ} (num : 0 < d ∧ 0 ≤ c ∧ d ≤ N)
    (one : ∃ a, a ≡ δ [ZMOD N+d] ∧ a+c < g-d ∧ g-d < a+d)
    (two : ∃ a, a ≡ δ [ZMOD N+d] ∧ a+c < g ∧ g < a+d) : False := by
  obtain ⟨a,p,x,y⟩ := one
  obtain ⟨z,q,u,w⟩ := two
  have e := mod_eq_of_small (p.trans q.symm) (by omega) (by omega)
  omega

lemma lift_gap {d N c δ g : ℤ} (num : 0 ≤ c ∧ d ≤ N)
    (a : c < g ∧ g < d)
    (w : ∃ z, z ≡ δ [ZMOD N+d] ∧ z+c < g ∧ g < z+d) :
    ∃ z, z ≡ δ [ZMOD N+d] ∧ -d < z ∧ z < d ∧ z+c < g ∧ g < z+d := by
  obtain ⟨z,t,l,h⟩ := w
  exact ⟨z,t,by omega,by omega,l,h⟩

lemma intermediate_band {S B : ℤ → ℤ → Prop} {H W N d r c u s R Z δ k : ℤ}
    (sizes : 0 < r ∧ 0 ≤ u ∧ 0 ≤ s ∧ 0 ≤ R ∧ R ≤ H ∧ d ≤ N ∧
      W=N+c ∧ 0 ≤ c ∧ 2*(H+1) ≤ d ∧ H+1 < Z ∧ Z ≤ W+1)
    (lin : ∀ x j, S x j ↔ j ≡ u+k*x [ZMOD d])
    (data : ∀ y j, B y j → r ≤ y)
    (old : ∀ y j, B y j → y ≤ H → -N ≤ j+R → j+R ≤ d+N+c → c < j ∧ j+H < d)
    (away : ∀ y j, B y j → y ≤ H → -N ≤ j+H → j ≤ c → False)
    (fill : ∀ t g, H < t → t < Z → S t g → ∃ y j, B y j ∧ y ≤ t ∧ j ≤ g ∧ g ≤ j+H)
    (safe : ∀ y j, B y j → Z+H ≤ y+W → ∀ g, j ≤ g → g ≤ j+H →
      ∃ a, a ≡ δ [ZMOD N+d] ∧ a+c < g ∧ g < a+d) :
    d+c-H+r+1 ≤ Z ∧
    ∀ t g, H < t → t < Z → S t g → 0 ≤ g → g < d →
      ∃ y j, (B y j ∧ y ≤ H ∧ c < j ∧ j+H < d) ∧ j ≤ g ∧ g ≤ j+H := by
  have point (t g) (ht : H < t) (tz : t < Z) (tg : S t g) (gp : 0 ≤ g) (gd : g < d) :
      ∃ y j, (B y j ∧ y ≤ H ∧ c < j ∧ j+H < d) ∧ j ≤ g ∧ g ≤ j+H ∧ y+W < Z+H := by
    have left : S t (g-d) := by
      rw [lin,sub_eq_add_neg]
      exact mod_shift ((lin _ _).mp tg) (dvd_neg.mpr (dvd_refl d))
    obtain ⟨p,u',a,_,l,h⟩ := fill _ _ ht tz left
    obtain ⟨q,w,b,_,m,n⟩ := fill _ _ ht tz tg
    have high : H < p := by
      by_contra! no
      exact away _ _ a no (by omega) (by omega)
    have short : q+W < Z+H := by
      by_contra! no
      exact skip_gap (by omega) (safe _ _ a (by omega) _ l h) (safe _ _ b no _ m n)
    exact ⟨q,w,⟨b,by omega,old _ _ b (by omega) (by omega) (by omega)⟩,m,n,short⟩
  constructor
  · let g := (u+k*(H+1))%d
    obtain ⟨y,j,⟨h,_⟩,_,_,l⟩ := point (H+1) g (by omega) (by omega)
      ((lin _ _).mpr (by simp [g,Int.ModEq])) (Int.emod_nonneg _ (by omega))
      (Int.emod_lt_of_pos _ (by omega))
    have := data _ _ h
    omega
  · intro t g ht tz tg gp gd
    obtain ⟨y,j,h,l,v,_⟩ := point _ _ ht tz tg gp gd
    exact ⟨y,j,h,l,v⟩

lemma old_windows {S B : ℤ → ℤ → Prop} {H W N d c u s L R r b Z : ℤ}
    (num : 1 ≤ b ∧ 0 ≤ c ∧ b ≤ H ∧ H < d ∧ d ≤ N ∧ N ≤ W ∧ 0 ≤ u ∧ 0 ≤ s ∧
      0 ≤ L ∧ 0 ≤ R ∧ L+R=H ∧ 0 < r ∧ r ≤ H ∧ H < Z)
    (a : S R c) (e : S L d)
    (turn : ∀ x y z w, S x y → S z w →
      S (x-(w-y)) (y+(z-x)) ∧ S (x+(w-y)) (y-(z-x)))
    (dis : ∀ x i, B x i → ∀ y j, B y j → i ≤ j → j ≤ i+H →
      (x=y ∧ i=j) ∨ y+N+s < x ∨ x+N+u < y)
    (data : ∀ y j, B y j → r ≤ y ∧ S y (j+R))
    (noC : ∀ y j, B y j → y ≤ H → j ≤ c → c ≤ j+H → R < y-r)
    (noD : ∀ y j, B y j → y ≤ H → j ≤ d → d ≤ j+H → L < y-r)
    (sight : ∀ g t, ∃ i j, S i j ∧ t ≤ i ∧ i < t+b ∧ g ≤ j ∧ j ≤ g+H)
    (fill : ∀ t g, 0 ≤ t → t < Z → S t g → (H < t ∨ c < g ∧ g < d) →
      ∃ y j, B y j ∧ y ≤ t ∧ j ≤ g ∧ g ≤ j+H)
    (apart : ∀ y j, B y j → y ≤ H → -N ≤ j+R → j+R ≤ d+N+c → c < j+R ∧ j+R < d)
    (per : ∀ y j, B y j → B y (j+(N+d)))
    (seed : ∃ j, B r j ∧ c < j+R ∧ j+R < d) :
    c+H+1 < d ∧
    (∀ y j, B y j → y ≤ H → -N ≤ j+R → j+R ≤ d+N+c → c < j ∧ j+H < d ∧ y < b) ∧
    ∀ y j, B y j → y ≤ H → -N ≤ j+H → j ≤ c → False := by
  obtain ⟨width,inside⟩ := corner_clear (W:=W) (by omega) a e turn dis data noC noD
    (fun t g h _ p l q => fill _ _ h (by omega) p (.inr ⟨l,q⟩)) (by omega) seed
  have old (y j) (hy : B y j) (lo : y ≤ H) (l : -N ≤ j+R) (t : j+R ≤ d+N+c) :
      c < j ∧ j+H < d ∧ y < b := by
    obtain ⟨m,n⟩ := apart _ _ hy lo l t
    obtain ⟨x,z⟩ := inside _ _ hy lo m n
    obtain ⟨i,g,p,h₁,h₂,g₁,g₂⟩ := sight j 0
    obtain ⟨a,q,mq,w,u',v⟩ := fill _ _ h₁ (by omega) p (.inr (by omega))
    have := (data _ _ hy).1
    have := (data _ _ mq).1
    have := same_entry (by omega) dis hy mq (by omega) (by omega) (by omega) (by omega)
    omega
  refine ⟨width,old,?_⟩
  intro y j h q l t
  by_cases b' : -N ≤ j+R
  · have := old _ _ h q b' (by omega)
    omega
  · have := old _ _ (per _ _ h) q (by omega) (by omega)
    omega

/-! Under the packing and covering conditions of the first strip, the
first return is at height H+1. Its offset leaves empty margins. -/
set_option maxHeartbeats 1800000 in
theorem return_band {S B : ℤ → ℤ → Prop} {H W N d c u s L R r b Z δ k : ℤ}
    (num : 1 ≤ b ∧ b ≤ H ∧ H < d ∧ d ≤ N ∧ (N=d ∨ 2*d ≤ N) ∧ W=N+c ∧
      0 ≤ u ∧ 0 ≤ s ∧ u+s=c ∧ 0 ≤ L ∧ 0 ≤ R ∧ L+R=H ∧ 0 < r ∧ r < b ∧
      c+2*r+1 < d ∧ b^2+1 ≤ d ∧ b ≤ k ∧ 2*k < d ∧ H < Z)
    (lin : ∀ x j, S x j ↔ j ≡ u+k*x [ZMOD d])
    (inv : ∀ x j, S x j ↔ x ≡ k*(u-j) [ZMOD d])
    (left : S R c) (right : S L d) (endH : S H s)
    (slack : ∀ t g, 0 ≤ t → t ≤ H → S t g → c < g → g ≤ c+r → False)
    (slack' : ∀ t g, 0 ≤ t → t ≤ H → S t g → d-r ≤ g → g < d → False)
    (sight : ∀ g t, ∃ i j, S i j ∧ t ≤ i ∧ i < t+b ∧ g ≤ j ∧ j ≤ g+H)
    (small : ∀ i j, j ≡ k*i [ZMOD d] → 0 ≤ i → i+|j| < 2*b →
      i ≡ j [ZMOD 2] → i ≡ d [ZMOD 2] → i = 0)
    (dis : ∀ x i, B x i → ∀ y j, B y j → i ≤ j → j ≤ i+H →
      (x=y ∧ i=j) ∨ y+N+s < x ∨ x+N+u < y)
    (data : ∀ y j, B y j → r ≤ y ∧ S y (j+R) ∧ S (y+s) j ∧ S (y+u) (j+H))
    (noC : ∀ y j, B y j → y ≤ H → j ≤ c → c ≤ j+H → R < y-r)
    (noD : ∀ y j, B y j → y ≤ H → j ≤ d → d ≤ j+H → L < y-r)
    (fill : ∀ t g, 0 ≤ t → t < Z → S t g → (H < t ∨ c < g ∧ g < d) →
      ∃ y j, B y j ∧ y ≤ t ∧ j ≤ g ∧ g ≤ j+H)
    (apart : ∀ y j, B y j → y ≤ H → -N ≤ j+R → j+R ≤ d+N+c → c < j+R ∧ j+R < d)
    (per : ∀ y j, B y j → B y (j+(N+d)))
    (seed : ∃ j, B r j ∧ c < j+R ∧ j+R < d)
    (safe : ∀ y j, B y j → Z+H ≤ y+W → ∀ g, j ≤ g → g ≤ j+H →
      ∃ a, a ≡ δ [ZMOD N+d] ∧ a+c < g ∧ g < a+d) :
    Z=H+1 ∧ ∃ w, w ≡ δ [ZMOD N+d] ∧
      ∀ t g, 0 ≤ t → t ≤ H → S t g → c < g → g ≤ c+|w| → False := by
  obtain ⟨b1,bh,hd,dn,m,ww,up,sp,uc,lp,rp,le,pr,rb,cw,d2,kb,kd,hz⟩ := num
  obtain ⟨width,old,away⟩ := old_windows (W:=W) (by omega) left right
    (fun _ _ _ _ a q => turn_site lin inv a q) dis
    (fun _ _ a => ⟨(data _ _ a).1,(data _ _ a).2.1⟩) noC noD sight fill apart per seed
  let I := fun y j => B y j ∧ y ≤ H ∧ c < j ∧ j+H < d
  obtain ⟨a,ha,al,ar⟩ := seed
  have init (y j) (q : I y j) :
      r ≤ y ∧ y < b ∧ c < j ∧ j+H < d ∧ S y (j+R) ∧ S (y+s) j ∧ S (y+u) (j+H) := by
    obtain ⟨p,n,l,h⟩ := q
    have t := old _ _ p n (by omega) (by omega)
    exact ⟨(data _ _ p).1,t.2.2,l,h,(data _ _ p).2⟩
  have sa : I r a := ⟨ha,by omega,(old r a ha (by omega) (by omega) (by omega)).1,
    (old r a ha (by omega) (by omega) (by omega)).2.1⟩
  have within (t g) (p : 0 ≤ t) (q : t ≤ H) (eq : S t g) (l : c < g) (h : g < d) :
      ∃ y j, I y j ∧ y ≤ t ∧ j ≤ g ∧ g ≤ j+H := by
    obtain ⟨y,j,mj,yh,x,z⟩ := fill _ _ p (by omega) eq (.inr ⟨l,h⟩)
    have t := old _ _ mj (by omega) (by omega) (by omega)
    exact ⟨y,j,⟨mj,by omega,t.1,t.2.1⟩,yh,x,z⟩
  have low : S L 0 := by
    apply (lin _ _).mpr
    exact ((by simp [Int.ModEq] : 0 ≡ d [ZMOD d]).trans ((lin _ _).mp right))
  have half : 2*(H+1) ≤ d := by
    refine narrow_width (I:=I) (by omega) lin inv slack low left endH ?_ ?_ within ⟨a,sa⟩
    · intro y j q
      obtain ⟨l,h,t,v,e⟩ := init _ _ q
      exact ⟨l,by omega,t,v,e⟩
    · intro x i p y j q l h
      have := init _ _ p
      have := init _ _ q
      exact same_entry (by omega) dis p.1 q.1 (by omega) (by omega) l h
  have ret : Z=H+1 := by
    by_contra! no
    rcases le_or_gt Z (W+1) with short|long
    · obtain ⟨late,band⟩ := intermediate_band (s:=s) (r:=r) (R:=R) (by omega) lin (fun _ _ p => (data _ _ p).1)
        (fun _ _ p h t q => (old _ _ p h t q).imp_right And.left)
        away (fun _ _ p l eq => fill _ _ (by omega) l eq (.inl p)) safe
      refine middle_exclusion (I:=I) (b:=b) (by omega) lin inv low endH slack' ?_ ?_ ⟨_,_,sa⟩ band late
      · intro y j q
        obtain ⟨l,h,t,v,_,e⟩ := init _ _ q
        exact ⟨l,h,t,v,e⟩
      · intro t g h q e l y
        obtain ⟨n,z,p,_,v⟩ := within t g h q e l y
        exact ⟨n,z,p,v⟩
    · exact late_exclusion
        ⟨b1,bh,d2,half,up,sp,rp,lp,by omega,uc,width,dn,m,kb,kd,by omega⟩
        inv left right (fun _ h t q => slack _ _ h t q (by omega) (by omega)) sight small
        (fun y j p => ⟨pr.trans_le (data y j p).1,(data y j p).2⟩)
        dis old ⟨_,_,sa⟩ per fill
  have site (y j) (q : I y j) (g) (l : j ≤ g) (h : g ≤ j+H) :
      ∃ w, w ≡ δ [ZMOD N+d] ∧ -d < w ∧ w < d ∧ w+c < g ∧ g < w+d := by
    have := init _ _ q
    exact lift_gap (by omega) (by omega) (safe _ _ q.1 (by omega) _ l h)
  obtain ⟨w,modw,pw,qw,_⟩ := site _ _ sa a le_rfl (by omega)
  have inside (t g) (p : 0 ≤ t) (q : t ≤ H) (e : S t g) (l : c < g) (z : g < d) :
      w+c < g ∧ g < w+d := by
    obtain ⟨y,j,mj,_,a',b'⟩ := within _ _ p q e l z
    obtain ⟨v,vq,vp,vr,t'⟩ := site _ _ mj g a' b'
    rwa [mod_eq_of_small (modw.trans vq.symm) (by omega) (by omega)]
  refine ⟨ret,w,modw,?_⟩
  intro t g p q e h z
  rw [abs_eq_max_neg] at z
  have maxw : w+c < d ∧ c < w+d := by
    obtain ⟨x,e',l,t',b',c'⟩ := site _ _ sa a le_rfl (by omega)
    have := mod_eq_of_small (modw.trans e'.symm) (by omega) (by omega)
    have := init _ _ sa
    omega
  have v := inside _ _ p q e h (by omega)
  have other : S (H-t) (d+c-g) := by
    apply (lin _ _).mpr
    rw [show d+c-g=s-g+u+d by omega]
    apply mod_shift _ (dvd_refl _)
    convert (((lin _ _).mp endH).sub ((lin _ _).mp e)).add_right u using 1
    ring
  have o := inside _ _ (by omega) (by omega) other (by omega) (by omega)
  omega

end Stair

namespace Stair

/-! Periodic continuation up to the first return of the horizontal orientation. -/

lemma interval_or_gap {N d c : ℤ} (size : 0 < d ∧ d ≤ N ∧ 0 ≤ c)
    (g : ℤ) :
    ∃ t, t ≡ 0 [ZMOD N+d] ∧
      ((t-N ≤ g ∧ g ≤ t+c) ∨ (t+c < g ∧ g < t+d)) := by
  let h := (g+N)%(N+d)
  have lo : 0 ≤ h := Int.emod_nonneg _ (by omega)
  have hi : h < N+d := Int.emod_lt_of_pos _ (by omega)
  refine ⟨g+N-h,?_,by omega⟩
  rw [Int.modEq_iff_dvd,zero_sub,dvd_neg]
  unfold h
  rw [Int.emod_def,sub_sub_cancel]
  exact dvd_mul_right _ _

lemma seed_starts {S V A : ℤ → ℤ → Prop} {H W N d c u r R k Z δ : ℤ}
    (num : 0 < d ∧ d ≤ N ∧ 0 ≤ c ∧ 0 ≤ u ∧ u ≤ c ∧
      0 ≤ R ∧ R ≤ H ∧ H < d ∧ 0 < r ∧ r ≤ H ∧ 0 < Z)
    (dn : d ∣ N)
    (lin : ∀ i j, S i j ↔ j ≡ u+k*i [ZMOD d])
    (seed : ∃ j, S r j ∧ c < j ∧ j < d)
    (early : ∀ i j, S i j → 0 ≤ i → c < j → j < d → r ≤ i)
    (row : ∀ z, A 0 z ↔ z ≡ 0 [ZMOD N+d])
    (ret : A Z δ) (first : ∀ i j, A i j → 0 < i → Z ≤ i)
    (av : ∀ i j, A i j → j ≡ k*i [ZMOD d])
    (vv : ∀ i j, V i j → S i (j+R))
    (oh : ∀ i j, A i j → 0 < i → i ≤ H → ∀ x z, S i x → j-N ≤ x → x ≤ j+c →
      A 0 z → z-N ≤ x → x ≤ z+c → False)
    (ov : ∀ y j, V y j → 0 ≤ y → y ≤ H → ∀ z, A 0 z →
      z-N ≤ j+R → j+R ≤ z+c → False)
    (fill : ∀ i j, 0 ≤ i → S i j →
      (∃ y z, A y z ∧ 0 ≤ y ∧ y ≤ i ∧ i ≤ y+H ∧ z-N ≤ j ∧ j ≤ z+c) ∨
      ∃ y z, V y z ∧ 0 ≤ y ∧ y ≤ i ∧ i ≤ y+W ∧ z ≤ j ∧ j ≤ z+H) :
    H < Z ∧ (∀ y j, V y j → 0 ≤ y → r ≤ y) ∧
    ∃ j, V r j ∧ c < j+R ∧ j+R < d := by
  have lift (z : ℤ) (t : z ≡ 0 [ZMOD N+d]) : z ≡ 0 [ZMOD d] :=
    t.of_dvd (dvd_add dn (dvd_refl d))
  have up : H < Z := by
    by_contra! lb
    have gap (x) (hx : S Z x) (a : δ-N ≤ x) (b : x ≤ δ+c) :
        ∃ z, z ≡ 0 [ZMOD N+d] ∧ z+c < x ∧ x < z+d := by
      obtain ⟨z,hz,m|m⟩ := interval_or_gap (N:=N) (d:=d) (c:=c) (by omega) x
      · exact (oh _ _ ret (by omega) lb x z hx a b ((row z).mpr hz) m.1 m.2).elim
      · exact ⟨z,hz,m⟩
    have hit : S Z (u+δ) := (lin _ _).mpr ((av _ _ ret).add_left _)
    have hit' : S Z (u+δ-d) := by
      rw [lin,sub_eq_add_neg]
      exact mod_shift ((lin _ _).mp hit) (dvd_neg.mpr (dvd_refl d))
    exact skip_gap (by omega) (gap _ hit' (by omega) (by omega)) (gap _ hit (by omega) (by omega))
  have minV (i j) (p : V i j) (lo : 0 ≤ i) : r ≤ i := by
    by_contra! low
    obtain ⟨z,hz,m|m⟩ := interval_or_gap (N:=N) (d:=d) (c:=c) (by omega) (j+R)
    · exact ov _ _ p lo (by omega) _ ((row _).mpr hz) m.1 m.2
    have t : S i (j+R-z) := by
      apply (lin _ _).mpr
      simpa using ((lin _ _).mp (vv _ _ p)).sub (lift z hz)
    exact low.not_ge (early _ _ t lo (by omega) (by omega))
  refine ⟨up,minV,?_⟩
  obtain ⟨z,h,l,a⟩ := seed
  rcases fill _ _ (by omega) h with ⟨y,w,p,q,t,_,e,g⟩|⟨y,w,p,q,t,_,e,g⟩
  · have y0 : y=0 := by
      by_contra! ne
      have := first _ _ p (by omega)
      omega
    subst y
    have k' := (row _).mp p
    have eq := mod_eq_of_small k' (by omega) (by omega)
    omega
  · have yr : y=r := le_antisymm t (minV _ _ p q)
    subst y
    have e' := mod_eq_of_small (((lin _ _).mp h).trans ((lin _ _).mp (vv _ _ p)).symm)
      (by omega) (by omega)
    exact ⟨_,p,by omega,by omega⟩

lemma before_return {S V A : ℤ → ℤ → Prop} {H W N d c u R k Z : ℤ}
    (num : 0 < d ∧ d ≤ N ∧ 0 ≤ c ∧ 0 ≤ R ∧ R ≤ H ∧ H < d ∧ H < Z)
    (dn : d ∣ N)
    (lin : ∀ i j, S i j ↔ j ≡ u+k*i [ZMOD d])
    (row : ∀ z, A 0 z ↔ z ≡ 0 [ZMOD N+d])
    (first : ∀ i j, A i j → 0 < i → Z ≤ i)
    (vv : ∀ i j, V i j → S i (j+R))
    (ov : ∀ y j, V y j → 0 ≤ y → y ≤ H → ∀ z, A 0 z →
      z-N ≤ j+R → j+R ≤ z+c → False)
    (miss : ∀ i j, V i j → ∀ y z, V y z → y < i → i ≤ y+W →
      z ≤ j+R → j+R ≤ z+H → False)
    (fill : ∀ i j, 0 ≤ i → S i j →
      (∃ y z, A y z ∧ 0 ≤ y ∧ y ≤ i ∧ i ≤ y+H ∧ z-N ≤ j ∧ j ≤ z+c) ∨
      ∃ y z, V y z ∧ 0 ≤ y ∧ y ≤ i ∧ i ≤ y+W ∧ z ≤ j ∧ j ≤ z+H) :
    (∀ y j, V y j → 0 ≤ y → y < Z → ∀ z, z ≡ 0 [ZMOD N+d] → V y (j+z)) ∧
    ∀ i j, 0 ≤ i → i < Z → S i j → (H < i ∨ c < j ∧ j < d) →
      ∃ y z, (V y z ∧ 0 ≤ y ∧ y < Z) ∧ y ≤ i ∧ z ≤ j ∧ j ≤ z+H := by
  have lift (z : ℤ) (t : z ≡ 0 [ZMOD N+d]) : z ≡ 0 [ZMOD d] :=
    t.of_dvd (dvd_add dn (dvd_refl d))
  have empty (y z) (p : A y z) (q : 0 ≤ y) (r : y < Z) : y=0 := by
    by_contra! ne
    have := first _ _ p (by omega)
    omega
  constructor
  · intro i j p qi iz z hz
    generalize e : i.toNat = n
    induction n using Nat.strong_induction_on generalizing i j z with
    | h n ih =>
      have hit := vv _ _ p
      have tr : S i (j+z+R) := by
        apply (lin _ _).mpr
        rw [add_right_comm]
        simpa using ((lin _ _).mp hit).add (lift z hz)
      rcases fill _ _ qi tr with ⟨y,w,t,lo,le,m,g,r⟩|⟨y,w,t,lo,le,m,g,r⟩
      · have y0 := empty _ _ t lo (by omega)
        subst y
        have wp := (row _).mp t
        exact (ov _ _ p qi (by omega) (w-z)
          ((row _).mpr (by simpa using wp.sub hz)) (by omega) (by omega)).elim
      rcases le.eq_or_lt with eq|lt
      · subst y
        have wv := (lin _ _).mp (vv _ _ t)
        have b := mod_eq_of_small (((lin _ _).mp tr).trans wv.symm) (by omega) (by omega)
        rwa [show j+z=w by omega]
      · have pm := ih y.toNat (by omega) _ _ t lo (by omega) (-z)
          (by simpa using hz.neg) rfl
        exact (miss _ _ p _ _ pm lt m (by omega) (by omega)).elim
  · intro i j qi iz h col
    rcases fill _ _ qi h with ⟨y,w,t,lo,le,m,g,r⟩|⟨y,w,t,lo,le,m,g,r⟩
    · have y0 := empty _ _ t lo (by omega)
      subst y
      have eq := mod_eq_of_small ((row _).mp t) (by omega) (by omega)
      omega
    exact ⟨y,w,⟨t,lo,by omega⟩,le,g,r⟩

lemma avoided_column {S : ℤ → ℤ → Prop} {H W R Z δ N d c u k : ℤ}
    (num : 0 < d ∧ d ≤ N ∧ c < d ∧ 0 ≤ c ∧ 0 ≤ R ∧ R ≤ H ∧ H < d)
    (lin : ∀ i j, S i j ↔ j ≡ u+k*i [ZMOD d])
    (a : S R c) {L : ℤ} (b : S L (-N)) (sizes : 0 ≤ L ∧ L ≤ H)
    (v : δ ≡ k*Z [ZMOD d])
    (sight : ∀ i j, ∃ x y, S x y ∧ j ≤ x ∧ x ≤ j+H ∧ i ≤ y ∧ y ≤ i+H)
    {q y : ℤ} (lo : y < Z) (hi : Z+H ≤ y+W)
    (avoid : ∀ i j, S i j → Z ≤ i → i ≤ Z+H → δ-N ≤ j → j ≤ δ+c →
      y ≤ i → i ≤ y+W → q ≤ j → j ≤ q+H → False)
    {g} (l : q ≤ g) (r : g ≤ q+H) : g < δ-N ∨ δ+c < g := by
  have lift (x z) (p : S x z) : S (Z+x) (δ+z) := by
    apply (lin _ _).mpr
    convert v.add ((lin _ _).mp p) using 1
    ring
  by_contra! no
  by_cases left : q ≤ δ-N
  · exact avoid _ _ (lift _ _ b) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) left (by omega)
  by_cases right : δ+c ≤ q+H
  · exact avoid _ _ (lift _ _ a) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) right
  obtain ⟨i,j,p,ip,iq,jp,jq⟩ := sight q Z
  exact avoid _ _ p ip iq (by omega) (by omega) (by omega) (by omega) jp jq

set_option maxHeartbeats 900000 in
theorem tilted_rectangle {S A V : ℤ → ℤ → Prop} {H W N d c u s L R r b Z δ k : ℤ}
    (num : 1 ≤ b ∧ b ≤ H ∧ H < d ∧ d ≤ N ∧ (N=d ∨ 2*d ≤ N) ∧ W=N+c ∧
      0 ≤ u ∧ 0 ≤ s ∧ u+s=c ∧ 0 ≤ L ∧ 0 ≤ R ∧ L+R=H ∧ 0 < r ∧ r < b ∧
      c+2*r+1 < d ∧ b^2+1 ≤ d ∧ b ≤ k ∧ 2*k < d ∧ 0 < Z)
    (lin : ∀ x j, S x j ↔ j ≡ u+k*x [ZMOD d])
    (inv : ∀ x j, S x j ↔ x ≡ k*(u-j) [ZMOD d])
    (left : S R c) (right : S L d) (endH : S H s)
    (slack : ∀ t g, 0 ≤ t → t ≤ H → S t g → c < g → g ≤ c+r → False)
    (slack' : ∀ t g, 0 ≤ t → t ≤ H → S t g → d-r ≤ g → g < d → False)
    (sight : ∀ g t, ∃ i j, S i j ∧ t ≤ i ∧ i < t+b ∧ g ≤ j ∧ j ≤ g+H)
    (small : ∀ i j, j ≡ k*i [ZMOD d] → 0 ≤ i → i+|j| < 2*b →
      i ≡ j [ZMOD 2] → i ≡ d [ZMOD 2] → i = 0)
    (dn : d ∣ N)
    (early : ∀ i j, S i j → 0 ≤ i → c < j → j < d → r ≤ i)
    (seed : ∃ j, S r j ∧ c < j ∧ j < d)
    (row : ∀ z, A 0 z ↔ z ≡ 0 [ZMOD N+d])
    (ret : A Z δ) (first : ∀ i j, A i j → 0 < i → Z ≤ i)
    (av : ∀ i j, A i j → j ≡ k*i [ZMOD d])
    (vv : ∀ i j, V i j → S i (j+R) ∧ S (i+s) j ∧ S (i+u) (j+H))
    (oh : ∀ i j, A i j → 0 < i → i ≤ H → ∀ x z, S i x → j-N ≤ x → x ≤ j+c →
      A 0 z → z-N ≤ x → x ≤ z+c → False)
    (avoid : ∀ a z, A a z → ∀ y q, V y q →
      ∀ i j, S i j → a ≤ i → i ≤ a+H → z-N ≤ j → j ≤ z+c →
      y-r ≤ i → i ≤ y+W+r → q ≤ j → j ≤ q+H → False)
    (dis : ∀ x i, V x i → ∀ y j, V y j → i ≤ j → j ≤ i+H →
      (x=y ∧ i=j) ∨ y+N+s < x ∨ x+N+u < y)
    (miss : ∀ i j, V i j → ∀ y z, V y z → y < i → i ≤ y+W →
      z ≤ j+R → j+R ≤ z+H → False)
    (fill : ∀ i j, 0 ≤ i → S i j →
      (∃ y z, A y z ∧ 0 ≤ y ∧ y ≤ i ∧ i ≤ y+H ∧ z-N ≤ j ∧ j ≤ z+c) ∨
      ∃ y z, V y z ∧ 0 ≤ y ∧ y ≤ i ∧ i ≤ y+W ∧ z ≤ j ∧ j ≤ z+H) :
    Z=H+1 ∧ ∃ w, w ≡ δ [ZMOD N+d] ∧
      ∀ t g, 0 ≤ t → t ≤ H → S t g → c < g → g ≤ c+|w| → False := by
  obtain ⟨b1,bh,hd,dle,m,ww,up,sp,uc,lp,rp,le,pr,rb,cw,d2,kb,kd,zp⟩ := num
  have ov (y j) (e : V y j) (a : 0 ≤ y) (v : y ≤ H) (z) (p : A 0 z)
      (l : z-N ≤ j+R) (h : j+R ≤ z+c) : False :=
    avoid _ _ p _ _ e _ _ (vv y j e).1 a (by omega) l h (by omega) (by omega)
      (by omega) (by omega)
  obtain ⟨hz,low,j,pj,x,y⟩ := seed_starts (by omega) dn lin seed early row ret first av
    (fun _ _ h => (vv _ _ h).1) oh ov fill
  obtain ⟨per,cov⟩ := before_return (by omega) dn lin row first (fun _ _ h => (vv _ _ h).1)
    ov miss fill
  have rr := (row 0).mpr (Int.ModEq.refl _)
  have rr' := (row (N+d)).mpr (by simp [Int.ModEq])
  let B := fun i j => V i j ∧ 0 ≤ i ∧ i < Z
  refine return_band (B:=B) (W:=W)
    ⟨b1,bh,hd,dle,m,ww,up,sp,uc,lp,rp,le,pr,rb,cw,d2,kb,kd,hz⟩
    lin inv left right endH slack slack' sight small
    (fun _ _ a _ _ t => dis _ _ a.1 _ _ t.1)
    (fun _ _ t => ⟨low _ _ t.1 t.2.1,vv _ _ t.1⟩)
    ?_ ?_ cov ?_
    (fun _ _ a => ⟨per _ _ a.1 a.2.1 a.2.2 _ (by simp [Int.ModEq]),a.2⟩)
    ⟨_,⟨pj,by omega,by omega⟩,x,y⟩ ?_
  · rintro v i ⟨p,q,_⟩ _ l h
    by_contra! fail
    exact avoid _ _ rr _ _ p _ _ left rp (by omega) (by omega) (by omega) fail (by omega) l h
  · rintro v i ⟨p,q,_⟩ _ l h
    by_contra! fail
    exact avoid _ _ rr' _ _ p _ _ right lp (by omega) (by omega) (by omega) fail (by omega) l h
  · rintro v i ⟨p,q,_⟩ high l h
    constructor
    · exact lt_of_not_ge fun fail => ov v i p q high _ rr (by omega) (by omega)
    · exact lt_of_not_ge fun fail => ov v i p q high _ rr' (by omega) (by omega)
  · rintro v i ⟨p,q,l⟩ top g r₁ r₂
    obtain ⟨t,ht,a|a⟩ := interval_or_gap (N:=N) (d:=d) (c:=c) (by omega) (g-δ)
    · have pv := per v i p q l (-t) (by simpa using ht.neg)
      have close : g-t < δ-N ∨ δ+c < g-t := by
        refine avoided_column (L:=L) (W:=W) (by omega) lin left ?_ (by omega) (av _ _ ret) ?_ l top ?_
          (q:=i+-t) (by omega) (by omega)
        · apply (lin _ _).mpr
          refine Int.ModEq.trans ?_ ((lin _ _).mp right)
          rw [Int.modEq_iff_dvd]
          rw [sub_neg_eq_add]
          exact dvd_add (dvd_refl d) dn
        · intro i j
          obtain ⟨a,w,h,n,t',v',m'⟩ := sight i j
          exact ⟨a,w,h,n,by omega,v',m'⟩
        · exact fun i j s p q r t h l => avoid _ _ ret _ _ pv i j s p q r t (by omega) (by omega)
      omega
    · exact ⟨δ+t,by simpa using (Int.ModEq.refl δ).add ht,by omega,by omega⟩

end Stair

/-! Tiling by a lattice band. Use the first and next attained values to
avoid any surjectivity assumption on the transverse functional. -/

lemma same_index {a b i j n : ℤ} (pos : 0 < n)
    (l : b ≤ a-i*n) (h : a-i*n < b+n) (p : b ≤ a-j*n) (q : a-j*n < b+n) : i=j := by
  have inj (x y : ℤ) (t : b ≤ a-x*n) (s : a-y*n < b+n) : x ≤ y := by
    by_contra! lt
    have e := mul_le_mul_of_nonneg_right (show y+1 ≤ x by omega) pos.le
    rw [add_mul,one_mul] at e
    omega
  exact le_antisymm (inj i j l q) (inj j i p h)

lemma count_index (x a n : ℤ) (pos : 0 < n) :
    ∃ i : ℤ, a ≤ x-i*n ∧ x-i*n < a+n := by
  have u := Int.emod_nonneg (x-a) pos.ne'
  have v := Int.emod_lt_of_pos (x-a) pos
  rw [Int.emod_def,mul_comm n] at u v
  exact ⟨(x-a)/n,by omega,by omega⟩

lemma band_growth {P A : Finset (ℤ × ℤ)} (poly : IsPolyomino P)
    (copy : IsCopy P A) (z : 0 ∈ A) {F T : (ℤ × ℤ) →+ ℤ}
    {h l r : ℤ} (hp : 0 < h) {v w} (fv : F v = h) (tv : T v = 0) (tw : 0 < T w)
    (rect : ∀ x, x ∈ A ↔ 0 ≤ F x ∧ F x < h ∧ l ≤ T x ∧ T x ≤ r) :
    ∃ Q, IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧ TilesBy Q Set.univ := by
  have nv : v ≠ 0 := fun e => hp.ne (by rw [← fv,e,map_zero])
  obtain ⟨_,_,l0,zr⟩ := (rect _).mp z
  obtain ⟨_,⟨lx,x,rfl⟩,minx⟩ := Int.exists_least_of_bdd
    (P:=fun a => l ≤ a ∧ ∃ x, T x=a)
    ⟨l,fun _ t => t.1⟩ ⟨_,l0,0,rfl⟩
  have lr := (minx _ ⟨l0,0,rfl⟩).trans zr
  have far : ∃ y, r < T y := by
    obtain ⟨i,li,_⟩ := count_index 0 (r+1) _ tw
    refine ⟨(-i) • w,?_⟩
    rw [map_zsmul,zsmul_eq_mul,Int.cast_id,neg_mul]
    omega
  obtain ⟨b,hb⟩ := far
  obtain ⟨_,⟨ry,y,rfl⟩,miny⟩ := Int.exists_least_of_bdd
    (P:=fun a => r < a ∧ ∃ y, T y=a)
    ⟨r,fun _ t => t.1.le⟩ ⟨_,hb,b,rfl⟩
  let t := y-x
  have ht : T x + T t = T y := by unfold t;rw [map_sub,add_sub_cancel]
  have tp : 0 < T t := by omega
  have interval (p) : p ∈ A ↔ 0 ≤ F p ∧ F p < h ∧ T x ≤ T p ∧ T p < T x+T t := by
    rw [rect,ht]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    exact ⟨fun a => ⟨minx _ ⟨a.1,p,rfl⟩,a.2.trans_lt ry⟩,fun a => ⟨lx.trans a.1,
      le_of_not_gt fun bad => a.2.not_ge (miny _ ⟨bad,p,rfl⟩)⟩⟩
  let move := fun i j : ℤ => i • t+j • v
  let tile := fun i j : ℤ => A.image (· + move i j)
  have mt (p i j) : T (p-move i j)=T p-i*T t := by
    unfold move
    rw [map_sub,map_add,map_zsmul,map_zsmul,tv,smul_zero,add_zero,zsmul_eq_mul,Int.cast_id]
  have mf (p i j) : F (p-move i j)=F p-i*F t-j*h := by
    unfold move
    rw [map_sub,map_add,map_zsmul,map_zsmul,fv,zsmul_eq_mul,zsmul_eq_mul,
      Int.cast_id,Int.cast_id,sub_add_eq_sub_sub]
  have member (p i j) : p ∈ tile i j ↔
      0 ≤ F p-i*F t-j*h ∧ F p-i*F t-j*h < h ∧
      T x ≤ T p-i*T t ∧ T p-i*T t < T x+T t := by
    rw [← mt p i j,← mf p i j,← interval]
    constructor
    · intro e
      obtain ⟨q,hq,rfl⟩ := mem_image.mp e
      simpa
    exact fun h => mem_image.mpr ⟨_,h,sub_add_cancel p (move i j)⟩
  let R := {Q | ∃ i j, Q = tile i j}
  refine PolyPatch.periodic_growth poly (T:=R) nv ?_ ?_ ?_ P.card
  · rintro _ ⟨i,j,rfl⟩
    exact PolyPatch.copy_shift copy _
  · intro p
    obtain ⟨i,a,b'⟩ := count_index (T p) (T x) _ tp
    obtain ⟨j,c,d⟩ := count_index (F p-i*F t) 0 _ hp
    rw [zero_add] at d
    refine ⟨_,⟨⟨i,j,rfl⟩,(member p i j).mpr ⟨c,d,a,b'⟩⟩,?_⟩
    rintro _ ⟨⟨u,w,rfl⟩,m⟩
    obtain ⟨r,s,f,g⟩ := (member _ _ _).mp m
    have u' := same_index tp f g a b'
    subst u
    have w' := same_index hp r (by simpa using s) c (by simpa using d)
    rw [w']
  · rintro _ ⟨i,j,rfl⟩
    refine ⟨i,j+1,?_⟩
    unfold tile move
    rw [image_image,add_smul,one_smul]
    simp [Function.comp_def,add_assoc]

lemma margin_criterion {H N c w x y : ℤ} (l : 0 ≤ x) (h : x ≤ H)
    (avoid : c < y → y ≤ c+|w| → False) (back : -N-|w| ≤ y → y < -N → False) :
    -N ≤ y ∧ y ≤ c ↔
    (H+1)*(-N) + min 0 (-w*H) ≤ (H+1)*y-w*x ∧
    (H+1)*y-w*x ≤ (H+1)*c + max 0 (-w*H) := by
  have hp : 0 < H+1 := by omega
  have product : min 0 (-w*H) ≤ -(w*x) ∧ -(w*x) ≤ max 0 (-w*H) := by
    rw [neg_mul]
    rcases le_total 0 w with p|n
    · have := mul_le_mul_of_nonneg_left h p
      have := mul_nonneg p l
      omega
    · have := mul_le_mul_of_nonpos_left h n
      have := mul_nonpos_of_nonpos_of_nonneg n l
      omega
  constructor
  · rintro ⟨a,b⟩
    have := mul_le_mul_of_nonneg_left a hp.le
    have := mul_le_mul_of_nonneg_left b hp.le
    omega
  have span : max 0 (-w*H)-min 0 (-w*H) ≤ (H+1)*|w| := by
    rw [neg_mul,add_mul,one_mul]
    rcases le_total 0 w with p|n
    · rw [abs_of_nonneg p,mul_comm H]
      have := mul_nonneg p (show 0 ≤ H by omega)
      omega
    · rw [abs_of_nonpos n,mul_neg,mul_comm H]
      have := mul_nonpos_of_nonpos_of_nonneg n (show 0 ≤ H by omega)
      omega
  rintro ⟨a,b⟩
  constructor
  · by_contra! fail
    have far : y < -N-|w| := lt_of_not_ge (fun e => back e fail)
    have q := mul_lt_mul_of_pos_left far hp
    rw [mul_sub] at q
    omega
  · by_contra! fail
    have far : c+|w| < y := lt_of_not_ge (avoid fail)
    have q := mul_lt_mul_of_pos_left far hp
    rw [mul_add] at q
    omega

lemma empty_margins {P A : Finset (ℤ × ℤ)} (poly : IsPolyomino P)
    (copy : IsCopy P A) (z : 0 ∈ A)
    {F G : (ℤ × ℤ) →+ ℤ} {d H N c t u s k w : ℤ} {v e : ℤ × ℤ}
    (num : 0 ≤ H ∧ 0 < d ∧ u+s=c)
    (fv : F v = 0) (gv : G v = d) (fe : F e = H+1) (ge : G e = w)
    (dn : d ∣ N)
    (sites : ∀ x, G x+t ≡ u+k*F x [ZMOD d]) (top : s ≡ u+k*H [ZMOD d])
    (rect : ∀ x, x ∈ A ↔ 0 ≤ F x ∧ F x ≤ H ∧ -N ≤ G x+t ∧ G x+t ≤ c)
    (avoid : ∀ i j, 0 ≤ i → i ≤ H → j ≡ u+k*i [ZMOD d] → c < j → j ≤ c+|w| → False) :
    ∃ Q, IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧ TilesBy Q Set.univ := by
  let T := (H+1) • G - w • F
  have val (x) : T x = (H+1)*G x-w*F x := by
    simp only [T,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id]
  have te : T e = 0 := by rw [val,ge,fe,mul_comm,sub_self]
  have tv : 0 < T v := by
    rw [val,gv,fv,mul_zero,sub_zero]
    exact mul_pos (by omega) (by omega)
  refine band_growth (l:=(H+1)*(-N)+min 0 (-w*H)-(H+1)*t)
    (r:=(H+1)*c+max 0 (-w*H)-(H+1)*t) poly copy z (by omega) fe te tv ?_
  intro x
  rw [rect,show F x < H+1 ↔ F x ≤ H by omega]
  refine and_congr_right fun p => and_congr_right fun q => ?_
  have back (l : -N-|w| ≤ G x+t) (r : G x+t < -N) : False := by
    have hit : c-N-(G x+t) ≡ u+k*(H-F x) [ZMOD d] := by
      rw [show c-N-(G x+t)=(s-(G x+t)+u)+ -N by omega]
      apply Stair.mod_shift _ (dvd_neg.mpr dn)
      convert (top.sub (sites x)).add_right u using 1
      ring
    exact avoid _ _ (by omega) (by omega) hit (by omega) (by omega)
  rw [margin_criterion p q (avoid _ _ p q (sites x)) back,val,mul_add]
  omega

/-! Return from rectangle placements to actual tile marks. -/

lemma contact_same {f : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (c : ∀ x, ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    {x y p} (m : p-x ∈ f x) (n : p-y ∈ f y) (t) :
    t-x ∈ f x ↔ t-y ∈ f y := by
  have a := PolyPatch.tile_eq c ((PolyPatch.cell_spec _ _ _).mpr m)
  have b := PolyPatch.tile_eq c ((PolyPatch.cell_spec _ _ _).mpr n)
  rw [← PolyPatch.cell_spec,← PolyPatch.cell_spec,a,b]

lemma common_anchor {f : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (c : ∀ x, ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    {x y p} (m : p-x ∈ f x) (n : p-y ∈ f y) (eq : f x = f y) : x=y := by
  have cmp (a b) (ha : p-a ∈ f a) (hb : p-b ∈ f b) (e : f a = f b) :
      (a-b).1 ≤ 0 ∧ (a-b).2 ≤ 0 := by
    apply PolyPatch.translate_le (A:=f a) ⟨_,ha⟩
    intro z hz
    rw [e,show z+(a-b)=z+a-b by abel,← contact_same c ha hb]
    simpa
  have u := cmp x y m n eq
  have v := cmp y x n m eq.symm
  simp only [Prod.fst_sub,Prod.snd_sub] at u v
  ext <;> omega

lemma horizontal_row {f : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (c : ∀ x, ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    {F G : (ℤ × ℤ) →+ ℤ} {w} {D : ℤ}
    (fw : F w = 0) (gw : G w = D)
    (row : ∀ n : ℤ, f (n • w) = f 0)
    (line : ∀ x, F x = 0 → ∃ n : ℤ, x-n • w ∈ f 0)
    (z : 0 ∈ f 0)
    (t : ℤ) :
    (∃ x, f x = f 0 ∧ F x = 0 ∧ G x = t) ↔ t ≡ 0 [ZMOD D] := by
  constructor
  · rintro ⟨x,e,h,rfl⟩
    obtain ⟨n,hn⟩ := line _ h
    have eq : x=n • w := common_anchor c (p:=x) (by simpa [e] using z)
      (by rwa [row]) (by rw [e,row])
    rw [eq,map_zsmul,zsmul_eq_mul,Int.cast_id,gw]
    simp [Int.ModEq]
  · intro h
    obtain ⟨n,hn⟩ := Int.modEq_iff_dvd.mp h.symm
    rw [sub_zero] at hn
    exact ⟨n • w,row n,by rw [map_zsmul,fw,smul_zero],
      by rw [map_zsmul,zsmul_eq_mul,Int.cast_id,gw,hn,mul_comm]⟩

lemma later_anchor {f : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (recurs : ∀ S : Finset (ℤ × ℤ), ∃ D : Finset (ℤ × ℤ),
      ∀ t, ∃ v ∈ D, ∀ x ∈ S, f (x+v+t) = f x)
    {F : (ℤ × ℤ) →+ ℤ} (nz : ∃ x, F x ≠ 0) :
    ∃ x, f x = f 0 ∧ 0 < F x ∧ ∀ y, f y = f 0 → 0 < F y → F x ≤ F y := by
  obtain ⟨D,h⟩ := recurs {0}
  obtain ⟨N,_,bound⟩ := PolyPatch.bound D (-F)
  obtain ⟨p,hp⟩ := nz
  obtain ⟨n,l⟩ := low_point (X:=-F) (neg_ne_zero.mpr hp) (-N-1)
  obtain ⟨v,hv,e⟩ := h (n • p)
  have pos : 0 < F (v+n • p) := by
    have s := bound v hv
    change -F v ≤ N at s
    rw [AddMonoidHom.neg_apply] at l
    rw [map_add]
    omega
  obtain ⟨_,⟨m,x,s,rfl⟩,best⟩ := Int.exists_least_of_bdd
    (P:=fun t => 0 < t ∧ ∃ x, f x = f 0 ∧ F x=t)
    ⟨0,fun _ h => h.1.le⟩ ⟨_,pos,v+n • p,by simpa using e 0 (by simp),rfl⟩
  exact ⟨x,s,m,fun y b h => best _ ⟨h,y,b,rfl⟩⟩

lemma vertical_limits {S : ℤ → ℤ → Prop} {d N k R L H c u s : ℤ}
    (sum : u+s=c ∧ L+R=H)
    (dn : d ∣ N)
    (lin : ∀ i j, S i j ↔ j ≡ u+k*i [ZMOD d])
    (inv : ∀ i j, S i j ↔ i ≡ k*(u-j) [ZMOD d])
    (left : S R c) (right : S L d)
    (y j : ℤ) (hit : S y (j+R)) :
    S (y+s) j ∧ S (y+u) (j+H) ∧ S (y+N+s) j ∧ S (y+N+u) (j+H) ∧
      S (y+(N+c)) (j+L) := by
  have st : -R ≡ k*s [ZMOD d] := by
    convert ((inv _ _).mp left).neg using 1
    rw [show c=u+s by omega]
    ring
  have sw : L ≡ k*u [ZMOD d] := by
    have b := (inv _ _).mp right
    rw [mul_sub] at b
    refine b.trans ?_
    rw [Int.modEq_iff_dvd,sub_sub_cancel]
    exact dvd_mul_left _ _
  have q := (lin _ _).mp hit
  have first : S (y+s) j := by
    apply (lin _ _).mpr
    convert q.add st using 1 <;> ring
  have last : S (y+u) (j+H) := by
    apply (lin _ _).mpr
    convert q.add sw using 1
    · omega
    · ring
  have step (i j) (h : S i j) : S (i+N) j :=
    (inv _ _).mpr (Stair.mod_shift ((inv _ _).mp h) dn)
  refine ⟨first,last,by rw [add_right_comm];exact step _ _ first,
    by rw [add_right_comm];exact step _ _ last,?_⟩
  rw [show y+(N+c)=(y+s+u)+N by omega]
  apply step
  apply (lin _ _).mpr
  convert ((lin _ _).mp first).add sw using 1
  ring

lemma two_vertical {S V : ℤ → ℤ → Prop} {H N c u s R : ℤ}
    (num : 0 ≤ u ∧ 0 ≤ s ∧ u+s=c ∧ 0 ≤ N ∧ 0 ≤ R ∧ R ≤ H)
    (limits : ∀ y j, V y j →
      S y (j+R) ∧ S (y+s) j ∧ S (y+u) (j+H) ∧ S (y+N+s) j ∧ S (y+N+u) (j+H))
    (match' : ∀ x i, V x i → ∀ y j, V y j → ∀ a b, S a b →
      x ≤ a → a ≤ x+(N+c) → i ≤ b → b ≤ i+H →
      y ≤ a → a ≤ y+(N+c) → j ≤ b → b ≤ j+H → x=y ∧ i=j) :
    (∀ x i, V x i → ∀ y j, V y j → i ≤ j → j ≤ i+H →
      (x=y ∧ i=j) ∨ y+N+s < x ∨ x+N+u < y) ∧
    ∀ x i, V x i → ∀ y j, V y j → y < x → x ≤ y+(N+c) →
      j ≤ i+R → i+R ≤ j+H → False := by
  constructor
  · intro x i p y j q l h
    by_cases eq : y+N+s < x ∨ x+N+u < y
    · exact .inr eq
    left
    rcases le_total x y with a|a
    · exact match' _ _ p _ _ q _ _ (limits _ _ p).2.2.2.2
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h (by omega)
    · exact match' _ _ p _ _ q _ _ (limits _ _ q).2.2.2.1
        (by omega) (by omega) l h (by omega) (by omega) (by omega) (by omega)
  · intro x i p y j q l h v w
    exact l.ne (match' _ _ p _ _ q _ _ (limits _ _ p).1
      le_rfl (by omega) (by omega) (by omega) l.le h v w).1.symm

lemma within_one_mark {f : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (coh : ∀ x, ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    {F G : (ℤ × ℤ) →+ ℤ} {t H W N c R L r : ℤ}
    (size : 0 ≤ H ∧ H < W ∧ L+R=H ∧ 0 ≤ L ∧ 0 ≤ R ∧ 0 < r)
    {C : Finset (ℤ × ℤ)}
    (horizontal : ∀ x, x ∈ f 0 ↔ 0 ≤ F x ∧ F x ≤ H ∧ -N ≤ G x+t ∧ G x+t ≤ c)
    (vertical : ∀ x, x ∈ C ↔ 0 ≤ F x ∧ F x ≤ W ∧ -R ≤ G x ∧ G x ≤ L)
    (ext : ∀ x, x ∈ C ↔ -r ≤ F x ∧ F x ≤ W+r ∧ -R ≤ G x ∧ G x ≤ L)
    {x y} (hx : f x = f 0) (hy : f y = C) {a b : ℤ × ℤ}
    (ma : a-x ∈ f x) (mb : a-y ∈ f y) (endY : F b=F y+W) (gb : G b+t=G y+t-R+L) :
    False := by
  have at_y := (contact_same coh ma mb y).mpr
    (by rw [hy,vertical];simp only [sub_self,map_zero];omega)
  have at_b := (contact_same coh ma mb b).mpr
    (by rw [hy,ext,map_sub,map_sub];omega)
  rw [hx,horizontal,map_sub] at at_y at_b
  omega

set_option maxHeartbeats 980000 in
lemma mark_band {f : (ℤ × ℤ) → Finset (ℤ × ℤ)} {C : Finset (ℤ × ℤ)}
    {S : ℤ → ℤ → Prop} {H W N d c u s L R r b k t : ℤ}
    {F G : (ℤ × ℤ) →+ ℤ}
    (coh : ∀ x, ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (zall : ∀ x, 0 ∈ f x)
    (upper : ∀ x, 0 ≤ F x → ∀ p ∈ f x, 0 ≤ F (x+p))
    (sites : ∀ x, S (F x) (G x+t))
    (chart : ∀ i j, S i j → ∃ x, F x=i ∧ G x+t=j)
    (horizontal : ∀ x, x ∈ f 0 ↔ 0 ≤ F x ∧ F x ≤ H ∧ -N ≤ G x+t ∧ G x+t ≤ c)
    (vertical : ∀ x, x ∈ C ↔ 0 ≤ F x ∧ F x ≤ W ∧ -R ≤ G x ∧ G x ≤ L)
    (ext : ∀ x, x ∈ C ↔ -r ≤ F x ∧ F x ≤ W+r ∧ -R ≤ G x ∧ G x ≤ L)
    (parts : ∀ x, ∃ p ∈ f x, f (x+p) = f 0 ∨ f (x+p) = C)
    {v : ℤ × ℤ} (fv : F v = 0) (gv : G v = N+d)
    (row : ∀ n : ℤ, f (n • v) = f 0)
    (line : ∀ x, F x = 0 → ∃ n : ℤ, x-n • v ∈ f 0)
    {q : ℤ × ℤ} (fq : f q = f 0) (pq : 0 < F q)
    (best : ∀ y, f y = f 0 → 0 < F y → F q ≤ F y)
    (num : 1 ≤ b ∧ b ≤ H ∧ H < d ∧ d ≤ N ∧ (N=d ∨ 2*d ≤ N) ∧ W=N+c ∧
      0 ≤ u ∧ 0 ≤ s ∧ u+s=c ∧ 0 ≤ L ∧ 0 ≤ R ∧ L+R=H ∧ 0 < r ∧ r < b ∧
      c+2*r+1 < d ∧ b^2+1 ≤ d ∧ b ≤ k ∧ 2*k < d)
    (lin : ∀ x j, S x j ↔ j ≡ u+k*x [ZMOD d])
    (inv : ∀ x j, S x j ↔ x ≡ k*(u-j) [ZMOD d])
    (left : S R c) (right : S L d) (endH : S H s)
    (slack : ∀ t g, 0 ≤ t → t ≤ H → S t g → c < g → g ≤ c+r → False)
    (slack' : ∀ t g, 0 ≤ t → t ≤ H → S t g → d-r ≤ g → g < d → False)
    (sight : ∀ g t, ∃ i j, S i j ∧ t ≤ i ∧ i < t+b ∧ g ≤ j ∧ j ≤ g+H)
    (small : ∀ i j, j ≡ k*i [ZMOD d] → 0 ≤ i → i+|j| < 2*b →
      i ≡ j [ZMOD 2] → i ≡ d [ZMOD 2] → i = 0)
    (dn : d ∣ N)
    (early : ∀ i j, S i j → 0 ≤ i → c < j → j < d → r ≤ i)
    (seed : ∃ j, S r j ∧ c < j ∧ j < d)
    : F q=H+1 ∧ ∃ w, w ≡ G q [ZMOD N+d] ∧
      ∀ t g, 0 ≤ t → t ≤ H → S t g → c < g → g ≤ c+|w| → False := by
  obtain ⟨b1,bh,hd,dle,m,ww,up,sp,uc,lp,rp,le,pr,rb,cw,d2,kb,kd⟩ := num
  let A := fun i j => ∃ x, f x = f 0 ∧ F x = i ∧ G x = j
  let V := fun i j => ∃ x, f x = C ∧ F x = i ∧ G x+t = j+R
  have av (i j) (a : A i j) : j ≡ k*i [ZMOD d] := by
    obtain ⟨x,_,rfl,rfl⟩ := a
    have s0 := (lin _ _).mp (sites 0)
    simp only [map_zero,zero_add,mul_zero,add_zero] at s0
    simpa using ((lin _ _).mp (sites x)).sub s0
  have vv (y j) (p : V y j) : S y (j+R) := by
    obtain ⟨x,_,fx,gx⟩ := p
    rw [← fx,← gx]
    exact sites _
  have limits (y j) (p : V y j) := vertical_limits ⟨uc,le⟩ dn lin inv left right y j (vv _ _ p)
  have vm {x y : ℤ × ℤ} {i j a z : ℤ} (hy : f y = C)
      (fy : F y = a) (gy : G y+t = z+R) (fx : F x=i) (gx : G x+t=j)
      (l : a ≤ i) (h : i ≤ a+(N+c)) (e : z ≤ j) (w : j ≤ z+H) :
      x-y ∈ f y := by
    rw [hy,vertical,map_sub,map_sub]
    omega
  have limits' (y j) (p : V y j) :
      S y (j+R) ∧ S (y+s) j ∧ S (y+u) (j+H) ∧ S (y+N+s) j ∧ S (y+N+u) (j+H) := by
    obtain ⟨a,b,c,d,_⟩ := limits _ _ p
    exact ⟨vv _ _ p,a,b,c,d⟩
  obtain ⟨dis,miss⟩ := two_vertical (c:=c) (by omega) limits' (by
    intro i j p a z h m n hit l₁ r₁ x₁ y₁ l₂ r₂ x₂ y₂
    obtain ⟨x,fx,hx,gx⟩ := p
    obtain ⟨y,fy,hy,gy⟩ := h
    obtain ⟨q,hq,gq⟩ := chart _ _ hit
    have eq := common_anchor coh (vm fx hx gx hq gq l₁ r₁ x₁ y₁)
      (vm fy hy gy hq gq l₂ r₂ x₂ y₂) (fx.trans fy.symm)
    subst y
    omega)
  have hm {x y} (ey : f y=f 0) : x-y ∈ f y ↔
      F y ≤ F x ∧ F x ≤ F y+H ∧ G y-N ≤ G x+t ∧ G x+t ≤ G y+c := by
    rw [ey,horizontal,map_sub,map_sub]
    omega
  refine Stair.tilted_rectangle (S:=S) (A:=A) (V:=V) (W:=W)
    ⟨b1,bh,hd,dle,m,ww,up,sp,uc,lp,rp,le,pr,rb,cw,d2,kb,kd,pq⟩ lin inv left right endH
    slack slack' sight small dn early seed (horizontal_row coh fv gv row line (zall 0))
    ⟨q,fq,rfl,rfl⟩ (by rintro _ _ ⟨x,h,rfl,_⟩;exact best x h) av
    (fun i j h => ⟨vv _ _ h,(limits i j h).1,(limits i j h).2.1⟩) ?_ ?_ dis (by rw [ww];exact miss) ?_
  · rintro i j ⟨a,ha,fa,ga⟩ pos h x z site l m ⟨b,hb,fb,gb⟩ r s'
    obtain ⟨y,fy,gy⟩ := chart _ _ site
    have eq := common_anchor coh (x:=a) (y:=b) (p:=y)
      ((hm ha).mpr (by omega)) ((hm hb).mpr (by omega)) (ha.trans hb.symm)
    subst a
    omega
  · intro i j ha y z hv v' w site l t₁ p q' u' v₁ r₁ s₁
    obtain ⟨_,_,_,_,top⟩ := limits _ _ hv
    obtain ⟨a,ea,fa,ga⟩ := ha
    obtain ⟨b,eb,fb,gb⟩ := hv
    obtain ⟨x,fx,gx⟩ := chart _ _ site
    obtain ⟨z',fz,gz⟩ := chart _ _ top
    exact within_one_mark (W:=W) coh (by omega) horizontal vertical ext ea eb
      (a:=x) (b:=z') ((hm ea).mpr (by omega)) (by rw [eb,ext,map_sub,map_sub];omega)
      (by omega) (by omega)
  · intro i j pos site
    obtain ⟨x,fx,gx⟩ := chart _ _ site
    obtain ⟨p,hp,alt⟩ := parts x
    have at_x : x-(x+p) ∈ f (x+p) := by
      apply (coh x p hp _).mpr
      rw [show p+(x-(x+p)) = 0 by abel]
      exact zall x
    have lo := upper x (by omega) p hp
    rcases alt with h|h
    · left
      refine ⟨_,_,⟨x+p,h,rfl,rfl⟩,lo,?_⟩
      have := (hm h).mp at_x
      omega
    · right
      refine ⟨F (x+p),G (x+p)+t-R,⟨_,h,rfl,by omega⟩,lo,?_⟩
      rw [h,vertical,map_sub,map_sub] at at_x
      omega

/-! Remaining implications. The first is an independent geometric
classification of centrally symmetric tiles with a clean row, allowing
a periodic plane tiling as an exit. The second concerns tiles without
central symmetry. -/

def H1 : Prop :=
  ∀ (P : Finset (ℤ × ℤ)) (f : (ℤ × ℤ) → Finset (ℤ × ℤ)), IsPolyomino P →
    (∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧ ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x) →
    (∃ w, f 0 = (f 0).image (w - ·)) →
    ∀ (T : (ℤ × ℤ) →+ ℤ) (v : ℤ × ℤ) (m : ℤ),
    (∃ x, T x ≠ 0) → v ≠ 0 → 2 ≤ m → (∀ t, T t = 0 ↔ ∃ n : ℤ, t = n • v) →
    (∀ x, ∀ r ∈ f x, 0 < T (x+r) ↔ 0 < T x) →
    (∀ n : ℤ, f (n • (m • v)) = f 0) → (∀ x, T x = 0 → ∃ n : ℤ, x-n • (m • v) ∈ f 0) →
    (∃ U : Set (Finset (ℤ × ℤ)), ∃ w : ℤ × ℤ, w ≠ 0 ∧ (∀ A ∈ U, IsCopy P A) ∧
      (∀ x, ∃! A, A ∈ U ∧ x ∈ A) ∧ ∀ A ∈ U, A.image (· + w) ∈ U) ∨
    ∃ (F G : (ℤ × ℤ) →+ ℤ) (b d k H c u s L R r t : ℤ),
      let N := (m-1)*d
      let S := fun i j => j ≡ u+k*i [ZMOD d]
      1 ≤ b ∧ b ≤ H ∧ H < d ∧ b^2+1 ≤ d ∧ b ≤ k ∧ 2*k < d ∧ k*k ≡ -1 [ZMOD d] ∧
      0 ≤ u ∧ 0 ≤ s ∧ u+s=c ∧ 0 ≤ L ∧ 0 ≤ R ∧ L+R=H ∧ 0 < r ∧ r < b ∧ c+2*r+1 < d ∧
      S R c ∧ S H s ∧ S L d ∧
      (∀ x, 0 ≤ F x ↔ T x ≤ 0) ∧ (G v=d ∨ G v= -d) ∧
      (∀ x, S (F x) (G x+t)) ∧ (∀ i j, S i j → ∃! x, F x=i ∧ G x+t=j) ∧
      (∀ i j, ∃ x y, S x y ∧ j ≤ x ∧ x < j+b ∧ i ≤ y ∧ y ≤ i+H) ∧
      (∀ i j, j ≡ k*i [ZMOD d] → 0 ≤ i → i+|j| < 2*b →
        i ≡ j [ZMOD 2] → i ≡ d [ZMOD 2] → i=0) ∧
      (∀ i j, S i j → 0 ≤ i → c < j → j < d → r ≤ i) ∧
      (∃ j, S r j ∧ c < j ∧ j < d) ∧
      (∀ x, x ∈ f 0 ↔ 0 ≤ F x ∧ F x ≤ H ∧ -N ≤ G x+t ∧ G x+t ≤ c) ∧
      (∀ i j, S i j → 0 ≤ i → i ≤ H → c < j → j ≤ c+r → False) ∧
      (∀ i j, S i j → 0 ≤ i → i ≤ H → d-r ≤ j → j < d → False) ∧
      ∃ B : Finset (ℤ × ℤ),
        (∀ x, x ∈ B ↔ 0 ≤ F x ∧ F x ≤ N+c ∧ -R ≤ G x ∧ G x ≤ L) ∧
        (∀ x, x ∈ B ↔ -r ≤ F x ∧ F x ≤ N+c+r ∧ -R ≤ G x ∧ G x ≤ L) ∧
        ∀ x, ∃ p ∈ f x, f (x+p) = f 0 ∨ f (x+p) = B

def H2 : Prop :=
  ∀ P : Finset (ℤ × ℤ), IsPolyomino P →
    (∃ W : Finset (ℤ × ℤ), ¬ ∃ f : (ℤ × ℤ) → Fin 4 × ↥P,
      (∀ x ∈ W, ∀ p : ↥P, f (x + rot90^[(f x).1.val] (p.val - (f x).2.val)) = ((f x).1, p)) ∧
      ∀ a ∈ P, ∀ b ∉ P, Adj a b → ∀ S : Finset (ℤ × ℤ), S ⊆ W →
        ((S.filter (fun x => (f x).2.val = a)).image (fun x =>
          let y := x + rot90^[(f x).1.val] (b - a)
          (((f y).1.val + 4 - (f x).1.val) % 4, (f y).2.val))).card ≤ 2) →
    (∃ f : (ℤ × ℤ) → Finset (ℤ × ℤ),
      (¬ ∃ w, f 0 = (f 0).image (w - ·)) ∧
      (∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧ ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x) ∧
      (∀ S : Finset (ℤ × ℤ), ∃ D : Finset (ℤ × ℤ),
        ∀ t, ∃ v ∈ D, ∀ x ∈ S, f (x+v+t) = f x) ∧
      (∀ S : Finset (ℤ × ℤ), ∀ a b,
        (∀ x ∈ S, ∀ r ∈ f (x+a), x+r ∈ S) → (∀ x ∈ S, ∀ r ∈ f (x+b), x+r ∈ S) →
        ∀ x ∈ S, f (x+a) = f (x+b)) ∧
      (∀ v, v ≠ 0 → ¬ Periodic f v) ∧
      (∃ D : Finset (ℤ × ℤ), ∀ x y, ∀ a b : ℝ, a^2+b^2 = 1 →
        (∀ r ∈ D, 0 < a*r.1+b*r.2 → f (x+r) = f (y+r)) → ∃ u, f y = (f x).image (· + u)) ∧
      ∃ (L : (ℤ × ℤ) →+ ℤ) (v : ℤ × ℤ) (m p i j : ℤ),
        (∃ x, L x ≠ 0) ∧ v ≠ 0 ∧ L v = 0 ∧ 2 ≤ m ∧ p ≠ 0 ∧ i < 0 ∧ 0 < j ∧
        (∀ t, L t = 0 ↔ ∃ n : ℤ, t = n • v) ∧
        (∀ x, ∀ r ∈ f x, 0 < L (x+r) ↔ 0 < L x) ∧
        (∀ n : ℤ, f (n • (m • v)) = f 0) ∧
        (∀ x, L x = 0 → ∃ n : ℤ, x-n • (m • v) ∈ f 0) ∧
        (∃ w ∈ f 0, L w = 0 ∧ f w ≠ f 0 ∧
          ∀ S : Finset (ℤ × ℤ), ∃ t, ∀ x ∈ S, (0 < L x → f (x+t) = f x) ∧
            (L x = 0 → f (x+t) = f (x+w))) ∧
        ∀ n : ℤ, n ≠ 0 →
          let g := fun x => f (x+n • (p • (m • v)))
          (∀ x, i < L x → L x < j → g x = f x) ∧
          (∃ x, L x = j ∧ ¬ ∃ t, g x = (f x).image (· + t)) ∧
          ∃ x, L x = i ∧ ¬ ∃ t, g x = (f x).image (· + t)) →
    ∃ Q : Finset (ℤ × ℤ), IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧
      TilesBy Q Set.univ

theorem main : H1 → H2 → OMA.R_mse_100293_c2_R2_H2_R1_H2_R1.H1 := by
  rintro geo other P poly window ⟨f,leg,recurs,unif,aper,det,cut⟩
  by_cases central : ∃ w, f 0 = (f 0).image (w - ·)
  · obtain ⟨T,v,m,_,_,_,nz,nv,_,mm,_,_,_,ker,sat,row,line,_⟩ := cut
    rcases geo P f poly leg central T v m nz nv mm ker sat row line with done|case1
    · obtain ⟨U,w,nw,cp,cover,per⟩ := done
      exact PolyPatch.periodic_growth poly nw cp cover per _
    obtain ⟨F,G,b,d,k,H,c,u,s,L,R,r,t,info⟩ := case1
    dsimp only at info
    obtain ⟨b1,bh,hd,d2,kb,kd,kk,up,sp,uc,lp,rp,le,pr,rb,cw,left,endH,right,
      link,gstep,sites,chart,sight,small,early,seed,rect,slack,slack',B,vert,ext,all⟩ := info
    let N := (m-1)*d
    let S := fun i j => j ≡ u+k*i [ZMOD d]
    have dp : 0 < d := by omega
    have dn : d ∣ N := dvd_mul_left _ _
    have size : N=d ∨ 2*d ≤ N := by
      rcases mm.eq_or_lt with eq|gt
      · left
        unfold N
        rw [← eq]
        ring
      · exact .inr (mul_le_mul_of_nonneg_right (by omega) dp.le)
    have eq (x) : F x = 0 ↔ T x = 0 := by
      have e := link x
      have t' := link (-x)
      rw [map_neg,map_neg] at t'
      omega
    have tv := (ker v).mpr ⟨1,by simp⟩
    have tag : ∃ w, F w=0 ∧ G w=d ∧
        (∀ n : ℤ, f (n • (m • w)) = f 0) ∧
        ∀ x, F x = 0 → ∃ n : ℤ, x-n • (m • w) ∈ f 0 := by
      rcases gstep with g|g
      · exact ⟨v,(eq _).mpr tv,g,row,fun x hx => line x ((eq x).mp hx)⟩
      · refine ⟨-v,by rw [map_neg,(eq _).mpr tv,neg_zero],by rw [map_neg,g,neg_neg],
          fun n => ?_,fun x hx => ?_⟩
        · simpa using row (-n)
        obtain ⟨n,h⟩ := line x ((eq x).mp hx)
        exact ⟨-n,by simpa⟩
    obtain ⟨w,fw,gw,rows,lines⟩ := tag
    have fw' : F (m • w) = 0 := by rw [map_zsmul,fw,smul_zero]
    have gw' : G (m • w) = N+d := by
      unfold N
      rw [map_zsmul,gw,zsmul_eq_mul,Int.cast_id]
      ring
    have nF : ∃ x, F x ≠ 0 := by
      obtain ⟨x,hx⟩ := nz
      exact ⟨x,fun h => hx ((eq x).mp h)⟩
    have upper (x) (p : 0 ≤ F x) (a) (q : a ∈ f x) : 0 ≤ F (x+a) :=
      (link _).mpr (le_of_not_gt fun z => ((link x).mp p).not_gt ((sat x a q).mp z))
    obtain ⟨q,fq,pq,least⟩ := later_anchor recurs nF
    obtain ⟨ret,z,sz,margin⟩ := mark_band (S:=S) (N:=N)
      (fun x => (leg x).2.2) (fun x => (leg x).1) upper sites
      (fun i j hit => (chart _ _ hit).exists) rect vert ext all fw' gw' rows lines fq pq least
      ⟨b1,bh,hd,by omega,size,rfl,up,sp,uc,lp,rp,le,pr,rb,cw,d2,kb,kd⟩
      (fun _ _ => Iff.rfl) (Stair.sign_flip kk) left right endH
      (fun i j l h e => slack i j e l h) (fun i j l h e => slack' i j e l h)
      sight small dn early seed
    obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp sz.symm
    let e := q+a • (m • w)
    have fe : F e=H+1 := by unfold e;rw [map_add,map_zsmul,fw',smul_zero,add_zero,ret]
    have ge : G e=z := by
      unfold e
      rw [map_add,map_zsmul,gw',zsmul_eq_mul,Int.cast_id,mul_comm a,← ha]
      abel
    exact empty_margins poly (leg 0).2.1 (leg 0).1 ⟨by omega,dp,uc⟩
      fw gw fe ge dn sites endH rect margin
  exact other P poly window ⟨f,central,leg,recurs,unif,aper,det,cut⟩

end OMA.R_mse_100293_c2_R2_H2_R1_H2_R1_H1_R1
