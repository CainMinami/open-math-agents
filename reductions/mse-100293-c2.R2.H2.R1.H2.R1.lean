import OMAReductions.R_mse_100293_c2_R2_H2_R1

-- Reduction mse-100293-c2.R2.H2.R1.H2.R1
-- Credit: @Dirac-sea1
-- Source: https://math.stackexchange.com/questions/100293/tiling-with-polyominos
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/00569b5e89b1f3fba78c176c61b67d2bf2493ad5/reductions/mse-100293-c2.R2.H2.R1.lean
-- Original formalization by @Genbox. PolyPatch lemmas in R2 credited
-- there to @minimumnz. Apache-2.0.

/-!
# A periodic boundary, a row of translates and two lines of changing orientations

We treat H2 of the supporting-line reduction. A mark f x records all
offsets to cells of the tile containing x. Its translation class records
the orientation up to actual symmetries of the tile.

The region U of whole tiles reaching the open half-plane is common to
the two configurations. Its complement meets the supporting line in
a set of contacts. Theorem leading_row proves that one row of equally
spaced translates accounts for all these contacts. The two configurations
induce different phases of the row. The difference of phase is itself a
period of U, so that the row spacing is a proper multiple of the least
boundary period.

The key geometric fact is no_escape. Between two contacts of a tile, a
different tile below the line cannot reach an exit above it. A signed
crossing count on a lattice path would force the second tile to have
strictly smaller maximum coordinate span. This also lets us transport
the boundary through gaps between contacts.

Independently translating one side of U gives a new tiling. It need
not belong to the recurrent family. A uniform bound for signed line
recurrences forces the first changed level to include an orientation
change for every sufficiently divisible shift. Using finite prediction
only on full translates gives a fixed first nonperiodic level on each
side. The lower level is strictly below the original supporting line.

The two unresolved implications concern an exact half-plane and a
boundary with protrusions, respectively. Neither assumes that the
tiling by a larger tile has to respect the given partition.
-/

open OMA.S_mse_100293_c2 Finset Function Relation
open OMA.R_mse_100293_c2_R2 hiding H1 H2 main
open OMA.R_mse_100293_c2_R2_H2_R1 hiding H1 H2 main

namespace OMA.R_mse_100293_c2_R2_H2_R1_H2_R1

/-! Signed counts of steps of a lattice path below a vertical ray. -/

set_option maxHeartbeats 450000 in
lemma crossing_step (a b c d i j k l : ℤ)
    (step : |a-c|+|b-d| = 1) (near : |i-k|+|j-l| = 1)
    (h1 : a ≠ i ∨ b ≠ j) (h2 : c ≠ i ∨ d ≠ j)
    (h3 : a ≠ k ∨ b ≠ l) (h4 : c ≠ k ∨ d ≠ l) :
    let t := fun x y : ℤ => if x ≤ y then (1 : ℤ) else 0
    let w := fun x y : ℤ => if b < y then t a x - t c x else 0
    w k l - w i j =
      (if b < l then t a k-t a i else 0) - (if d < l then t c k-t c i else 0) := by
  dsimp only
  simp only [abs_eq_max_neg] at step near
  split_ifs <;> omega

lemma path_count (X Y : (ℤ × ℤ) → ℤ)
    (dist : ∀ x y : ℤ × ℤ, |X x-X y| + |Y x-Y y| = |x.1-y.1| + |x.2-y.2|)
    {A : Finset (ℤ × ℤ)} {p q : ℤ × ℤ}
    (h : ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ Adj u v) p q) :
    let s := fun x y => if X x ≤ X y then (1 : ℤ) else 0
    let e := fun x u v => if Y x < Y v then s x v - s x u else 0
    ∃ w : (ℤ × ℤ) → ℤ,
      (∀ u v, Adj u v → u ∉ A → v ∉ A → w v-w u = e p u v-e q u v) ∧
      (∀ z, (∀ x ∈ A, X x = X z → Y x < Y z) → w z = s p z-s q z) ∧
      (∀ z, w z ≠ 0 → (∃ x ∈ A, X x = X z ∧ Y x < Y z) ∧ (∃ x ∈ A, X x = X z+1)) := by
  intro s e
  have neq (x u) (hx : x ∈ A) (hu : u ∉ A) : X x ≠ X u ∨ Y x ≠ Y u := by
    by_contra! both
    have r := dist x u
    rw [both.1,both.2,sub_self,sub_self,abs_zero,zero_add] at r
    simp only [abs_eq_max_neg] at r
    have z : x = u := by ext <;> omega
    exact hu (z ▸ hx)
  induction h with
  | refl => exact ⟨fun _ => 0,by simp⟩
  | @tail a b _ ab ih =>
    obtain ⟨ha,hb,h⟩ := ab
    obtain ⟨w,step,top,wit⟩ := ih
    let add := fun z => if Y a < Y z then s a z-s b z else 0
    have l : |X a-X b|+|Y a-Y b| = 1 := (dist a b).trans h
    refine ⟨fun z => w z + add z,?_,?_,?_⟩
    · intro u v uv nu nv
      have k : add v-add u = e a u v-e b u v :=
        crossing_step _ _ _ _ _ _ _ _ l ((dist _ _).trans uv)
          (neq _ _ ha nu) (neq _ _ hb nu) (neq _ _ ha nv) (neq _ _ hb nv)
      linarith [step u v uv nu nv]
    · intro z bound
      have ag : add z = s a z-s b z := by
        unfold add
        split
        · rfl
        rename_i big
        have m : X a = X z → Y a < Y z := bound a ha
        have n : X b = X z → Y b < Y z := bound b hb
        unfold s
        simp only [abs_eq_max_neg] at l
        split_ifs <;> omega
      change w z + add z = _
      rw [top z bound,ag]
      omega
    intro z hz
    change w z + add z ≠ 0 at hz
    by_cases hw : w z ≠ 0
    · exact wit z hw
    have hn : add z ≠ 0 := by omega
    have cases : (X a = X z ∧ X b = X z+1 ∧ Y a < Y z) ∨
        (X a = X z+1 ∧ X b = X z ∧ Y b < Y z) := by
      unfold add s at hn
      simp only [abs_eq_max_neg] at l
      split_ifs at hn <;> omega
    rcases cases with ⟨ea,eb,ey⟩|⟨ea,eb,ey⟩
    · exact ⟨⟨a,ha,ea,ey⟩,b,hb,eb⟩
    · exact ⟨⟨b,hb,eb,ey⟩,a,ha,ea⟩

lemma copy_radius (P : Finset (ℤ × ℤ)) (poly : IsPolyomino P) :
    ∃ r : ℤ, ∀ A, IsCopy P A →
      (∀ x ∈ A, ∀ y ∈ A, max |x.1-y.1| |x.2-y.2| ≤ r) ∧
      (∃ x ∈ A, ∃ y ∈ A, max |x.1-y.1| |x.2-y.2| = r) := by
  let d := fun x y : ℤ × ℤ => max |x.1-y.1| |x.2-y.2|
  obtain ⟨a,b⟩ := poly.1
  obtain ⟨⟨x,y⟩,h,hi⟩ := (P ×ˢ P).exists_max_image
    (fun w => d w.1 w.2) ⟨(a,a),mem_product.mpr ⟨b,b⟩⟩
  have tr (x y v : ℤ × ℤ) (k : ℕ) :
      d (rot90^[k] x+v) (rot90^[k] y+v) = d x y := by
    have u (c e : ℤ × ℤ) : d (c+v) (e+v) = d c e := by simp [d]
    rw [u]
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      apply Eq.trans _ ih
      simp only [d,rot90,neg_sub_neg,abs_sub_comm,max_comm]
  refine ⟨d x y,?_⟩
  rintro A ⟨k,v,rfl⟩
  obtain ⟨hx,hy⟩ := mem_product.mp h
  refine ⟨?_,⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,tr x y v k⟩⟩
  intro u hu t ht
  obtain ⟨u,mu,rfl⟩ := mem_image.mp hu
  obtain ⟨t,mt',rfl⟩ := mem_image.mp ht
  exact (tr u t v k).trans_le (hi (u,t) (mem_product.mpr ⟨mu,mt'⟩))

lemma narrow {P A C : Finset (ℤ × ℤ)} (poly : IsPolyomino P)
    (cp : IsCopy P A) (cq : IsCopy P C)
    {X Y : (ℤ × ℤ) → ℤ}
    (dist : ∀ x y : ℤ × ℤ, max |X x-X y| |Y x-Y y| = max |x.1-y.1| |x.2-y.2|)
    (box : ∀ z ∈ C, (∃ x ∈ A, X x = X z ∧ Y x < Y z) ∧
      (∃ x ∈ A, X x = X z+1) ∧ ∃ x ∈ A, Y z ≤ Y x) : False := by
  obtain ⟨r,all⟩ := copy_radius P poly
  have strict (x) (hx : x ∈ C) (y) (hy : y ∈ C) : X x-X y < r ∧ Y x-Y y < r := by
    obtain ⟨_,⟨i,hi,ei⟩,j,hj,ej⟩ := box x hx
    obtain ⟨⟨k,hk,ek,ey⟩,_⟩ := box y hy
    have a := (all A cp).1 i hi k hk
    have b := (all A cp).1 j hj k hk
    rw [← dist] at a b
    simp only [abs_eq_max_neg] at a b
    omega
  obtain ⟨x,hx,y,hy,d⟩ := (all C cq).2
  rw [← dist] at d
  have := strict x hx y hy
  have := strict y hy x hx
  simp only [abs_eq_max_neg] at d
  omega

/-- A tile cannot escape between two supporting cells of another tile
without itself extending above the support line. -/
lemma no_escape {P A C : Finset (ℤ × ℤ)} (poly : IsPolyomino P)
    (cp : IsCopy P A) (cq : IsCopy P C) (dis : Disjoint A C)
    {X Y : (ℤ × ℤ) → ℤ}
    (dist : ∀ x y : ℤ × ℤ, |X x-X y|+|Y x-Y y| = |x.1-y.1|+|x.2-y.2|)
    (diam : ∀ x y : ℤ × ℤ, max |X x-X y| |Y x-Y y| = max |x.1-y.1| |x.2-y.2|)
    {F : (ℤ × ℤ) → ℤ} {a b : ℤ} (bp : 0 < b)
    (form : ∀ x, F x = a * X x + b * Y x)
    (ba : ∀ x ∈ A, F x ≤ 0) (bc : ∀ x ∈ C, F x ≤ 0)
    {p q y z : ℤ × ℤ} (hp : p ∈ A) (hq : q ∈ A) (pp : F p = 0) (pq : F q = 0)
    (left : X p ≤ X z) (right : X z < X q) (high : 0 < F z + b)
    (hy : y ∈ C) (hz : z ∉ A)
    (path : ReflTransGen (fun u v => F u ≤ 0 ∧ F v ≤ 0 ∧ u ∉ A ∧ v ∉ A ∧ Adj u v) y z) :
    False := by
  let e := fun x u v => if Y x < Y v then
    (if X x ≤ X v then (1 : ℤ) else 0)-(if X x ≤ X u then 1 else 0) else 0
  obtain ⟨w,step,top,wit⟩ := path_count X Y dist ((PolyPatch.copy_poly poly cp).2 p hp q hq)
  have event (x) (hx : F x = 0) (u v) (hu : F u ≤ 0) (hv : F v ≤ 0) (uv : Adj u v) :
      e x u v = 0 := by
    by_cases lt : Y x < Y v
    · rw [show e x u v = _ from if_pos lt]
      by_cases eq : X u = X v
      · rw [eq,sub_self]
      have d := (dist u v).trans uv
      simp only [abs_eq_max_neg] at d
      have sy : Y u = Y v := by omega
      have nr : X x ≠ X u ∧ X x ≠ X v := by
        rw [form] at hx hu hv
        have m := mul_lt_mul_of_pos_left lt bp
        constructor
        · intro r
          rw [r] at hx
          rw [← sy] at m
          omega
        · intro r
          rw [r] at hx
          omega
      split_ifs <;> omega
    exact if_neg lt
  have keep (u v) (h : ReflTransGen
      (fun r s => F r ≤ 0 ∧ F s ≤ 0 ∧ r ∉ A ∧ s ∉ A ∧ Adj r s) u v) : w u = w v := by
    induction h with
    | refl => rfl
    | @tail i j _ h ih =>
      obtain ⟨hi,hj,ni,nj,adj⟩ := h
      have d : w j - w i = e p i j - e q i j := step i j adj ni nj
      rw [event p pp i j hi hj adj,event q pq i j hi hj adj,sub_self,sub_eq_zero] at d
      exact ih.trans d.symm
  have one : w z = 1 := by
    apply (top z ?_).trans
    · dsimp only
      rw [if_pos left,if_neg right.not_ge,sub_zero]
    intro i hi eq
    have below := ba i hi
    rw [form,eq] at below
    rw [form] at high
    by_contra! no
    have less : Y z < Y i := by
      apply lt_of_le_of_ne no
      intro same
      have m := dist i z
      rw [eq,same,sub_self,sub_self,abs_zero,zero_add] at m
      simp only [abs_eq_max_neg] at m
      have r : i = z := by ext <;> omega
      exact hz (r ▸ hi)
    have m := mul_le_mul_of_nonneg_left (show Y z+1 ≤ Y i by omega) bp.le
    rw [mul_add,mul_one] at m
    omega
  apply narrow poly cp cq diam
  intro t ht
  have sub : ReflTransGen
      (fun r s => F r ≤ 0 ∧ F s ≤ 0 ∧ r ∉ A ∧ s ∉ A ∧ Adj r s) t y := by
    refine ReflTransGen.mono (r:=fun i j => i ∈ C ∧ j ∈ C ∧ Adj i j) ?_ t y ((PolyPatch.copy_poly poly cq).2 t ht y hy)
    rintro i j ⟨hi,hj,adj⟩
    exact ⟨bc i hi,bc j hj,fun hr => disjoint_left.mp dis hr hi,
      fun hr => disjoint_left.mp dis hr hj,adj⟩
  have wt := (keep t y sub).trans ((keep y z path).trans one)
  obtain ⟨m,n⟩ := wit t (by omega)
  refine ⟨m,n,?_⟩
  by_contra! greater
  have sum := top t (fun x hx _ => greater x hx)
  dsimp only at sum
  have span : X p ≤ X t ∧ X t < X q := by split_ifs at sum <;> omega
  have h := bc t ht
  rw [form] at h pp pq
  rcases le_total 0 a with pos|neg
  · have := mul_le_mul_of_nonneg_left span.1 pos
    have := mul_lt_mul_of_pos_left (greater p hp) bp
    omega
  · have := mul_le_mul_of_nonpos_left span.2.le neg
    have := mul_lt_mul_of_pos_left (greater q hq) bp
    omega

lemma integer_normal {a b : ℝ} (unit : a^2+b^2 = 1) {v : ℤ × ℤ}
    (nz : v ≠ 0) (tan : a*v.1+b*v.2 = 0) :
    ∃ (F : (ℤ × ℤ) →+ ℤ) (s : ℝ), 0 < s ∧
      ∀ x : ℤ × ℤ, (F x : ℝ) = s * (a*x.1+b*x.2) := by
  let G : (ℤ × ℤ) →+ ℤ :=
    { toFun := fun x => v.1*x.2 - v.2*x.1
      map_zero' := by simp
      map_add' := by intro x y; simp;ring }
  let t := (v.1 : ℝ)*b - (v.2 : ℝ)*a
  have h₁ : - (v.2 : ℝ) = t*a := by
    unfold t
    linear_combination -b * tan + v.2 * unit
  have h₂ : (v.1 : ℝ) = t*b := by
    unfold t
    linear_combination a * tan - v.1 * unit
  have ne : t ≠ 0 := by
    intro e
    simp only [e,zero_mul,neg_eq_zero,Int.cast_eq_zero] at h₁ h₂
    exact nz (Prod.ext h₂ h₁)
  have eq (x : ℤ × ℤ) : (G x : ℝ) = t*(a*x.1+b*x.2) := by
    simp only [G,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_sub,Int.cast_mul]
    rw [mul_add,← mul_assoc t a,← mul_assoc t b,← h₁,← h₂]
    ring
  rcases lt_or_gt_of_ne ne with l|g
  · exact ⟨-G,-t,neg_pos.mpr l,fun x => by rw [AddMonoidHom.neg_apply,Int.cast_neg,eq,neg_mul]⟩
  · exact ⟨G,t,g,eq⟩

lemma frame_axes (F : (ℤ × ℤ) →+ ℤ) (nz : ∃ x, F x ≠ 0) :
    ∃ (X Y : (ℤ × ℤ) →+ ℤ) (a b : ℤ), 0 < b ∧ |a| ≤ b ∧
      (∀ x, F x = a*X x + b*Y x) ∧
      (∀ x y : ℤ × ℤ, |X x-X y|+|Y x-Y y| = |x.1-y.1|+|x.2-y.2|) ∧
      (∀ x y : ℤ × ℤ, max |X x-X y| |Y x-Y y| = max |x.1-y.1| |x.2-y.2|) := by
  let a := F (1,0)
  let b := F (0,1)
  have frm (x : ℤ × ℤ) : F x = a*x.1+b*x.2 := by
    have e : x.1 • ((1,0) : ℤ × ℤ) + x.2 • ((0,1) : ℤ × ℤ) = x := by ext <;> simp
    calc
      _ = F (x.1 • ((1,0) : ℤ × ℤ) + x.2 • ((0,1) : ℤ × ℤ)) := congrArg F e.symm
      _ = _ := by rw [map_add,map_zsmul,map_zsmul]; simp [a,b,mul_comm]
  have ne : a ≠ 0 ∨ b ≠ 0 := by
    obtain ⟨x,h⟩ := nz
    by_contra! bad
    exact h (by rw [frm,bad.1,bad.2];simp)
  have d : |a| ≤ b ∧ 0 < b ∨ |a| ≤ -b ∧ 0 < -b ∨
      |b| ≤ a ∧ 0 < a ∨ |b| ≤ -a ∧ 0 < -a := by
    simp only [abs_eq_max_neg]
    omega
  let i := AddMonoidHom.fst ℤ ℤ
  let j := AddMonoidHom.snd ℤ ℤ
  rcases d with m|m|m|m
  · exact ⟨i,j,a,b,m.2,m.1,frm,fun _ _ => rfl,fun _ _ => rfl⟩
  · refine ⟨i,-j,a,-b,m.2,m.1,fun x => ?_,fun x y => ?_,fun x y => ?_⟩
    · rw [frm,AddMonoidHom.neg_apply,neg_mul_neg];rfl
    · simp only [AddMonoidHom.neg_apply,neg_sub_neg]
      rw [abs_sub_comm (j y)];rfl
    · simp only [AddMonoidHom.neg_apply,neg_sub_neg]
      rw [abs_sub_comm (j y)];rfl
  · refine ⟨j,i,b,a,m.2,m.1,fun x => ?_,fun x y => add_comm _ _,fun x y => max_comm _ _⟩
    rw [frm,add_comm];rfl
  · refine ⟨j,-i,b,-a,m.2,m.1,fun x => ?_,fun x y => ?_,fun x y => ?_⟩
    · rw [frm,AddMonoidHom.neg_apply,neg_mul_neg,add_comm];rfl
    · simp only [AddMonoidHom.neg_apply,neg_sub_neg]
      rw [abs_sub_comm (i y),add_comm];rfl
    · simp only [AddMonoidHom.neg_apply,neg_sub_neg]
      rw [abs_sub_comm (i y),max_comm];rfl

/-! Convert line information to a whole-tile cut. -/

lemma mismatch_tile {f g : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (zf : ∀ x, 0 ∈ f x)
    (cf : ∀ x, ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (cg : ∀ x, ∀ r ∈ g x, ∀ z, z ∈ g (x+r) ↔ r+z ∈ g x)
    {x : ℤ × ℤ} (bad : f x ≠ g x) (r) (hr : r ∈ f x) :
    f (x+r) ≠ g (x+r) := by
  intro e
  have back : -r ∈ f (x+r) := (cf x r hr _).mpr (by simpa using zf x)
  have other : -r ∈ g (x+r) := e ▸ back
  apply bad
  ext a
  rw [← add_neg_cancel_right x r, cf _ _ back, cg _ _ other,e]

lemma cut_saturated {f : (ℤ × ℤ) → Finset (ℤ × ℤ)} (L : (ℤ × ℤ) →+ ℤ)
    (c : ∀ x, ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (x) (r) (hr : r ∈ f x) :
    (∃ a ∈ f (x+r), 0 < L (x+r+a)) ↔ ∃ a ∈ f x, 0 < L (x+a) := by
  constructor
  · rintro ⟨a,ha,lt⟩
    exact ⟨_,(c x r hr _).mp ha,by rwa [← add_assoc]⟩
  · rintro ⟨a,ha,lt⟩
    exact ⟨a-r,(c x r hr _).mpr (by simpa using ha),
      by rwa [add_assoc,add_sub_cancel]⟩

lemma low_point {X : (ℤ × ℤ) →+ ℤ} {v : ℤ × ℤ} (nz : X v ≠ 0) (i : ℤ) :
    ∃ k : ℤ, X (k • v) ≤ i := by
  have bound (x : ℤ) (h : 0 < x) :
      (min i 0) * x ≤ i := by
    have a := mul_le_mul_of_nonpos_left (show 1 ≤ x by omega) (min_le_right i 0)
    exact a.trans (by simp)
  rcases lt_or_gt_of_ne nz with l|g
  · exact ⟨-min i 0,by rw [map_zsmul,zsmul_eq_mul,Int.cast_id,neg_mul,← mul_neg]; exact bound _ (neg_pos.mpr l)⟩
  · exact ⟨min i 0,by rw [map_zsmul,zsmul_eq_mul,Int.cast_id]; exact bound _ g⟩

lemma crossing_tile {f g : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (zf : ∀ x, 0 ∈ f x) (zg : ∀ x, 0 ∈ g x)
    (cf : ∀ x, ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (cg : ∀ x, ∀ r ∈ g x, ∀ z, z ∈ g (x+r) ↔ r+z ∈ g x)
    {X L : (ℤ × ℤ) →+ ℤ} (inj : ∀ v, L v = 0 → X v = 0 → v = 0)
    (tan : ∀ x, L x = 0 → ∃ u, L u = 0 ∧ g x = (f x).image (· + u))
    {v : ℤ × ℤ} (nv : v ≠ 0) (lv : L v = 0)
    (diff : ∀ k : ℤ, f (k • v) ≠ g (k • v)) (i : ℤ) :
    ∃ p, L p = 0 ∧ X p ≤ i ∧ f p ≠ g p ∧
      ∃ r, (r ∈ f p ∨ r ∈ g p) ∧ L (p+r) = 0 ∧ i < X (p+r) := by
  let T := fun j => j ≤ i ∧ ∃ x, L x = 0 ∧ X x = j ∧ f x ≠ g x
  obtain ⟨k,hk⟩ := low_point (show X v ≠ 0 from fun e => nv (inj _ lv e)) i
  have non : ∃ j, T j :=
    ⟨_,hk,k • v,by rw [map_zsmul,lv,smul_zero],rfl,diff k⟩
  obtain ⟨j,⟨lo,p,lp,xp,bad⟩,hi⟩ :=
    Int.exists_greatest_of_bdd (P:=T) ⟨i,fun _ h => h.1⟩ non
  obtain ⟨u,lu,eq⟩ := tan p lp
  have d : X u ≠ 0 := by
    intro h
    exact bad (by simpa [inj _ lu h] using eq.symm)
  have step : ∃ r, (r ∈ f p ∨ r ∈ g p) ∧ L r = 0 ∧ 0 < X r := by
    rcases lt_or_gt_of_ne d with l|g'
    · have h := zg p
      rw [eq] at h
      obtain ⟨s,hs,e⟩ := mem_image.mp h
      rw [eq_neg_of_add_eq_zero_left e] at hs
      exact ⟨-u,.inl hs,by rw [map_neg,lu,neg_zero],by rw [map_neg];omega⟩
    exact ⟨u,.inr (by rw [eq];simpa using mem_image_of_mem (· + u) (zf p)),lu,g'⟩
  obtain ⟨r,hr,lr,pos⟩ := step
  have zero : L (p+r) = 0 := by rw [map_add,lr,lp,add_zero]
  refine ⟨p,lp,xp.trans_le lo,bad,r,hr,zero,?_⟩
  by_contra! le
  have de : f (p+r) ≠ g (p+r) := by
    rcases hr with m|m
    · exact mismatch_tile zf cf cg bad r m
    exact Ne.symm (mismatch_tile zg cg cf (Ne.symm bad) r m)
  have above := hi _ ⟨le,p+r,zero,rfl,de⟩
  rw [map_add] at above
  omega

lemma first_exit {C : Finset (ℤ × ℤ)} (poly : IsPolyomino C)
    (L : (ℤ × ℤ) →+ ℤ) (b : ℤ)
    (bound : ∀ x y, Adj x y → L y ≤ L x + b)
    {y : ℤ × ℤ} (hy : y ∈ C) (low : L y ≤ 0) (up : ∃ x ∈ C, 0 < L x) :
    ∃ z ∈ C, 0 < L z + b ∧ ReflTransGen
      (fun i j => L i ≤ 0 ∧ L j ≤ 0 ∧ i ∈ C ∧ j ∈ C ∧ Adj i j) y z := by
  obtain ⟨x,hx,top⟩ := up
  have aux (t) (p : ReflTransGen (fun i j => i ∈ C ∧ j ∈ C ∧ Adj i j) y t) :
      (L t ≤ 0 ∧ ReflTransGen
        (fun i j => L i ≤ 0 ∧ L j ≤ 0 ∧ i ∈ C ∧ j ∈ C ∧ Adj i j) y t) ∨
      (∃ z ∈ C, 0 < L z + b ∧ ReflTransGen
        (fun i j => L i ≤ 0 ∧ L j ≤ 0 ∧ i ∈ C ∧ j ∈ C ∧ Adj i j) y z) := by
    induction p with
    | refl => exact .inl ⟨low,.refl⟩
    | @tail i j _ ij ih =>
      rcases ih with ⟨hi,p⟩|done
      · by_cases hj : L j ≤ 0
        · exact .inl ⟨hj,p.tail ⟨hi,hj,ij⟩⟩
        · exact .inr ⟨i,ij.1,(lt_of_not_ge hj).trans_le (bound i j ij.2.2),p⟩
      · exact .inr done
  exact (aux x (poly.2 y hy x hx)).resolve_left (fun k => top.not_ge k.1)

lemma all_high {P : Finset (ℤ × ℤ)}
    {f g : (ℤ × ℤ) → Finset (ℤ × ℤ)} {L : (ℤ × ℤ) →+ ℤ}
    (leg : ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
      ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (cg : ∀ x, ∀ r ∈ g x, ∀ z, z ∈ g (x+r) ↔ r+z ∈ g x)
    (same : ∀ x, 0 < L x → f x = g x) :
    ∀ x, (∃ r ∈ f x, 0 < L (x+r)) → f x = g x := by
  intro x touch
  obtain ⟨r,hr,lt⟩ := touch
  by_contra bad
  exact mismatch_tile (fun x => (leg x).1) (fun x => (leg x).2.2) cg bad r hr (same _ lt)

/-! A uniform period for a fixed finite mask. The proof of line_repeat
from the parent is refined by bounding the finite pigeonhole. -/

/-- Make the line recurrence uniform over all bounded discrepancy functions. -/
lemma common_repeat (L : (ℤ × ℤ) →+ ℝ) (K : (ℤ × ℤ) →+ ℤ)
    (inj : ∀ x y, L x = 0 → L y = 0 → K x = K y → x = y)
    (u : ℤ × ℤ) (hu : L u = 0)
    (A : Finset (ℤ × ℤ)) (ne : A.Nonempty) (front : ∀ p ∈ A, L p = 0)
    : ∃ k : ℤ, k ≠ 0 ∧ ∀ h : (ℤ × ℤ) → ℤ, (∀ x, h x ∈ Icc (-1 : ℤ) 1) →
      (∀ x, L x = 0 → ∑ y ∈ A, h (x-y) = 0) →
      ∀ n : ℤ, ∀ x, L x = 0 → h (x+n • (k • u)) = h x := by
  classical
  obtain ⟨p,hp,lo⟩ := A.exists_min_image K ne
  obtain ⟨q,hq,hi⟩ := A.exists_max_image K ne
  let S := {x | L x = 0 ∧ K x ∈ Set.Icc (K p-K q) (K q-K p)}
  have finite : S.Finite := Set.Finite.of_injOn (f:=K)
    (fun _ hx => hx.2) (fun x hx y hy => inj x y hx.1 hy.1) (Set.finite_Icc _ _)
  let := finite.fintype
  let N := Fintype.card (↥S → ↥(Icc (-1 : ℤ) 1))
  refine ⟨N.factorial,by exact_mod_cast (Nat.factorial_pos N).ne',?_⟩
  intro h ran zero
  let word := fun i : Fin (N+1) => fun x : ↥S =>
    (⟨h (x.val + (i.val : ℤ) • u),ran _⟩ : ↥(Icc (-1 : ℤ) 1))
  obtain ⟨a,b,ne,m⟩ := Fintype.exists_ne_map_eq_of_card_lt word
    (by rw [Fintype.card_fin];exact Nat.lt_succ_self N)
  let i := (a.val : ℤ)
  let j := (b.val : ℤ)
  have divides : i-j ∣ (N.factorial : ℤ) := by
    rw [← Int.natAbs_dvd,Int.natCast_dvd_natCast]
    apply Nat.dvd_factorial <;> unfold i j <;> omega
  have hit (x) (hx : L x = 0) : h (x+i • u) = h (x+j • u) := by
    generalize el : (K x).natAbs = n
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases hs : x ∈ S
      · exact congrArg Subtype.val (congrFun m ⟨x,hs⟩)
      have out : K x < K p - K q ∨ K x > K q - K p := by
        by_contra! no
        exact hs ⟨hx,no.1,no.2⟩
      have extremal : ∃ r ∈ A, ∀ y ∈ A, y ≠ r → (K (x+r-y)).natAbs < n := by
        rcases out with small|big
        · refine ⟨q,hq,fun y hy neq => ?_⟩
          have a := lo y hy
          have b := lt_of_le_of_ne (hi y hy)
            (fun eq => neq (inj _ _ (front y hy) (front q hq) eq))
          rw [map_sub,map_add]
          omega
        · refine ⟨p,hp,fun y hy neq => ?_⟩
          have a := hi y hy
          have b := lt_of_le_of_ne (lo y hy)
            (fun eq => neq (inj _ _ (front y hy) (front p hp) eq.symm))
          rw [map_sub,map_add]
          omega
      obtain ⟨r,hr,less⟩ := extremal
      have tie (a : ℤ) : ∑ y ∈ A, h (x+r-y+a • u) = 0 := by
        simp_rw [show ∀ y, x+r-y+a • u = x+r+a • u-y from fun y => by abel]
        exact zero _ (by rw [map_add,map_zsmul,hu]; simp [hx,front r hr])
      have eq : ∑ y ∈ A, (h (x+r-y+i • u)-h (x+r-y+j • u)) = 0 := by
        rw [sum_sub_distrib,tie,tie,sub_zero]
      rw [sum_eq_single_of_mem r hr,add_sub_cancel_right,sub_eq_zero] at eq
      · exact eq
      · intro y hy ny
        exact sub_eq_zero.mpr (ih _ (less y hy ny) _ (by simp [hx,front r hr,front y hy]) rfl)
  let v := (i-j) • u
  have lv : L v = 0 := by rw [show v = (i-j) • u by rfl,map_zsmul,hu,smul_zero]
  intro n x hx
  have per : Periodic (fun k : ℤ => h (x+k • v)) 1 := by
    intro k
    have eq := hit (x+k • v-j • u) (by rw [map_sub,map_add,map_zsmul,lv,map_zsmul,hx,hu];simp)
    rw [sub_add_cancel] at eq
    change h (x+(k+1) • v) = h (x+k • v)
    rw [add_smul,one_smul,← add_assoc]
    convert eq using 2
    unfold v
    rw [sub_smul]
    abel
  obtain ⟨r,er⟩ := divides
  rw [er,mul_comm (i-j),mul_smul,smul_smul n r]
  change h (x+(n*r) • v) = h x
  simpa using (per.zsmul (n*r)) 0

/-- A shift on the first line of change cannot be purely translational,
provided its size is a multiple of one constant fixed in advance. -/
lemma shift_test (P : Finset (ℤ × ℤ))
    {L : (ℤ × ℤ) →+ ℝ} {K : (ℤ × ℤ) →+ ℤ}
    (inj : ∀ x y, L x = 0 → L y = 0 → K x = K y → x = y)
    (v : ℤ × ℤ) (lv : L v = 0) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ (n : ℤ) (f g : (ℤ × ℤ) → Finset (ℤ × ℤ)),
      (∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
        ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x) →
      (∀ x, 0 ∈ g x ∧ IsCopy P (g x) ∧
        ∀ r ∈ g x, ∀ z, z ∈ g (x+r) ↔ r+z ∈ g x) →
      (∀ x, 0 < L x → f x = g x) →
      (∀ x, L x = 0 → ∃ u, g x = (f x).image (· + u)) →
      g 0 = f (n • (m • v)) → f 0 = g 0 := by
  classical
  obtain ⟨opts,bd⟩ := PolyPatch.small_options P
  let D := (opts 0).filter fun A => 0 ∈ A
  let mask := fun A : ↥D => A.val.filter fun p => L p = 0
  have pick (A : ↥D) := common_repeat L K inj v lv (mask A)
    ⟨0,mem_filter.mpr ⟨(mem_filter.mp A.property).2,map_zero _⟩⟩
    (fun _ hp => (mem_filter.mp hp).2)
  choose k kn peri using pick
  let m := ∏ A, k A
  refine ⟨m,prod_ne_zero_iff.mpr (fun A _ => kn A),?_⟩
  intro n f g legf legg same tr hit
  have zf (x) := (legf x).1
  have zg (x) := (legg x).1
  have cf (x) := (legf x).2.2
  have cg (x) := (legg x).2.2
  let A : ↥D := ⟨f 0,mem_filter.mpr ⟨bd 0 _ (zf 0) (legf 0).2.1,zf 0⟩⟩
  let h := fun x => (if f x = f 0 then (1 : ℤ) else 0)-(if g x = f 0 then (1 : ℤ) else 0)
  have ran (x) : h x ∈ Icc (-1 : ℤ) 1 := by
    rw [mem_Icc]
    unfold h
    split <;> split <;> omega
  have zero (x) (hx : L x = 0) : ∑ y ∈ mask A, h (x-y) = 0 := by
    have spec (r) : r ∈ mask A ↔ r ∈ f 0 ∧ L r = 0 := mem_filter
    obtain ⟨u,hu,eq⟩ := comparison_at zf zg cf cg L same x hx (tr x hx)
    have rev : f x = (g x).image (· + -u) := by
      rw [eq,image_image]
      simp [Function.comp_def]
    have q := le_antisymm (count_front zg cf cg hu eq (f 0) (mask A) (zf 0) spec)
      (count_front zf cg cf (show L (-u) = 0 by rw [map_neg,hu,neg_zero]) rev
        (f 0) (mask A) (zf 0) spec)
    unfold h
    rw [sum_sub_distrib,sum_boole,sum_boole,q,sub_self]
  have e : h (n • (m • v)) = h 0 := by
    obtain ⟨r,er⟩ := show k A ∣ m from dvd_prod_of_mem k (mem_univ _)
    rw [er,mul_comm (k A),mul_smul,smul_smul n r]
    simpa using peri A h ran zero (n*r) 0 (map_zero _)
  by_contra ne
  simp only [h,← hit,if_neg (Ne.symm ne),↓reduceIte] at e
  split at e <;> omega

/-! Shift one side independently. There is no requirement that a shifted
configuration should stay in the original recurrent family. -/

lemma interior_changes {f : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (recurs : ∀ S : Finset (ℤ × ℤ), ∃ D : Finset (ℤ × ℤ),
      ∀ t, ∃ v ∈ D, ∀ x ∈ S, f (x+v+t) = f x)
    (aper : ∀ v, v ≠ 0 → ¬ Periodic f v)
    {F : (ℤ × ℤ) →+ ℤ} (nz : ∃ y, F y ≠ 0)
    {R : Set (ℤ × ℤ)} {c : ℤ} (low : ∀ x, F x < c → x ∈ R)
    {v : ℤ × ℤ} (nv : v ≠ 0) :
    ∃ x ∈ R, f x ≠ f (x+v) := by
  by_contra! same
  apply aper v nv
  intro x
  obtain ⟨D,d⟩ := recurs {x,x+v}
  obtain ⟨b,_,bd⟩ := PolyPatch.bound D F
  obtain ⟨y,ny⟩ := nz
  obtain ⟨k,l⟩ := low_point ny (c - F x - b - 1)
  obtain ⟨z,hz,match'⟩ := d (k • y)
  have h : x+z+k • y ∈ R := by
    apply low
    rw [map_add,map_add]
    have := bd z hz
    omega
  rw [← match' (x+v) (by simp),← match' x (by simp),
    show x+v+z+k • y = x+z+k • y+v by abel,← same _ h]

lemma legal_splice {P : Finset (ℤ × ℤ)} {f : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (leg : ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
      ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    {R : Set (ℤ × ℤ)} [DecidablePred (· ∈ R)]
    (sat : ∀ x, ∀ r ∈ f x, x+r ∈ R ↔ x ∈ R)
    {u : ℤ × ℤ} (st : Periodic (fun x => x ∈ R) u) :
    let g := fun x => if x ∈ R then f (x+u) else f x
    ∀ x, 0 ∈ g x ∧ IsCopy P (g x) ∧ ∀ r ∈ g x, ∀ z, z ∈ g (x+r) ↔ r+z ∈ g x := by
  intro g x
  have eq (a) (ha : a ∈ R) : g a = f (a+u) := if_pos ha
  have ne (a) (ha : a ∉ R) : g a = f a := if_neg ha
  by_cases h : x ∈ R
  · rw [eq _ h]
    refine ⟨(leg _).1,(leg _).2.1,fun r hr z => ?_⟩
    have inside : x+r ∈ R := (Iff.of_eq (st (x+r))).mp (by
      rw [add_right_comm]
      exact (sat _ _ hr).mpr ((Iff.of_eq (st x)).mpr h))
    rw [eq _ inside,add_right_comm x r u]
    exact (leg _).2.2 _ hr _
  · rw [ne _ h]
    refine ⟨(leg _).1,(leg _).2.1,fun r hr z => ?_⟩
    rw [ne _ (mt (sat _ _ hr).mp h)]
    exact (leg _).2.2 _ hr _

lemma leading_changes {P : Finset (ℤ × ℤ)} {f : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (leg : ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
      ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (recurs : ∀ S : Finset (ℤ × ℤ), ∃ D : Finset (ℤ × ℤ),
      ∀ t, ∃ v ∈ D, ∀ x ∈ S, f (x+v+t) = f x)
    (aper : ∀ v, v ≠ 0 → ¬ Periodic f v)
    {F : (ℤ × ℤ) →+ ℤ} (nz : ∃ y, F y ≠ 0)
    {R : Set (ℤ × ℤ)} {c d : ℤ} (low : ∀ x, F x < c → x ∈ R)
    (high : ∀ x ∈ R, F x ≤ d) (sat : ∀ x, ∀ r ∈ f x, x+r ∈ R ↔ x ∈ R)
    {v : ℤ × ℤ} (nv : v ≠ 0) (lv : F v = 0) (per : Periodic (fun x => x ∈ R) v) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ n : ℤ, n ≠ 0 → ∃ j : ℤ,
      (∀ x ∈ R, j < F x → f (x+n • (m • v)) = f x) ∧
      ∃ x ∈ R, F x = j ∧ ¬ ∃ u, f (x+n • (m • v)) = (f x).image (· + u) := by
  classical
  let L := (Int.castAddHom ℝ).comp F
  have lzero (x) : L x = 0 ↔ F x = 0 := Int.cast_eq_zero
  have lpos (x) : 0 < L x ↔ 0 < F x := Int.cast_pos
  obtain ⟨K,Y,a,b,bp,_,form,dist,_⟩ := frame_axes F nz
  have inj (x y) (hx : L x = 0) (hy : L y = 0) (eq : K x = K y) : x = y := by
    have l := (lzero x).mp hx
    have r := (lzero y).mp hy
    rw [form,eq] at l
    rw [form] at r
    have ye : Y x = Y y := mul_left_cancel₀ bp.ne' (by omega)
    have dd := dist x y
    simp only [eq,ye,sub_self,abs_eq_max_neg] at dd
    ext <;> omega
  obtain ⟨m,nm,test⟩ := shift_test P inj v ((lzero _).mpr lv)
  refine ⟨m,nm,fun n nn => ?_⟩
  let w := n • (m • v)
  have nw : w ≠ 0 := smul_ne_zero nn (smul_ne_zero nm nv)
  let T := fun j => ∃ x ∈ R, F x = j ∧ f x ≠ f (x+w)
  obtain ⟨p,hp,dp⟩ := interior_changes recurs aper nz low nw
  obtain ⟨j,⟨y,hy,ly,dy⟩,hi⟩ := Int.exists_greatest_of_bdd (P:=T)
    ⟨d,by rintro _ ⟨x,hx,rfl,_⟩;exact high x hx⟩ ⟨_,p,hp,rfl,dp⟩
  have upper (x) (hx : x ∈ R) (above : j < F x) : f (x+w) = f x := by
    by_contra ne
    exact above.not_ge (hi _ ⟨x,hx,rfl,Ne.symm ne⟩)
  refine ⟨j,upper,?_⟩
  by_contra! all
  let g := fun x => if x ∈ R then f (x+w) else f x
  have ok := legal_splice leg sat ((per.zsmul m).zsmul n)
  have shift (f' : (ℤ × ℤ) → Finset (ℤ × ℤ))
      (leg' : ∀ x, 0 ∈ f' x ∧ IsCopy P (f' x) ∧
        ∀ r ∈ f' x, ∀ z, z ∈ f' (x+r) ↔ r+z ∈ f' x) (x) :
      0 ∈ f' (y+x) ∧ IsCopy P (f' (y+x)) ∧
        ∀ r ∈ f' (y+x), ∀ z, z ∈ f' (y+(x+r)) ↔ r+z ∈ f' (y+x) :=
    ⟨(leg' _).1,(leg' _).2.1,fun r hr z => by rw [← add_assoc];exact (leg' _).2.2 _ hr _⟩
  have same (x) (hx : 0 < L x) : f (y+x) = g (y+x) := by
    unfold g
    split
    · rename_i h
      exact (upper _ h (by rw [map_add,ly];exact lt_add_of_pos_right _ ((lpos _).mp hx))).symm
    · rfl
  have tr (x) (hx : L x = 0) : ∃ u, g (y+x) = (f (y+x)).image (· + u) := by
    unfold g
    split
    · rename_i h
      exact all _ h (by rw [map_add,ly,(lzero _).mp hx,add_zero])
    · exact ⟨0,by simp⟩
  have hit : g (y+0) = f (y+n • (m • v)) := by rw [add_zero];exact if_pos hy
  have e := test n (fun x => f (y+x)) (fun x => g (y+x)) (shift _ leg)
    (shift g ok) same tr hit
  rw [hit,add_zero] at e
  exact dy e

/-- A fixed level on one side with no period of its orientation labels. -/
theorem first_level {P : Finset (ℤ × ℤ)} {f : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (leg : ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
      ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (recurs : ∀ S : Finset (ℤ × ℤ), ∃ D : Finset (ℤ × ℤ),
      ∀ t, ∃ v ∈ D, ∀ x ∈ S, f (x+v+t) = f x)
    (aper : ∀ v, v ≠ 0 → ¬ Periodic f v)
    {F : (ℤ × ℤ) →+ ℤ} (nz : ∃ y, F y ≠ 0)
    {R : Set (ℤ × ℤ)} {c d : ℤ} (low : ∀ x, F x < c → x ∈ R)
    (high : ∀ x ∈ R, F x ≤ d) (sat : ∀ x, ∀ r ∈ f x, x+r ∈ R ↔ x ∈ R)
    {v : ℤ × ℤ} (nv : v ≠ 0) (lv : F v = 0) (per : Periodic (fun x => x ∈ R) v)
    {D : Finset (ℤ × ℤ)} (det : ∀ x y,
      (∀ r ∈ D, 0 < F r → f (x+r) = f (y+r)) → ∃ u, f y = (f x).image (· + u)) :
    ∃ (k j : ℤ), k ≠ 0 ∧ ∀ n : ℤ, n ≠ 0 →
      (∀ x ∈ R, j < F x → f (x+n • (k • v)) = f x) ∧
      ∃ x ∈ R, F x = j ∧ ¬ ∃ u, f (x+n • (k • v)) = (f x).image (· + u) := by
  obtain ⟨m,nm,h⟩ := leading_changes leg recurs aper nz low high sat nv lv per
  have ex (n : ℤ) : ∃ j : ℤ, n ≠ 0 →
      (∀ x ∈ R, j < F x → f (x+n • (m • v)) = f x) ∧
      ∃ x ∈ R, F x = j ∧ ¬ ∃ u, f (x+n • (m • v)) = (f x).image (· + u) := by
    by_cases nn : n = 0
    · exact ⟨0,fun no => (no nn).elim⟩
    obtain ⟨j,hj⟩ := h n nn
    exact ⟨j,fun _ => hj⟩
  choose J spec using ex
  obtain ⟨b,_,bd⟩ := PolyPatch.bound D F
  have lower (n : ℤ) (ne : n ≠ 0) : c-b ≤ J n := by
    obtain ⟨fix',x,_,eq,change⟩ := spec n ne
    by_contra! l
    apply change
    apply det
    intro r hr pos
    have hh := bd r hr
    have mem : x+r ∈ R := low _ (by rw [map_add,eq];omega)
    rw [add_right_comm x _ r]
    exact (fix' _ mem (by rw [map_add,eq];omega)).symm
  let T := fun j => ∃ n : ℤ, n ≠ 0 ∧ J n = j
  obtain ⟨j,⟨k,nk,rfl⟩,minimal⟩ := Int.exists_least_of_bdd (P:=T)
    ⟨c-b,by rintro _ ⟨l,e,rfl⟩;exact lower _ e⟩ ⟨_,1,one_ne_zero,rfl⟩
  refine ⟨k*m,J k,mul_ne_zero nk nm,fun n nn => ?_⟩
  have fixed (x) (hx : x ∈ R) (top : J k < F x) : f (x+n • ((k*m) • v)) = f x := by
    let w := (k*m) • v
    have rep : Periodic (fun i : ℤ => f (x+i • w)) 1 := by
      intro i
      have mem : x+i • w ∈ R := (Iff.of_eq (((per.zsmul (k*m)).zsmul i) x)).mpr hx
      have up : J k < F (x+i • w) := by
        rw [map_add,map_zsmul,show F w = 0 by unfold w;rw [map_zsmul,lv,smul_zero],
          smul_zero,add_zero]
        exact top
      change f (x+(i+1) • w) = _
      rw [add_smul,one_smul,← add_assoc]
      have s := (spec k nk).1 _ mem up
      rw [← mul_smul k m] at s
      exact s
    simpa [w] using (rep.zsmul n) 0
  refine ⟨fixed,?_⟩
  obtain ⟨x,hx,fx,ne⟩ := (spec (n*k) (mul_ne_zero nn nk)).2
  rw [mul_smul n k,← mul_smul k m] at ne
  refine ⟨x,hx,le_antisymm ?_ (fx.symm ▸ minimal _ ⟨n*k,mul_ne_zero nn nk,rfl⟩),ne⟩
  by_contra! q
  exact ne ⟨0,by simpa using fixed _ hx q⟩

lemma covers_columns {ψ : ℤ → ℤ} (zero : ψ 0 = 0) (order : StrictMono ψ) (z : ℤ) :
    ∃ i, ψ i ≤ z ∧ z < ψ (i+1) := by
  have plus (i : ℕ) : (i : ℤ) ≤ ψ i := by
    induction i with
    | zero => simp [zero]
    | succ i ih =>
      have h := order (show (i : ℤ) < i+1 by omega)
      rw [Nat.cast_succ]
      omega
  have minus (i : ℕ) : ψ (-i) ≤ -(i : ℤ) := by
    induction i with
    | zero => simp [zero]
    | succ i ih =>
      have h := order (show -((i : ℤ)+1) < -i by omega)
      rw [Nat.cast_succ]
      omega
  obtain ⟨i,le,hi⟩ := Int.exists_greatest_of_bdd (P:=fun i => ψ i ≤ z)
    ⟨z.natAbs,fun _ e => order.le_iff_le.mp (e.trans (le_trans (by omega) (plus z.natAbs)))⟩
    ⟨-(z.natAbs : ℤ),(minus z.natAbs).trans (by omega)⟩
  exact ⟨i,le,lt_of_not_ge (fun h => by have := hi _ h;omega)⟩

/-! The leading row. Consecutive boundary contacts are in a common
tile of at least one of the two tilings. -/

lemma line_sites {M : Set (ℤ × ℤ)} (zero : 0 ∈ M)
    {X : (ℤ × ℤ) →+ ℤ} (inj : ∀ x ∈ M, ∀ y ∈ M, X x = X y → x = y)
    (below : ∀ i : ℤ, ∃ x ∈ M, X x < i) (above : ∀ i : ℤ, ∃ x ∈ M, i < X x) :
    ∃ s : ℤ → (ℤ × ℤ), s 0 = 0 ∧ (∀ i, s i ∈ M) ∧
      StrictMono (fun i => X (s i)) ∧ ∀ x ∈ M, ∃ i, s i = x := by
  let adj := fun x y : ↥M => X x < X y ∧ ∀ z ∈ M, X x < X z → X y ≤ X z
  have up (x : ↥M) : ∃ y, adj x y := by
    let T := fun i => X x < i ∧ ∃ z ∈ M, X z = i
    obtain ⟨p,hp,t⟩ := above (X x)
    obtain ⟨_,⟨a,y,hy,rfl⟩,m⟩ := Int.exists_least_of_bdd (P:=T)
      ⟨X x,fun _ h => h.1.le⟩ ⟨_,t,p,hp,rfl⟩
    exact ⟨⟨y,hy⟩,a,fun z hz l => m _ ⟨l,z,hz,rfl⟩⟩
  have down (x : ↥M) : ∃ y, adj y x := by
    let T := fun i => i < X x ∧ ∃ z ∈ M, X z = i
    obtain ⟨p,hp,t⟩ := below (X x)
    obtain ⟨_,⟨a,y,hy,rfl⟩,m⟩ := Int.exists_greatest_of_bdd (P:=T)
      ⟨X x,fun _ h => h.1.le⟩ ⟨_,t,p,hp,rfl⟩
    exact ⟨⟨y,hy⟩,a,fun z hz l => le_of_not_gt (fun r => l.not_ge (m _ ⟨r,z,hz,rfl⟩))⟩
  choose n hn using up
  choose p hp using down
  let o : ↥M := ⟨0,zero⟩
  let t : ℤ → ↥M
    | .ofNat i => n^[i] o
    | .negSucc i => p^[i+1] o
  have good (i : ℤ) : adj (t i) (t (i+1)) := by
    cases i with
    | ofNat i =>
      change adj (n^[i] o) (n^[i+1] o)
      rw [iterate_succ_apply']
      exact hn _
    | negSucc i =>
      have q : t (Int.negSucc i + 1) = p^[i] o := by
        cases i with
        | zero => rfl
        | succ j => rfl
      rw [q]
      change adj (p^[i+1] o) _
      rw [iterate_succ_apply']
      exact hp _
  let s := fun i => (t i).val
  have order : StrictMono (fun i => X (s i)) := strictMono_int_of_lt_succ fun i => (good i).1
  refine ⟨s,rfl,fun _ => (t _).property,order,fun x hx => ?_⟩
  obtain ⟨i,le,lt⟩ := covers_columns (by rw [show s 0 = 0 by rfl,map_zero]) order (X x)
  exact ⟨i,inj _ (t i).property _ hx (le_antisymm le (le_of_not_gt fun h =>
    lt.not_ge ((good i).2 x hx h)))⟩

lemma fills_interval {P : Finset (ℤ × ℤ)} (poly : IsPolyomino P)
    {X Y L : (ℤ × ℤ) →+ ℤ} {a b : ℤ} (bp : 0 < b)
    (form : ∀ x, L x = a*X x+b*Y x)
    (dist : ∀ x y : ℤ × ℤ, |X x-X y|+|Y x-Y y| = |x.1-y.1|+|x.2-y.2|)
    (diam : ∀ x y : ℤ × ℤ, max |X x-X y| |Y x-Y y| = max |x.1-y.1| |x.2-y.2|)
    {f : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (leg : ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
      ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    {p q z : ℤ × ℤ} (mem : q-p ∈ f p)
    (pp : L p = 0) (pq : L q = 0) (pz : L z = 0)
    (lo : X p ≤ X z) (hi : X z ≤ X q)
    (lp : ∀ r ∈ f p, L (p+r) ≤ 0) (lz : ∀ r ∈ f z, L (z+r) ≤ 0) :
    z-p ∈ f p := by
  rcases hi.eq_or_lt with eq|lt
  · rw [form] at pq pz
    rw [eq] at pz
    have ey : Y z = Y q := mul_left_cancel₀ bp.ne' (by omega)
    have d := dist z q
    simp only [eq,ey,sub_self,abs_eq_max_neg] at d
    have e : z = q := by ext <;> omega
    rwa [e]
  let A := (f p).image (p + ·)
  let C := (f z).image (z + ·)
  have pa : p ∈ A := by simpa [A] using mem_image_of_mem (p + ·) (leg p).1
  have qa : q ∈ A := by simpa [A] using mem_image_of_mem (p + ·) mem
  have zc : z ∈ C := by simpa [C] using mem_image_of_mem (z + ·) (leg z).1
  by_contra bad
  have az : z ∉ A := by
    intro h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact bad (by simpa using hr)
  have c (x) := (leg x).2.2
  have dc : Disjoint A C := by
    refine disjoint_left.mpr fun {t} ta tc => ?_
    have et : A = C := (PolyPatch.tile_eq c ta).trans (PolyPatch.tile_eq c tc).symm
    exact az (et.symm ▸ zc)
  refine no_escape poly (PolyPatch.offset_copy (leg p).2.1 p)
    (PolyPatch.offset_copy (leg z).2.1 z) dc dist diam bp form ?_ ?_ pa qa pp pq lo lt
    (by rw [pz,zero_add];exact bp) zc az .refl
  · intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    exact lp r hr
  · intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    exact lz r hr

lemma mark_change {f : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (coh : ∀ x, ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    {x y} (r : y-x ∈ f x) : f y = (f x).image (· + (x-y)) := by
  ext z
  have e := coh _ _ r z
  rw [add_sub_cancel] at e
  rw [e,mem_image]
  constructor
  · exact fun h => ⟨_,h,by abel⟩
  · rintro ⟨a,ha,rfl⟩
    rwa [show y-x+(a+(x-y)) = a by abel]

lemma tangent_trans {L : (ℤ × ℤ) →+ ℤ} {A B C : Finset (ℤ × ℤ)}
    (p : ∃ u, L u = 0 ∧ B = A.image (· + u))
    (q : ∃ u, L u = 0 ∧ C = B.image (· + u)) :
    ∃ u, L u = 0 ∧ C = A.image (· + u) := by
  obtain ⟨u,hu,eu⟩ := p
  obtain ⟨v,hv,ev⟩ := q
  exact ⟨u+v,by rw [map_add,hu,hv,zero_add],
    by rw [ev,eu,image_image];simp [Function.comp_def,add_assoc]⟩

lemma tangent_symm {L : (ℤ × ℤ) →+ ℤ} {A B : Finset (ℤ × ℤ)}
    (p : ∃ u, L u = 0 ∧ B = A.image (· + u)) :
    ∃ u, L u = 0 ∧ A = B.image (· + u) := by
  obtain ⟨u,hu,eu⟩ := p
  exact ⟨-u,by rw [map_neg,hu,neg_zero],by rw [eu,image_image];simp [Function.comp_def]⟩

lemma gap_rules {P : Finset (ℤ × ℤ)} (poly : IsPolyomino P)
    {X Y L : (ℤ × ℤ) →+ ℤ} {a b : ℤ} (bp : 0 < b)
    (form : ∀ x, L x = a*X x+b*Y x)
    (dist : ∀ x y : ℤ × ℤ, |X x-X y|+|Y x-Y y| = |x.1-y.1|+|x.2-y.2|)
    (diam : ∀ x y : ℤ × ℤ, max |X x-X y| |Y x-Y y| = max |x.1-y.1| |x.2-y.2|)
    {f : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (leg : ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
      ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    {M : Set (ℤ × ℤ)} (top : ∀ x ∈ M, L x = 0 ∧ ∀ r ∈ f x, L (x+r) ≤ 0)
    (sat : ∀ x ∈ M, ∀ r ∈ f x, L r = 0 → x+r ∈ M)
    {x y} (hx : x ∈ M) (hy : y ∈ M) (lt : X x < X y)
    (first : ∀ z ∈ M, X x < X z → X y ≤ X z) :
    (∀ r ∈ f x, L r = 0 → 0 < X r → X (y-x) ≤ X r ∧ y-x ∈ f x) ∧
    (∀ r ∈ f y, L r = 0 → X r < 0 → y-x ∈ f x) := by
  obtain ⟨lx,bx⟩ := top x hx
  obtain ⟨ly,by'⟩ := top y hy
  constructor
  · intro r hr lr pos
    have h := first _ (sat _ hx _ hr lr) (by rw [map_add];omega)
    refine ⟨by rw [map_add] at h;rw [map_sub];omega,?_⟩
    exact fills_interval poly bp form dist diam leg
      (q:=x+r) (by simpa using hr) lx (by rw [map_add,lx,lr,add_zero]) ly lt.le h bx by'
  · intro r hr lr neg
    have z := sat _ hy _ hr lr
    have h : X (y+r) ≤ X x := le_of_not_gt (fun e => by
      have s := first _ z e
      rw [map_add] at s
      omega)
    have m : y-(y+r) ∈ f (y+r) := (leg y).2.2 _ hr _ |>.mpr (by simpa using (leg y).1)
    have n := fills_interval poly bp form dist diam leg m (top _ z).1 ly lx h lt.le
      (top _ z).2 bx
    have k := ((leg _).2.2 _ n (y-x)).mpr (by rwa [show x-(y+r)+(y-x) = y-(y+r) by abel])
    rwa [add_sub_cancel] at k

lemma same_successor {L X : (ℤ × ℤ) →+ ℤ}
    (inj : ∀ v, L v = 0 → X v = 0 → v = 0)
    {f g : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (cf : ∀ x, ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (cg : ∀ x, ∀ r ∈ g x, ∀ z, z ∈ g (x+r) ↔ r+z ∈ g x)
    {p q x y} (zq : 0 ∈ f q) (zy : 0 ∈ g y)
    (l : L (q-p) = 0) (r : L (y-x) = 0) (a : 0 < X (q-p)) (b : 0 < X (y-x))
    (fa : (∀ u ∈ f p, L u = 0 → 0 < X u → X (q-p) ≤ X u ∧ q-p ∈ f p) ∧
      (∀ u ∈ f q, L u = 0 → X u < 0 → q-p ∈ f p))
    (gb : (∀ u ∈ g x, L u = 0 → 0 < X u → X (y-x) ≤ X u ∧ y-x ∈ g x) ∧
      (∀ u ∈ g y, L u = 0 → X u < 0 → y-x ∈ g x))
    (tr : ∃ u, L u = 0 ∧ g y = (f q).image (· + u))
    (eq : f p = g x) : f q = g y ∧ (q-p ∈ f p → q-p = y-x) := by
  by_cases m : q-p ∈ f p
  · obtain ⟨le,ng⟩ := gb.1 _ (eq ▸ m) l a
    obtain ⟨ge,_⟩ := fa.1 _ (eq.symm ▸ ng) r b
    have e : q-p = y-x := sub_eq_zero.mp (inj _ (by rw [map_sub,l,r,sub_zero])
      (by rw [map_sub];omega))
    refine ⟨?_,fun _ => e⟩
    rw [mark_change cf m,mark_change cg ng,eq,show p-q = x-y by rw [← neg_sub q p,e,neg_sub]]
  · have n : y-x ∉ g x := fun t => m (fa.1 _ (eq.symm ▸ t) r b).2
    obtain ⟨u,lu,e⟩ := tr
    have ug : u ∈ g y := by rw [e];simpa using mem_image_of_mem (· + u) zq
    have uf : -u ∈ f q := by
      rw [e,mem_image] at zy
      obtain ⟨v,hv,h⟩ := zy
      rwa [← eq_neg_of_add_eq_zero_left h]
    have i := le_of_not_gt (fun pos => m (fa.2 _ uf (by rw [map_neg,lu,neg_zero]) pos))
    have j := le_of_not_gt (fun neg => n (gb.2 _ ug lu neg))
    rw [map_neg] at i
    have ue := inj u lu (by omega)
    exact ⟨by simpa [ue] using e.symm,fun t => (m t).elim⟩

lemma compare_steps {P : Finset (ℤ × ℤ)} (poly : IsPolyomino P)
    {X Y L : (ℤ × ℤ) →+ ℤ} {a b : ℤ} (bp : 0 < b)
    (form : ∀ x, L x = a*X x+b*Y x)
    (dist : ∀ x y : ℤ × ℤ, |X x-X y|+|Y x-Y y| = |x.1-y.1|+|x.2-y.2|)
    (diam : ∀ x y : ℤ × ℤ, max |X x-X y| |Y x-Y y| = max |x.1-y.1| |x.2-y.2|)
    (inj : ∀ v, L v = 0 → X v = 0 → v = 0)
    {M : Set (ℤ × ℤ)} {s : ℤ → (ℤ × ℤ)}
    (mem : ∀ i, s i ∈ M) (order : StrictMono (fun i => X (s i)))
    (onto : ∀ x ∈ M, ∃ i, s i = x)
    {f g : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (legf : ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
      ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (legg : ∀ x, 0 ∈ g x ∧ IsCopy P (g x) ∧
      ∀ r ∈ g x, ∀ z, z ∈ g (x+r) ↔ r+z ∈ g x)
    (topf : ∀ x ∈ M, L x = 0 ∧ ∀ r ∈ f x, L (x+r) ≤ 0)
    (topg : ∀ x ∈ M, L x = 0 ∧ ∀ r ∈ g x, L (x+r) ≤ 0)
    (satf : ∀ x ∈ M, ∀ r ∈ f x, L r = 0 → x+r ∈ M)
    (satg : ∀ x ∈ M, ∀ r ∈ g x, L r = 0 → x+r ∈ M)
    (tr : ∀ i j, ∃ u, L u = 0 ∧ g (s j) = (f (s i)).image (· + u))
    {i j : ℤ} (e : f (s i) = g (s j)) :
    (f (s (i+1)) = g (s (j+1)) ∧
      (s (i+1)-s i ∈ f (s i) → s (i+1)-s i = s (j+1)-s j)) ∧
      f (s (i-1)) = g (s (j-1)) := by
  have cf (x) := (legf x).2.2
  have cg (x) := (legg x).2.2
  have z i := (topf _ (mem i)).1
  have p (i : ℤ) : X (s i) < X (s (i+1)) := order (show i < i+1 by omega)
  have one (i : ℤ) : ∀ x ∈ M, X (s i) < X x → X (s (i+1)) ≤ X x := by
    intro x hx h
    obtain ⟨l,rfl⟩ := onto _ hx
    have t := order.lt_iff_lt.mp h
    exact order.monotone (show i+1 ≤ l by omega)
  have q (i : ℤ) : (-X) (s i) < (-X) (s (i-1)) :=
    neg_lt_neg (order (show i-1 < i by omega))
  have two (i : ℤ) : ∀ x ∈ M, (-X) (s i) < (-X) x → (-X) (s (i-1)) ≤ (-X) x := by
    intro x hx h
    obtain ⟨l,rfl⟩ := onto _ hx
    have t := order.lt_iff_lt.mp (neg_lt_neg_iff.mp h)
    exact neg_le_neg (order.monotone (show l ≤ i-1 by omega))
  have backwards (x) : L x = (-a)*(-X) x+b*Y x := by
    rw [form,AddMonoidHom.neg_apply,neg_mul_neg]
  have dst (x y) : |(-X) x-(-X) y|+|Y x-Y y| = |x.1-y.1|+|x.2-y.2| := by
    rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_sub_neg,abs_sub_comm]
    exact dist _ _
  have dia (x y) : max |(-X) x-(-X) y| |Y x-Y y| = max |x.1-y.1| |x.2-y.2| := by
    rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_sub_neg,abs_sub_comm]
    exact diam _ _
  constructor
  · exact same_successor inj cf cg (legf _).1 (legg _).1
      (by rw [map_sub,z,z,sub_zero]) (by rw [map_sub,z,z,sub_zero])
      (by rw [map_sub];exact sub_pos.mpr (p i)) (by rw [map_sub];exact sub_pos.mpr (p j))
      (gap_rules poly bp form dist diam legf topf satf (mem i) (mem _) (p i) (one i))
      (gap_rules poly bp form dist diam legg topg satg (mem j) (mem _) (p j) (one j))
      (tr _ _) e
  · have ni : ∀ v, L v = 0 → (-X) v = 0 → v = 0 :=
      fun v h t => inj v h (neg_eq_zero.mp t)
    exact (same_successor ni cf cg (legf _).1 (legg _).1
      (by rw [map_sub,z,z,sub_zero]) (by rw [map_sub,z,z,sub_zero])
      (by rw [map_sub];exact sub_pos.mpr (q i)) (by rw [map_sub];exact sub_pos.mpr (q j))
      (gap_rules poly bp backwards dst dia legf topf satf (mem i) (mem _) (q i) (two i))
      (gap_rules poly bp backwards dst dia legg topg satg (mem j) (mem _) (q j) (two j))
      (tr _ _) e).1

lemma carry_match {α : Type} {f g : ℤ → α}
    (rule : ∀ i j, f i = g j → f (i+1) = g (j+1) ∧ f (i-1) = g (j-1))
    {m : ℤ} (start : f 0 = g m) (i) : f i = g (i+m) := by
  induction i using Int.induction_on with
  | zero => simpa using start
  | succ i ih =>
    rw [add_right_comm]
    exact (rule _ _ ih).1
  | pred i ih =>
    rw [sub_add_eq_add_sub]
    exact (rule _ _ ih).2

lemma straddling {P : Finset (ℤ × ℤ)} (poly : IsPolyomino P)
    {X Y L : (ℤ × ℤ) →+ ℤ} {a b : ℤ} (bp : 0 < b)
    (form : ∀ x, L x = a*X x+b*Y x)
    (dist : ∀ x y : ℤ × ℤ, |X x-X y|+|Y x-Y y| = |x.1-y.1|+|x.2-y.2|)
    (diam : ∀ x y : ℤ × ℤ, max |X x-X y| |Y x-Y y| = max |x.1-y.1| |x.2-y.2|)
    (inj : ∀ v, L v = 0 → X v = 0 → v = 0)
    {f g : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (legf : ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
      ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (legg : ∀ x, 0 ∈ g x ∧ IsCopy P (g x) ∧
      ∀ r ∈ g x, ∀ z, z ∈ g (x+r) ↔ r+z ∈ g x)
    (same : ∀ x, 0 < L x → f x = g x)
    (tan : ∀ x, L x = 0 → ∃ u, L u = 0 ∧ g x = (f x).image (· + u))
    {v : ℤ × ℤ} (nv : v ≠ 0) (lv : L v = 0)
    (diff : ∀ k : ℤ, f (k • v) ≠ g (k • v)) :
    let M := {x | L x = 0 ∧ f x ≠ g x}
    (∀ x, L x = 0 → (x ∈ M ↔ ¬ ∃ r ∈ f x, 0 < L (x+r))) ∧
      ∃ s : ℤ → (ℤ × ℤ), s 0 = 0 ∧ (∀ i, s i ∈ M) ∧
        StrictMono (fun i => X (s i)) ∧ (∀ x ∈ M, ∃ i, s i = x) ∧
        ∀ i, s (i+1)-s i ∈ f (s i) ∨ s (i+1)-s i ∈ g (s i) := by
  intro M
  have zf (x) := (legf x).1
  have zg (x) := (legg x).1
  have cf (x) := (legf x).2.2
  have cg (x) := (legg x).2.2
  have bf (x) (bad : f x ≠ g x) (r) (hr : r ∈ f x) : L (x+r) ≤ 0 :=
    le_of_not_gt fun e => mismatch_tile zf cf cg bad _ hr (same _ e)
  have bg (x) (bad : f x ≠ g x) (r) (hr : r ∈ g x) : L (x+r) ≤ 0 :=
    le_of_not_gt fun e => mismatch_tile zg cg cf (Ne.symm bad) _ hr (same _ e).symm
  have ic (x) (hx : x ∈ M) (y) (hy : y ∈ M) (e : X x = X y) : x = y :=
    sub_eq_zero.mp (inj _ (by rw [map_sub,hx.1,hy.1,sub_zero]) (by rw [map_sub,e,sub_self]))
  have dm (k : ℤ) : k • v ∈ M := ⟨by rw [map_zsmul,lv,smul_zero],diff k⟩
  have n : X v ≠ 0 := fun h => nv (inj _ lv h)
  have lm (j : ℤ) : ∃ x ∈ M, X x < j := by
    obtain ⟨k,h⟩ := low_point n (j-1)
    exact ⟨_,dm k,by omega⟩
  have hm (j : ℤ) : ∃ x ∈ M, j < X x := by
    obtain ⟨k,h⟩ := low_point n (-j-1)
    exact ⟨_,dm (-k),by rw [neg_smul,map_neg];omega⟩
  have cross := crossing_tile zf zg cf cg inj tan nv lv diff
  constructor
  · intro x hx
    refine ⟨fun h => fun q => h.2 (all_high legf cg same x q),fun low => ⟨hx,?_⟩⟩
    have lx (r) (hr : r ∈ f x) : L (x+r) ≤ 0 := le_of_not_gt fun e => low ⟨r,hr,e⟩
    have ly (r) (hr : r ∈ g x) : L (x+r) ≤ 0 := by
      by_contra! pos
      have eq := all_high legg cf (fun a h => (same a h).symm) x ⟨_,hr,pos⟩
      exact low ⟨_,eq ▸ hr,pos⟩
    obtain ⟨p,hp,l,bad,r,hr,hq,right⟩ := cross (X x)
    rcases hr with j|j
    · have k := fills_interval poly bp form dist diam legf (q:=p+r) (by simpa using j)
        hp hq hx l right.le (bf _ bad) lx
      simpa using mismatch_tile zf cf cg bad _ k
    · have k := fills_interval poly bp form dist diam legg (q:=p+r) (by simpa using j)
        hp hq hx l right.le (bg _ bad) ly
      simpa using Ne.symm (mismatch_tile zg cg cf (Ne.symm bad) _ k)
  · have mz : 0 ∈ M := by simpa using dm 0
    obtain ⟨s,z,mem,order,onto⟩ := line_sites mz ic lm hm
    refine ⟨s,z,mem,order,onto,fun i => ?_⟩
    obtain ⟨p,hp,l,bad,r,hr,hq,right⟩ := cross (X (s i))
    have right' : X (s (i+1)) ≤ X (p+r) := by
      have de : f (p+r) ≠ g (p+r) := by
        rcases hr with j|j
        · exact mismatch_tile zf cf cg bad _ j
        exact Ne.symm (mismatch_tile zg cg cf (Ne.symm bad) _ j)
      obtain ⟨j,e⟩ := onto _ ⟨hq,de⟩
      rw [← e] at right ⊢
      have t := order.lt_iff_lt.mp right
      exact order.monotone (by omega : i+1 ≤ j)
    have step : X (s i) < X (s (i+1)) := order (show i < i+1 by omega)
    have mi := mem i
    have mj := mem (i+1)
    rcases hr with j|j
    · have t := fills_interval poly bp form dist diam legf (q:=p+r) (by simpa using j)
        hp hq mi.1 l right.le (bf _ bad) (bf _ mi.2)
      have u := fills_interval poly bp form dist diam legf (q:=p+r) (by simpa using j)
        hp hq mj.1 (l.trans step.le) right' (bf _ bad) (bf _ mj.2)
      have m := (cf _ _ t (s (i+1)-s i)).mpr (by rwa [show s i-p+(s (i+1)-s i) = s (i+1)-p by abel])
      exact .inl (by simpa using m)
    · have t := fills_interval poly bp form dist diam legg (q:=p+r) (by simpa using j)
        hp hq mi.1 l right.le (bg _ bad) (bg _ mi.2)
      have u := fills_interval poly bp form dist diam legg (q:=p+r) (by simpa using j)
        hp hq mj.1 (l.trans step.le) right' (bg _ bad) (bg _ mj.2)
      have m := (cg _ _ t (s (i+1)-s i)).mpr (by rwa [show s i-p+(s (i+1)-s i) = s (i+1)-p by abel])
      exact .inr (by simpa using m)

/-- If a periodic sequence could change under a shift only from one value,
then it is invariant under that shift. -/
lemma closed_cycle {α : Type} {h : ℤ → α} {d k : ℤ} (dp : 0 < d)
    (period : Periodic h d)
    (rule : ∀ i j, h (i+k) ≠ h i → h (j+k) ≠ h j → h i = h j) :
    Periodic h k := by
  intro i
  by_contra ne
  have stay (n : ℕ) : h (i+k+n*k) = h (i+k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      by_cases change : h (i+k+n*k+k) = h (i+k+n*k)
      · exact change.trans ih
      exact (ne (ih.symm.trans (rule _ _ change ne))).elim
  have q := stay (d-1).toNat
  rw [Int.toNat_of_nonneg (by omega),show i+k+(d-1)*k = i+k*d by ring] at q
  exact ne (q.symm.trans (period.int_mul k i))

lemma carry_affine {s : ℤ → (ℤ × ℤ)} (zero : s 0 = 0)
    {k : ℤ} (p : Periodic (fun i => s (i+1)-s i) k) (i) :
    s (i+k) = s i+s k := by
  have e (n) : s (n+1+k)-s (n+k) = s (n+1)-s n := by
    rw [add_right_comm]
    exact p n
  induction i using Int.induction_on with
  | zero => simp [zero]
  | succ i ih =>
    have r := e i
    rw [ih] at r
    rw [sub_eq_iff_eq_add] at r
    rw [r]
    abel
  | pred i ih =>
    have r := e (-i-1)
    rw [sub_add_cancel,ih] at r
    have t := sub_eq_sub_iff_add_eq_add.mp r
    rw [add_assoc,add_left_cancel_iff,add_comm] at t
    exact t.symm

lemma contact_period {α : Type} {F : ℤ → α} (occ : ∃ i, i ≠ 0 ∧ F i = F 0)
    (rep : ∀ i, F i = F 0 → Periodic F i) :
    ∃ d, 0 < d ∧ Periodic F d ∧ ∀ i, F i = F 0 → d ∣ i := by
  have ex : ∃ i, 0 < i ∧ Periodic F i := by
    obtain ⟨i,ne,hit⟩ := occ
    rcases lt_or_gt_of_ne ne with neg|pos
    · exact ⟨-i,neg_pos.mpr neg,(rep _ hit).neg⟩
    exact ⟨i,pos,rep _ hit⟩
  obtain ⟨d,⟨dp,per⟩,best⟩ := Int.exists_least_of_bdd
    (P:=fun i => 0 < i ∧ Periodic F i) ⟨0,fun _ h => h.1.le⟩ ex
  refine ⟨d,dp,per,fun i hi => ?_⟩
  have t : Periodic F (i%d) := by
    rw [Int.emod_def,mul_comm d]
    intro x
    rw [sub_eq_add_neg,← add_assoc,show F (x+i+-((i/d)*d)) = F (x+i) from
      (by simpa using (per.int_mul (i/d)).neg (x+i))]
    exact rep _ hi _
  have a := Int.emod_nonneg i dp.ne'
  have b := Int.emod_lt_of_pos i dp
  exact Int.dvd_of_emod_eq_zero (a.eq_or_lt.elim Eq.symm
    (fun pos => (b.not_ge (best _ ⟨pos,t⟩)).elim))

lemma label_cycle {α β : Type} {F G : ℤ → α} {k d : ℤ}
    (dp : 0 < d) (per : Periodic F d) (align : ∀ i, G i = F (i+k))
    (equal : ∀ i j, F i = F j ↔ G i = G j)
    {A B : ℤ → Prop} (cross : ∀ i, A i ∨ B i)
    (endB : ∀ i j, ¬ B i → ¬ B j → G i = G j)
    {h : ℤ → β}
    (ff : ∀ i j, F i = F j → A i → h i = h j)
    (gg : ∀ i j, G i = G j → B i → h i = h j)
    (gf : ∀ i j, G i = F j → B i → h i = h j) :
    Periodic h d ∧ Periodic h k := by
  have hF (i j) (e : F i = F j) : h i = h j :=
    (cross i).elim (ff i j e) (gg i j ((equal i j).mp e))
  have p : Periodic h d := fun i => hF _ _ (per i)
  refine ⟨p,closed_cycle dp p ?_⟩
  intro i j ne diff
  exact hF _ _ ((equal i j).mpr (endB i j (fun e => ne (gf _ _ (align i) e).symm)
    (fun e => diff (gf _ _ (align j) e).symm)))

lemma row_equivalences {P : Finset (ℤ × ℤ)} (poly : IsPolyomino P)
    {X Y L : (ℤ × ℤ) →+ ℤ} {a b : ℤ} (bp : 0 < b)
    (form : ∀ x, L x = a*X x+b*Y x)
    (dist : ∀ x y : ℤ × ℤ, |X x-X y|+|Y x-Y y| = |x.1-y.1|+|x.2-y.2|)
    (diam : ∀ x y : ℤ × ℤ, max |X x-X y| |Y x-Y y| = max |x.1-y.1| |x.2-y.2|)
    (inj : ∀ v, L v = 0 → X v = 0 → v = 0)
    {M : Set (ℤ × ℤ)} {s : ℤ → (ℤ × ℤ)}
    (zero : s 0 = 0) (mem : ∀ i, s i ∈ M) (order : StrictMono (fun i => X (s i)))
    (onto : ∀ x ∈ M, ∃ i, s i = x)
    {f g : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (legf : ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
      ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (legg : ∀ x, 0 ∈ g x ∧ IsCopy P (g x) ∧
      ∀ r ∈ g x, ∀ z, z ∈ g (x+r) ↔ r+z ∈ g x)
    (topf : ∀ x ∈ M, L x = 0 ∧ ∀ r ∈ f x, L (x+r) ≤ 0)
    (topg : ∀ x ∈ M, L x = 0 ∧ ∀ r ∈ g x, L (x+r) ≤ 0)
    (satf : ∀ x ∈ M, ∀ r ∈ f x, L r = 0 → x+r ∈ M)
    (satg : ∀ x ∈ M, ∀ r ∈ g x, L r = 0 → x+r ∈ M)
    (tr : ∀ i, ∃ u, L u = 0 ∧ g (s i) = (f (s i)).image (· + u))
    (cross : ∀ i, s (i+1)-s i ∈ f (s i) ∨ s (i+1)-s i ∈ g (s i))
    {v : ℤ × ℤ} (nv : v ≠ 0) (mv : v ∈ M) (fv : f v = f 0) :
    ∃ d k : ℤ, 0 < d ∧ s k ∈ f 0 ∧ Periodic (fun i => f (s i)) d ∧
      (∀ i, f (s i) = f 0 → d ∣ i) ∧ (∀ i, g (s i) = f (s (i+k))) ∧
      (∀ i, ∃ u, L u = 0 ∧ f (s i) = (f 0).image (· + u)) ∧
      (∀ i, s (i+d) = s i+s d) ∧ (∀ i, s (i+k) = s i+s k) ∧
      ∀ H : ℤ → Prop, (∀ i j, s (i+1)-s i = s (j+1)-s j →
        ((s (i+1)-s i ∈ f (s i) ∧ f (s i) = f (s j)) ∨
         (s (i+1)-s i ∈ g (s i) ∧ (g (s i) = g (s j) ∨ g (s i) = f (s j)))) →
        H i = H j) → Periodic H d ∧ Periodic H k := by
  have cf (x) := (legf x).2.2
  have cg (x) := (legg x).2.2
  have z i := (topf _ (mem i)).1
  have neighbor (i) : ∃ u, L u = 0 ∧ f (s (i+1)) = (f (s i)).image (· + u) := by
    have t : L (s i-s (i+1)) = 0 := by rw [map_sub,z,z,sub_zero]
    rcases cross i with m|m
    · exact ⟨_,t,mark_change cf m⟩
    · exact tangent_trans (tr i) (tangent_trans ⟨_,t,mark_change cg m⟩ (tangent_symm (tr (i+1))))
  have af (i) : ∃ u, L u = 0 ∧ f (s i) = (f 0).image (· + u) := by
    induction i using Int.induction_on with
    | zero => exact ⟨0,map_zero _,by simp [zero]⟩
    | succ i ih => exact tangent_trans ih (neighbor _)
    | pred i ih =>
      have q := neighbor (-i-1)
      rw [sub_add_cancel] at q
      exact tangent_trans ih (tangent_symm q)
  have ag i := tangent_trans (af i) (tr i)
  have ff := @compare_steps P poly X Y L a b bp form dist diam inj M s mem order onto
    f f legf legf topf topf satf satf (fun i j => tangent_trans (tangent_symm (af i)) (af j))
  have gg := @compare_steps P poly X Y L a b bp form dist diam inj M s mem order onto
    g g legg legg topg topg satg satg (fun i j => tangent_trans (tangent_symm (ag i)) (ag j))
  have gf := @compare_steps P poly X Y L a b bp form dist diam inj M s mem order onto
    g f legg legf topg topf satg satf (fun i j => tangent_trans (tangent_symm (ag i)) (af j))
  obtain ⟨u,lu,eu⟩ := tr 0
  have back : -u ∈ f (s 0) := by
    have h := (legg (s 0)).1
    rw [eu,mem_image] at h
    obtain ⟨w,hw,e⟩ := h
    rwa [← eq_neg_of_add_eq_zero_left e]
  obtain ⟨k,ek⟩ := onto _ (satf _ (mem 0) _ back (by rw [map_neg,lu,neg_zero]))
  have start : g (s 0) = f (s k) := by
    rw [eu,ek,mark_change cf (show s 0+-u-s 0 ∈ f (s 0) by simpa)]
    simp
  have align : ∀ i, g (s i) = f (s (i+k)) :=
    carry_match (f:=fun i => g (s i)) (g:=fun i => f (s i))
      (fun _ _ e => ⟨(gf e).1.1,(gf e).2⟩) start
  have chain {i j} (e : f (s i) = f (s j)) (n : ℤ) : f (s (i+n)) = f (s (j+n)) := by
    induction n using Int.induction_on with
    | zero => simpa using e
    | succ n ih => rw [← add_assoc,← add_assoc];exact (ff ih).1.1
    | pred n ih => rw [← add_sub_assoc,← add_sub_assoc];exact (ff ih).2
  have equal (i j) : f (s i) = f (s j) ↔ g (s i) = g (s j) := by
    rw [align,align]
    exact ⟨fun e => chain e k,fun e => by simpa using chain e (-k)⟩
  obtain ⟨n,en⟩ := onto _ mv
  have nn : n ≠ 0 := fun h => nv (en.symm.trans (h ▸ zero))
  obtain ⟨d,dp,per,mins⟩ := contact_period (F:=fun i => f (s i))
    ⟨n,nn,by rw [en,zero,fv]⟩ (fun i h j => by simpa [add_comm i j] using chain h j)
  have endB (i j) (ei : s (i+1)-s i ∉ g (s i)) (ej : s (j+1)-s j ∉ g (s j)) :
      g (s i) = g (s j) := by
    have bound (i) (no : s (i+1)-s i ∉ g (s i)) (r) (hr : r ∈ g (s i)) (lr : L r = 0) :
        X r ≤ 0 := by
      have lt : X (s i) < X (s (i+1)) := order (show i < i+1 by omega)
      have first (x) (hx : x ∈ M) (less : X (s i) < X x) : X (s (i+1)) ≤ X x := by
        obtain ⟨l,rfl⟩ := onto x hx
        have := order.lt_iff_lt.mp less
        exact order.monotone (show i+1 ≤ l by omega)
      exact le_of_not_gt fun pos => no ((gap_rules poly bp form dist diam legg topg satg
        (mem i) (mem (i+1)) lt first).1 _ hr lr pos).2
    obtain ⟨w,lw,ew⟩ := tangent_trans (tangent_symm (ag i)) (ag j)
    have wj : w ∈ g (s j) := by rw [ew];simpa using mem_image_of_mem (· + w) (legg (s i)).1
    have wi : -w ∈ g (s i) := by
      have q := (legg (s j)).1
      rw [ew,mem_image] at q
      obtain ⟨t,ht,e⟩ := q
      rwa [← eq_neg_of_add_eq_zero_left e]
    have l := bound j ej _ wj lw
    have r := bound i ei _ wi (by rw [map_neg,lw,neg_zero])
    rw [map_neg] at r
    simpa [inj _ lw (by omega)] using ew.symm
  obtain ⟨pd,pk⟩ := label_cycle dp per align equal cross endB
    (h:=fun i => s (i+1)-s i)
    (fun _ _ e => (ff e).1.2) (fun _ _ e => (gg e).1.2) (fun _ _ e => (gf e).1.2)
  have sk : s k ∈ f 0 := by simpa [zero,ek] using back
  refine ⟨d,k,dp,sk,per,fun i e => mins i (by rw [zero];exact e),align,af,
    carry_affine zero pd,carry_affine zero pk,fun H h => ?_⟩
  exact label_cycle dp per align equal cross endB
    (fun i j e m => h i j ((ff e).1.2 m) (.inl ⟨m,e⟩))
    (fun i j e m => h i j ((gg e).1.2 m) (.inr ⟨m,.inl e⟩))
    (fun i j e m => h i j ((gf e).1.2 m) (.inr ⟨m,.inr e⟩))

/-- Test a finite part of the boundary by a path to a fixed exit.
For each gap the answer is entirely determined by any tile spanning it. -/
lemma gap_component {P : Finset (ℤ × ℤ)} (poly : IsPolyomino P)
    {X Y L : (ℤ × ℤ) →+ ℤ} {a b : ℤ} (bp : 0 < b)
    (form : ∀ x, L x = a*X x+b*Y x)
    (dist : ∀ x y : ℤ × ℤ, |X x-X y|+|Y x-Y y| = |x.1-y.1|+|x.2-y.2|)
    (diam : ∀ x y : ℤ × ℤ, max |X x-X y| |Y x-Y y| = max |x.1-y.1| |x.2-y.2|)
    {f : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (leg : ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
      ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    {U W : Set (ℤ × ℤ)} (upper : ∀ x, x ∈ U ↔ ∃ r ∈ f x, 0 < L (x+r))
    {z : ℤ × ℤ} (zw : z ∈ W) (high : 0 < L z + b) (left : 0 ≤ X z)
    (paths : ∀ x ∈ W, ReflTransGen
      (fun i j => L i ≤ 0 ∧ L j ≤ 0 ∧ i ∈ W ∧ j ∈ W ∧ Adj i j) x z)
    {p q} (lp : L p = 0) (lq : L q = 0) (low : ∀ r ∈ f p, L (p+r) ≤ 0)
    (mem : q-p ∈ f p) (right : X z < X (q-p)) :
    (∀ x ∈ W, x+p ∈ U) ↔ ∀ x ∈ W, x ∉ f p := by
  have c (x) := (leg x).2.2
  constructor
  · intro h x hx m
    have u := (upper _).mp (h x hx)
    rw [add_comm x] at u
    obtain ⟨a,ha,t⟩ := (cut_saturated L c _ _ m).mp u
    exact t.not_ge (low _ ha)
  intro avoid x hx
  by_contra bad
  let A := (f p).image (p + ·)
  let C := (f (x+p)).image (x+p + ·)
  have ca : p ∈ A := by simpa [A] using mem_image_of_mem (p + ·) (leg p).1
  have cb : q ∈ A := by simpa [A] using mem_image_of_mem (p + ·) mem
  have cc : x+p ∈ C := by simpa [C] using mem_image_of_mem (x+p + ·) (leg (x+p)).1
  have miss (y) (hy : y ∈ W) : y+p ∉ A := by
    intro h
    obtain ⟨r,hr,e⟩ := mem_image.mp h
    exact avoid y hy (by rwa [← add_left_cancel (e.trans (add_comm y p))])
  have dc : Disjoint A C := by
    refine disjoint_left.mpr fun {t} ta tc => ?_
    have et : A = C := (PolyPatch.tile_eq c ta).trans (PolyPatch.tile_eq c tc).symm
    exact miss _ hx (et.symm ▸ cc)
  rw [map_sub] at right
  refine no_escape poly (PolyPatch.offset_copy (leg p).2.1 p)
    (PolyPatch.offset_copy (leg (x+p)).2.1 (x+p)) dc dist diam bp form ?_ ?_ ca cb lp lq
    (z:=z+p) (by rw [map_add];omega) (by rw [map_add];omega)
    (by rwa [map_add,lp,add_zero]) cc (miss z zw) ?_
  · intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    exact low r hr
  · intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    exact le_of_not_gt fun pos => bad ((upper _).mpr ⟨_,hr,pos⟩)
  · refine ReflTransGen.lift (fun t => t+p)
      (r:=fun i j => L i ≤ 0 ∧ L j ≤ 0 ∧ i ∈ W ∧ j ∈ W ∧ Adj i j)
      (p:=fun u v => L u ≤ 0 ∧ L v ≤ 0 ∧ u ∉ A ∧ v ∉ A ∧ Adj u v)
      ?_ x z (paths x hx)
    rintro i j ⟨li,lj,wi,wj,ij⟩
    exact ⟨by simpa [lp] using li,by simpa [lp] using lj,miss _ wi,miss _ wj,
      PolyPatch.adj_shift ij p⟩

lemma exit_component {P : Finset (ℤ × ℤ)} (poly : IsPolyomino P)
    {X L : (ℤ × ℤ) →+ ℤ} {b : ℤ} (step : ∀ x y, Adj x y → L y ≤ L x + b)
    {s : ℤ → (ℤ × ℤ)} (zero : s 0 = 0)
    (order : StrictMono (fun i => X (s i))) (flat : ∀ i, L (s i) = 0)
    {f : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (leg : ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
      ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    {U : Set (ℤ × ℤ)} (upper : ∀ x, x ∈ U ↔ ∃ r ∈ f x, 0 < L (x+r))
    {x} (hx : x ∈ U) (low : L x ≤ 0) :
    ∃ (W : Set (ℤ × ℤ)) (z : ℤ × ℤ) (i : ℤ), z ∈ W ∧ 0 < L z + b ∧ 0 ≤ X z ∧
      X z < X (s (i+1)-s i) ∧ x-s i ∈ W ∧ (∀ y ∈ W, y+s i ∈ U) ∧
      ∀ y ∈ W, ReflTransGen (fun t u => L t ≤ 0 ∧ L u ≤ 0 ∧
        t ∈ W ∧ u ∈ W ∧ Adj t u) y z := by
  let C := (f x).image (x + ·)
  have cx : x ∈ C := by simpa [C] using mem_image_of_mem (x + ·) (leg x).1
  have ct : ∃ y ∈ C, 0 < L y := by
    obtain ⟨r,hr,h⟩ := (upper x).mp hx
    exact ⟨_,mem_image_of_mem (x + ·) hr,h⟩
  obtain ⟨z,hz,hi,path⟩ := first_exit
    (PolyPatch.copy_poly poly (PolyPatch.offset_copy (leg x).2.1 x)) L b step cx low ct
  obtain ⟨i,le,lt⟩ := covers_columns (by simp [zero]) order (X z)
  let R := fun t u => L t ≤ 0 ∧ L u ≤ 0 ∧ t ∈ C ∧ u ∈ C ∧ Adj t u
  let W := {y | ReflTransGen R (y+s i) z}
  have lift (t) (h : ReflTransGen R t z) :
      t ∈ C ∧ ReflTransGen (fun r u => L r ≤ 0 ∧ L u ≤ 0 ∧
        r ∈ W ∧ u ∈ W ∧ Adj r u) (t-s i) (z-s i) := by
    induction h using ReflTransGen.head_induction_on with
    | refl => exact ⟨hz,.refl⟩
    | @head a c ac h ih =>
      have wa : a-s i ∈ W := by simpa [W] using h.head ac
      have wc : c-s i ∈ W := by simpa [W] using h
      obtain ⟨la,lc,ca,_,adj⟩ := ac
      exact ⟨ca,ih.2.head ⟨by simpa [flat] using la,by simpa [flat] using lc,
        wa,wc,PolyPatch.adj_shift adj (-s i)⟩⟩
  refine ⟨W,z-s i,i,by simp only [W,Set.mem_ofPred_eq,sub_add_cancel];exact .refl,by simpa [flat] using hi,sub_nonneg.mpr le |>.trans_eq
    (map_sub X _ _).symm,by rw [map_sub,map_sub];omega,by simpa only [W,Set.mem_ofPred_eq,sub_add_cancel] using path,?_,?_⟩
  · intro y hy
    obtain ⟨r,hr,e⟩ := mem_image.mp (lift _ hy).1
    rw [← e,upper,cut_saturated L (fun t => (leg t).2.2) _ _ hr]
    exact (upper x).mp hx
  · intro y hy
    simpa using (lift _ hy).2

lemma motion_multiple {s : ℤ → ℤ × ℤ} {k : ℤ}
    (motion : ∀ i, s (i+k) = s i+s k) (o i : ℤ) : s (o+i*k) = s o+i • s k := by
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [add_mul,one_mul,← add_assoc,motion,ih,add_smul,one_smul,add_assoc]
    | pred i ih =>
      rw [sub_mul,one_mul,← add_sub_assoc,sub_smul,one_smul]
      have eq := motion (o+-i*k-k)
      rw [sub_add_cancel,ih] at eq
      rw [← add_sub_assoc,eq,add_sub_cancel_right]

lemma cut_transfer {P : Finset (ℤ × ℤ)} (poly : IsPolyomino P)
    {X Y L : (ℤ × ℤ) →+ ℤ} {a b : ℤ} (bp : 0 < b)
    (form : ∀ x, L x = a*X x+b*Y x)
    (dist : ∀ x y : ℤ × ℤ, |X x-X y|+|Y x-Y y| = |x.1-y.1|+|x.2-y.2|)
    (diam : ∀ x y : ℤ × ℤ, max |X x-X y| |Y x-Y y| = max |x.1-y.1| |x.2-y.2|)
    (step : ∀ x y, Adj x y → L y ≤ L x + b)
    {s : ℤ → (ℤ × ℤ)} (zero : s 0 = 0)
    (order : StrictMono (fun i => X (s i))) (flat : ∀ i, L (s i) = 0)
    {f g : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (legf : ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
      ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (legg : ∀ x, 0 ∈ g x ∧ IsCopy P (g x) ∧
      ∀ r ∈ g x, ∀ z, z ∈ g (x+r) ↔ r+z ∈ g x)
    {U : Set (ℤ × ℤ)}
    (uf : ∀ x, x ∈ U ↔ ∃ r ∈ f x, 0 < L (x+r))
    (ug : ∀ x, x ∈ U ↔ ∃ r ∈ g x, 0 < L (x+r))
    (lowf : ∀ i, ∀ r ∈ f (s i), L (s i+r) ≤ 0)
    (lowg : ∀ i, ∀ r ∈ g (s i), L (s i+r) ≤ 0)
    {k : ℤ} (motion : ∀ i, s (i+k) = s i+s k)
    (labels : ∀ H : ℤ → Prop, (∀ i j, s (i+1)-s i = s (j+1)-s j →
        ((s (i+1)-s i ∈ f (s i) ∧ f (s i) = f (s j)) ∨
         (s (i+1)-s i ∈ g (s i) ∧ (g (s i) = g (s j) ∨ g (s i) = f (s j)))) →
        H i = H j) → Periodic H k) : Periodic (fun x => x ∈ U) (s k) := by
  have move (x) (hx : x ∈ U) (n : ℤ) : x+n • (s k) ∈ U := by
    rcases le_or_gt (L x) 0 with lo|hi
    · obtain ⟨W,z,o,zw,high,left,right,mem,cover,paths⟩ :=
        exit_component poly step zero order flat legf uf hx lo
      let H := fun i => X z < X (s (i+1)-s i) ∧ ∀ t ∈ W, t+s i ∈ U
      have from_mark (h : (ℤ × ℤ) → Finset (ℤ × ℤ))
          (leg : ∀ x, 0 ∈ h x ∧ IsCopy P (h x) ∧
            ∀ r ∈ h x, ∀ t, t ∈ h (x+r) ↔ r+t ∈ h x)
          (up : ∀ x, x ∈ U ↔ ∃ r ∈ h x, 0 < L (x+r))
          (low : ∀ i, ∀ r ∈ h (s i), L (s i+r) ≤ 0)
          (i : ℤ) (q : s (i+1)-s i ∈ h (s i)) :
          H i = (X z < X (s (i+1)-s i) ∧ ∀ t ∈ W, t ∉ h (s i)) := by
        apply propext
        exact and_congr_right fun lt => gap_component poly bp form dist diam leg up
          zw high left paths (flat i) (flat _) (low i) q lt
      have mf := from_mark f legf uf lowf
      have mg := from_mark g legg ug lowg
      have per : Periodic H k := by
        apply labels
        intro i j d side
        rcases side with ⟨m,e⟩|⟨m,e|e⟩
        · rw [mf _ m,mf j (by rwa [← e,← d]),e,d]
        · rw [mg _ m,mg j (by rwa [← e,← d]),e,d]
        · rw [mg _ m,mf j (by rwa [← e,← d]),e,d]
      have q := (per.zsmul n) o
      have hh : H (o+n*k) := by
        simpa only [zsmul_eq_mul,Int.cast_id] using (show H (o+n • k) from q.symm ▸
          (show H o from ⟨right,cover⟩))
      have r := hh.2 _ mem
      rwa [motion_multiple motion,← add_assoc,sub_add_cancel] at r
    · exact (uf _).mpr ⟨0,(legf _).1,by rwa [add_zero,map_add,map_zsmul,flat,smul_zero,add_zero]⟩
  intro x
  exact propext ⟨fun h => by simpa using move (x+s k) h (-1),fun h => by simpa using move x h 1⟩

/-- A common periodic whole-tile cut and a single row of translates on
its lower side. The offset between the two phases is itself a cut period. -/
theorem leading_row {P : Finset (ℤ × ℤ)} (poly : IsPolyomino P)
    {f g : (ℤ × ℤ) → Finset (ℤ × ℤ)} {L : (ℤ × ℤ) →+ ℤ}
    (legf : ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
      ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (legg : ∀ x, 0 ∈ g x ∧ IsCopy P (g x) ∧
      ∀ r ∈ g x, ∀ z, z ∈ g (x+r) ↔ r+z ∈ g x)
    (nz : ∃ x, L x ≠ 0)
    (same : ∀ x, 0 < L x → f x = g x)
    (tan : ∀ x, L x = 0 → ∃ u, L u = 0 ∧ g x = (f x).image (· + u))
    (neq : f 0 ≠ g 0)
    {v : ℤ × ℤ} (nv : v ≠ 0) (lv : L v = 0)
    (stable : ∀ k : ℤ, ∀ x, L x = 0 → f x ≠ g x →
      f (x+k • v) = f x ∧ g (x+k • v) = g x) :
    let U := {x | ∃ r ∈ f x, 0 < L (x+r)}
    ∃ t w : ℤ × ℤ, t ≠ 0 ∧ L t = 0 ∧ w ∈ f 0 ∧ L w = 0 ∧ f w = g 0 ∧
      Periodic (fun x => x ∈ U) t ∧ Periodic (fun x => x ∈ U) w ∧
      (∀ n : ℤ, f (n • t) = f 0) ∧
      (∀ x, L x = 0 → (x ∉ U ↔ ∃ n : ℤ, x-n • t ∈ f 0)) ∧
      (∀ x ∈ U, f x = g x) ∧ ∀ x, L x = 0 → x ∉ U → g x = f (x+w) := by
  intro U
  obtain ⟨X,Y,a,b,bp,ab,form,dist,diam⟩ := frame_axes L nz
  have inj (v) (hv : L v = 0) (xv : X v = 0) : v = 0 := by
    rw [form,xv,mul_zero,zero_add] at hv
    have yv := (mul_eq_zero.mp hv).resolve_left bp.ne'
    have k := dist v 0
    simp only [xv,yv,map_zero,sub_zero,Prod.fst_zero,Prod.snd_zero,
      abs_eq_max_neg] at k
    ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> omega
  have step (i j : ℤ × ℤ) (ij : Adj i j) : L j ≤ L i + b := by
    have d := (dist i j).trans ij
    rw [form,form]
    simp only [abs_eq_max_neg] at d ab
    have cases : (X i = X j ∧ Y i = Y j+1) ∨ (X i = X j ∧ Y j = Y i+1) ∨
        (Y i = Y j ∧ X i = X j+1) ∨ (Y i = Y j ∧ X j = X i+1) := by omega
    rcases cases with ⟨m,n⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩ <;> rw [m,n,mul_add,mul_one] <;> omega
  have zf (x) := (legf x).1
  have zg (x) := (legg x).1
  have cf (x) := (legf x).2.2
  have cg (x) := (legg x).2.2
  let M := {x | L x = 0 ∧ f x ≠ g x}
  have stable0 (k : ℤ) : f (k • v) = f 0 ∧ g (k • v) = g 0 := by
    simpa using stable k 0 (map_zero _) neq
  have diff (k : ℤ) : f (k • v) ≠ g (k • v) := by
    rw [(stable0 k).1,(stable0 k).2]
    exact neq
  obtain ⟨all,s,zero,mem,order,onto,cross⟩ :=
    straddling poly bp form dist diam inj legf legg same tan nv lv diff
  have uf (x) : x ∈ U ↔ ∃ r ∈ f x, 0 < L (x+r) := Iff.rfl
  have ag (x) (h : x ∈ U) := all_high legf cg same x h
  have ug (x) : x ∈ U ↔ ∃ r ∈ g x, 0 < L (x+r) := by
    rw [uf]
    constructor
    · intro h
      rwa [← ag x h]
    · intro h
      rwa [← all_high legg cf (fun y hy => (same y hy).symm) x h]
  have tf (x) (hx : x ∈ M) : L x = 0 ∧ ∀ r ∈ f x, L (x+r) ≤ 0 :=
    ⟨hx.1,fun r hr => le_of_not_gt fun p => hx.2 (ag x ⟨r,hr,p⟩)⟩
  have tg (x) (hx : x ∈ M) : L x = 0 ∧ ∀ r ∈ g x, L (x+r) ≤ 0 :=
    ⟨hx.1,fun r hr => le_of_not_gt fun p => hx.2 (ag x ((ug x).mpr ⟨r,hr,p⟩))⟩
  have sf (x) (hx : x ∈ M) (r) (hr : r ∈ f x) (lr : L r = 0) : x+r ∈ M :=
    ⟨by rw [map_add,hx.1,lr,add_zero],mismatch_tile zf cf cg hx.2 _ hr⟩
  have sg (x) (hx : x ∈ M) (r) (hr : r ∈ g x) (lr : L r = 0) : x+r ∈ M :=
    ⟨by rw [map_add,hx.1,lr,add_zero],Ne.symm (mismatch_tile zg cg cf (Ne.symm hx.2) _ hr)⟩
  have flat (i) : L (s i) = 0 := (mem i).1
  have mv : v ∈ M := ⟨lv,by simpa using diff 1⟩
  obtain ⟨d,k,dp,sk,rep,mins,align,af,md,mk,labels⟩ :=
    row_equivalences poly bp form dist diam inj zero mem order onto legf legg tf tg sf sg
      (fun i => tan _ (flat i)) cross nv mv (by simpa using (stable0 1).1)
  have u := @cut_transfer P poly X Y L a b bp form dist diam step s zero order flat
    f g legf legg U uf ug (fun i => (tf _ (mem i)).2) (fun i => (tg _ (mem i)).2)
  have nd : s d ≠ 0 := fun h => (order dp).ne (congrArg X (zero.trans h.symm))
  have eqk : f (s k) = g 0 := by simpa [zero] using (align 0).symm
  have shifts (n : ℤ) : s (n*d) = n • s d := by simpa [zero] using motion_multiple md 0 n
  have fr (n : ℤ) : f (n • s d) = f 0 := by
    rw [← shifts]
    simpa [zero] using (rep.int_mul n) 0
  refine ⟨s d,s k,nd,flat d,sk,flat k,eqk,u md (fun H h => (labels H h).1),
    u mk (fun H h => (labels H h).2),fr,?_,ag,?_⟩
  · intro x hx
    rw [show (x ∉ U) ↔ x ∈ M from (all _ hx).symm]
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := onto x h
      obtain ⟨r,lr,e⟩ := af i
      have m : r ∈ f (s i) := by rw [e];simpa using mem_image_of_mem (· + r) (zf 0)
      obtain ⟨j,hj⟩ := onto _ (sf _ (mem i) r m lr)
      have f0 : f (s j) = f 0 := by
        rw [hj,mark_change cf (show s i+r-s i ∈ f (s i) by simpa),e,image_image]
        simp [Function.comp_def]
      obtain ⟨n,nn⟩ := mins _ f0
      refine ⟨n,?_⟩
      rw [← shifts,mul_comm n,← nn,hj]
      have back := zf (s i)
      rw [e,mem_image] at back
      obtain ⟨p,hp,t⟩ := back
      simpa [eq_neg_of_add_eq_zero_left t] using hp
    · rintro ⟨n,h⟩
      have e := fr n
      have t : n • s d ∈ M := by rw [← shifts];exact mem _
      have v' := sf _ t (x-n • s d) (e.symm ▸ h) (by rw [map_sub,hx,map_zsmul,flat];simp)
      simpa using v'
  · intro x lx h
    obtain ⟨i,rfl⟩ := onto _ ((all _ lx).mpr h)
    rw [align,mk]

/-- The least boundary period along the line is strictly shorter than
the pitch of the actual row of translates. -/
lemma short_period {U : Set (ℤ × ℤ)} {L : (ℤ × ℤ) →+ ℤ}
    (nz : ∃ x, L x ≠ 0) {t w : ℤ × ℤ} (nt : t ≠ 0) (lt : L t = 0) (lw : L w = 0)
    (pt : Periodic (fun x => x ∈ U) t) (pw : Periodic (fun x => x ∈ U) w)
    (different : ∀ n : ℤ, w ≠ n • t) :
    ∃ (v : ℤ × ℤ) (m : ℤ), v ≠ 0 ∧ L v = 0 ∧ 2 ≤ m ∧ t = m • v ∧
      ∀ y, L y = 0 → (Periodic (fun x => x ∈ U) y ↔ ∃ j : ℤ, y = j • v) := by
  obtain ⟨X,Y,a,b,bp,_,form,dist,_⟩ := frame_axes L nz
  have inj (v) (hv : L v = 0) (xv : X v = 0) : v = 0 := by
    rw [form,xv,mul_zero,zero_add] at hv
    have yv := (mul_eq_zero.mp hv).resolve_left bp.ne'
    have k := dist v 0
    simp only [xv,yv,map_zero,sub_zero,Prod.fst_zero,Prod.snd_zero,
      abs_eq_max_neg] at k
    ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> omega
  let P := fun d => 0 < d ∧ ∃ x, L x = 0 ∧ X x = d ∧ Periodic (fun y => y ∈ U) x
  have has : ∃ d, P d := by
    rcases lt_or_gt_of_ne (show X t ≠ 0 from fun h => nt (inj _ lt h)) with neg|pos
    · exact ⟨_,neg_pos.mpr neg,-t,by rw [map_neg,lt,neg_zero],map_neg _ _,pt.neg⟩
    exact ⟨_,pos,t,lt,rfl,pt⟩
  obtain ⟨_,⟨dp,v,lv,rfl,pv⟩,best⟩ :=
    Int.exists_least_of_bdd (P:=P) ⟨0,fun _ h => h.1.le⟩ has
  have nv : v ≠ 0 := by intro e;rw [e,map_zero] at dp;omega
  have gen (y) (ly : L y = 0) : Periodic (fun x => x ∈ U) y ↔ ∃ j : ℤ, y = j • v := by
    constructor
    · intro hy
      let j := X y / X v
      have q : L (y-j • v) = 0 := by rw [map_sub,map_zsmul,ly,lv,smul_zero,sub_zero]
      have r : X (y-j • v) = X y % X v := by
        rw [map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id,Int.emod_def,mul_comm j]
      refine ⟨j,sub_eq_zero.mp (inj _ q ?_)⟩
      rw [r]
      apply le_antisymm _ (Int.emod_nonneg _ dp.ne')
      exact le_of_not_gt fun p => (Int.emod_lt_of_pos _ dp).not_ge
        (best _ ⟨p,_,q,r,hy.sub_period (pv.zsmul j)⟩)
    · rintro ⟨j,rfl⟩
      exact pv.zsmul j
  obtain ⟨m,hm⟩ := (gen _ lt).mp pt
  obtain ⟨k,hk⟩ := (gen _ lw).mp pw
  have abs : m ≤ -2 ∨ 2 ≤ m := by
    have n : m ≠ 0 := by intro e;apply nt;simpa [e] using hm
    have e1 : m ≠ 1 := by intro e;apply different k;rw [hm,e,one_smul,hk]
    have en : m ≠ -1 := by intro e;apply different (-k);rw [hm,e,hk];simp
    omega
  rcases abs with neg|pos
  · refine ⟨-v,-m,neg_ne_zero.mpr nv,by rw [map_neg,lv,neg_zero],by omega,
      by rw [neg_smul,smul_neg,neg_neg,hm],fun y ly => ?_⟩
    rw [gen y ly]
    exact ⟨fun ⟨j,ej⟩ => ⟨-j,by rw [neg_smul,smul_neg,neg_neg,ej]⟩,
      fun ⟨j,ej⟩ => ⟨-j,by rw [neg_smul,ej,smul_neg]⟩⟩
  exact ⟨v,m,nv,lv,pos,hm,gen⟩

lemma two_levels {P : Finset (ℤ × ℤ)} {f : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (leg : ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
      ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (recurs : ∀ S : Finset (ℤ × ℤ), ∃ D : Finset (ℤ × ℤ),
      ∀ t, ∃ v ∈ D, ∀ x ∈ S, f (x+v+t) = f x)
    (aper : ∀ v, v ≠ 0 → ¬ Periodic f v)
    {L : (ℤ × ℤ) →+ ℤ} (nz : ∃ y, L y ≠ 0)
    {t : ℤ × ℤ} (nt : t ≠ 0) (lt : L t = 0)
    {U : Set (ℤ × ℤ)} (upper : ∀ x, x ∈ U ↔ ∃ r ∈ f x, 0 < L (x+r))
    (per : Periodic (fun x => x ∈ U) t)
    (anchors : ∀ n : ℤ, f (n • t) = f 0)
    (row : ∀ x, L x = 0 → (x ∉ U ↔ ∃ n : ℤ, x-n • t ∈ f 0))
    {D : Finset (ℤ × ℤ)}
    (above : ∀ x y, (∀ r ∈ D, 0 < L r → f (x+r) = f (y+r)) → ∃ u, f y = (f x).image (· + u))
    (below : ∀ x y, (∀ r ∈ D, L r < 0 → f (x+r) = f (y+r)) → ∃ u, f y = (f x).image (· + u)) :
    ∃ p i j : ℤ, p ≠ 0 ∧ i < 0 ∧ ∀ n : ℤ, n ≠ 0 →
      let g := fun x => f (x+n • (p • t))
      (∀ x, (x ∈ U ∧ L x < j) ∨ (x ∉ U ∧ i < L x) → g x = f x) ∧
      (∃ x ∈ U, L x = j ∧ ¬ ∃ u, g x = (f x).image (· + u)) ∧
      ∃ x ∉ U, L x = i ∧ ¬ ∃ u, g x = (f x).image (· + u) := by
  have sat (x) (r) (hr : r ∈ f x) : x+r ∈ U ↔ x ∈ U := by
    rw [upper,upper]
    exact cut_saturated L (fun x => (leg x).2.2) _ _ hr
  have positive (x) (hx : 0 < L x) : x ∈ U :=
    (upper _).mpr ⟨0,(leg x).1,by simpa using hx⟩
  obtain ⟨S,bound⟩ := PolyPatch.finite_marks P
  obtain ⟨N,_,hn⟩ := PolyPatch.bound S L
  have limited (x) (hx : x ∈ U) : -N < L x := by
    obtain ⟨r,hr,h⟩ := (upper _).mp hx
    have := hn _ (bound _ (leg x).1 (leg x).2.1 hr)
    rw [map_add] at h
    omega
  obtain ⟨a,i,na,lo⟩ := first_level leg recurs aper nz (R:=Uᶜ) (c:=-N) (d:=0)
    (fun x hx h => hx.not_ge (limited _ h).le)
    (fun x hx => le_of_not_gt (fun h => hx (positive x h)))
    (fun x r hr => not_congr (sat _ _ hr)) nt lt
    (fun x => congrArg Not (per x)) above
  have nL : ∃ x, (-L) x ≠ 0 := by
    obtain ⟨x,hx⟩ := nz
    exact ⟨x,neg_ne_zero.mpr hx⟩
  obtain ⟨b,j,nb,hi⟩ := first_level leg recurs aper nL (R:=U) (c:=0) (d:=N)
    (fun x hx => positive _ (neg_neg_iff_pos.mp hx))
    (fun x hx => by rw [AddMonoidHom.neg_apply];have := limited _ hx;omega)
    sat nt (by rw [AddMonoidHom.neg_apply,lt,neg_zero]) per (D:=D)
    (fun x y h => below x y (fun r hr l => h r hr (neg_pos.mpr l)))
  have neg : i < 0 := by
    obtain ⟨x,hx,e,diff⟩ := (lo 1 one_ne_zero).2
    have le : L x ≤ 0 := le_of_not_gt fun h => hx (positive x h)
    by_contra! pos
    obtain ⟨r,hr⟩ := (row x (by omega)).mp hx
    let y := x-r • t
    have rep (k : ℤ) : f (k • t + y) = (f 0).image (· + -y) := by
      have h : y ∈ f (k • t) := (anchors k).symm ▸ hr
      rw [mark_change (fun x => (leg x).2.2) (show k • t+y-k • t ∈ f (k • t) by simpa)]
      rw [anchors]
      simp
    have p := (rep (r+a)).trans (rep r).symm
    rw [add_smul,show r • t+a • t+y = x+a • t by unfold y;abel,
      show r • t+y = x by unfold y;abel] at p
    exact diff ⟨0,by simpa using p⟩
  refine ⟨a*b,i,-j,mul_ne_zero na nb,neg,fun n nn => ?_⟩
  obtain ⟨l,x,hx,fx,nx⟩ := lo (n*b) (mul_ne_zero nn nb)
  obtain ⟨h,y,hy,fy,ny⟩ := hi (n*a) (mul_ne_zero nn na)
  have eq := show (n*b) • (a • t) = n • ((a*b) • t) from by
    rw [mul_smul,← mul_smul b a,mul_comm b]
  have eq' : (n*a) • (b • t) = n • ((a*b) • t) := by rw [mul_smul,← mul_smul a b]
  rw [eq] at l nx
  rw [eq'] at h ny
  rw [AddMonoidHom.neg_apply] at fy
  refine ⟨fun z hz => ?_,⟨y,hy,by omega,ny⟩,⟨x,hx,fx,nx⟩⟩
  rcases hz with ⟨m,d⟩|⟨m,d⟩
  · exact h _ m (by rw [AddMonoidHom.neg_apply];omega)
  · exact l _ m d

/-! Two remaining geometric problems. H1 has a rational half-plane cut.
H2 has a cut containing some nonpositive cells. In both problems the
boundary period is smaller than the pitch of the row of copies. Each
side has an orientation line with no period along any nonzero multiple
of the stated shift. -/

def H1 : Prop :=
  ∀ P : Finset (ℤ × ℤ), IsPolyomino P →
    (∃ W : Finset (ℤ × ℤ), ¬ ∃ f : (ℤ × ℤ) → Fin 4 × ↥P,
      (∀ x ∈ W, ∀ p : ↥P, f (x + rot90^[(f x).1.val] (p.val - (f x).2.val)) = ((f x).1, p)) ∧
      ∀ a ∈ P, ∀ b ∉ P, Adj a b → ∀ S : Finset (ℤ × ℤ), S ⊆ W →
        ((S.filter (fun x => (f x).2.val = a)).image (fun x =>
          let y := x + rot90^[(f x).1.val] (b - a)
          (((f y).1.val + 4 - (f x).1.val) % 4, (f y).2.val))).card ≤ 2) →
    (∃ f : (ℤ × ℤ) → Finset (ℤ × ℤ),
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

def H2 : Prop :=
  ∀ P : Finset (ℤ × ℤ), IsPolyomino P →
    (∃ W : Finset (ℤ × ℤ), ¬ ∃ f : (ℤ × ℤ) → Fin 4 × ↥P,
      (∀ x ∈ W, ∀ p : ↥P, f (x + rot90^[(f x).1.val] (p.val - (f x).2.val)) = ((f x).1, p)) ∧
      ∀ a ∈ P, ∀ b ∉ P, Adj a b → ∀ S : Finset (ℤ × ℤ), S ⊆ W →
        ((S.filter (fun x => (f x).2.val = a)).image (fun x =>
          let y := x + rot90^[(f x).1.val] (b - a)
          (((f y).1.val + 4 - (f x).1.val) % 4, (f y).2.val))).card ≤ 2) →
    (∃ f : (ℤ × ℤ) → Finset (ℤ × ℤ),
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
        let U := {x | ∃ r ∈ f x, 0 < L (x+r)}
        (∃ x, L x ≠ 0) ∧ v ≠ 0 ∧ L v = 0 ∧ 2 ≤ m ∧ p ≠ 0 ∧ i < 0 ∧
        (∀ t, L t = 0 → (Periodic (fun x => x ∈ U) t ↔ ∃ n : ℤ, t = n • v)) ∧
        (∀ n : ℤ, f (n • (m • v)) = f 0) ∧
        (∀ x, L x = 0 → (x ∉ U ↔ ∃ n : ℤ, x-n • (m • v) ∈ f 0)) ∧
        (∃ w ∈ f 0, L w = 0 ∧ f w ≠ f 0 ∧ Periodic (fun x => x ∈ U) w ∧
          ∀ S : Finset (ℤ × ℤ), ∃ t, ∀ x ∈ S, (x ∈ U → f (x+t) = f x) ∧
            (x ∉ U → L x = 0 → f (x+t) = f (x+w))) ∧
        (∃ x ∈ U, L x ≤ 0) ∧
        ∀ n : ℤ, n ≠ 0 →
          let g := fun x => f (x+n • (p • (m • v)))
          (∀ x, (x ∈ U ∧ L x < j) ∨ (x ∉ U ∧ i < L x) → g x = f x) ∧
          (∃ x ∈ U, L x = j ∧ ¬ ∃ t, g x = (f x).image (· + t)) ∧
          ∃ x ∉ U, L x = i ∧ ¬ ∃ t, g x = (f x).image (· + t)) →
    ∃ Q : Finset (ℤ × ℤ), IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧
      TilesBy Q Set.univ

lemma rational_normal {a b : ℝ} (unit : a^2+b^2 = 1) {v : ℤ × ℤ}
    (nv : v ≠ 0) (hv : a*v.1+b*v.2 = 0) :
    ∃ L : (ℤ × ℤ) →+ ℤ, (∃ x, L x ≠ 0) ∧
      (∀ x : ℤ × ℤ, L x = 0 ↔ a*x.1+b*x.2 = 0) ∧
      (∀ x : ℤ × ℤ, 0 < L x ↔ 0 < a*x.1+b*x.2) ∧
      ∀ x : ℤ × ℤ, L x < 0 ↔ 0 < (-a)*x.1+(-b)*x.2 := by
  obtain ⟨L,s,p,e⟩ := integer_normal unit nv hv
  have z (x : ℤ × ℤ) : L x = 0 ↔ a*x.1+b*x.2 = 0 := by
    rw [← Int.cast_eq_zero (α:=ℝ),e,mul_eq_zero,or_iff_right p.ne']
  refine ⟨L,?_,z,fun x => ?_,fun x => ?_⟩
  · by_contra! no
    have a0 := (z _).mp (no (1,0))
    have b0 := (z _).mp (no (0,1))
    simp at a0 b0
    simp [a0,b0] at unit
  · rw [← Int.cast_pos (R:=ℝ),e,mul_pos_iff_of_pos_left p]
  · rw [← neg_pos,← Int.cast_pos (R:=ℝ),Int.cast_neg,e,← mul_neg,mul_pos_iff_of_pos_left p,
      neg_add,neg_mul,neg_mul]

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_mse_100293_c2_R2_H2_R1.H2 := by
  rintro flat uneven P poly window
    ⟨X,trans,legal,recurs,unique,aper,⟨D,det⟩,f,hf,g,hg,a,b,unit,same,neq,v,nv,hv,rep⟩
  have lf := legal f hf
  have lg := legal g hg
  have df (x y) (c d : ℝ) (un : c^2+d^2 = 1)
      (h : ∀ r ∈ D, 0 < c*r.1+d*r.2 → f (x+r) = f (y+r)) :
      ∃ u, f y = (f x).image (· + u) := by
    have t := det _ (trans f hf x) _ (trans f hf y) c d un
      (fun r hr pr => by simpa [add_comm r] using h r hr pr)
    simpa using t
  have rf (S : Finset (ℤ × ℤ)) : ∃ A : Finset (ℤ × ℤ),
      ∀ t, ∃ u ∈ A, ∀ x ∈ S, f (x+u+t) = f x := by
    obtain ⟨A,hA⟩ := recurs f hf S
    exact ⟨A,fun t => hA _ (trans f hf t)⟩
  have unif (S : Finset (ℤ × ℤ)) (x y) :=
    unique _ (trans f hf x) _ (trans f hf y) S
  obtain ⟨L,nz,zero,pos,neg⟩ := rational_normal unit nv hv
  have tan (x) (hx : L x = 0) : ∃ u, L u = 0 ∧ g x = (f x).image (· + u) := by
    obtain ⟨T,val,_⟩ := tangent_axis unit
    have tr : ∃ u, g x = (f x).image (· + u) := by
      have rule := det _ (trans _ hf x) _ (trans _ hg x) a b unit
        (fun r _ hr => same _ (by
          simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
          linarith [(zero x).mp hx]))
      simpa using rule
    obtain ⟨u,tu,h⟩ := comparison_at (fun y => (lf y).1) (fun y => (lg y).1)
      (fun y => (lf y).2.2) (fun y => (lg y).2.2) T (fun y hy => same y (by rwa [← val]))
      x (by rw [val];exact (zero x).mp hx) tr
    exact ⟨u,(zero _).mpr (by rwa [← val]),h⟩
  let U := {x | ∃ r ∈ f x, 0 < L (x+r)}
  have upper (x) : x ∈ U ↔ ∃ r ∈ f x, 0 < L (x+r) := Iff.rfl
  obtain ⟨t,w,nt,lt,hw,lw,fw,pt,pw,anchors,row,common,align⟩ :=
    leading_row poly lf lg nz (fun x h => same _ ((pos x).mp h)) tan neq nv
      ((zero v).mpr hv) (fun k x h => rep k x ((zero _).mp h))
  have diff : f w ≠ f 0 := fw.symm ▸ Ne.symm neq
  have offsets (S : Finset (ℤ × ℤ)) : ∃ u, ∀ x ∈ S,
      (x ∈ U → f (x+u) = f x) ∧ (x ∉ U → L x = 0 → f (x+u) = f (x+w)) := by
    obtain ⟨_,sub⟩ := recurs _ hg S
    obtain ⟨u,_,hit⟩ := sub _ hf
    exact ⟨u,fun x hx => ⟨fun m => (hit x hx).trans (common x m).symm,
      fun m l => (hit x hx).trans (align x l m)⟩⟩
  obtain ⟨r,m,nr,lr,mm,tm,period⟩ :=
    short_period (U:=U) nz nt lt lw pt pw (fun i e => diff (by rw [e,anchors]))
  have u' : (-a)^2+(-b)^2 = 1 := by simpa using unit
  obtain ⟨p,i,j,np,ni,first⟩ :=
    two_levels lf rf (aper _ hf) nz nt lt upper pt anchors row (D:=D)
      (fun x y h => df x y a b unit (fun u hu pp => h u hu ((pos _).mpr pp)))
      (fun x y h => df x y (-a) (-b) u' (fun u hu pp => h u hu ((neg _).mpr pp)))
  subst t
  by_cases protrusion : ∃ x ∈ U, L x ≤ 0
  · exact uneven P poly window ⟨f,lf,rf,unif,aper _ hf,⟨D,df⟩,L,r,m,p,i,j,nz,nr,lr,mm,
      np,ni,period,anchors,row,⟨w,hw,lw,diff,pw,offsets⟩,protrusion,first⟩
  have up (x) : x ∈ U ↔ 0 < L x := by
    refine ⟨fun h => lt_of_not_ge fun e => protrusion ⟨x,h,e⟩,?_⟩
    exact fun p => ⟨0,(lf x).1,by simpa using p⟩
  have res (x) (hx : L x = 0) : x ∉ U := fun h => (up x).mp h |>.ne hx.symm
  have jp : 0 < j := by
    obtain ⟨y,hy,eq,_⟩ := (first 1 one_ne_zero).2.1
    exact eq ▸ (up y).mp hy
  refine flat P poly window ⟨f,lf,rf,unif,aper _ hf,⟨D,df⟩,L,r,m,p,i,j,nz,nr,lr,mm,np,ni,jp,
    ?_,?_,anchors,fun x hx => (row x hx).mp (res x hx),⟨w,hw,lw,diff,?_⟩,?_⟩
  · intro u
    constructor
    · intro h
      apply (period _ h).mp
      intro x
      exact propext (by change x+u ∈ U ↔ x ∈ U;rw [up,up,map_add,h,add_zero])
    · rintro ⟨n,rfl⟩
      rw [map_zsmul,lr,smul_zero]
  · intro x z hz
    rw [← up,← up,upper,upper]
    exact cut_saturated L (fun y => (lf y).2.2) _ _ hz
  · intro S
    obtain ⟨u,h⟩ := offsets S
    exact ⟨u,fun x hx => ⟨fun q => (h x hx).1 ((up x).mpr q),
      fun q => (h x hx).2 (res x q) q⟩⟩
  · intro n nn
    obtain ⟨eq,⟨x,_,ex,dx⟩,y,_,ey,dy⟩ := first n nn
    refine ⟨fun z lo hi => eq z ?_,⟨x,ex,dx⟩,⟨y,ey,dy⟩⟩
    exact (em (z ∈ U)).imp (fun h => ⟨h,hi⟩) (fun h => ⟨h,lo⟩)

end OMA.R_mse_100293_c2_R2_H2_R1_H2_R1
