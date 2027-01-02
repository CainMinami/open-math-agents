import OMAStatements.S_oeis_a246054_c2

/-!
Cellarosi and Munday (arXiv:1408.3454) give different right endpoints
for the piece starting at 339/662 in formula (3) and in the worked
calculation on page 9. We check the latter directly from the orbit.

For odd size n let a be the median. After one insertion let b be the
least element of the upper half. The next two insertions are
b + n(b-a)/2 and b + (n+2)(b-a)/2. The lemma advance proves this
reduction. The checker tracks both endpoints of a whole affine piece.
The choice made by pick is verified against every remaining element,
so the same minimum works throughout the interval, including ties.
-/

open OMA.S_oeis_a246054_c2
namespace CheckMMM

abbrev Pt := ℕ × ℕ

def below (a b : Pt) : Bool := Nat.ble a.1 b.1 && Nat.ble a.2 b.2

def pick (a : Pt) : List Pt → Pt × List Pt
  | [] => (a, [])
  | b :: l =>
    let p := pick b l
    if below a p.1 then (a, b :: l) else (p.1, a :: p.2)

def bump (n a b : ℕ) := b + n * (b - a) / 2

def newPt (n : ℕ) (a b : Pt) : Pt := (bump n a.1 b.1, bump n a.2 b.2)

def exactHalf (n : ℕ) (a b : Pt) : Bool :=
  (n * (b.1 - a.1) % 2 == 0) && (n * (b.2 - a.2) % 2 == 0)

def run (goal : Pt) : ℕ → ℕ → Pt → Pt → List Pt → Bool
  | 0, _, a, h, l =>
    (a == goal) && (h :: l).contains a
  | k+1, n, a, h, l =>
    let p := pick h l
    let b := p.1
    below a b && p.2.all (below b) && exactHalf n a b && exactHalf (n+2) a b &&
      run goal k (n+2) b (newPt n a b) (newPt (n+2) a b :: p.2)

def cert (k : ℕ) (x one goal : Pt) : Bool :=
  run goal k 3 x one [(3*x.1-one.1, 3*x.2-one.2)]

abbrev Bag := Multiset ℝ

lemma sortedParts (l u : Bag) (a : ℝ)
    (hl : ∀ z ∈ l, z ≤ a) (hu : ∀ z ∈ u, a ≤ z) :
    (l + (a ::ₘ u)).sort (· ≤ ·) = l.sort (· ≤ ·) ++ a :: u.sort (· ≤ ·) := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
  · exact Multiset.pairwise_sort _ _
  · refine List.pairwise_append.mpr ⟨Multiset.pairwise_sort _ _, ?_, ?_⟩
    · exact List.pairwise_cons.mpr ⟨fun z hz => hu z ((Multiset.mem_sort _).mp hz),
        Multiset.pairwise_sort _ _⟩
    · intro z hz w hw
      have H := hl z ((Multiset.mem_sort _).mp hz)
      rcases List.mem_cons.mp hw with rfl | hw
      · exact H
      · exact H.trans (hu _ ((Multiset.mem_sort _).mp hw))
  · apply Multiset.coe_eq_coe.mp
    rw [Multiset.sort_eq, ← Multiset.coe_add, Multiset.sort_eq]
    change _ = l + (a ::ₘ (↑(u.sort (· ≤ ·)) : Bag))
    rw [Multiset.sort_eq]

lemma oddMed (l u : Bag) (a : ℝ)
    (hl : ∀ z ∈ l, z ≤ a) (hu : ∀ z ∈ u, a ≤ z) (hc : l.card = u.card) :
    median (l + (a ::ₘ u)) = a := by
  have hc' : (l + (a ::ₘ u)).card = 2 * l.card + 1 := by
    rw [Multiset.card_add, Multiset.card_cons]; omega
  unfold median
  rw [sortedParts l u a hl hu, hc', show (2*l.card+1-1)/2 = l.card by omega,
    show (2*l.card+1)/2 = l.card by omega]
  simp [List.getD]

lemma evenMed (l u : Bag) (a b : ℝ)
    (hl : ∀ z ∈ l, z ≤ a) (hab : a ≤ b) (hu : ∀ z ∈ u, b ≤ z)
    (hc : l.card = u.card) :
    median (l + (a ::ₘ b ::ₘ u)) = (a+b)/2 := by
  have hc' : (l + (a ::ₘ b ::ₘ u)).card = 2 * l.card + 2 := by
    simp only [Multiset.card_add, Multiset.card_cons]; omega
  have hu' : ∀ z ∈ b ::ₘ u, a ≤ z := by
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact hab
    · exact hab.trans (hu _ hz)
  unfold median
  rw [sortedParts l _ a hl hu', Multiset.sort_cons b u _ hu, hc',
    show (2*l.card+2-1)/2 = l.card by omega, show (2*l.card+2)/2 = l.card+1 by omega]
  simp only [List.getD]
  rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
  simp

/-- At size n+1, a is the preceding odd median. Only the upper half u
can supply the next odd median. The sum records the mean constraint. -/
def Ready (s : Bag) (n : ℕ) (a : ℝ) (u : Bag) : Prop :=
  s.card = n+1 ∧ s.sum = (n+1 : ℝ)*a ∧ (∀ z ∈ u, a ≤ z) ∧
  ∃ l : Bag, s = l + (a ::ₘ u) ∧ l.card + 1 = u.card ∧ ∀ z ∈ l, z ≤ a

noncomputable def nextVal (n : ℕ) (a b : ℝ) := b + n * (b-a) / 2

set_option maxHeartbeats 800000 in
lemma advance {s : Bag} {n : ℕ} {a b : ℝ} {u : Bag}
    (h : Ready s n a (b ::ₘ u)) (hb : ∀ z ∈ u, b ≤ z) :
    median s = (a+b)/2 ∧ median (step s) = b ∧
    Ready (step (step s)) (n+2) b (nextVal n a b ::ₘ nextVal (n+2) a b ::ₘ u) := by
  obtain ⟨hc,hs,ha,l,he,hl,hd⟩ := h
  have hab := ha b (by simp)
  rw [Multiset.card_cons] at hl
  have hm : median s = (a+b)/2 := he.symm ▸ evenMed l u a b hd hab hb (by omega)
  have hn (i : ℕ) : b ≤ nextVal i a b := by
    unfold nextVal
    exact le_add_of_nonneg_right (by have := sub_nonneg.mpr hab; positivity)
  have e : step s = nextVal n a b ::ₘ s := by
    unfold step
    rw [hc, hs, hm]
    congr 1
    unfold nextVal
    push_cast
    ring
  have hlow : ∀ z ∈ a ::ₘ l, z ≤ b := by
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact hab
    · exact (hd _ hz).trans hab
  have hm' : median (step s) = b := by
    rw [e, he]
    convert oddMed (a ::ₘ l) (nextVal n a b ::ₘ u) b hlow (by
      intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · exact hn _
      · exact hb _ hz) (by simp only [Multiset.card_cons]; omega) using 2
    simp only [Multiset.add_cons, Multiset.cons_add]
    rw [Multiset.cons_swap a b, Multiset.cons_swap b (nextVal n a b)]
  have hc' : (step s).card = n+2 := by rw [e, Multiset.card_cons, hc]
  have hs' : (step s).sum = (n+2 : ℝ)*((a+b)/2) := by
    rw [e, Multiset.sum_cons, hs]; unfold nextVal; ring
  have e' : step (step s) = nextVal (n+2) a b ::ₘ step s := by
    rw [step, hc', hs', hm']
    congr 1
    unfold nextVal
    push_cast
    ring
  refine ⟨hm, hm', ?_, ?_, ?_, a ::ₘ l, ?_, ?_, hlow⟩
  · rw [e', Multiset.card_cons, hc']
  · rw [e', Multiset.sum_cons, hs']; unfold nextVal; push_cast; ring
  · simp only [Multiset.mem_cons, forall_eq_or_imp]
    exact ⟨hn _, hn _, hb⟩
  · rw [e', e, he]
    simp only [Multiset.add_cons, Multiset.cons_add]
    rw [Multiset.cons_swap a b, Multiset.cons_swap b (nextVal n a b),
      Multiset.cons_swap b (nextVal (n+2) a b), Multiset.cons_swap (nextVal n a b) (nextVal (n+2) a b)]
  · simp only [Multiset.card_cons]; omega

def Settles (s : Bag) (v : ℝ) := ∃ N : ℕ, ∀ k ≥ N, median (step^[k] s) = v

lemma back {s : Bag} {v : ℝ} (h : Settles (step s) v) : Settles s v := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N+1, ?_⟩
  rintro (_|k) hk
  · omega
  · rw [Function.iterate_succ_apply]
    exact hN k (by omega)

lemma fixed {a : ℝ} (k : ℕ) {s : Bag} {n : ℕ} {u : Bag}
    (h : Ready s n a u) (hm : a ∈ u) : median (step^[k] s) = a := by
  induction k using Nat.strong_induction_on generalizing s n u with
  | h k ih =>
    obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem hm
    obtain ⟨hs,ht,hr⟩ := advance h (fun z hz => h.2.2.1 z (by simp [hz]))
    match k with
    | 0 => simp [hs]
    | 1 => exact ht
    | k+2 =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ih k (by omega) hr (by simp [nextVal])

lemma pick_perm (a : Pt) (l : List Pt) :
    (a :: l).Perm ((pick a l).1 :: (pick a l).2) := by
  induction l generalizing a with
  | nil => exact List.Perm.refl _
  | cons b l ih =>
    simp only [pick]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons _ (ih b)).trans (List.Perm.swap _ _ _)

/-- Integer endpoint data are evaluated with nonnegative weights. -/
noncomputable def ev (u v : ℝ) (p : Pt) := u*p.1 + v*p.2

lemma bump_cast {n a b : ℕ} (h : a ≤ b) (he : n*(b-a)%2 = 0) :
    (bump n a b : ℝ) = nextVal n a b := by
  have he' : 2 * (n*(b-a)/2) = n*(b-a) := by omega
  have ht := congrArg Nat.cast (α := ℕ) (β := ℝ) he'
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h] at ht
  unfold bump nextVal
  rw [Nat.cast_add]
  norm_num at ht
  linarith

lemma new_ev (u v : ℝ) {a b : Pt} {n : ℕ}
    (h : below a b = true) (he : exactHalf n a b = true) :
    ev u v (newPt n a b) = nextVal n (ev u v a) (ev u v b) := by
  simp only [below, Bool.and_eq_true, Nat.ble_eq] at h
  simp only [exactHalf, Bool.and_eq_true, beq_iff_eq] at he
  simp only [ev, newPt, bump_cast h.1 he.1, bump_cast h.2 he.2, nextVal]
  ring

def bag (f : Pt → ℝ) (l : List Pt) : Bag := ↑(l.map f)

lemma bag_cons (f : Pt → ℝ) (a : Pt) (l : List Pt) :
    bag f (a :: l) = f a ::ₘ bag f l := rfl

lemma run_sound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    {g : Pt} {k n : ℕ} {a h : Pt} {l : List Pt} {s : Bag}
    (hr : run g k n a h l = true)
    (hs : Ready s n (ev u v a) (bag (ev u v) (h :: l))) :
    Settles s (ev u v g) := by
  induction k generalizing s n a h l with
  | zero =>
    simp only [run, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hr
    obtain ⟨rfl,hm⟩ := hr
    exact ⟨0,fun k _ => fixed k hs (by
      unfold bag
      exact Multiset.mem_coe.mpr (List.mem_map_of_mem hm))⟩
  | succ k ih =>
    simp only [run, Bool.and_eq_true] at hr
    obtain ⟨⟨⟨⟨hab,hmin⟩,he⟩,he'⟩,hr⟩ := hr
    let b := (pick h l).1
    let w := (pick h l).2
    have eq : bag (ev u v) (h :: l) = ev u v b ::ₘ bag (ev u v) w :=
      Multiset.coe_eq_coe.mpr ((pick_perm h l).map _)
    rw [eq] at hs
    have hmin' : ∀ z ∈ bag (ev u v) w, ev u v b ≤ z := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hz)
      have H : below b p = true := List.all_eq_true.mp hmin p hp
      simp only [below, Bool.and_eq_true, Nat.ble_eq] at H
      exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr H.1) hu)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr H.2) hv)
    have hs' := (advance hs hmin').2.2
    apply back
    apply back
    apply ih hr
    rw [bag_cons, bag_cons, new_ev u v hab he, new_ev u v hab he']
    exact hs'

lemma init_ready (x : ℝ) (hx : 1/2 ≤ x) (hx' : x ≤ 1) :
    Ready (step {0,x,1}) 3 x ({1,3*x-1} : Bag) := by
  have hm : median {0,x,1} = x := by
    convert oddMed {0} {1} x (by simp; linarith) (by simpa) (by simp) using 2
    simp [Multiset.singleton_add]
    exact Multiset.cons_swap _ _ _
  have he : step {0,x,1} = (3*x-1) ::ₘ ({0,x,1} : Bag) := by
    rw [step, hm]
    congr 1
    simp
    ring
  rw [he]
  refine ⟨by simp, by simp; ring, ?_, {0}, ?_, by simp, by simp; linarith⟩
  · simp [hx']; linarith
  · simp only [Multiset.singleton_add]
    change (3*x-1) ::ₘ 0 ::ₘ x ::ₘ ({1} : Bag) = 0 ::ₘ x ::ₘ 1 ::ₘ ({3*x-1} : Bag)
    rw [Multiset.cons_swap (3*x-1) 0, Multiset.cons_swap (3*x-1) x]
    change 0 ::ₘ x ::ₘ (3*x-1) ::ₘ 1 ::ₘ (0 : Bag) = _
    rw [Multiset.cons_swap (3*x-1) 1]
    rfl

lemma cert_sound {k : ℕ} {p q g : Pt} (hc : cert k p q g = true)
    (hp : q.1 ≤ 3*p.1) (hp' : q.2 ≤ 3*p.2)
    {u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : 1/2 ≤ x) (hx' : x ≤ 1)
    (h1 : ev u v q = 1) (h2 : ev u v p = x) : Value x (ev u v g) := by
  apply back
  apply run_sound hu hv hc
  have h3 : ev u v (3*p.1-q.1, 3*p.2-q.2) = 3*x-1 := by
    rw [← h2, ← h1]
    simp only [ev, Nat.cast_sub hp, Nat.cast_sub hp', Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [bag_cons, bag_cons, h1, h2, h3]
  exact init_ready x hx hx'

def Piece (l r a b : ℝ) := ∀ x ∈ Set.Icc l r, Value x (a*x+b)

set_option maxHeartbeats 500000 in
lemma piece_of_cert {k : ℕ} {p q g : Pt} {l r a b : ℝ} (hc : cert k p q g = true)
    (h : q.1 ≤ 3*p.1 ∧ q.2 ≤ 3*p.2 ∧ (0 : ℝ) < q.1 ∧ (0 : ℝ) < q.2 ∧
      1/2 ≤ l ∧ l < r ∧ r ≤ 1 ∧
      (p.1 : ℝ) = q.1*l ∧ (p.2 : ℝ) = q.2*r ∧
      (g.1 : ℝ) = q.1*(a*l+b) ∧ (g.2 : ℝ) = q.2*(a*r+b)) :
    Piece l r a b := by
  obtain ⟨hp,hp',hq,hq',hl,hlr,hr,hp1,hp2,hg1,hg2⟩ := h
  rintro x ⟨hxl,hxr⟩
  let u := (r-x)/(r-l)/(q.1 : ℝ)
  let v := (x-l)/(r-l)/(q.2 : ℝ)
  have hrl := sub_pos.mpr hlr
  have hu : 0 ≤ u := div_nonneg (div_nonneg (sub_nonneg.mpr hxr) hrl.le) hq.le
  have hv : 0 ≤ v := div_nonneg (div_nonneg (sub_nonneg.mpr hxl) hrl.le) hq'.le
  have h1 : ev u v q = 1 := by
    unfold ev u v
    field_simp
    ring
  have h2 : ev u v p = x := by
    unfold ev u v
    rw [hp1,hp2]
    field_simp
    ring
  have h3 : ev u v g = a*x+b := by
    unfold ev u v
    rw [hg1,hg2]
    field_simp
    ring
  rw [← h3]
  exact cert_sound hc hp hp' hu hv (hl.trans hxl) (hxr.trans hr) h1 h2

/-- Clear dyadic denominators before iterating. Each division is checked. -/
def scale (i j : ℕ) : Pt := (i * 2^140, j * 2^140)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma initial : Piece (1/2) (5119/10000) (333/8) (-325/16) := by
  apply piece_of_cert (k := 34) (p := scale 1 40952) (q := scale 2 80000)
    (g := scale 1 79627)
  · decide +kernel
  · norm_num [scale]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma leftPiece : Piece (2911001/5684610) (339/662) (-2840973/32) (2909701/64) := by
  apply piece_of_cert (k := 133) (p := scale 2911001 339) (q := scale 5684610 662)
    (g := scale 5701776 662)
  · decide +kernel
  · norm_num [scale]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma middle : Piece (339/662) (2909629/5681930) (2842297/32) (-2910929/64) := by
  apply piece_of_cert (k := 133) (p := scale 339 2909629) (q := scale 662 5681930)
    (g := scale 662 5699104)
  · decide +kernel
  · norm_num [scale]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma rightPiece : Piece (2909629/5681930) (249694/487603) (333/8) (-325/16) := by
  apply piece_of_cert (k := 133) (p := scale 2909629 3995104) (q := scale 5681930 7801648)
    (g := scale 5699104 7825229)
  · decide +kernel
  · norm_num [scale]

lemma unique_value {x y z : ℝ} (h : Value x y) (g : Value x z) : y = z := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := g
  exact (hn (max n m) (le_max_left _ _)).symm.trans (hm _ (le_max_right _ _))

lemma no_corner {l r a b x : ℝ} (h : Piece l r a b)
    (hl : l < x) (hr : x < r) : ¬ Corner x := by
  rintro ⟨i,j,v,c,d,_,hi,hj,_,hne,hc,hd⟩
  have h0 := unique_value (h x ⟨hl.le,hr.le⟩) (hc x ⟨hi.le,le_rfl⟩)
  rw [sub_self, mul_zero, add_zero] at h0
  have H₁ := max_lt hl hi
  have H₂ := lt_min hr hj
  have h1 := unique_value
    (h (max l i) ⟨le_max_left _ _, H₁.le.trans hr.le⟩)
    (hc _ ⟨le_max_right _ _, H₁.le⟩)
  have h2 := unique_value
    (h (min r j) ⟨hl.le.trans H₂.le, min_le_left _ _⟩)
    (hd _ ⟨H₂.le, min_le_right _ _⟩)
  apply hne
  calc
    c = a := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr H₁.ne)
      linarith
    _ = d := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr H₂.ne')
      linarith

lemma junction {l x r a b c d : ℝ} (h : Piece l x a b) (g : Piece x r c d)
    (hh : 0 < l ∧ l < x ∧ x < r ∧ r < 1 ∧ a ≠ c) : Corner x := by
  obtain ⟨h0,hl,hr,h1,hne⟩ := hh
  have eq := unique_value (h x ⟨hl.le,le_rfl⟩) (g x ⟨le_rfl,hr.le⟩)
  refine ⟨l,r,a*x+b,a,c,h0,hl,hr,h1,hne,?_,?_⟩
  · intro t ht
    convert h t ht using 1
    ring
  · intro t ht
    rw [eq]
    convert g t ht using 1
    ring

lemma cornerA : Corner ((339/662 : ℚ) : ℝ) := by
  push_cast
  exact junction leftPiece middle (by norm_num)

lemma cornerB : Corner ((2909629/5681930 : ℚ) : ℝ) := by
  push_cast
  exact junction middle rightPiece (by norm_num)

/-- A reduced numerator of 339 leaves a gap between possible abscissae.
All candidates in (1/2,339/662) lie in the interior of the first piece. -/
lemma lower_bound {q : ℚ} (hq : 1/2 < q) (hn : q.num = 339)
    (hc : Corner q) : 339/662 ≤ q := by
  have hq' : ((1/2 : ℚ) : ℝ) < q := Rat.cast_lt.mpr hq
  push_cast at hq'
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have he : (q : ℝ) = 339 / (q.den : ℝ) := by rw [Rat.cast_def, hn]; norm_num
  have hd : q.den ≤ 662 := by
    by_contra! H
    have hh : (663 : ℝ) ≤ q.den := by exact_mod_cast (show 663 ≤ q.den by omega)
    apply no_corner initial hq' _ hc
    rw [he, div_lt_iff₀ hden]
    linarith
  have hd' : (q.den : ℝ) ≤ 662 := by exact_mod_cast hd
  have : (339/662 : ℝ) ≤ q := by
    rw [he, le_div_iff₀ hden]
    linarith
  have hh : ((339/662 : ℚ) : ℝ) ≤ q := by push_cast; exact this
  exact Rat.cast_le.mp hh

end CheckMMM

open CheckMMM

/-- The corner following 339/662 has reduced numerator 2909629. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a246054_c2.main) := by
  rintro ⟨p,q,r,s,t,u,hp,hpq,hqr,hrs,hst,htu,_,hc,np,nq,nr,_⟩
  have hqu := hqr.le.trans (hrs.le.trans (hst.le.trans htu.le))
  have hrU := hrs.le.trans (hst.le.trans htu.le)
  have hq := hp.trans hpq
  have hA := lower_bound hq nq ((hc q hq hqu).mpr (Or.inr (Or.inl rfl)))
  have hqA : q = 339/662 := by
    rcases (hc (339/662) (by norm_num) (hA.trans hqu)).mp cornerA with
      e | e | e | e | e | e
    · rw [← e] at np
      exact absurd np (by decide +kernel)
    · exact e.symm
    all_goals linarith
  subst q
  have hB : (2909629/5681930 : ℚ) ≤ r := by
    by_contra! h
    have hrc := (hc r (hq.trans hqr) hrU).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hl : ((339/662 : ℚ) : ℝ) < r := Rat.cast_lt.mpr hqr
    have hh : (r : ℝ) < ((2909629/5681930 : ℚ) : ℝ) := Rat.cast_lt.mpr h
    push_cast at hl hh
    exact no_corner middle hl hh hrc
  have hrB : r = 2909629/5681930 := by
    rcases (hc (2909629/5681930) (by norm_num) (hB.trans hrU)).mp cornerB with
      e | e | e | e | e | e
    · linarith
    · norm_num at e
    · exact e.symm
    all_goals linarith
  rw [hrB] at nr
  exact absurd nr (by decide +kernel)
