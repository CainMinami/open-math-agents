import OMAStatements.S_oeis_a250122_c2

open OMA.S_oeis_a250122_c2
namespace Net
open Axis

def bit (b : Bool) : ℕ := if b then 1 else 0
def level (b : Bool) (i : ℕ) (j : ℤ) : ℕ :=
  if j < 0 then ((i : ℤ) - j).toNat else if j ≤ i + (bit b : ℤ) then i else (j - bit b).toNat

def inward (b : Bool) (p : Axis) (i : ℕ) (j : ℤ) : Prop :=
  match b, p with
  | false, .x => i > 0 ∨ j = 0
  | false, .y => j ≤ -1
  | false, .z => j > i
  | true, .x => False
  | true, .y => j > 0
  | true, .z => j ≤ i

open Classical in
noncomputable def dist (v : V) : ℕ :=
  4 * level v.b v.i v.j + 2 * bit v.b + bit v.s +
    (if inward v.b v.p v.i v.j then 0 else 1)

lemma edge (v : V) : dist v ≤ dist (cross v) + 1 ∧
    (inward v.b v.p v.i v.j → v ≠ origin → dist v = dist (cross v) + 1) := by
  rcases v with ⟨s,b,p,i,j⟩
  cases s <;> cases i <;> cases b <;> cases p <;>
    simp only [cross, Nat.succ_ne_zero, if_false, if_true] <;>
    simp only [dist] <;> split_ifs <;>
    simp [origin, level, inward, bit] at * <;> (try split_ifs) <;> omega

lemma zero : dist origin = 0 := by
  simp [dist, origin, bit, level, inward]

lemma turn (v : V) (q : Axis) : dist v ≤ dist {v with p := q} + 1 := by
  simp only [dist]
  split_ifs <;> omega

lemma lower : ∀ n v, walk n v → dist v ≤ n
  | 0, _, rfl => zero.le
  | n+1, v, .inl h => (edge v).1.trans (Nat.succ_le_succ (lower n _ h))
  | n+1, v, .inr ⟨q,_,h⟩ => (turn v q).trans (Nat.succ_le_succ (lower n _ h))

lemma path (v : V) : walk (dist v) v := by
  by_cases h : v = origin
  · rw [h, zero, walk]
  by_cases hv : inward v.b v.p v.i v.j
  · have e := (edge v).2 hv h
    rw [e, walk]
    exact .inl (path _)
  have ⟨q, hq⟩ : ∃ q, inward v.b q v.i v.j := by
    by_contra! c
    have := c x; have := c y; have := c z
    cases g : v.b <;> simp [inward, g] at * <;> omega
  have e : dist v = dist {v with p := q} + 1 := by simp [dist, hv, hq]
  rw [e, walk]
  exact .inr ⟨q, fun f => hv (f ▸ hq), path _⟩
termination_by dist v
decreasing_by all_goals omega

lemma sphere (n : ℕ) : a n = Set.ncard {v | dist v = n} := by
  have h (v : V) : IsLeast {m | walk m v} (dist v) := ⟨path v, fun m => lower m v⟩
  exact congrArg Set.ncard (Set.ext fun v => ⟨(h v).unique, fun g => g ▸ h v⟩)

def idx (b : Bool) (k i : ℕ) (j : ℤ) : ℤ :=
  if j ≤ i + (bit b : ℤ) then j else 2*(k : ℤ) + bit b - i

def point (b : Bool) (k : ℕ) (t : ℤ) : ℕ × ℤ :=
  if t < 0 then ((k+t).toNat,t)
  else if t ≤ k + (bit b : ℤ) then (k,t)
  else ((2*(k : ℤ)+bit b-t).toNat,k+(bit b : ℤ))

def bounds (b : Bool) (k : ℕ) (p : Axis) (near : Bool) : ℤ × ℤ :=
  let m : ℤ := k
  if near then
    match b,p with
    | false,.x => if k = 0 then (0,1) else (1-m,2*m)
    | false,.y => (-m,0)
    | false,.z => (m+1,2*m+1)
    | true,.x => (0,0)
    | true,.y => (1,2*m+2)
    | true,.z => (-m,m+1)
  else (-m,2*m+bit b+1)

lemma rule (b : Bool) (k i : ℕ) (j : ℤ) (p : Axis) (r : Bool)
    (h : level b i j = k) :
    (r = true → inward b p i j) ↔
    idx b k i j ∈ Set.Ico (bounds b k p r).1 (bounds b k p r).2 := by
  cases r <;> cases b <;> cases p <;> simp [bounds, inward, idx, level, bit] at * <;>
    split_ifs at * <;> (try dsimp) <;> omega

def layer (s b : Bool) (k : ℕ) (r : Bool) : Set V :=
  {v | v.s = s ∧ v.b = b ∧ level v.b v.i v.j = k ∧ (r = true → inward v.b v.p v.i v.j)}

def part (s b : Bool) (k : ℕ) (r : Bool) (p : Axis) : Set V :=
  {v | v ∈ layer s b k r ∧ v.p = p}

lemma piece (s b : Bool) (k : ℕ) (r : Bool) (p : Axis) :
    (part s b k r p).Finite ∧
    (part s b k r p).ncard = ((bounds b k p r).2 - (bounds b k p r).1).toNat := by
  have d : ∀ t ∈ Set.Ico (bounds b k p r).1 (bounds b k p r).2,
      level b (point b k t).1 (point b k t).2 = k ∧
      idx b k (point b k t).1 (point b k t).2 = t := by
    intro t ht
    have : -(k : ℤ) ≤ t ∧ t < 2*k+bit b+1 := by
      cases r <;> cases b <;> cases p <;> simp [bounds, bit] at * <;> (try split_ifs at *) <;> (try simp_all) <;> omega
    unfold point
    split_ifs <;> simp only [level,idx] <;> split_ifs <;> omega
  have bij : Set.BijOn (fun t => (⟨s,b,p,(point b k t).1,(point b k t).2⟩ : V))
      (Set.Ico (bounds b k p r).1 (bounds b k p r).2) (part s b k r p) := by
    refine Set.InvOn.bijOn (f' := fun v => idx b k v.i v.j) ⟨fun t h => (d t h).2, ?_⟩
      (fun t h => ⟨⟨rfl,rfl,(d t h).1,(rule b k _ _ p r (d t h).1).2 (by rwa [(d t h).2])⟩,rfl⟩) ?_
    · rintro v ⟨⟨rfl,rfl,h,_⟩,rfl⟩
      have e : point v.b k (idx v.b k v.i v.j) = (v.i, v.j) := by
        unfold level at h
        unfold point idx
        split_ifs at * <;> simp [Prod.ext_iff] <;> omega
      simp [e]
    · rintro v ⟨⟨rfl,rfl,h,g⟩,rfl⟩
      exact (rule _ _ _ _ _ _ h).1 g
  rw [← bij.ncard_eq, ← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico]
  exact ⟨bij.finite_iff_finite.1 (Set.finite_Ico _ _), rfl⟩

def size (b : Bool) (k : ℕ) (r : Bool) : ℕ :=
  let f p := ((bounds b k p r).2 - (bounds b k p r).1).toNat
  f x + f y + f z

lemma count (s b : Bool) (k : ℕ) (r : Bool) :
    (layer s b k r).Finite ∧ (layer s b k r).ncard = size b k r := by
  have ex : layer s b k r = part s b k r x ∪ part s b k r y ∪ part s b k r z := by
    ext v
    cases h : v.p <;> simp [part, h]
  have d (p q : Axis) (h : p ≠ q) : Disjoint (part s b k r p) (part s b k r q) :=
    Set.disjoint_left.2 fun v f g => h (f.2.symm.trans g.2)
  obtain ⟨fx,hx⟩ := piece s b k r x
  obtain ⟨fy,hy⟩ := piece s b k r y
  obtain ⟨fz,hz⟩ := piece s b k r z
  rw [ex]
  refine ⟨(fx.union fy).union fz, ?_⟩
  rw [Set.ncard_union_eq (Set.disjoint_union_left.2 ⟨d x z nofun, d y z nofun⟩) (fx.union fy) fz,
    Set.ncard_union_eq (d x y nofun) fx fy,hx,hy,hz]
  rfl

lemma card (s b d : Bool) (k l n : ℕ) (h : n = 4*k+2*bit b+bit s)
    (g : n = 4*l+2*bit d+bit (!s)+1) :
    a n = size b k true + (size d l false - size d l true) := by
  have e : {v | dist v = n} = layer s b k true ∪ (layer (!s) d l false \ layer (!s) d l true) := by
    subst h
    ext ⟨t,c,p,i,j⟩
    by_cases f : inward c p i j <;> cases s <;> cases t <;> cases c <;> cases b <;> cases d <;>
      simp [dist,layer,bit,f] at * <;> omega
  have ⟨u, v⟩ := count (!s) d l false
  have ⟨w, m⟩ := count (!s) d l true
  rw [sphere, e, Set.ncard_union_eq _ (count s b k true).1 u.sdiff, Set.ncard_sdiff _ w,
    (count s b k true).2, v, m]
  · exact fun _ h => ⟨h.1, h.2.1, h.2.2.1, by simp⟩
  · exact Set.disjoint_left.2 fun _ h g => by cases s <;> simpa [h.1] using g.1.1

lemma closed (k : ℕ) :
    a (4*k) = (if k = 0 then 1 else 10*k - 2) ∧
    a (4*k+1) = 9*k+3 ∧ a (4*k+2) = (if k = 0 then 4 else 8*k+6) ∧
    a (4*k+3) = 9*k+6 := by
  rw [card true false false k k (4*k+1) rfl rfl, card false true false k k (4*k+2) rfl rfl,
    card true true true k k (4*k+3) rfl rfl]
  cases k with
  | zero =>
    have h0 : {v | dist v = 0} = layer false false 0 true := by
      ext ⟨s,b,p,i,j⟩
      by_cases h : inward b p i j <;> cases s <;> cases b <;> simp [dist,bit,layer,h]
    rw [Nat.mul_zero,sphere,h0,(count _ _ _ _).2]
    decide
  | succ k =>
    rw [card false false true (k+1) k (4*(k+1)) rfl rfl]
    simp [size,bounds,bit]
    omega

def coeff (n : ℤ) : ℤ :=
  let k := n / 4
  if n < 0 then 0 else if n = 0 then 1 else if n = 2 then 4
  else if n % 4 = 0 then 10*k-2 else if n % 4 = 1 then 9*k+3
  else if n % 4 = 2 then 8*k+6 else 9*k+6

lemma evalC (n : ℤ) : c n = coeff n := by
  unfold c coeff
  obtain ⟨k, r|r|r|r⟩ : ∃ k, n.toNat = 4*k ∨ n.toNat = 4*k+1 ∨ n.toNat = 4*k+2 ∨ n.toNat = 4*k+3 :=
    ⟨n.toNat/4, by omega⟩
  all_goals
    simp only [r, closed k]
    split_ifs <;> omega

lemma series : generatingFunction := by
  intro n
  simp only [evalC]
  by_cases hn : n < 9
  · interval_cases n <;> decide
  rw [List.getD_eq_default _ _ (by simp; omega)]
  obtain r|r|r|r : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  all_goals
    simp (disch := omega) only [coeff, if_pos, if_neg]
    omega

end Net

theorem OMA.solution : type_of% @OMA.S_oeis_a250122_c2.main :=
  ⟨Net.closed, Net.series⟩
