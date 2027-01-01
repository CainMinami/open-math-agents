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

lemma down (v : V) (h : v ≠ origin) :
    dist v = dist (cross v) + 1 ∨
    ∃ q, q ≠ v.p ∧ dist v = dist {v with p := q} + 1 := by
  by_cases hv : inward v.b v.p v.i v.j
  · exact Or.inl ((edge v).2 hv h)
  have ex : ∃ q, inward v.b q v.i v.j := by
    rcases v with ⟨s,b,p,i,j⟩
    cases b
    · by_cases hj : j ≤ -1
      · exact ⟨y,hj⟩
      by_cases hi : j > i
      · exact ⟨z,hi⟩
      exact ⟨x, by simp [inward]; omega⟩
    · by_cases hj : j > 0
      · exact ⟨y,hj⟩
      exact ⟨z, by simp [inward]; omega⟩
  obtain ⟨q,hq⟩ := ex
  refine Or.inr ⟨q, fun e => hv (e ▸ hq), ?_⟩
  simp [dist, hv, hq]

lemma lower (n : ℕ) (v : V) (h : walk n v) : dist v ≤ n := by
  induction n generalizing v with
  | zero => rw [walk] at h; subst v; exact zero.le
  | succ n ih =>
    rw [walk] at h
    rcases h with h | ⟨q,_,h⟩
    · exact (edge v).1.trans (Nat.succ_le_succ (ih _ h))
    · exact (turn v q).trans (Nat.succ_le_succ (ih _ h))

lemma path (v : V) : walk (dist v) v := by
  by_cases h : v = origin
  · rw [h, zero, walk]
  rcases down v h with e | ⟨q,hq,e⟩
  · rw [e, walk]
    exact Or.inl (path (cross v))
  · rw [e, walk]
    exact Or.inr ⟨q,hq,path _⟩
termination_by dist v
decreasing_by all_goals omega

lemma sphere (n : ℕ) : a n = Set.ncard {v | dist v = n} := by
  unfold a
  congr 1
  ext v
  change IsLeast {m | walk m v} n ↔ dist v = n
  constructor
  · intro h
    exact le_antisymm (lower _ _ h.1) (h.2 (path v))
  · rintro rfl
    exact ⟨path v, fun m hm => lower m v hm⟩

/- 每个半平面内，一层由两条侧边和中间一段组成。按顺序编号。 -/
def idx (b : Bool) (k i : ℕ) (j : ℤ) : ℤ :=
  if j ≤ i + (bit b : ℤ) then j else 2*(k : ℤ) + bit b - i

def point (b : Bool) (k : ℕ) (t : ℤ) : ℕ × ℤ :=
  if t < 0 then ((k+t).toNat,t)
  else if t ≤ k + (bit b : ℤ) then (k,t)
  else ((2*(k : ℤ)+bit b-t).toNat,k+(bit b : ℤ))

lemma encode (b : Bool) (k i : ℕ) (j : ℤ) (h : level b i j = k) :
    -(k : ℤ) ≤ idx b k i j ∧ idx b k i j < 2*(k : ℤ)+bit b+1 ∧
    point b k (idx b k i j) = (i,j) := by
  unfold level at h
  unfold point idx
  split_ifs at * <;> simp only [Prod.mk.injEq,and_true] <;> omega

lemma decode (b : Bool) (k : ℕ) (t : ℤ) (h : -(k : ℤ) ≤ t)
    (g : t < 2*(k : ℤ)+bit b+1) :
    level b (point b k t).1 (point b k t).2 = k ∧
    idx b k (point b k t).1 (point b k t).2 = t := by
  unfold point
  split_ifs <;> simp only [level,idx] <;> split_ifs <;> omega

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

lemma inside (b : Bool) (k : ℕ) (p : Axis) (r : Bool) (t : ℤ)
    (h : t ∈ Set.Ico (bounds b k p r).1 (bounds b k p r).2) :
    -(k : ℤ) ≤ t ∧ t < 2*(k : ℤ)+bit b+1 := by
  cases r <;> cases b <;> cases p <;> simp [bounds, bit] at * <;>
    (try split_ifs at *) <;> (try simp_all) <;> omega

lemma rule (b : Bool) (k i : ℕ) (j : ℤ) (p : Axis) (r : Bool)
    (h : level b i j = k) :
    (r = true → inward b p i j) ↔
    idx b k i j ∈ Set.Ico (bounds b k p r).1 (bounds b k p r).2 := by
  have he := encode b k i j h
  cases r
  · simpa [bounds] using And.intro he.1 he.2.1
  clear he
  cases b <;> cases p <;> simp [bounds, inward, idx, level, bit] at * <;>
    split_ifs at * <;> (try dsimp) <;> omega

def layer (s b : Bool) (k : ℕ) (r : Bool) : Set V :=
  {v | v.s = s ∧ v.b = b ∧ level b v.i v.j = k ∧ (r = true → inward b v.p v.i v.j)}

def part (s b : Bool) (k : ℕ) (r : Bool) (p : Axis) : Set V :=
  {v | v ∈ layer s b k r ∧ v.p = p}

lemma piece (s b : Bool) (k : ℕ) (r : Bool) (p : Axis) :
    (part s b k r p).Finite ∧
    (part s b k r p).ncard = ((bounds b k p r).2 - (bounds b k p r).1).toNat := by
  have bij : Set.BijOn (fun v : V => idx b k v.i v.j) (part s b k r p)
      (Set.Ico (bounds b k p r).1 (bounds b k p r).2) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s',b',q,i,j⟩ ⟨⟨hs,hb,hk,hr⟩,hp⟩
      change q = p at hp
      subst q
      exact (rule b k i j p r hk).mp hr
    · rintro ⟨s₁,b₁,p₁,i,j⟩ ⟨⟨hs,hb,hk,_⟩,hp⟩ ⟨s₂,b₂,p₂,l,m⟩ ⟨⟨ht,hc,hl,_⟩,hq⟩ e
      change idx b k i j = idx b k l m at e
      have eq := (encode b k i j hk).2.2
      rw [e, (encode b k l m hl).2.2] at eq
      simp only [Prod.mk.injEq] at eq
      simp only at hs hb hp ht hc hq
      rw [hs,hb,hp,ht,hc,hq,eq.1,eq.2]
    · intro t ht
      obtain ⟨h,g⟩ := inside b k p r t ht
      obtain ⟨hl,hi⟩ := decode b k t h g
      refine ⟨⟨s,b,p,(point b k t).1,(point b k t).2⟩, ⟨⟨rfl,rfl,hl,?_⟩,rfl⟩,hi⟩
      apply (rule b k _ _ p r hl).mpr
      rwa [hi]
  refine ⟨bij.finite_iff_finite.mpr (Set.finite_Ico _ _), ?_⟩
  rw [bij.ncard_eq, ← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico]

def size (b : Bool) (k : ℕ) (r : Bool) : ℕ :=
  if r then if b then 4*k+2 else if k = 0 then 1 else 5*k-1
  else 3*(3*k+bit b+1)

lemma count (s b : Bool) (k : ℕ) (r : Bool) :
    (layer s b k r).Finite ∧ (layer s b k r).ncard = size b k r := by
  have ex : layer s b k r = part s b k r x ∪ part s b k r y ∪ part s b k r z := by
    ext v
    simp only [part, Set.mem_union, Set.mem_ofPred_eq]
    cases v.p <;> simp
  have d : Disjoint (part s b k r x) (part s b k r y) := by
    rw [Set.disjoint_left]
    intro v hx hy
    exact Axis.noConfusion (hx.2.symm.trans hy.2)
  have e : Disjoint (part s b k r x ∪ part s b k r y) (part s b k r z) := by
    rw [Set.disjoint_left]
    rintro v (h|h) hz <;> exact Axis.noConfusion (h.2.symm.trans hz.2)
  obtain ⟨fx,hx⟩ := piece s b k r x
  obtain ⟨fy,hy⟩ := piece s b k r y
  obtain ⟨fz,hz⟩ := piece s b k r z
  rw [ex]
  refine ⟨(fx.union fy).union fz, ?_⟩
  rw [Set.ncard_union_eq e (fx.union fy) fz, Set.ncard_union_eq d fx fy,hx,hy,hz]
  cases b <;> cases r <;> cases k <;> simp [bounds,size,bit] <;> omega

def outer (s b : Bool) (k : ℕ) : Set V := layer s b k false \ layer s b k true

lemma outCount (s b : Bool) (k : ℕ) :
    (outer s b k).Finite ∧ (outer s b k).ncard = size b k false - size b k true := by
  have h : layer s b k true ⊆ layer s b k false := by
    rintro v ⟨hs,hb,hk,_⟩
    exact ⟨hs,hb,hk,by simp⟩
  unfold outer
  exact ⟨(count s b k false).1.sdiff, by
    rw [Set.ncard_sdiff h (count s b k true).1,(count s b k false).2,(count s b k true).2]⟩

lemma both (s b d : Bool) (k l : ℕ) :
    (layer s b k true ∪ outer (!s) d l).ncard =
    size b k true + (size d l false - size d l true) := by
  have h : Disjoint (layer s b k true) (outer (!s) d l) := by
    rw [Set.disjoint_left]
    intro v hv hw
    have e : s = !s := hv.1.symm.trans hw.1.1
    cases s <;> contradiction
  rw [Set.ncard_union_eq h (count s b k true).1 (outCount (!s) d l).1,
    (count s b k true).2, (outCount (!s) d l).2]

lemma closed (k : ℕ) :
    a (4*k) = (if k = 0 then 1 else 10*k - 2) ∧
    a (4*k+1) = 9*k+3 ∧ a (4*k+2) = (if k = 0 then 4 else 8*k+6) ∧
    a (4*k+3) = 9*k+6 := by
  have h0 : {v | dist v = 0} = layer false false 0 true := by
    ext v
    rcases v with ⟨s,b,p,i,j⟩
    by_cases h : inward b p i j <;> cases s <;> cases b <;>
      simp [dist,bit,layer,h]
  have h4 (k : ℕ) : {v | dist v = 4*(k+1)} = layer false false (k+1) true ∪ outer (!false) true k := by
    ext v
    rcases v with ⟨s,b,p,i,j⟩
    by_cases h : inward b p i j <;> cases s <;> cases b <;>
      simp [dist,bit,outer,layer,h] <;> omega
  have h1 : {v | dist v = 4*k+1} = layer true false k true ∪ outer (!true) false k := by
    ext v
    rcases v with ⟨s,b,p,i,j⟩
    by_cases h : inward b p i j <;> cases s <;> cases b <;>
      simp [dist,bit,outer,layer,h] <;> omega
  have h2 : {v | dist v = 4*k+2} = layer false true k true ∪ outer (!false) false k := by
    ext v
    rcases v with ⟨s,b,p,i,j⟩
    by_cases h : inward b p i j <;> cases s <;> cases b <;>
      simp [dist,bit,outer,layer,h] <;> omega
  have h3 : {v | dist v = 4*k+3} = layer true true k true ∪ outer (!true) true k := by
    ext v
    rcases v with ⟨s,b,p,i,j⟩
    by_cases h : inward b p i j <;> cases s <;> cases b <;>
      simp [dist,bit,outer,layer,h] <;> omega
  rw [sphere,sphere,sphere,sphere,h1,h2,h3,both,both,both]
  refine ⟨?_,by simp [size,bit]; split_ifs <;> omega⟩
  cases k with
  | zero => rw [Nat.mul_zero,h0,(count _ _ _ _).2]; rfl
  | succ k => rw [h4 k,both]; simp [size,bit]; omega

def coeff (n : ℤ) : ℤ :=
  let k := n / 4
  if n < 0 then 0 else if n = 0 then 1 else if n = 2 then 4
  else if n % 4 = 0 then 10*k-2 else if n % 4 = 1 then 9*k+3
  else if n % 4 = 2 then 8*k+6 else 9*k+6

lemma evalC (n : ℤ) : c n = coeff n := by
  unfold c coeff
  by_cases hn : n < 0
  · simp [hn]
  rw [if_neg hn]
  let k := n.toNat / 4
  obtain ⟨e,f,g,h⟩ := closed k
  have r : n.toNat = 4*k ∨ n.toNat = 4*k+1 ∨ n.toNat = 4*k+2 ∨ n.toNat = 4*k+3 := by
    dsimp [k]; omega
  rcases r with r|r|r|r <;> rw [r] <;> simp only [e,f,g,h] <;> split_ifs <;> omega

lemma series : generatingFunction := by
  intro n
  simp only [evalC]
  by_cases hn : n < 9
  · interval_cases n <;> decide
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
  change _ = (0 : ℤ)
  have r : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases r with r|r|r|r <;>
    simp (disch := omega) only [coeff, if_pos, if_neg] <;> omega

end Net

theorem OMA.solution : type_of% @OMA.S_oeis_a250122_c2.main :=
  ⟨Net.closed, Net.series⟩
