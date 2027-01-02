import OMAStatements.S_oeis_a377111_c2
open OMA.S_oeis_a377111_c2
namespace A377111
abbrev Quad (R : Type) := R × R × R × R
def lin {R : Type} [CommSemiring R] (x : Quad R) : Quad R :=
  let (u,v,w,t) := x
  (2*u+2*v+3*w,u+2*v+3*t,u+2*w+2*t,v+w+2*t)

def z (p n : ℕ) : Quad (ZMod p) :=
  let (u,v,w,t) := coords n
  (u,v,w,t)

lemma zs (p n : ℕ) : z p (n+1) = lin (z p n) := by
  unfold z
  rw [coords]
  cases h : coords n with
  | mk u r => obtain ⟨v,w,t⟩ := r; simp [lin]

lemma inj (p : ℕ) [Fact p.Prime] (h : p ≠ 23) :
    Function.Injective (lin (R := ZMod p)) := by
  have hn : (23 : ZMod p) ≠ 0 := by
    have q : ¬ p ∣ 23 := fun e =>
      h ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide)).mp e)
    have := mt (ZMod.natCast_eq_zero_iff 23 p).mp q
    simpa using this
  let inv : Quad (ZMod p) → Quad (ZMod p) := fun (u,v,w,t) =>
    (2*u+10*v+9*w-24*t,5*u+2*v-12*w+9*t,3*u-8*v+2*w+10*t,-4*u+3*v+5*w+2*t)
  have aux (x : Quad (ZMod p)) :
      inv (lin x) = (23*x.1,23*x.2.1,23*x.2.2.1,23*x.2.2.2) := by
    obtain ⟨u,v,w,t⟩ := x
    simp [inv, lin]
    refine ⟨?_,?_,?_,?_⟩ <;> ring
  intro x y e
  have a := congrArg inv e
  rw [aux, aux] at a
  simp only [Prod.mk.injEq, mul_right_inj' hn] at a
  exact Prod.ext a.1 (Prod.ext a.2.1 (Prod.ext a.2.2.1 a.2.2.2))

lemma repeatZ (p i j : ℕ) (h : z p i = z p j) (m : ℕ) :
    z p (i+m) = z p (j+m) := by
  induction m with
  | zero => exact h
  | succ m ih => rw [← Nat.add_assoc, ← Nat.add_assoc, zs, zs, ih]

lemma hit (p n : ℕ) : p ∣ a n ↔ (z p n).2.2.1 = 0 := by
  exact (ZMod.natCast_eq_zero_iff (a n) p).symm

lemma collision {β : Type} [Finite β] (f : ℕ → β) :
    ∃ i d : ℕ, 0 < d ∧ f (i+d) = f i := by
  obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne h with l|l
  · exact ⟨i,j-i,by omega,by rwa [Nat.add_sub_of_le l.le, eq_comm]⟩
  · exact ⟨j,i-j,by omega,by rwa [Nat.add_sub_of_le l.le]⟩

lemma cycleZ (p : ℕ) [Fact p.Prime] :
    ∃ i d : ℕ, 0 < d ∧ p ∣ a i ∧ z p (i+d) = z p i := by
  by_cases h : p = 23
  · subst p
    exact ⟨5,22,by decide,by decide,by decide +kernel⟩
  obtain ⟨i,d,hd,e⟩ := collision (z p)
  refine ⟨0,d,hd,dvd_zero _,?_⟩
  induction i with
  | zero => exact e
  | succ i ih =>
    rw [Nat.succ_add, zs, zs] at e
    exact ih (inj p h e)

lemma infHits (p : ℕ) [Fact p.Prime] : (Set.ofPred fun n => p ∣ a n).Infinite := by
  obtain ⟨i,d,hd,hi,e⟩ := cycleZ p
  apply Set.infinite_of_forall_exists_gt
  intro n
  induction n with
  | zero =>
    refine ⟨i+d,?_,by omega⟩
    change p ∣ a (i+d)
    rwa [hit,e,← hit]
  | succ n ih =>
    obtain ⟨b,hb,l⟩ := ih
    by_cases h : i < b
    · refine ⟨b+d,?_,by omega⟩
      change p ∣ a (b+d)
      have r := repeatZ p _ _ e (b-i)
      rw [show i+d+(b-i) = b+d by omega, show i+(b-i) = b by omega] at r
      rw [hit,r,← hit]
      exact hb
    · refine ⟨i+d,?_,by omega⟩
      change p ∣ a (i+d)
      rwa [hit,e,← hit]

variable {p : ℕ} {k : ℕ → ℕ} (sm : StrictMono k)
  (en : ∀ n, p ∣ a n ↔ ∃ j, k j = n)
include sm en

lemma leastGap (j d : ℕ) (hd : 0 < d) (h : p ∣ a (k j+d)) : gap k j ≤ d := by
  obtain ⟨m,hm⟩ := (en _).mp h
  have l : j < m := sm.lt_iff_lt.mp (by omega)
  have := sm.monotone (show j+1 ≤ m from l)
  unfold gap
  omega

lemma event [NeZero p] : ∃ N d : ℕ, 0 < d ∧ ∀ j : ℕ, N ≤ j → gap k (j+d) = gap k j := by
  obtain ⟨i,d,hd,e⟩ := collision (fun j => z p (k j))
  refine ⟨i,d,hd,?_⟩
  have step (u v : ℕ) (he : z p (k u) = z p (k v)) : gap k u ≤ gap k v := by
    have l : k v < k (v+1) := sm (Nat.lt_succ_self v)
    apply leastGap sm en u _ (by unfold gap; omega)
    rw [hit, repeatZ p _ _ he, show k v + gap k v = k (v+1) by unfold gap; omega, ← hit]
    exact (en _).mpr ⟨_,rfl⟩
  intro j hj
  have he : z p (k (j+d)) = z p (k j) := by
    induction j, hj using Nat.le_induction with
    | base => exact e
    | succ j hj ih =>
      have g := le_antisymm (step _ _ ih) (step _ _ ih.symm)
      have l : k j < k (j+1) := sm (Nat.lt_succ_self j)
      have r : k (j+d) < k (j+d+1) := sm (Nat.lt_succ_self (j+d))
      unfold gap at g
      have eq := repeatZ p _ _ ih (k (j+1)-k j)
      rwa [show k (j+d)+(k (j+1)-k j) = k (j.succ+d) by
             rw [Nat.succ_add, Nat.succ_eq_add_one]; omega, Nat.add_sub_of_le l.le] at eq
  exact le_antisymm (step _ _ he) (step _ _ he.symm)

def red (p : ℕ) (x : Quad ℕ) : Quad ℕ :=
  (x.1%p,x.2.1%p,x.2.2.1%p,x.2.2.2%p)
def res (p n : ℕ) := red p (coords n)
def move (p : ℕ) (x : Quad ℕ) := red p (lin x)
omit sm en in
lemma rs (p n : ℕ) : res p (n+1) = move p (res p n) := by
  unfold res move
  rw [coords]
  obtain ⟨u,v,w,t⟩ := coords n
  simp [red,lin, Nat.add_mod, Nat.mul_mod]

def walk (p : ℕ) : ℕ → Quad ℕ → Option (Quad ℕ)
  | 0, x => if x.2.2.1 = 0 then some x else none
  | m+1, x => if x.2.2.1 = 0 then none else walk p m (move p x)

omit sm en in
lemma walk_ok {m n : ℕ} {x : Quad ℕ} (e : walk p m (res p n) = some x) :
    res p (n+m) = x ∧ p ∣ a (n+m) ∧ ∀ b, n ≤ b → p ∣ a b → n+m ≤ b := by
  have eq (i : ℕ) : (res p i).2.2.1 = 0 ↔ p ∣ a i := (Nat.dvd_iff_mod_eq_zero).symm
  induction m generalizing n with
  | zero =>
    simp only [walk,eq] at e
    split at e
    · exact ⟨Option.some.inj e,by assumption,fun _ l _ => l⟩
    · contradiction
  | succ m ih =>
    simp only [walk,eq,← rs] at e
    split at e
    · contradiction
    next hn =>
      obtain ⟨r,h,l⟩ := ih (n := n+1) e
      rw [show n+m.succ = n+1+m by omega]
      refine ⟨r,h,fun b hb he => l b ?_ he⟩
      exact lt_of_le_of_ne hb (by rintro rfl; contradiction)

def word (w : List ℕ) (j : ℕ) := w.getD (j % w.length) 0

def scan (p : ℕ) (w : List ℕ) : ℕ → ℕ → Quad ℕ → Bool
  | 0, i, x => decide (i = 0 ∧ x = res p 0)
  | f+1, i, x =>
    match word w i with
    | 0 => false
    | m+1 =>
      match walk p m (move p x) with
      | none => false
      | some y => scan p w f ((i+1)%w.length) y

lemma scanStep (w : List ℕ) (j f : ℕ)
    (h : scan p w (f+1) (j%w.length) (res p (k j)) = true) :
    gap k j = word w j ∧
    scan p w f ((j+1)%w.length) (res p (k (j+1))) = true := by
  rw [scan, ← rs, Nat.mod_add_mod,
      show word w (j%w.length) = word w j by simp [word]] at h
  cases e : word w j with
  | zero => simp [e] at h
  | succ m =>
    rw [e] at h
    cases r : walk p m (res p (k j+1)) with
    | none => simp [r] at h
    | some x =>
      simp only [r] at h
      obtain ⟨rx,hx,l⟩ := walk_ok r
      have b := l (k (j+1)) (sm (Nat.lt_succ_self j)) ((en _).mpr ⟨_,rfl⟩)
      have c := leastGap sm en j (1+m) (by omega) (by rwa [← Nat.add_assoc])
      unfold gap at *
      have t : k (j+1) = k j+1+m := by omega
      exact ⟨by omega,by rwa [t,rx]⟩

def fuel (p : ℕ) (w : List ℕ) :=
  w.length * (if p = 41 then 10 else if p = 3 ∨ p = 13 ∨ p = 59 then 2 else 1)
def cert (p : ℕ) (w : List ℕ) : Bool :=
  decide (0 < w.length ∧ 0 < fuel p w) &&
  scan p w (fuel p w) 0 (res p 0) &&
  (List.range w.length).all fun d =>
    d == 0 || (List.range w.length).any fun j => word w (j+d) != word w j

omit sm en in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma certAll : displayed.all (fun x => cert x.1 x.2) = true := by decide +kernel

lemma explicitGaps (w : List ℕ) (mem : (p,w) ∈ displayed) :
    (∀ j, gap k j = word w j) ∧ purePeriod k w.length ∧
    ∀ d, purePeriod k d → w.length ≤ d := by
  have h : cert p w = true := List.all_eq_true.mp certAll _ mem
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hw,hf⟩,hs⟩,minimal⟩ := h
  have init : ∃ f, scan p w (f+1) 0 (res p 0) = true :=
    ⟨fuel p w - 1,by rwa [Nat.sub_add_cancel hf]⟩
  have inv (j : ℕ) : ∃ f, scan p w (f+1) (j%w.length) (res p (k j)) = true := by
    induction j with
    | zero =>
      obtain ⟨i,hi⟩ := (en 0).mp (dvd_zero p)
      have l := sm.monotone (Nat.zero_le i)
      rw [show k 0 = 0 by omega, Nat.zero_mod]
      exact init
    | succ j ih =>
      obtain ⟨f,e⟩ := ih
      have r := (scanStep sm en w j f e).2
      cases f with
      | succ f => exact ⟨f,r⟩
      | zero =>
        simp only [scan,decide_eq_true_eq] at r
        rw [r.1,r.2]
        exact init
  have g (j : ℕ) : gap k j = word w j := by
    obtain ⟨f,h⟩ := inv j
    exact (scanStep sm en w j f h).1
  refine ⟨g,⟨hw,fun j => by rw [g,g]; simp [word]⟩,?_⟩
  intro d hd
  by_contra! l
  have a := List.all_eq_true.mp minimal d (List.mem_range.mpr l)
  simp [Nat.ne_of_gt hd.1, List.any_eq_true] at a
  obtain ⟨j,_,ne⟩ := a
  exact ne (by rw [← g,← g,hd.2])

end A377111
open A377111

theorem OMA.solution : type_of% @OMA.S_oeis_a377111_c2.main := by
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  have inf := infHits p
  have sm := Nat.nth_strictMono inf
  have en : ∀ n, p ∣ a n ↔ ∃ j, Nat.nth (fun i => p ∣ a i) j = n := by
    intro n
    exact Set.ext_iff.mp (Nat.range_nth_of_infinite inf).symm n
  exact ⟨_,sm,en,event sm en,explicitGaps sm en⟩
