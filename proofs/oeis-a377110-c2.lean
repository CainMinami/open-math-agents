import OMAStatements.S_oeis_a377110_c2
open OMA.S_oeis_a377110_c2

namespace A377110
abbrev V (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p
variable {p : ℕ}

def step (x : V p) : V p :=
  let (a,b,c,d) := x
  (2*a+2*b+3*c, a+2*b+3*d, a+2*c+2*d, b+c+2*d)

def orbit (p : ℕ) : ℕ → V p
  | 0 => (1,0,0,0)
  | n+1 => step (orbit p n)

lemma hit (p n : ℕ) : p ∣ a n ↔ (orbit p n).2.1 = 0 := by
  have e : orbit p n = ((↑(coords n).1 : ZMod p), (↑(coords n).2.1 : ZMod p), (↑(coords n).2.2.1 : ZMod p),
      (↑(coords n).2.2.2 : ZMod p)) := by
    induction n with
    | zero => simp [orbit, coords]
    | succ n ih => simp [orbit, ih, step, coords]
  rw [e, ← ZMod.natCast_eq_zero_iff]
  rfl

lemma inj (hp : p.Prime) (hn : p ≠ 23) : Function.Injective (@step p) := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : (23 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 23 := fun hd =>
      ((Nat.dvd_prime (by decide : Nat.Prime 23)).mp hd).elim hp.ne_one hn
    simpa using (mt (ZMod.natCast_eq_zero_iff 23 p).mp h)
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,i⟩ h
  simp only [step, Prod.mk.injEq] at h ⊢
  obtain ⟨u,v,w,t⟩ := h
  refine ⟨mul_left_cancel₀ nz ?_, mul_left_cancel₀ nz ?_,
    mul_left_cancel₀ nz ?_, mul_left_cancel₀ nz ?_⟩
  · linear_combination 2*u + 10*v + 9*w - 24*t
  · linear_combination 5*u + 2*v - 12*w + 9*t
  · linear_combination 3*u - 8*v + 2*w + 10*t
  · linear_combination -4*u + 3*v + 5*w + 2*t

lemma repeatState {i j : ℕ} (e : orbit p i = orbit p j) (n : ℕ) :
    orbit p (i+n) = orbit p (j+n) := by
  induction n with
  | zero => exact e
  | succ n ih => exact congrArg step ih

lemma collision {α : Type} [Finite α] (f : ℕ → α) :
    ∃ i d : ℕ, 0 < d ∧ f i = f (i+d) := by
  obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨i,j-i,by omega,by rwa [Nat.add_sub_of_le h.le]⟩
  · exact ⟨j,i-j,by omega,by rw [Nat.add_sub_of_le h.le,e]⟩

lemma future (hp : p.Prime) (n : ℕ) : ∃ d, 0 < d ∧ (orbit p (n+d)).2.1 = 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  suffices ∃ i d, 0 < d ∧ (orbit p i).2.1 = 0 ∧ orbit p i = orbit p (i+d) by
    obtain ⟨i,d,hd,hz,e⟩ := this
    have loop (m : ℕ) : orbit p (i+m*d) = orbit p i := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, Nat.add_comm (m*d), ← Nat.add_assoc, ← repeatState e, ih]
    have big := Nat.mul_le_mul_left (n+1) hd
    refine ⟨i+(n+1)*d-n, by omega, ?_⟩
    rw [Nat.add_sub_of_le (by omega : n ≤ i+(n+1)*d), loop, hz]
  by_cases h : p = 23
  · subst p
    exact ⟨3,22,by decide,by decide +kernel,by decide +kernel⟩
  obtain ⟨i,d,hd,e⟩ := collision (orbit p)
  have back (j : ℕ) (eq : orbit p j = orbit p (j+d)) :
      orbit p 0 = orbit p (0+d) := by
    induction j with
    | zero => exact eq
    | succ j ih =>
      rw [Nat.succ_add] at eq
      exact ih (inj hp h eq)
  exact ⟨0,d,hd,rfl,back i e⟩

def run (x : V p) : ℕ → V p
  | 0 => x
  | n+1 => step (run x n)

lemma run_eq (i d : ℕ) : run (orbit p i) d = orbit p (i+d) := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg step ih

abbrev First (x : V p) (d : ℕ) : Prop :=
  0 < d ∧ (run x d).2.1 = 0 ∧ ∀ i : Fin d, 0 < i.val → (run x i.val).2.1 ≠ 0

lemma least {x : V p} {d i : ℕ} (h : First x d) (hi : 0 < i)
    (e : (run x i).2.1 = 0) : d ≤ i := by
  by_contra! hl
  exact h.2.2 ⟨i,hl⟩ hi e

lemma unique {x : V p} {d i : ℕ} (h : First x d) (g : First x i) : d = i :=
  le_antisymm (least h g.1 g.2.1) (least g h.1 h.2.1)

structure Good (p : ℕ) (k : ℕ → ℕ) : Prop where
  start : k 0 = 0
  mono : StrictMono k
  first : ∀ j, First (orbit p (k j)) (gap k j)

variable {k : ℕ → ℕ}

lemma advance (h : Good p k) (j : ℕ) :
    run (orbit p (k j)) (gap k j) = orbit p (k (j+1)) := by
  rw [run_eq, gap, Nat.add_sub_of_le (h.mono (Nat.lt_succ_self j)).le]

lemma build (hp : p.Prime) : ∃ k, Good p k := by
  classical
  let f (n : ℕ) := Nat.find (future hp n)
  have spec (n : ℕ) : 0 < f n ∧ (orbit p (n+f n)).2.1 = 0 :=
    Nat.find_spec (future hp n)
  let k : ℕ → ℕ := Nat.rec 0 (fun _ n => n + f n)
  have eq (j : ℕ) : k (j+1) = k j + f (k j) := rfl
  refine ⟨k, rfl, strictMono_nat_of_lt_succ (fun j => ?_), ?_⟩
  · rw [eq]
    exact Nat.lt_add_of_pos_right (spec _).1
  intro j
  rw [gap, eq, Nat.add_sub_cancel_left]
  refine ⟨(spec _).1, by rw [run_eq]; exact (spec _).2, ?_⟩
  intro i hi he
  rw [run_eq] at he
  exact Nat.not_le_of_lt i.isLt (Nat.find_min' (future hp (k j)) ⟨hi,he⟩)

lemma cover (h : Good p k) (n : ℕ) : p ∣ a n ↔ ∃ j, k j = n := by
  rw [hit]
  constructor
  · intro he
    have ex : ∃ j, n < k j := ⟨n+1, lt_of_lt_of_le (Nat.lt_succ_self n) (h.mono.id_le _)⟩
    obtain ⟨j,hj⟩ : ∃ j, Nat.find ex = j := ⟨_,rfl⟩
    have hi := Nat.find_spec ex
    rw [hj] at hi
    cases j with
    | zero => rw [h.start] at hi; omega
    | succ j =>
      have lo : k j ≤ n := le_of_not_gt fun g => by
        have := Nat.find_min' ex g
        omega
      refine ⟨j, ?_⟩
      by_contra ne
      have e : (run (orbit p (k j)) (n-k j)).2.1 = 0 := by
        rw [run_eq, Nat.add_sub_of_le lo, he]
      have := least (h.first j) (by omega : 0 < n-k j) e
      unfold gap at this
      omega
  · rintro ⟨j,rfl⟩
    cases j with
    | zero => rw [h.start]; rfl
    | succ j => rw [← advance h j]; exact (h.first j).2.1

lemma periodic (hp : p.Prime) (h : Good p k) :
    ∃ N d : ℕ, 0 < d ∧ ∀ j : ℕ, N ≤ j → gap k (j+d) = gap k j := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨N,d,hd,e⟩ := collision (fun i => orbit p (k i))
  have eq {i j : ℕ} (he : orbit p (k i) = orbit p (k j)) :
      gap k i = gap k j := by
    apply unique (h.first i)
    rw [he]
    exact h.first j
  refine ⟨N,d,hd,fun j hj => eq ?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact e.symm
  | succ j _ ih =>
    rw [Nat.succ_add, ← advance h (j+d), ← advance h j, eq ih, ih]

def word (w : List ℕ) (i : ℕ) := w.getD (i % w.length) 0

def state (s : List (V p)) (i : ℕ) := s.getD (i % s.length) (0,0,0,0)

lemma certify (h : Good p k) {w : List ℕ} (s : List (V p))
    (hw : 0 < w.length) (hs : 0 < s.length) (hd : w.length ∣ s.length)
    (hz : state s 0 = (1,0,0,0))
    (hc : ∀ i : Fin s.length, First (state s i.val) (word w i.val) ∧
      run (state s i.val) (word w i.val) = state s (i.val+1))
    (hm : ∀ d : Fin w.length, 0 < d.val →
      ∃ i : Fin w.length, word w (i.val+d.val) ≠ word w i.val) :
    (∀ j : ℕ, gap k j = w.getD (j % w.length) 0) ∧
      purePeriod k w.length ∧ (∀ d : ℕ, purePeriod k d → w.length ≤ d) := by
  have trans (j : ℕ) : First (state s j) (word w j) ∧
      run (state s j) (word w j) = state s (j+1) := by
    have t := hc ⟨j % s.length, Nat.mod_lt _ hs⟩
    simpa only [state, word, Nat.mod_mod, Nat.mod_mod_of_dvd j hd,
      Nat.mod_add_mod] using t
  have track (j : ℕ) : orbit p (k j) = state s j := by
    induction j with
    | zero => rw [h.start, hz]; rfl
    | succ j ih =>
      have u := h.first j
      rw [ih] at u
      rw [← advance h j, ih, unique u (trans j).1, (trans j).2]
  have g (j : ℕ) : gap k j = word w j := by
    apply unique (h.first j)
    rw [track]
    exact (trans j).1
  refine ⟨g, ⟨hw, fun j => ?_⟩, ?_⟩
  · simp [g, word]
  intro d hd'
  by_contra! lt
  obtain ⟨i,hi⟩ := hm ⟨d,lt⟩ hd'.1
  exact hi ((g _).symm.trans ((hd'.2 i.val).trans (g _)))

end A377110

open A377110

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a377110_c2.main := by
  intro p hp
  obtain ⟨k,h⟩ := build hp
  refine ⟨k,h.mono,cover h,periodic hp h,?_⟩
  intro w hw
  simp only [displayed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
  rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply certify h (
    [(1, 0, 0, 0)] : List (V 2))
    all_goals decide +kernel
  · apply certify h (
    [(1, 0, 0, 0), (2, 0, 2, 2), (1, 0, 2, 2), (2, 0, 0, 0),
     (1, 0, 1, 1), (2, 0, 1, 1)] : List (V 3))
    all_goals decide +kernel
  · apply certify h (
    [(1, 0, 0, 0), (0, 0, 4, 3), (4, 0, 0, 3), (0, 0, 0, 4),
     (2, 0, 0, 1), (4, 0, 4, 2), (0, 0, 1, 3), (4, 0, 1, 2)] : List (V 5))
    all_goals decide +kernel
  · apply certify h (
    [(1, 0, 0, 0), (2, 0, 2, 2), (5, 0, 5, 1), (2, 0, 5, 5),
     (5, 0, 2, 6)] : List (V 7))
    all_goals decide +kernel
  · apply certify h (
    [(1, 0, 0, 0), (5, 0, 4, 0), (5, 0, 1, 4), (7, 0, 7, 0),
     (9, 0, 10, 2), (5, 0, 1, 7), (9, 0, 8, 0), (10, 0, 9, 6),
     (9, 0, 10, 0), (0, 0, 9, 0), (5, 0, 7, 9), (10, 0, 9, 5),
     (5, 0, 7, 2), (9, 0, 1, 0), (2, 0, 8, 0), (7, 0, 4, 0),
     (9, 0, 10, 9), (6, 0, 4, 0)] : List (V 11))
    all_goals decide +kernel
  · apply certify h (
    [(1, 0, 0, 0), (5, 0, 4, 0), (8, 0, 1, 0), (12, 0, 11, 7),
     (0, 0, 11, 0), (7, 0, 9, 11), (7, 0, 9, 2), (2, 0, 3, 0),
     (2, 0, 9, 3), (1, 0, 2, 7), (7, 0, 10, 0), (2, 0, 9, 10),
     (12, 0, 0, 0), (8, 0, 9, 0), (5, 0, 12, 0), (1, 0, 2, 6),
     (0, 0, 2, 0), (6, 0, 4, 2), (6, 0, 4, 11), (11, 0, 10, 0),
     (11, 0, 4, 10), (12, 0, 11, 6), (6, 0, 3, 0), (11, 0, 4, 3)] : List (V 13))
    all_goals decide +kernel
  · apply certify h (
    [(1, 0, 0, 0), (4, 0, 2, 3), (9, 0, 6, 1), (1, 0, 1, 15),
     (9, 0, 11, 16), (2, 0, 1, 13), (16, 0, 2, 6), (4, 0, 15, 14),
     (4, 0, 4, 15), (4, 0, 13, 2), (15, 0, 3, 2), (8, 0, 1, 9),
     (15, 0, 14, 15), (1, 0, 16, 2), (2, 0, 16, 4), (8, 0, 16, 8),
     (16, 0, 15, 11)] : List (V 17))
    all_goals decide +kernel
