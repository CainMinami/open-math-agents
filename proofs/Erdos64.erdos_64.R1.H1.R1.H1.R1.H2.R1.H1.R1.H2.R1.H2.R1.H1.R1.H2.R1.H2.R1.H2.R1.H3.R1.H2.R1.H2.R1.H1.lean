import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-!
Erdős 64, long generator in the abelianization.
Credit: @jeremymccartycollective-ai (Marcellus) for the parent prism split.

Use a dumbbell throughout. The ends of path 0 carry the two cycles (paths 1 and 2).
If the first eight powers of a and their b-translates are disjoint, use two rows
of eight. Otherwise b is a short power of a or its inverse, and the exclusions
leave exponents 2 through 7. In those cases the first fifteen powers suffice.
The tables below were found by enumerating simple connectors between unit squares.
-/

namespace LongPrism

abbrev Site := Bool × ℕ
def bound (k : ℕ) := if k = 8 then 16 else 15

-- k = 8 encodes two rows of eight, without a horizontal edge from 7 to 8.
def edge (k : ℕ) (u v : Site) : Prop :=
  (u.1 ≠ v.1 ∧ u.2 = v.2) ∨
  (u.1 = v.1 ∧ v.2 = u.2 + (if u.1 then k else 1) ∧
    (k = 8 → u.1 = false → u.2 ≠ 7))

def table (k : ℕ) : Fin 3 → Fin 9 → Site :=
  match k with
  | 2 => ![
    ![(false,3),(false,4),(true,4),(true,6),(false,6),(false,7),(true,7),(true,9),(true,11)],
    ![(false,3),(true,3),(true,1),(false,1),(false,0),(true,0),(true,2),(false,2),(false,3)],
    ![(true,11),(false,11),(false,10),(true,10),(true,12),(false,12),(false,13),(true,13),(true,11)]]
  | 3 => ![
    ![(false,1),(false,2),(true,2),(true,5),(false,5),(false,6),(false,7),(true,7),(true,10)],
    ![(false,1),(true,1),(true,4),(false,4),(false,3),(true,3),(true,0),(false,0),(false,1)],
    ![(true,10),(false,10),(false,9),(true,9),(true,12),(false,12),(false,13),(true,13),(true,10)]]
  | 4 => ![
    ![(false,7),(false,8),(true,8),(true,12),(false,12),(false,13),(true,13),(true,9),(true,5)],
    ![(false,7),(true,7),(true,3),(false,3),(false,2),(true,2),(true,6),(false,6),(false,7)],
    ![(true,5),(false,5),(false,4),(true,4),(true,0),(false,0),(false,1),(true,1),(true,5)]]
  | 5 => ![
    ![(false,6),(false,7),(true,7),(true,12),(false,12),(false,13),(false,14),(true,14),(true,9)],
    ![(false,6),(true,6),(true,1),(false,1),(false,0),(true,0),(true,5),(false,5),(false,6)],
    ![(true,9),(false,9),(false,8),(true,8),(true,3),(false,3),(false,4),(true,4),(true,9)]]
  | 6 => ![
    ![(false,4),(false,5),(true,5),(true,11),(false,11),(false,12),(false,13),(true,13),(true,7)],
    ![(false,4),(true,4),(true,10),(false,10),(false,9),(true,9),(true,3),(false,3),(false,4)],
    ![(true,7),(false,7),(false,6),(true,6),(true,0),(false,0),(false,1),(true,1),(true,7)]]
  | 7 => ![
    ![(false,4),(false,5),(true,5),(true,12),(false,12),(false,13),(false,14),(true,14),(true,7)],
    ![(false,4),(true,4),(true,11),(false,11),(false,10),(true,10),(true,3),(false,3),(false,4)],
    ![(true,7),(false,7),(false,8),(true,8),(true,1),(false,1),(false,0),(true,0),(true,7)]]
  | _ => ![
    ![(false,1),(false,2),(true,2),(true,10),(false,10),(false,11),(false,12),(false,13),(false,14)],
    ![(false,1),(true,1),(true,9),(false,9),(false,8),(true,8),(true,0),(false,0),(false,1)],
    ![(false,14),(true,14),(true,6),(false,6),(false,7),(true,7),(true,15),(false,15),(false,14)]]

def path (k : ℕ) (e : Fin 3) (i : ℕ) := table k e ⟨i%9, Nat.mod_lt _ (by decide)⟩
def ends (k : ℕ) (c : Bool) := path k 0 (if c then 8 else 0)

def test (k : ℕ) : Prop :=
  let w := path k
  let u := ends k
  (∀ c, (u c).2 < bound k) ∧ u false ≠ u true ∧
  (∀ e, w e 0 = u (![false,false,true] e) ∧ w e 8 = u (![true,false,true] e)) ∧
  (∀ e, ∀ i : Fin 9, (w e i.val).2 < bound k) ∧
  (∀ e, ∀ i : Fin 8, edge k (w e i.val) (w e (i.val+1)) ∨
    edge k (w e (i.val+1)) (w e i.val)) ∧
  (∀ e, ∀ i : Fin 7, ∀ c, w e (i.val+1) ≠ u c) ∧
  (∀ e, ∀ i : Fin 7, ∀ d, ∀ j : Fin 7,
    w e (i.val+1) = w d (j.val+1) → e = d ∧ i = j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma checked (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 8) : test k := by
  interval_cases k <;> unfold test <;> dsimp only <;> unfold edge <;> decide +kernel

variable {A : Type} [CommGroup A]

def grid (a b : A) (k : ℕ) (z : ℕ → A) : Prop :=
  (∀ i j, i < bound k → j < bound k → z i = z j → i = j) ∧
  (∀ i, i+1 < bound k → (k = 8 → i ≠ 7) → z (i+1) = a * z i) ∧
  (∀ i, i+k < bound k → z (i+k) = b * z i ∨ z i = b * z (i+k))

lemma layout (a b : A) (ha : 15 ≤ orderOf a) (hb : b ≠ 1)
    (diff : b ≠ a) (inv : b ≠ a⁻¹) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 8 ∧ ∃ z, grid a b k z := by
  have inj (i j : ℕ) (hi : i < 15) (hj : j < 15) (e : a^i = a^j) : i = j :=
    pow_injOn_Iio_orderOf (show i < orderOf a by omega) (show j < orderOf a by omega) e
  by_cases hit : ∃ i j : ℕ, i < 8 ∧ j < 8 ∧ a^i = b*a^j
  · obtain ⟨i,j,hi,hj,e⟩ := hit
    obtain ⟨k,le,hk,h⟩ : ∃ k : ℕ, k ≤ 7 ∧ 2 ≤ k ∧ (a^k = b ∨ b*a^k = 1) := by
      rcases le_total j i with u|u
      · have w : a^(i-j) = b := by
          apply mul_right_cancel (b := a^j)
          rwa [← pow_add, Nat.sub_add_cancel u]
        refine ⟨i-j,by omega,?_,Or.inl w⟩
        by_contra! h
        rcases (show i-j=0 ∨ i-j=1 by omega) with h0|h1
        · rw [h0,pow_zero] at w
          exact hb w.symm
        · rw [h1,pow_one] at w
          exact diff w.symm
      · have w : b*a^(j-i) = 1 := by
          apply mul_right_cancel (b := a^i)
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel u, ← e, one_mul]
        refine ⟨j-i,by omega,?_,Or.inr w⟩
        by_contra! h
        rcases (show j-i=0 ∨ j-i=1 by omega) with h0|h1
        · rw [h0,pow_zero,mul_one] at w
          contradiction
        · rw [h1,pow_one] at w
          exact inv (eq_inv_of_mul_eq_one_left w)
    have size : bound k = 15 := if_neg (by omega)
    refine ⟨k,hk,by omega,fun i => a^i,?_,?_,?_⟩
    · rw [size]; exact inj
    · exact fun i _ _ => pow_succ' a i
    · intro i _
      dsimp only
      rw [add_comm,pow_add]
      rcases h with h|h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [← mul_assoc,h,one_mul])
  · let z (i : ℕ) := if i < 8 then a^i else b*a^(i-8)
    refine ⟨8,by decide,le_rfl,z,?_,?_,?_⟩ <;> simp only [show bound 8 = 16 by rfl]
    · intro i j hi hj
      unfold z
      split_ifs with h g g
      · exact inj _ _ (by omega) (by omega)
      · intro w; exact (hit ⟨i,j-8,h,by omega,w⟩).elim
      · intro w; exact (hit ⟨j,i-8,g,by omega,w.symm⟩).elim
      · intro w
        have := inj (i-8) (j-8) (by omega) (by omega) (mul_left_cancel w)
        omega
    · intro i _ h
      specialize h trivial
      unfold z
      by_cases v : i < 8
      · rw [if_pos v, if_pos (by omega),pow_succ']
      · rw [if_neg v, if_neg (by omega),show i+1-8 = i-8+1 by omega,pow_succ',mul_left_comm]
    · intro i hi
      left
      unfold z
      rw [if_neg (by omega : ¬ i+8 < 8),if_pos (by omega : i < 8),Nat.add_sub_cancel]

def prism (a b : A) := SimpleGraph.fromRel (fun u v : Bool × A =>
  (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
  (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))

def put (s : Bool) (z : ℕ → A) (u : Site) : Bool × A :=
  (if s then !u.1 else u.1,z u.2)

variable {a b : A} {k : ℕ} {z : ℕ → A}

lemma faithful (h : grid a b k z) (s : Bool) {u v : Site}
    (hu : u.2 < bound k) (hv : v.2 < bound k) (e : put s z u = put s z v) : u = v := by
  apply Prod.ext
  · have := congrArg Prod.fst e
    cases s <;> simpa [put] using this
  · exact h.1 _ _ hu hv (congrArg Prod.snd e)

lemma mapped (h : grid a b k z) (lo : 2 ≤ k) (s : Bool) {u v : Site}
    (hu : u.2 < bound k) (hv : v.2 < bound k) (e : edge k u v) :
    (prism (if s then b else a) (if s then a else b)).Adj (put s z u) (put s z v) := by
  refine ⟨fun eq => ?_, ?_⟩
  · have := faithful h s hu hv eq
    subst v
    rcases e with ⟨f,_⟩|⟨_,g,_⟩
    · exact f rfl
    · split at g <;> omega
  · rcases u with ⟨l,i⟩
    rcases v with ⟨r,j⟩
    rcases e with ⟨f,g⟩|⟨f,g,t⟩
    · change l ≠ r at f
      change i = j at g
      subst j
      cases l <;> cases r <;> cases s <;> simp_all [put]
    · change l = r at f
      subst r
      change j = i + (if l then k else 1) at g
      subst j
      cases l
      · have d := h.2.1 i hv (fun eq => t eq rfl)
        cases s <;> simp [put,d]
      · have d := h.2.2 i hv
        cases s <;> simpa [put] using d

def Built (a b : A) : Prop :=
  ∃ (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
    Function.Injective U ∧
    (∀ e, W e 0 = U (![false,false,true] e)) ∧
    (∀ e, W e 8 = U (![true,false,true] e)) ∧
    (∀ e i, i < 8 → (prism a b).Adj (W e i) (W e (i+1))) ∧
    (∀ e i, 0 < i → i < 8 → ∀ c, W e i ≠ U c) ∧
    (∀ e i, 0 < i → i < 8 → ∀ d j, 0 < j → j < 8 →
      W e i = W d j → e = d ∧ i = j)

lemma build (a b : A) (ha : 15 ≤ orderOf a) (hb : b ≠ 1)
    (diff : b ≠ a) (inv : b ≠ a⁻¹) (s : Bool) :
    Built (if s then b else a) (if s then a else b) := by
  obtain ⟨k,lo,hi,z,h⟩ := layout a b ha hb diff inv
  obtain ⟨u,ne,ex,bd,adj,avoid,disj⟩ := checked k lo hi
  have B (e : Fin 3) (i : ℕ) (l : i ≤ 8) : (path k e i).2 < bound k := bd e ⟨i,by omega⟩
  refine ⟨fun c => put s z (ends k c),fun e i => put s z (path k e i),?_,
    fun e => congrArg _ (ex e).1,fun e => congrArg _ (ex e).2,?_,?_,?_⟩
  · intro x y he
    have d := faithful h s (u x) (u y) he
    cases x <;> cases y <;> first | rfl | exact (ne d).elim | exact (ne d.symm).elim
  · intro e i li
    rcases adj e ⟨i,li⟩ with r|r
    · exact mapped h lo s (B e i li.le) (B e (i+1) li) r
    · exact (mapped h lo s (B e (i+1) li) (B e i li.le) r).symm
  · rintro e (_|i) hi li c he
    · omega
    exact avoid e ⟨i,by omega⟩ c (faithful h s (B _ _ li.le) (u c) he)
  · rintro e (_|i) hi li d (_|j) hj lj he <;> try omega
    obtain ⟨r,t⟩ := disj e ⟨i,by omega⟩ d ⟨j,by omega⟩
      (faithful h s (B _ _ li.le) (B _ _ lj.le) he)
    exact ⟨r,congrArg Nat.succ (congrArg Fin.val t)⟩

end LongPrism

open LongPrism

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro Q _ _ a b _ _ _ _ _ _ excl _ _ large
  let f : Q →* Abelianization Q := Abelianization.of
  have onto : Function.Surjective f := QuotientGroup.mk'_surjective (commutator Q)
  classical
  let _ : Fintype (Abelianization Q) := Fintype.ofSurjective f onto
  change ¬ ((f b = f a ∨ f b = (f a)⁻¹) ∧ 7 ≤ orderOf (f a)) at excl
  change (15 ≤ orderOf (f a) ∧ f b ≠ 1) ∨ (15 ≤ orderOf (f b) ∧ f a ≠ 1) at large
  have good : Built (f a) (f b) := by
    rcases large with ⟨ha,hb⟩|⟨hb,ha⟩
    · exact build _ _ ha hb (fun e => excl ⟨Or.inl e,by omega⟩)
        (fun e => excl ⟨Or.inr e,by omega⟩) false
    · refine build _ _ hb ha ?_ ?_ true
      · intro e
        exact excl ⟨Or.inl e.symm,by rw [e]; omega⟩
      · intro e
        exact excl ⟨Or.inr (by rw [e, inv_inv]),by rw [e, orderOf_inv]; omega⟩
  obtain ⟨U,W,inj,start,finish,adj,avoid,disj⟩ := good
  exact ⟨Abelianization Q,inferInstance,inferInstance,f,3,false,U,W,onto,by decide,by decide,
    by omega,inj,start,finish,adj,avoid,disj⟩
