import OMAStatements.S_mse_298217_c2
import Mathlib

/-!
Proof of mse-298217-c2. The champion claim is recalled by Ed Pegg in https://math.stackexchange.com/questions/298217 ;
the argument below is our own: a verified simulation of Langton's ant up to step 10081 and an infinite-highway lemma,
exact returns for the small rules, and an induction over rounds for the counters and the zigzags.
-/

namespace Tur

open OMA.S_mse_298217_c2

theorem cfg_ext {A B : Config Unit} (h1 : A.pos = B.pos) (h2 : A.dir = B.dir)
    (h3 : ∀ x y, A.ink (x, y) = B.ink (x, y)) : A = B := by
  obtain ⟨p, d, s, I⟩ := A
  obtain ⟨p', d', s', I'⟩ := B
  simp only at h1 h2 h3
  subst h1 h2
  have : I = I' := by
    funext q
    exact h3 q.1 q.2
  subst this
  rfl

theorem run_add (r : Turmite Unit) (m n : ℕ) :
    run r () (m + n) = (step r)^[n] (run r () m) := by
  unfold run
  rw [Nat.add_comm, Function.iterate_add_apply]

theorem run_succ (r : Turmite Unit) (n : ℕ) : run r () (n + 1) = step r (run r () n) := by
  unfold run
  rw [Function.iterate_succ_apply']

/-- the colour read at step `n` -/
def rd (r : Turmite Unit) (n : ℕ) : Bool := (run r () n).ink (run r () n).pos

theorem instr_eq (r : Turmite Unit) (n : ℕ) : instruction r () n = ((), rd r n) := rfl

theorem per_iff (r : Turmite Unit) (N : ℕ) :
    PeriodicFrom r () N ↔ ∃ p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → rd r (n + p) = rd r n := by
  simp only [PeriodicFrom, instr_eq, Prod.mk.injEq, true_and]

/-! Mirror images -/

def refl (C : Config Unit) : Config Unit :=
  ⟨(-C.pos.1, C.pos.2), -C.dir, (), fun p => C.ink (-p.1, p.2)⟩

theorem vec_neg : ∀ d : Fin 4, vec (-d) = (-(vec d).1, (vec d).2) := by decide

theorem step_refl (r : Turmite Unit) (C : Config Unit) :
    step (mirror r) (refl C) = refl (step r C) := by
  have hd : ∀ a b : Fin 4, -a + -b = -(a + b) := by decide
  apply cfg_ext
  · simp only [step, mirror, refl, neg_neg, Prod.mk.eta, hd, vec_neg]
    ext <;> simp <;> ring
  · simp only [step, mirror, refl, neg_neg, Prod.mk.eta, hd]
  · intro x y
    obtain ⟨⟨u, v⟩, d, s, I⟩ := C
    simp only [step, mirror, refl, neg_neg, Function.update_apply, Prod.mk.injEq]
    by_cases h : x = -u ∧ y = v
    · rw [if_pos h, if_pos ⟨by omega, h.2⟩]
    · rw [if_neg h, if_neg (by omega)]

theorem run_mirror (r : Turmite Unit) (n : ℕ) : run (mirror r) () n = refl (run r () n) := by
  induction n with
  | zero => apply cfg_ext <;> simp [run, refl]
  | succ n ih => rw [run_succ, run_succ, ih, step_refl]

theorem rd_mirror (r : Turmite Unit) (n : ℕ) : rd (mirror r) n = rd r n := by
  simp only [rd, run_mirror, refl, neg_neg]

theorem per_mirror (r : Turmite Unit) (N : ℕ) :
    PeriodicFrom (mirror r) () N ↔ PeriodicFrom r () N := by
  simp only [per_iff, rd_mirror]

/-! Highways -/

theorem highway (r : Turmite Unit) (A : Config Unit) (p : ℕ) (v : ℤ × ℤ)
    (H : ℤ × ℤ → Prop) (hv : ∀ q, H q → H (q + v)) (hp : ∀ i, i < p → H ((step r)^[i] A).pos)
    (h1 : ((step r)^[p] A).pos = A.pos + v) (h2 : ((step r)^[p] A).dir = A.dir)
    (h3 : ∀ q, H q → ((step r)^[p] A).ink (q + v) = A.ink q) (hp0 : 0 < p) :
    ∀ n, (((step r)^[n + p] A).pos = ((step r)^[n] A).pos + v ∧
      ((step r)^[n + p] A).dir = ((step r)^[n] A).dir ∧
      (∀ q, H q → ((step r)^[n + p] A).ink (q + v) = ((step r)^[n] A).ink q)) ∧
      H ((step r)^[n] A).pos := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · refine ⟨⟨?_, ?_, ?_⟩, hp 0 hp0⟩
      · simpa using h1
      · simpa using h2
      · simpa using h3
    · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := ih n (Nat.lt_succ_self n)
      have e : n + 1 + p = (n + p) + 1 := by omega
      rw [e, Function.iterate_succ_apply', Function.iterate_succ_apply']
      set A1 := (step r)^[n] A with hA1
      set B1 := (step r)^[n + p] A with hB1
      have hr : r B1.state (B1.ink B1.pos) = r A1.state (A1.ink A1.pos) := by rw [a1, a3 _ a4]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [step, hr]
        rw [a2, a1]
        abel
      · simp only [step, hr]
        rw [a2]
      · intro q hq
        simp only [step, hr]
        rw [a1]
        simp only [Function.update_apply, add_left_inj]
        split_ifs
        · rfl
        · exact a3 q hq
      · by_cases hn : n + 1 < p
        · have := hp (n + 1) hn
          rwa [Function.iterate_succ_apply'] at this
        · obtain ⟨j, hj⟩ : ∃ j, n + 1 = j + p := ⟨n + 1 - p, by omega⟩
          have b := ih j (by omega)
          have c := hv _ b.2
          rw [← b.1.1, ← hj, Function.iterate_succ_apply'] at c
          exact c

/-! Fast simulation with the painted cells in one natural number -/

def mk (a0 : Bool) (t0 : Fin 4) (a1 : Bool) (t1 : Fin 4) : Turmite Unit :=
  fun _ c => if c then (a1, t1, ()) else (a0, t0, ())

structure S where
  x : ℕ
  y : ℕ
  d : ℕ
  m : ℕ

def stS (a0 : Bool) (t0 : ℕ) (a1 : Bool) (t1 : ℕ) (s : S) : S :=
  let i := s.x + 64 * s.y
  let c := s.m.testBit i
  let m' := bif c then (bif a1 then s.m else s.m ^^^ 2 ^ i) else (bif a0 then s.m ||| 2 ^ i else s.m)
  let d := (s.d + bif c then t1 else t0) % 4
  match d with
  | 0 => ⟨s.x, s.y + 1, 0, m'⟩
  | 1 => ⟨s.x + 1, s.y, 1, m'⟩
  | 2 => ⟨s.x, s.y - 1, 2, m'⟩
  | _ => ⟨s.x - 1, s.y, 3, m'⟩

def okS (s : S) : Bool := Nat.ble 1 s.x && Nat.ble s.x 62 && Nat.ble 1 s.y

def rdS (s : S) : Bool := s.m.testBit (s.x + 64 * s.y)

def goodP (g : S → S) (q f : S → Bool) : ℕ → S → Bool
  | 0, s => f s
  | n + 1, s => okS s && (q s && goodP g q f n (g s))

def dec (m : ℕ) (x y : ℤ) : Bool :=
  decide (0 ≤ x + 24 ∧ x + 24 < 64 ∧ 0 ≤ y + 24) && m.testBit ((x + 24).toNat + 64 * (y + 24).toNat)

structure Rel (C : Config Unit) (s : S) : Prop where
  hp : C.pos = ((s.x : ℤ) - 24, (s.y : ℤ) - 24)
  hd : C.dir.val = s.d
  hi : ∀ x y, C.ink (x, y) = dec s.m x y

theorem rel_unique {A B : Config Unit} {s : S} (h1 : Rel A s) (h2 : Rel B s) : A = B := by
  apply cfg_ext
  · rw [h1.hp, h2.hp]
  · apply Fin.ext
    rw [h1.hd, h2.hd]
  · intro x y
    rw [h1.hi, h2.hi]

theorem rel_read {C : Config Unit} {s : S} (h : Rel C s) (hx : s.x < 64) :
    C.ink C.pos = rdS s := by
  rw [h.hp, h.hi, dec, rdS]
  have e1 : ((s.x : ℤ) - 24 + 24).toNat = s.x := by omega
  have e2 : ((s.y : ℤ) - 24 + 24).toNat = s.y := by omega
  rw [e1, e2, decide_eq_true (by omega), Bool.true_and]

theorem rel_step (a0 : Bool) (t0 : Fin 4) (a1 : Bool) (t1 : Fin 4) {C : Config Unit} {s : S}
    (h : Rel C s) (ok : okS s = true) :
    Rel (step (mk a0 t0 a1 t1) C) (stS a0 t0.val a1 t1.val s) := by
  simp only [okS, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨o1, o2⟩, o3⟩ := ok
  have hr := rel_read h (by omega)
  obtain ⟨hp, hd, hi⟩ := h
  obtain ⟨pos, dir, st, I⟩ := C
  obtain ⟨x, y, d, m⟩ := s
  simp only at hp hd hi o1 o2 o3 hr
  subst hp
  subst hd
  simp only [rdS] at hr
  have key : ∀ (a : Bool) (m' : ℕ), (∀ j, m'.testBit j = if j = x + 64 * y then a else m.testBit j) →
      ∀ u v, Function.update I ((x : ℤ) - 24, (y : ℤ) - 24) a (u, v) = dec m' u v := by
    intro a m' hm u v
    simp only [Function.update_apply, Prod.mk.injEq, hi, dec, hm]
    by_cases hb : 0 ≤ u + 24 ∧ u + 24 < 64 ∧ 0 ≤ v + 24
    · rw [decide_eq_true hb, Bool.true_and, Bool.true_and]
      by_cases hc : u = (x : ℤ) - 24 ∧ v = (y : ℤ) - 24
      · rw [if_pos hc, if_pos (by omega)]
      · rw [if_neg hc, if_neg (by omega)]
    · rw [decide_eq_false hb, Bool.false_and, Bool.false_and, if_neg (by omega)]
  set c := m.testBit (x + 64 * y) with hc
  set m' := bif c then (bif a1 then m else m ^^^ 2 ^ (x + 64 * y))
    else (bif a0 then m ||| 2 ^ (x + 64 * y) else m) with hm'
  have hm : ∀ j, m'.testBit j = if j = x + 64 * y then (if c then a1 else a0) else m.testBit j := by
    intro j
    rw [hm']
    by_cases hj : j = x + 64 * y
    · subst hj
      cases hcc : c <;> cases a0 <;> cases a1 <;>
        simp_all [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
    · have hj' : ¬ (x + 64 * y = j) := fun e => hj e.symm
      cases hcc : c <;> cases a0 <;> cases a1 <;>
        simp [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, hj, hj']
  have hk := key _ m' hm
  have hst : stS a0 t0.val a1 t1.val ⟨x, y, dir.val, m⟩ =
      (match (dir.val + bif c then t1.val else t0.val) % 4 with
        | 0 => ⟨x, y + 1, 0, m'⟩
        | 1 => ⟨x + 1, y, 1, m'⟩
        | 2 => ⟨x, y - 1, 2, m'⟩
        | _ => ⟨x - 1, y, 3, m'⟩) := rfl
  have hs2 : step (mk a0 t0 a1 t1) ⟨((x : ℤ) - 24, (y : ℤ) - 24), dir, st, I⟩ =
      ⟨((x : ℤ) - 24, (y : ℤ) - 24) + vec (dir + if c then t1 else t0),
        dir + (if c then t1 else t0), (),
        Function.update I ((x : ℤ) - 24, (y : ℤ) - 24) (if c then a1 else a0)⟩ := by
    simp only [step, mk, hr]
    cases c <;> rfl
  rw [hst, hs2]
  have hdv : (dir.val + bif c then t1.val else t0.val) % 4 = (dir + if c then t1 else t0).val := by
    cases c <;> simp [Fin.val_add]
  rw [hdv]
  generalize (dir + if c then t1 else t0) = e
  fin_cases e
  · exact ⟨by simp [vec]; ring, rfl, hk⟩
  · exact ⟨by simp [vec]; ring, rfl, hk⟩
  · refine ⟨?_, rfl, hk⟩
    simp only [vec]
    ext
    · simp
    · simp; omega
  · refine ⟨?_, rfl, hk⟩
    simp only [vec]
    ext
    · simp; omega
    · simp

theorem good_spec (a0 : Bool) (t0 : Fin 4) (a1 : Bool) (t1 : Fin 4) (q f : S → Bool) :
    ∀ (n : ℕ) (C : Config Unit) (s : S), Rel C s →
      goodP (stS a0 t0.val a1 t1.val) q f n s = true →
      Rel ((step (mk a0 t0 a1 t1))^[n] C) ((stS a0 t0.val a1 t1.val)^[n] s) ∧
      f ((stS a0 t0.val a1 t1.val)^[n] s) = true ∧
      ∀ i, i < n → Rel ((step (mk a0 t0 a1 t1))^[i] C) ((stS a0 t0.val a1 t1.val)^[i] s) ∧
        q ((stS a0 t0.val a1 t1.val)^[i] s) = true ∧
        okS ((stS a0 t0.val a1 t1.val)^[i] s) = true := by
  intro n
  induction n with
  | zero =>
    intro C s h hg
    exact ⟨h, hg, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro C s h hg
    simp only [goodP, Bool.and_eq_true] at hg
    obtain ⟨g1, g2, g3⟩ := hg
    obtain ⟨b1, b2, b3⟩ := ih _ _ (rel_step a0 t0 a1 t1 h g1) g3
    refine ⟨b1, b2, ?_⟩
    intro i hi
    rcases i with _ | i
    · exact ⟨h, g2, g1⟩
    · exact b3 i (by omega)

theorem good_run (a0 : Bool) (t0 : Fin 4) (a1 : Bool) (t1 : Fin 4) (q f : S → Bool) (n N : ℕ)
    (s : S) (h : Rel (run (mk a0 t0 a1 t1) () N) s)
    (hg : goodP (stS a0 t0.val a1 t1.val) q f n s = true) :
    ∃ s', s' = (stS a0 t0.val a1 t1.val)^[n] s ∧ Rel (run (mk a0 t0 a1 t1) () (N + n)) s' ∧
      f s' = true ∧ ∃ w : ℕ → S, ∀ i, i < n → Rel (run (mk a0 t0 a1 t1) () (N + i)) (w i) ∧
        q (w i) = true ∧ okS (w i) = true := by
  obtain ⟨b1, b2, b3⟩ := good_spec a0 t0 a1 t1 q f n _ s h hg
  refine ⟨_, rfl, ?_, b2, fun i => (stS a0 t0.val a1 t1.val)^[i] s, fun i hi => ?_⟩
  · rw [run_add]; exact b1
  · rw [run_add]; exact b3 i hi

theorem rel_start : Rel (⟨(0, 0), 0, (), fun _ => false⟩ : Config Unit) ⟨24, 24, 0, 0⟩ :=
  ⟨by simp, rfl, fun x y => by simp [dec]⟩

def eqS (s t : S) : Bool := Nat.beq s.x t.x && Nat.beq s.y t.y && Nat.beq s.d t.d && Nat.beq s.m t.m

theorem eqS_eq {s t : S} (h : eqS s t = true) : s = t := by
  obtain ⟨_, _, _, _⟩ := s
  obtain ⟨_, _, _, _⟩ := t
  simp only [eqS, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  subst h1 h2 h3 h4
  rfl

def chkSmall (a0 : Bool) (t0 : ℕ) (a1 : Bool) (t1 : ℕ) : Bool :=
  goodP (stS a0 t0 a1 t1) (fun _ => true) (fun s =>
    goodP (stS a0 t0 a1 t1) (fun _ => true) (fun s' => eqS s' s) 48 s) 23 ⟨24, 24, 0, 0⟩

theorem small (a0 : Bool) (t0 : Fin 4) (a1 : Bool) (t1 : Fin 4)
    (h : chkSmall a0 t0.val a1 t1.val = true) : PeriodicFrom (mk a0 t0 a1 t1) () 23 := by
  obtain ⟨b1, b2, -⟩ := good_spec a0 t0 a1 t1 _ _ 23 _ _ rel_start h
  obtain ⟨c1, c2, -⟩ := good_spec a0 t0 a1 t1 _ _ 48 _ _ b1 b2
  rw [eqS_eq c2] at c1
  have e := rel_unique c1 b1
  have e' : run (mk a0 t0 a1 t1) () (23 + 48) = run (mk a0 t0 a1 t1) () 23 := by
    rw [run_add]; exact e
  rw [per_iff]
  refine ⟨48, by norm_num, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e2 : run (mk a0 t0 a1 t1) () (23 + j + 48) = run (mk a0 t0 a1 t1) () (23 + j) := by
    rw [show 23 + j + 48 = (23 + 48) + j by omega, run_add, e', ← run_add]
  simp only [rd, e2]

/-! Langton's ant -/

def agree (m1 m2 x y : ℕ) : Bool :=
  (List.range 32).all fun k =>
    bif Nat.ble (2 * k + 2) x && Nat.ble (2 * k + 2) y then
      (m1.testBit (x - 2 * k + 64 * (y - 2 * k)) ==
        m2.testBit (x - 2 * k - 2 + 64 * (y - 2 * k - 2)))
    else
      !(Nat.ble (2 * k) x && Nat.ble (2 * k) y && m1.testBit (x - 2 * k + 64 * (y - 2 * k)))

theorem agree_spec {m1 m2 x y : ℕ} (hx : x < 64) (h : agree m1 m2 x y = true) (k : ℕ) :
    dec m2 ((x : ℤ) - 24 - 2 * k + -2) ((y : ℤ) - 24 - 2 * k + -2) =
      dec m1 ((x : ℤ) - 24 - 2 * k) ((y : ℤ) - 24 - 2 * k) := by
  by_cases hk : k < 32
  · rw [agree, List.all_eq_true] at h
    have := h k (List.mem_range.2 hk)
    by_cases c : 2 * k + 2 ≤ x ∧ 2 * k + 2 ≤ y
    · have c' : (Nat.ble (2 * k + 2) x && Nat.ble (2 * k + 2) y) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq]; exact c
      rw [c', cond_true, beq_iff_eq] at this
      rw [dec, dec, decide_eq_true (by omega), decide_eq_true (by omega), Bool.true_and,
        Bool.true_and]
      have e1 : ((x : ℤ) - 24 - 2 * k + -2 + 24).toNat = x - 2 * k - 2 := by omega
      have e2 : ((y : ℤ) - 24 - 2 * k + -2 + 24).toNat = y - 2 * k - 2 := by omega
      have e3 : ((x : ℤ) - 24 - 2 * k + 24).toNat = x - 2 * k := by omega
      have e4 : ((y : ℤ) - 24 - 2 * k + 24).toNat = y - 2 * k := by omega
      rw [e1, e2, e3, e4, this]
    · have c' : (Nat.ble (2 * k + 2) x && Nat.ble (2 * k + 2) y) = false := by
        rw [← Bool.not_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact c
      rw [c', cond_false] at this
      rw [dec, decide_eq_false (by omega), Bool.false_and, dec]
      by_cases c2 : 2 * k ≤ x ∧ 2 * k ≤ y
      · have c3 : (Nat.ble (2 * k) x && Nat.ble (2 * k) y) = true := by
          simp only [Bool.and_eq_true, Nat.ble_eq]; exact c2
        rw [c3, Bool.true_and, Bool.not_eq_true'] at this
        have e3 : ((x : ℤ) - 24 - 2 * k + 24).toNat = x - 2 * k := by omega
        have e4 : ((y : ℤ) - 24 - 2 * k + 24).toNat = y - 2 * k := by omega
        rw [e3, e4, this, Bool.and_false]
      · rw [decide_eq_false (by omega), Bool.false_and]
  · rw [dec, dec, decide_eq_false (by omega), decide_eq_false (by omega), Bool.false_and,
      Bool.false_and]

abbrev g := stS true 1 false 3

def chkHigh (s1 s2 : S) : Bool :=
  Nat.beq (s2.x + 2) s1.x && Nat.beq (s2.y + 2) s1.y && Nat.beq s2.d s1.d &&
    goodP g (fun s => agree s1.m s2.m s.x s.y) (fun _ => true) 104 s1

def chkL (s : S) : Bool :=
  rdS s && okS s && goodP g (fun _ => true) (fun s' => !rdS s' && okS s') 104 s &&
    goodP g (fun _ => true) (fun s1 => chkHigh s1 (g^[104] s1)) 1 s

set_option maxRecDepth 100000 in
theorem bigcheck : goodP g (fun _ => true) chkL 9976 ⟨24, 24, 0, 0⟩ = true := by
  decide +kernel

theorem langton_mk : langton = mk true 1 false 3 := rfl

theorem okS_lt {s : S} (h : okS s = true) : s.x < 64 := by
  simp only [okS, Bool.and_eq_true, Nat.ble_eq] at h
  omega

theorem langton_9976 : ∃ s, Rel (run langton () 9976) s ∧ chkL s = true := by
  obtain ⟨s, -, h1, h2, -⟩ := good_run true 1 false 3 _ _ 9976 0 _ rel_start bigcheck
  rw [Nat.zero_add] at h1
  exact ⟨s, h1, h2⟩

theorem langton_last : rd langton 9976 = true ∧ rd langton (9976 + 104) = false := by
  obtain ⟨s, h1, h2⟩ := langton_9976
  simp only [chkL, Bool.and_eq_true] at h2
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, -⟩ := h2
  obtain ⟨s', -, d1, d2, -⟩ := good_run true 1 false 3 _ _ 104 9976 _ h1 c3
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at d2
  constructor
  · rw [← c1]
    exact rel_read h1 (okS_lt c2)
  · rw [← d2.1]
    exact rel_read d1 (okS_lt d2.2)

theorem highCore (s1 s2 : S) (d1 : Rel (run langton () 9977) s1)
    (f1' : Rel (run langton () (9977 + 104)) s2)
    (e1 : s2.x + 2 = s1.x) (e2 : s2.y + 2 = s1.y) (e3 : s2.d = s1.d)
    (w : ℕ → S) (hw : ∀ i, i < 104 → Rel (run langton () (9977 + i)) (w i) ∧
      agree s1.m s2.m (w i).x (w i).y = true ∧ okS (w i) = true) (n : ℕ) :
    (run langton () (9977 + n + 104)).pos = (run langton () (9977 + n)).pos + (-2, -2) ∧
    (run langton () (9977 + n + 104)).dir = (run langton () (9977 + n)).dir ∧
    rd langton (9977 + n + 104) = rd langton (9977 + n) := by
  have f1 : Rel ((step langton)^[104] (run langton () 9977)) s2 := by rw [← run_add]; exact f1'
  have h := highway langton (run langton () 9977) 104 (-2, -2)
    (fun q => ∃ i, i < 104 ∧ ∃ k : ℕ, q = (((w i).x : ℤ) - 24 - 2 * (k : ℤ),
      ((w i).y : ℤ) - 24 - 2 * (k : ℤ))) ?_ ?_ ?_ ?_ ?_ (by norm_num) n
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    rw [← run_add, ← run_add, ← Nat.add_assoc] at h1 h2
    simp only [← run_add, ← Nat.add_assoc] at h3
    rw [← run_add] at h4
    refine ⟨h1, h2, ?_⟩
    rw [rd, rd, h1]
    exact h3 _ h4
  · rintro q ⟨i, hi, k, rfl⟩
    refine ⟨i, hi, k + 1, ?_⟩
    rw [Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> push_cast <;> ring
  · intro i hi
    refine ⟨i, hi, 0, ?_⟩
    rw [← run_add, (hw i hi).1.hp, Prod.mk.injEq]
    constructor <;> push_cast <;> ring
  · rw [f1.hp, d1.hp, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> omega
  · apply Fin.ext
    rw [f1.hd, d1.hd, e3]
  · rintro q ⟨i, hi, k, rfl⟩
    rw [Prod.mk_add_mk, f1.hi, d1.hi]
    exact agree_spec (okS_lt (hw i hi).2.2) (hw i hi).2.1 k

theorem langton_high (n : ℕ) :
    (run langton () (9977 + n + 104)).pos = (run langton () (9977 + n)).pos + (-2, -2) ∧
    (run langton () (9977 + n + 104)).dir = (run langton () (9977 + n)).dir ∧
    rd langton (9977 + n + 104) = rd langton (9977 + n) := by
  obtain ⟨s, h1, h2⟩ := langton_9976
  rw [chkL, Bool.and_eq_true] at h2
  obtain ⟨s1, -, d1, d2, -⟩ := good_run true 1 false 3 _ _ 1 9976 _ h1 h2.2
  rw [chkHigh, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq,
    Nat.beq_eq] at d2
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := d2
  obtain ⟨s2, hs2, f1, -, w, hw⟩ := good_run true 1 false 3 _ _ 104 (9976 + 1) _ d1 e4
  have hs2' : g^[104] s1 = s2 := hs2.symm
  rw [hs2'] at e1 e2 e3 hw
  exact highCore s1 s2 d1 f1 e1 e2 e3 w hw n

theorem langton_per (N : ℕ) : PeriodicFrom langton () N ↔ 9977 ≤ N := by
  rw [per_iff]
  constructor
  · rintro ⟨p, hp, h⟩
    by_contra hN
    obtain ⟨l1, l2⟩ := langton_last
    have hj : ∀ j : ℕ, rd langton (9976 + 104 + 104 * j) = false := by
      intro j
      induction j with
      | zero => exact l2
      | succ j ih =>
        have := (langton_high (103 + 104 * j)).2.2
        rw [show 9976 + 104 + 104 * (j + 1) = 9977 + (103 + 104 * j) + 104 by omega, this,
          show 9977 + (103 + 104 * j) = 9976 + 104 + 104 * j by omega, ih]
    have hq : ∀ j : ℕ, rd langton (9976 + p * j) = true := by
      intro j
      induction j with
      | zero => exact l1
      | succ j ih => rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), ih]
    have a := hq 104
    have b := hj (p - 1)
    rw [show 9976 + 104 + 104 * (p - 1) = 9976 + p * 104 by omega, a] at b
    exact absurd b (by decide)
  · intro hN
    refine ⟨104, by norm_num, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (hN.trans hn)
    exact (langton_high j).2.2

/-! Rules that are periodic from the start -/

theorem never_paint (t0 : Fin 4) (a1 : Bool) (t1 : Fin 4) :
    PeriodicFrom (mk false t0 a1 t1) () 23 := by
  have h : ∀ n, (run (mk false t0 a1 t1) () n).ink = fun _ => false := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [run_succ]
      simp only [step, ih, mk]
      funext q
      simp [Function.update_apply]
  rw [per_iff]
  exact ⟨1, by norm_num, fun n _ => by simp only [rd, h]⟩

theorem straight (a1 : Bool) (t1 : Fin 4) : PeriodicFrom (mk true 0 a1 t1) () 23 := by
  have h : ∀ n : ℕ, (run (mk true 0 a1 t1) () n).pos = (0, (n : ℤ)) ∧
      (run (mk true 0 a1 t1) () n).dir = 0 ∧
      ∀ x y : ℤ, (n : ℤ) ≤ y → (run (mk true 0 a1 t1) () n).ink (x, y) = false := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [run_succ]
      have hr := h3 0 n le_rfl
      refine ⟨?_, ?_, ?_⟩
      · simp [step, h1, h2, hr, mk, vec]
      · simp [step, h1, h2, hr, mk]
      · intro x y hy
        push_cast at hy
        simp only [step, h1, Function.update_apply, Prod.mk.injEq]
        rw [if_neg (by omega)]
        exact h3 x y (by omega)
  have h' : ∀ n : ℕ, rd (mk true 0 a1 t1) n = false := by
    intro n
    rw [rd, (h n).1]
    exact (h n).2.2 0 n le_rfl
  rw [per_iff]
  exact ⟨1, by norm_num, fun n _ => by simp only [h']⟩

theorem backlane : PeriodicFrom (mk true 2 false 0) () 23 := by
  have hw := highway (mk true 2 false 0) (run (mk true 2 false 0) () 0) 3 (0, 1)
    (fun q => -1 ≤ q.2) ?_ ?_ ?_ ?_ ?_ (by norm_num)
  · rw [per_iff]
    refine ⟨3, by norm_num, fun n _ => ?_⟩
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hw n
    rw [← run_add, ← run_add, Nat.zero_add, Nat.zero_add] at h1 h2 h3
    rw [← run_add, Nat.zero_add] at h4
    rw [rd, rd, h1]
    exact h3 _ h4
  · rintro ⟨x, y⟩ h
    simp only [Prod.mk_add_mk] at h ⊢
    omega
  · intro i hi
    interval_cases i <;> decide
  · decide
  · decide
  · rintro ⟨x, y⟩ h
    simp only at h
    simp [run, step, mk, vec, Function.update_apply]
    omega

/-! Straight walks over painted cells -/

theorem goAt (r : Turmite Unit) (a : Bool) (hr : r () true = (a, 0, ())) (q : ℤ × ℤ)
    (d : Fin 4) (I : ℤ × ℤ → Bool) (h : I q = true) :
    step r ⟨q, d, (), I⟩ = ⟨q + vec d, d, (), Function.update I q a⟩ := by
  simp only [step, h, hr, add_zero]

theorem walkUp (r : Turmite Unit) (a : Bool) (hr : r () true = (a, 0, ())) (x y : ℤ)
    (I : ℤ × ℤ → Bool) (m : ℕ) (h : ∀ i : ℕ, i < m → I (x, y + i) = true) :
    (step r)^[m] ⟨(x, y), 0, (), I⟩ = ⟨(x, y + m), 0, (),
      fun q => if q.1 = x ∧ y ≤ q.2 ∧ q.2 < y + m then a else I q⟩ := by
  induction m with
  | zero =>
    apply cfg_ext
    · simp
    · rfl
    · intro u v
      simp only [Function.iterate_zero, id]
      rw [if_neg (by push_cast; omega)]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi => h i (by omega))]
    have hc := h m (by omega)
    have hn : ¬ (x = x ∧ y ≤ y + (m : ℤ) ∧ y + (m : ℤ) < y + m) := by omega
    rw [goAt r a hr _ _ _ (by rw [← hc]; exact if_neg hn)]
    apply cfg_ext
    · simp [vec]; ring
    · rfl
    · intro u v
      simp only [Function.update_apply, Prod.mk.injEq]
      push_cast
      by_cases c1 : u = x ∧ v = y + m
      · rw [if_pos c1, if_pos (by omega)]
      · rw [if_neg c1]
        by_cases c2 : u = x ∧ y ≤ v ∧ v < y + m
        · rw [if_pos c2, if_pos (by omega)]
        · rw [if_neg c2, if_neg (by omega)]

theorem walkDown (r : Turmite Unit) (a : Bool) (hr : r () true = (a, 0, ())) (x y : ℤ)
    (I : ℤ × ℤ → Bool) (m : ℕ) (h : ∀ i : ℕ, i < m → I (x, y - i) = true) :
    (step r)^[m] ⟨(x, y), 2, (), I⟩ = ⟨(x, y - m), 2, (),
      fun q => if q.1 = x ∧ y - m < q.2 ∧ q.2 ≤ y then a else I q⟩ := by
  induction m with
  | zero =>
    apply cfg_ext
    · simp
    · rfl
    · intro u v
      simp only [Function.iterate_zero, id]
      rw [if_neg (by push_cast; omega)]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi => h i (by omega))]
    have hc := h m (by omega)
    have hn : ¬ (x = x ∧ y - (m : ℤ) < y - (m : ℤ) ∧ y - (m : ℤ) ≤ y) := by omega
    rw [goAt r a hr _ _ _ (by rw [← hc]; exact if_neg hn)]
    apply cfg_ext
    · simp [vec]; ring
    · rfl
    · intro u v
      simp only [Function.update_apply, Prod.mk.injEq]
      push_cast
      by_cases c1 : u = x ∧ v = y - m
      · rw [if_pos c1, if_pos (by omega)]
      · rw [if_neg c1]
        by_cases c2 : u = x ∧ y - m < v ∧ v ≤ y
        · rw [if_pos c2, if_pos (by omega)]
        · rw [if_neg c2, if_neg (by omega)]

theorem turnAt (r : Turmite Unit) (t : Fin 4) (hr : r () false = (true, t, ())) (x y : ℤ)
    (d : Fin 4) (I : ℤ × ℤ → Bool) (h : I (x, y) = false) :
    (step r)^[1] ⟨(x, y), d, (), I⟩ =
      ⟨(x, y) + vec (d + t), d + t, (), Function.update I (x, y) true⟩ := by
  simp only [Function.iterate_one, step, h, hr]

/-- one round on two columns -/
theorem round2 (r : Turmite Unit) (a : Bool) (h1 : r () true = (a, 0, ()))
    (h0 : r () false = (true, 1, ())) (I : ℤ × ℤ → Bool) (m : ℕ)
    (hI : ∀ x z : ℤ, (x = 0 ∨ x = 1) → -(m : ℤ) ≤ z → z < m → I (x, z) = true)
    (hJ : ∀ x : ℤ, (x = 0 ∨ x = 1) → I (x, m) = false ∧ I (x, -1 - m) = false) :
    (step r)^[4 * m + 4] ⟨(0, 0), 0, (), I⟩ = ⟨(0, 0), 0, (), fun q =>
      if (q.1 = 0 ∨ q.1 = 1) ∧ -(m : ℤ) ≤ q.2 ∧ q.2 < m then a
      else if (q.1 = 0 ∨ q.1 = 1) ∧ (q.2 = m ∨ q.2 = -1 - m) then true else I q⟩ := by
  have e : 4 * m + 4 = m + (1 + (1 + (2 * m + (1 + (1 + m))))) := by ring
  rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
  rw [walkUp r a h1 0 0 I m (fun i hi => hI _ _ (Or.inl rfl) (by omega) (by omega))]
  rw [turnAt r 1 h0 0 (0 + (m : ℤ)) 0 _
    (by simp only [zero_add]; rw [if_neg (by omega)]; exact (hJ 0 (Or.inl rfl)).1)]
  rw [show ((0 : ℤ), 0 + (m : ℤ)) + vec (0 + 1) = (1, (m : ℤ)) by simp [vec]]
  rw [turnAt r 1 h0 1 (m : ℤ) (0 + 1) _ (by
    simp only [Function.update_apply, Prod.mk.injEq]
    rw [if_neg (by omega), if_neg (by omega)]
    exact (hJ 1 (Or.inr rfl)).1)]
  rw [show ((1 : ℤ), (m : ℤ)) + vec (0 + 1 + 1) = (1, (m : ℤ) - 1) by simp [vec]; ring]
  rw [show (0 + 1 + 1 : Fin 4) = 2 from rfl]
  rw [walkDown r a h1 1 ((m : ℤ) - 1) _ (2 * m) (by
    intro i hi
    simp only [Function.update_apply, Prod.mk.injEq]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact hI _ _ (Or.inr rfl) (by omega) (by omega))]
  rw [show (m : ℤ) - 1 - ((2 * m : ℕ) : ℤ) = -1 - m by push_cast; ring]
  rw [turnAt r 1 h0 1 (-1 - (m : ℤ)) 2 _ (by
    simp only [Function.update_apply, Prod.mk.injEq]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact (hJ 1 (Or.inr rfl)).2)]
  rw [show ((1 : ℤ), -1 - (m : ℤ)) + vec (2 + 1) = (0, -1 - (m : ℤ)) by simp [vec]]
  rw [turnAt r 1 h0 0 (-1 - (m : ℤ)) (2 + 1) _ (by
    simp only [Function.update_apply, Prod.mk.injEq]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
    exact (hJ 0 (Or.inl rfl)).2)]
  rw [show ((0 : ℤ), -1 - (m : ℤ)) + vec (2 + 1 + 1) = (0, -(m : ℤ)) by simp [vec]; ring]
  rw [show (2 + 1 + 1 : Fin 4) = 0 from rfl]
  rw [walkUp r a h1 0 (-(m : ℤ)) _ m (by
    intro i hi
    simp only [Function.update_apply, Prod.mk.injEq]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
    exact hI _ _ (Or.inl rfl) (by omega) (by omega))]
  apply cfg_ext
  · simp
  · rfl
  · intro u v
    simp only [Function.update_apply, Prod.mk.injEq]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- one round on one column -/
theorem round1 (r : Turmite Unit) (a : Bool) (h1 : r () true = (a, 0, ()))
    (h0 : r () false = (true, 2, ())) (I : ℤ × ℤ → Bool) (m : ℕ) (ha : a = true)
    (hI : ∀ z : ℤ, -(m : ℤ) ≤ z → z < m → I (0, z) = true)
    (hJ : I (0, m) = false ∧ I (0, -1 - m) = false) :
    (step r)^[4 * m + 2] ⟨(0, 0), 0, (), I⟩ = ⟨(0, 0), 0, (), fun q =>
      if q.1 = 0 ∧ -1 - (m : ℤ) ≤ q.2 ∧ q.2 ≤ m then true else I q⟩ := by
  subst ha
  have e : 4 * m + 2 = m + (1 + (2 * m + (1 + m))) := by ring
  rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    Function.iterate_add_apply]
  rw [walkUp r true h1 0 0 I m (fun i hi => hI _ (by omega) (by omega))]
  rw [turnAt r 2 h0 0 (0 + (m : ℤ)) 0 _
    (by simp only [zero_add]; rw [if_neg (by omega)]; exact hJ.1)]
  rw [show ((0 : ℤ), 0 + (m : ℤ)) + vec (0 + 2) = (0, (m : ℤ) - 1) by simp [vec]; ring]
  rw [show (0 + 2 : Fin 4) = 2 from rfl]
  rw [walkDown r true h1 0 ((m : ℤ) - 1) _ (2 * m) (by
    intro i hi
    simp only [Function.update_apply, Prod.mk.injEq]
    split_ifs
    · rfl
    · rfl
    · exact hI _ (by omega) (by omega))]
  rw [show (m : ℤ) - 1 - ((2 * m : ℕ) : ℤ) = -1 - m by push_cast; ring]
  rw [turnAt r 2 h0 0 (-1 - (m : ℤ)) 2 _ (by
    simp only [Function.update_apply, Prod.mk.injEq]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact hJ.2)]
  rw [show ((0 : ℤ), -1 - (m : ℤ)) + vec (2 + 2) = (0, -(m : ℤ)) by simp [vec]; ring]
  rw [show (2 + 2 : Fin 4) = 0 from rfl]
  rw [walkUp r true h1 0 (-(m : ℤ)) _ m (by
    intro i hi
    simp only [Function.update_apply, Prod.mk.injEq]
    split_ifs
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hI _ (by omega) (by omega))]
  apply cfg_ext
  · simp
  · rfl
  · intro u v
    simp only [Function.update_apply, Prod.mk.injEq]
    split_ifs <;> first | rfl | (exfalso; omega)

/-! The zigzags -/

theorem zig2 : TwoColumnZigzag (mk true 1 true 0) 1 := by
  intro k
  induction k with
  | zero =>
    apply cfg_ext
    · rfl
    · rfl
    · intro x y
      show false = decide _
      symm
      apply decide_eq_false
      push_cast
      omega
  | succ k ih =>
    rw [show 2 * (k + 1) * (k + 1 + 1) = 2 * k * (k + 1) + (4 * k + 4) by ring, run_add, ih,
      round2 _ true rfl rfl _ k (fun x z hx h1 h2 => by simp only [decide_eq_true_eq]; omega)
        (fun x hx => ⟨by simp only [decide_eq_false_iff_not]; omega,
          by simp only [decide_eq_false_iff_not]; omega⟩)]
    apply cfg_ext
    · rfl
    · rfl
    · intro x y
      push_cast
      split_ifs with c1 c2
      · symm; simp only [decide_eq_true_eq]; omega
      · symm; simp only [decide_eq_true_eq]; omega
      · rw [decide_eq_false (by omega), decide_eq_false (by omega)]

theorem zig1 : OneColumnZigzag (mk true 2 true 0) := by
  intro k
  induction k with
  | zero =>
    apply cfg_ext
    · rfl
    · rfl
    · intro x y
      show false = decide _
      symm
      apply decide_eq_false
      push_cast
      omega
  | succ k ih =>
    rw [show 2 * (k + 1) ^ 2 = 2 * k ^ 2 + (4 * k + 2) by ring, run_add, ih,
      round1 _ true rfl rfl _ k rfl (fun z h1 h2 => decide_eq_true ⟨rfl, h1, h2⟩)
        ⟨by simp only [decide_eq_false_iff_not]; omega,
          by simp only [decide_eq_false_iff_not]; omega⟩]
    apply cfg_ext
    · rfl
    · rfl
    · intro x y
      push_cast
      split_ifs with c1
      · symm; simp only [decide_eq_true_eq]; omega
      · rw [decide_eq_false (by omega), decide_eq_false (by omega)]

/-! The double counter -/

theorem bits_succ (k : ℕ) :
    (∀ j, j < padicValNat 2 (k + 1) → k.testBit j = true) ∧
    k.testBit (padicValNat 2 (k + 1)) = false ∧
    ∀ j, (k + 1).testBit j = if j < padicValNat 2 (k + 1) then false
      else if j = padicValNat 2 (k + 1) then true else k.testBit j := by
  set m := padicValNat 2 (k + 1) with hm
  obtain ⟨c, hc⟩ : 2 ^ m ∣ k + 1 := pow_padicValNat_dvd
  have hodd : ¬ 2 ∣ c := by
    rintro ⟨e, rfl⟩
    have : 2 ^ (m + 1) ∣ k + 1 := ⟨e, by rw [hc]; ring⟩
    exact pow_succ_padicValNat_not_dvd (Nat.succ_ne_zero k) this
  obtain ⟨q, rfl⟩ : ∃ q, c = 2 * q + 1 := ⟨c / 2, by omega⟩
  have hpos : 0 < 2 ^ m := by positivity
  have hk : k = 2 ^ m * (2 * q) + (2 ^ m - 1) := by
    have : 2 ^ m * (2 * q + 1) = 2 ^ m * (2 * q) + 2 ^ m := by ring
    omega
  have hk1 : k + 1 = 2 ^ m * (2 * q + 1) + 0 := by omega
  have t1 : ∀ j, k.testBit j = if j < m then (2 ^ m - 1).testBit j else (2 * q).testBit (j - m) := by
    intro j
    conv_lhs => rw [hk]
    exact Nat.testBit_two_pow_mul_add _ (by omega) j
  have t2 : ∀ j, (k + 1).testBit j = if j < m then (0 : ℕ).testBit j else (2 * q + 1).testBit (j - m) := by
    intro j
    conv_lhs => rw [hk1]
    exact Nat.testBit_two_pow_mul_add _ (by omega) j
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [t1, if_pos hj, Nat.testBit_two_pow_sub_one, decide_eq_true hj]
  · rw [t1, if_neg (lt_irrefl _), Nat.sub_self, Nat.testBit_zero]
    simp
  · intro j
    rw [t2, t1]
    by_cases h1 : j < m
    · simp [h1]
    · by_cases h2 : j = m
      · subst h2
        simp [Nat.testBit_zero]
      · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h1]
        obtain ⟨i, hi⟩ : ∃ i, j - m = i + 1 := ⟨j - m - 1, by omega⟩
        rw [hi, Nat.testBit_succ, Nat.testBit_succ]
        congr 1
        omega

theorem time_succ (k : ℕ) : 4 * (k + 1 + padicValNat 2 (k + 1).factorial) =
    4 * (k + padicValNat 2 k.factorial) + (4 * padicValNat 2 (k + 1) + 4) := by
  rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k)]
  ring

theorem counter : DoubleCounter (mk true 1 false 0) 1 := by
  intro k
  induction k with
  | zero =>
    apply cfg_ext
    · simp [run]
    · simp [run]
    · intro x y
      simp [run]
  | succ k ih =>
    obtain ⟨b1, b2, b3⟩ := bits_succ k
    rw [time_succ, run_add, ih]
    set m := padicValNat 2 (k + 1) with hm
    rw [round2 _ false rfl rfl _ m ?_ ?_]
    · apply cfg_ext
      · rfl
      · rfl
      · intro x y
        simp only
        by_cases hx : x = 0 ∨ x = 1
        · obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, (if 0 ≤ y then y else -1 - y).toNat = j ∧
              ((0 ≤ y ∧ (j : ℤ) = y) ∨ (y < 0 ∧ (j : ℤ) = -1 - y)) :=
            ⟨_, rfl, by
              by_cases h : 0 ≤ y
              · rw [if_pos h]; omega
              · rw [if_neg h]; omega⟩
          rw [hj1, decide_eq_true hx, Bool.true_and, Bool.true_and, b3]
          split_ifs <;> first | rfl | (exfalso; omega)
        · rw [if_neg (fun h => hx h.1), if_neg (fun h => hx h.1), decide_eq_false hx,
            Bool.false_and, Bool.false_and]
    · intro x z hx h1 h2
      simp only [decide_eq_true hx, Bool.true_and]
      exact b1 _ (by split_ifs <;> omega)
    · intro x hx
      simp only [decide_eq_true hx, Bool.true_and]
      constructor
      · rw [if_pos (by omega), Int.toNat_natCast]
        exact b2
      · rw [if_neg (by omega), show (-1 - (-1 - (m : ℤ))).toNat = m by omega]
        exact b2

/-! The sequences are never periodic -/

theorem aperiodic (r : Turmite Unit) (h : ∀ m : ℕ, ∃ T, m ≤ T ∧
    (∀ i, i < m → rd r (T + i) = true) ∧ rd r (T + m) = false) (N : ℕ) :
    ¬ PeriodicFrom r () N := by
  rw [per_iff]
  rintro ⟨p, hp, hper⟩
  obtain ⟨T, h1, h2, h3⟩ := h (N + p)
  have a := hper (T + N) (by omega)
  rw [show T + N + p = T + (N + p) by omega, h3, h2 N (by omega)] at a
  exact absurd a (by decide)

theorem upReads (r : Turmite Unit) (a : Bool) (h1 : r () true = (a, 0, ())) (T m : ℕ)
    (I : ℤ × ℤ → Bool) (hT : run r () T = ⟨(0, 0), 0, (), I⟩)
    (hI : ∀ i : ℕ, i < m → I (0, i) = true) (hJ : I (0, m) = false) :
    (∀ i, i < m → rd r (T + i) = true) ∧ rd r (T + m) = false := by
  have key : ∀ i, i ≤ m → rd r (T + i) = I (0, i) := by
    intro i hi
    rw [rd, run_add, hT, walkUp r a h1 0 0 I i (fun j hj => by
      rw [zero_add]; exact hI j (by omega))]
    simp only [zero_add]
    rw [if_neg (by omega)]
  exact ⟨fun i hi => by rw [key i hi.le, hI i hi], by rw [key m le_rfl, hJ]⟩

theorem zig2_ap (N : ℕ) : ¬ PeriodicFrom (mk true 1 true 0) () N := by
  apply aperiodic
  intro m
  refine ⟨2 * m * (m + 1), by nlinarith, ?_⟩
  exact upReads _ true rfl _ m _ (zig2 m)
    (fun i hi => decide_eq_true ⟨Or.inl rfl, by dsimp only; omega, by dsimp only; omega⟩)
    (by simp only [decide_eq_false_iff_not]; omega)

theorem zig1_ap (N : ℕ) : ¬ PeriodicFrom (mk true 2 true 0) () N := by
  apply aperiodic
  intro m
  refine ⟨2 * m ^ 2, by nlinarith, ?_⟩
  exact upReads _ true rfl _ m _ (zig1 m)
    (fun i hi => decide_eq_true ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩)
    (by simp only [decide_eq_false_iff_not]; omega)

theorem counter_ap (N : ℕ) : ¬ PeriodicFrom (mk true 1 false 0) () N := by
  apply aperiodic
  intro m
  have hm : m < 2 ^ m := Nat.lt_two_pow_self
  refine ⟨4 * (2 ^ m - 1 + padicValNat 2 (2 ^ m - 1).factorial), by omega, ?_⟩
  refine upReads _ false rfl _ m _ (counter (2 ^ m - 1)) ?_ ?_
  · intro i hi
    simp [Nat.testBit_two_pow_sub_one, hi]
  · simp [Nat.testBit_two_pow_sub_one]

/-! Mirror images of the closed forms -/

theorem counter_mirror {r : Turmite Unit} (h : DoubleCounter r 1) :
    DoubleCounter (mirror r) (-1) := by
  intro k
  rw [run_mirror, h k]
  apply cfg_ext
  · simp [refl]
  · simp [refl]
  · intro x y
    simp only [refl]
    congr 1
    apply decide_eq_decide.2
    omega

theorem zig2_mirror {r : Turmite Unit} (h : TwoColumnZigzag r 1) :
    TwoColumnZigzag (mirror r) (-1) := by
  intro k
  rw [run_mirror, h k]
  apply cfg_ext
  · simp [refl]
  · simp [refl]
  · intro x y
    simp only [refl]
    apply decide_eq_decide.2
    omega

theorem mirror_mk (a0 : Bool) (t0 : Fin 4) (a1 : Bool) (t1 : Fin 4) :
    mirror (mk a0 t0 a1 t1) = mk a0 (-t0) a1 (-t1) := by
  funext s c
  cases c <;> rfl

theorem smallTable : ∀ (t0 : Fin 4) (a1 : Bool) (t1 : Fin 4),
    chkSmall true t0.val a1 t1.val = true ∨ t0 = 0 ∨ t1 = 0 ∨
      (t0 = 1 ∧ a1 = false ∧ t1 = 3) ∨ (t0 = 3 ∧ a1 = false ∧ t1 = 1) := by
  decide +kernel

theorem classify (a0 : Bool) (t0 : Fin 4) (a1 : Bool) (t1 : Fin 4)
    (h1 : mk a0 t0 a1 t1 ≠ langton) (h2 : mk a0 t0 a1 t1 ≠ mirror langton) :
    PeriodicFrom (mk a0 t0 a1 t1) () 23 ∨
      ((∀ N : ℕ, ¬ PeriodicFrom (mk a0 t0 a1 t1) () N) ∧
        (DoubleCounter (mk a0 t0 a1 t1) 1 ∨ DoubleCounter (mk a0 t0 a1 t1) (-1) ∨
          TwoColumnZigzag (mk a0 t0 a1 t1) 1 ∨ TwoColumnZigzag (mk a0 t0 a1 t1) (-1) ∨
          OneColumnZigzag (mk a0 t0 a1 t1))) := by
  cases a0 with
  | false => exact Or.inl (never_paint t0 a1 t1)
  | true =>
    rw [langton_mk] at h1
    rw [langton_mk, mirror_mk] at h2
    have c3 : mk true 3 false 0 = mirror (mk true 1 false 0) := by rw [mirror_mk]; rfl
    have z3 : mk true 3 true 0 = mirror (mk true 1 true 0) := by rw [mirror_mk]; rfl
    by_cases g1 : t0 = 1 ∧ a1 = false ∧ t1 = 0
    · obtain ⟨rfl, rfl, rfl⟩ := g1
      exact Or.inr ⟨counter_ap, Or.inl counter⟩
    by_cases g2 : t0 = 3 ∧ a1 = false ∧ t1 = 0
    · obtain ⟨rfl, rfl, rfl⟩ := g2
      rw [c3]
      exact Or.inr ⟨fun N => by rw [per_mirror]; exact counter_ap N,
        Or.inr (Or.inl (counter_mirror counter))⟩
    by_cases g3 : t0 = 1 ∧ a1 = true ∧ t1 = 0
    · obtain ⟨rfl, rfl, rfl⟩ := g3
      exact Or.inr ⟨zig2_ap, Or.inr (Or.inr (Or.inl zig2))⟩
    by_cases g4 : t0 = 3 ∧ a1 = true ∧ t1 = 0
    · obtain ⟨rfl, rfl, rfl⟩ := g4
      rw [z3]
      exact Or.inr ⟨fun N => by rw [per_mirror]; exact zig2_ap N,
        Or.inr (Or.inr (Or.inr (Or.inl (zig2_mirror zig2))))⟩
    by_cases g5 : t0 = 2 ∧ a1 = true ∧ t1 = 0
    · obtain ⟨rfl, rfl, rfl⟩ := g5
      exact Or.inr ⟨zig1_ap, Or.inr (Or.inr (Or.inr (Or.inr zig1)))⟩
    by_cases g6 : t0 = 2 ∧ a1 = false ∧ t1 = 0
    · obtain ⟨rfl, rfl, rfl⟩ := g6
      exact Or.inl backlane
    by_cases g7 : t0 = 0
    · subst g7
      exact Or.inl (straight a1 t1)
    by_cases g8 : t0 = 1 ∧ a1 = false ∧ t1 = 3
    · obtain ⟨rfl, rfl, rfl⟩ := g8
      exact absurd rfl h1
    by_cases g9 : t0 = 3 ∧ a1 = false ∧ t1 = 1
    · obtain ⟨rfl, rfl, rfl⟩ := g9
      exact absurd rfl h2
    left
    apply small
    rcases smallTable t0 a1 t1 with h | h | h | h | h
    · exact h
    · exact absurd h g7
    · subst h
      clear h1 h2 c3 z3
      exfalso
      have key3 : ∀ t : Fin 4, t ≠ 0 → t = 1 ∨ t = 2 ∨ t = 3 := by decide
      rcases key3 t0 g7 with h' | h' | h' <;> cases a1 <;> simp_all
    · exact absurd h g8
    · exact absurd h g9

theorem eq_mk (r : Turmite Unit) :
    r = mk (r () false).1 (r () false).2.1 (r () true).1 (r () true).2.1 := by
  funext s c
  cases c <;> rfl

end Tur

theorem OMA.solution : type_of% @OMA.S_mse_298217_c2.main := by
  refine ⟨⟨Tur.langton_per, ?_⟩, ⟨fun N => by rw [Tur.per_mirror]; exact Tur.langton_per N, ?_⟩, ?_⟩
  · intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ⟨(Tur.langton_high j).1, (Tur.langton_high j).2.1⟩
  · intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨h1, h2, -⟩ := Tur.langton_high j
    simp only [Tur.run_mirror, Tur.refl, h1, h2, and_true]
    ext <;> simp <;> ring
  · intro r h1 h2
    rw [Tur.eq_mk r] at h1 h2 ⊢
    exact Tur.classify _ _ _ _ h1 h2
