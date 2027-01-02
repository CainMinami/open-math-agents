import OMAStatements.S_tree_evaluation_in_l

-- Reduction tree-evaluation-in-l.R1 of Is Tree Evaluation in logspace?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_tree_evaluation_in_l_R1

open OMA.S_tree_evaluation_in_l

-- Local lookup with two unknown symbols. The common register has (k+1)^c
-- states. A leaf x acts by E x, and a single table may interleave d pairs
-- of these calls with its own transitions, saving one base-b digit. Only
-- the first coordinate is returned. The graph condition gives uniformity.
-- Related background on clean register programs is in Cook and Mertz,
-- Tree Evaluation is in Space O(log n log log n), sections 2 and 4.
def H1 : Prop :=
  ∃ (d b c : ℕ) (G : ℕ → ℕ → List Bool → ℕ → ℕ → ℕ × ℕ), 0 < d ∧ 0 < b ∧
  InL (fun z => ∃ k j a t u v w, z = code k ++ code j ++ code a ++ code t ++
    code u ++ code v ++ w ∧ G k j w a t = (u,v)) ∧
  (∀ k j w a t, (G k j w a t).1 < (k+1)^c ∧ (G k j w a t).2 < b) ∧
  ∀ k > 0, let W := (k+1)^c
           let E := fun x a => (G k 0 (code x) a 0).1
           (∀ x < k, E x 0 = x) ∧
           ∀ f : ℕ → ℕ → ℕ, (∀ x < k, ∀ y < k, f x y < k) →
             let w := (List.range k).flatMap fun x => (List.range k).flatMap fun y => code (f x y)
             ∀ x < k, ∀ y < k, ∀ a < W,
               ((List.range d).foldl (fun p j =>
                 let u := G k (2*j+2) w (E x p.1) p.2
                 G k (2*j+3) w (E y u.1) u.2) (G k 1 w a 0)).1 = E (f x y) a

-- Bounded iteration from an indexed transition graph. Query 0 gives the
-- comparison value and length. Query i+1 tests a proposed step at index i.
-- A simulation can enumerate successors inside the square of side N,
-- returning the zero pair when no successor fits.
def H2 : Prop :=
  ∀ (R : List Bool → ℕ → List (ℕ × ℕ → ℕ × ℕ) → Prop),
    (∀ x v p y q, R x v p → R x y q → v = y ∧ p = q) →
    InL (fun z => ∃ x v p i a t u r, R x v p ∧
    z = code i ++ code a ++ code t ++ code u ++ code r ++ x ∧
    if i = 0 then u = v ∧ r = p.length
    else ∃ g, p[i-1]? = some g ∧ g (a,t) = (u,r)) →
    ∀ c : ℕ, InL (fun x => ∃ v p, R x v p ∧
      let N := (x.length+2)^c
      v < N ∧ p.length < N ∧
      (p.foldl (fun s g => if (g s).1 < N ∧ (g s).2 < N then g s else (0,0)) (0,0)).1 = v)

-- Generate one indexed instruction from the input, without evaluating any
-- subtree. The instruction count starts at 1 and goes from L to
-- 2 + 2*d*(L+1). After the initial push, quotient and remainder by L+1
-- select one child or a local update. The last instruction pops.
-- At height zero, compare the potentially long fields directly.
def H3 : Prop :=
  ∀ (d b c : ℕ) (G : ℕ → ℕ → List Bool → ℕ → ℕ → ℕ × ℕ), 0 < d → 0 < b →
  InL (fun z => ∃ k j a t u v w, z = code k ++ code j ++ code a ++ code t ++
    code u ++ code v ++ w ∧ G k j w a t = (u,v)) →
  (∀ k j w a t, (G k j w a t).1 < (k+1)^c ∧ (G k j w a t).2 < b) →
  let R := fun (x : List Bool) (v : ℕ) (p : List (ℕ × ℕ → ℕ × ℕ)) =>
    ∃ h k l f u, ValidInstance h k l f ∧ x = encode h k l f ++ code u ∧ u < k ∧
    if h = 0 then u = l 0 ∧ v = 0 ∧ p = [] else v = u ∧
      p = (Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ))
        (fun i => [(i,0)])
        (fun _ r i => ((i,2) :: (List.range d).flatMap fun j =>
          r (2*i) ++ [(i,2*j+3)] ++ r (2*i+1) ++ [(i,2*j+4)]) ++ [(i,1)]) h 1).map
        (fun (z s : ℕ × ℕ) =>
          let i := z.1
          let j := z.2
          if j = 0 then ((G k 0 (code (l (i-2^h))) s.1 0).1,s.2)
          else if j = 1 then (s.1,s.2/b)
          else
            let w := (List.range k).flatMap fun a =>
              (List.range k).flatMap fun y => code (f i a y)
            let t := G k (j-1) w s.1 (if j = 2 then 0 else s.2 % b)
            (t.1, b * (if j = 2 then s.2 else s.2/b) + t.2))
  InL (fun z => ∃ x v p i a t u r, R x v p ∧
    z = code i ++ code a ++ code t ++ code u ++ code r ++ x ∧
    if i = 0 then u = v ∧ r = p.length
    else ∃ g, p[i-1]? = some g ∧ g (a,t) = (u,r))

-- At height r the subtree covers the half-open interval
-- [2^r*i, 2^r*(i+1)) of heap indices at the leaf level.
lemma heap_step (h r i : ℕ) (lo : 2 ^ h ≤ 2 ^ (r+1) * i)
    (hi : 2 ^ (r+1) * (i+1) ≤ 2 * 2 ^ h) :
    1 ≤ i ∧ i < 2 ^ h ∧ 2 ^ h ≤ 2 ^ r * (2*i) ∧
    2 ^ r * (2*i+1) ≤ 2 * 2 ^ h ∧ 2 ^ h ≤ 2 ^ r * (2*i+1) ∧
    2 ^ r * (2*i+1+1) ≤ 2 * 2 ^ h := by
  have ip : 1 ≤ i := by
    by_contra! hn
    have h0 : i = 0 := by omega
    rw [h0, mul_zero] at lo
    have : 0 < 2 ^ h := by positivity
    omega
  rw [pow_succ, mul_assoc] at lo hi
  have aux := Nat.le_mul_of_pos_left (2 * (i+1)) (show 0 < 2 ^ r by positivity)
  have t := aux.trans hi
  have j : i < 2 ^ h := by omega
  have j1 := Nat.mul_le_mul_left (2 ^ r) (show 2*i+1 ≤ 2*(i+1) by omega)
  have j2 := Nat.mul_le_mul_left (2 ^ r) (show 2*i ≤ 2*i+1 by omega)
  refine ⟨ip, j, lo, j1.trans hi, lo.trans j2, ?_⟩
  rwa [show 2*i+1+1 = 2*(i+1) by omega]

lemma heap_value (h k : ℕ) (l : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℕ) (V : ValidInstance h k l f)
    (r i : ℕ) (lo : 2 ^ h ≤ 2 ^ r * i) (hi : 2 ^ r * (i+1) ≤ 2 * 2 ^ h) :
    nodeValue h l f r i < k := by
  induction r generalizing i with
  | zero =>
    simp only [pow_zero, one_mul] at lo hi
    exact V.1 _ (by omega)
  | succ r ih =>
    obtain ⟨a,b,c,d,e,g⟩ := heap_step h r i lo hi
    exact V.2 i a b _ (ih _ c d) _ (ih _ e g)

lemma root_bound (h k : ℕ) (l : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℕ) (V : ValidInstance h k l f) :
    rootValue h l f < k :=
  heap_value h k l f V h 1 (by simp) (by ring_nf; exact le_rfl)

-- Self-delimitation holds even with different trailing bit strings.
lemma tag_inj (a b u v : List Bool)
    (e : a.flatMap (fun t => [true,t]) ++ [false,false] ++ u =
      b.flatMap (fun t => [true,t]) ++ [false,false] ++ v) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at e
    | cons y ys =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at e
      obtain ⟨hx, he⟩ := e
      obtain ⟨rfl,rfl⟩ := ih ys he
      exact ⟨by rw [hx], rfl⟩

lemma code_inj (m n : ℕ) (u v : List Bool) (e : code m ++ u = code n ++ v) :
    m = n ∧ u = v := by
  obtain ⟨h,rfl⟩ := tag_inj _ _ _ _ e
  refine ⟨?_, rfl⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, h]

lemma sequence_inj (l : List ℕ) (f g : ℕ → List Bool)
    (dec : ∀ i u v, f i ++ u = g i ++ v → f i = g i ∧ u = v)
    (u v : List Bool) (e : l.flatMap f ++ u = l.flatMap g ++ v) :
    (∀ i ∈ l, f i = g i) ∧ u = v := by
  induction l generalizing u v with
  | nil => simpa using e
  | cons i is ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at e
    obtain ⟨a,b⟩ := dec i _ _ e
    obtain ⟨c,d⟩ := ih _ _ b
    exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h.symm ▸ a) (c x), d⟩

lemma series_inj (l : List ℕ) (f g : ℕ → List Bool)
    (dec : ∀ i u v, f i ++ u = g i ++ v → f i = g i ∧ u = v)
    (u v : List Bool) (e : l.flatMap f ++ u = l.flatMap g ++ v) :
    l.flatMap f = l.flatMap g ∧ u = v := by
  obtain ⟨a,b⟩ := sequence_inj l f g dec u v e
  exact ⟨List.flatMap_congr a,b⟩

lemma field_inj (m n : ℕ) (u v : List Bool) (e : code m ++ u = code n ++ v) :
    code m = code n ∧ u = v :=
  (code_inj _ _ _ _ e).imp (congrArg code) id

lemma unique_fields (h k : ℕ) (l m : ℕ → ℕ) (f g : ℕ → ℕ → ℕ → ℕ) (u v : ℕ)
    (e : encode h k l f ++ code u = encode h k m g ++ code v) :
    u = v ∧ (∀ j < 2^h, code (l j) = code (m j)) ∧
    ∀ i, 1 ≤ i → i < 2^h → (List.range k).flatMap (fun a => (List.range k).flatMap fun y => code (f i a y)) =
      (List.range k).flatMap (fun a => (List.range k).flatMap fun y => code (g i a y)) := by
  unfold encode at e
  simp only [List.append_assoc, List.append_cancel_left_eq] at e
  obtain ⟨hl,he⟩ := sequence_inj _ _ _ (fun _ => field_inj _ _) _ _ e
  obtain ⟨hf,hv⟩ := sequence_inj _ _ _ (fun _ => series_inj _ _ _
    (fun _ => series_inj _ _ _ (fun _ => field_inj _ _))) _ _ he
  have hv' : code u ++ [] = code v ++ [] := by simpa using hv
  refine ⟨(code_inj _ _ _ _ hv').1, fun j hj => hl j (List.mem_range.mpr hj), ?_⟩
  intro i a c
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact hf i (List.mem_range.mpr (by omega))

lemma same_header (h k h' k' : ℕ) (l m : ℕ → ℕ) (f g : ℕ → ℕ → ℕ → ℕ) (u v : ℕ)
    (e : encode h k l f ++ code u = encode h' k' m g ++ code v) : h = h' ∧ k = k' := by
  unfold encode at e
  simp only [List.append_assoc] at e
  obtain ⟨q,r⟩ := code_inj _ _ _ _ e
  exact ⟨q,(code_inj _ _ _ _ r).1⟩

lemma flat_lb (l : List ℕ) (f : ℕ → List Bool) (a : ℕ)
    (h : ∀ i, a ≤ (f i).length) : l.length * a ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,add_mul,one_mul]
    have := h x
    omega

lemma size_bounds (h k : ℕ) (l : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℕ) (u : ℕ)
    (hh : h ≠ 0) (hk : 0 < k) :
    2^h ≤ (encode h k l f ++ code u).length ∧ k ≤ (encode h k l f ++ code u).length := by
  have clen (a : ℕ) : 1 ≤ (code a).length := by simp [code]
  have ha := flat_lb (List.range (2^h)) (fun i => code (l i)) 1 (fun i => clen _)
  have hb := flat_lb (List.range (2^h-1)) (fun i => (List.range k).flatMap (fun a => (List.range k).flatMap fun y => code (f (i+1) a y))) k (by
    intro i
    have hrow := flat_lb (List.range k) (fun a => (List.range k).flatMap fun y =>
      code (f (i+1) a y)) 1 (by
        intro a
        have hc := flat_lb (List.range k) (fun y => code (f (i+1) a y)) 1 (fun _ => clen _)
        simp only [List.length_range, mul_one] at hc
        exact hk.trans_le hc)
    simpa using hrow)
  have hx : 1 < 2^h := one_lt_pow₀ (by decide) hh
  have hc := Nat.le_mul_of_pos_left k (show 0 < 2^h-1 by omega)
  simp only [List.length_range, mul_one] at ha hb
  unfold encode
  simp only [List.length_append]
  omega

-- Only fields present in the input may influence the instruction list.
lemma plan_valid (d : ℕ) (P : ℕ → ℕ → List (ℕ × ℕ))
    (p0 : ∀ i, P 0 i = [(i,0)])
    (ps : ∀ r i, P (r+1) i = ((i,2) :: (List.range d).flatMap fun j =>
      P r (2*i) ++ [(i,2*j+3)] ++ P r (2*i+1) ++ [(i,2*j+4)]) ++ [(i,1)])
    (h r i : ℕ) (lo : 2 ^ h ≤ 2 ^ r * i) (hi : 2 ^ r * (i+1) ≤ 2 * 2 ^ h) :
    ∀ z ∈ P r i, if z.2 = 0 then z.1 - 2^h < 2^h else 1 ≤ z.1 ∧ z.1 < 2^h := by
  induction r generalizing i with
  | zero =>
    intro z hz
    rw [p0,List.mem_singleton] at hz
    subst z
    simp only [pow_zero,one_mul] at lo hi
    simp only [ite_true]
    omega
  | succ r ih =>
    obtain ⟨a,b,c,e,g,u⟩ := heap_step h r i lo hi
    intro z hz
    rw [ps,List.mem_append,List.mem_cons,List.mem_singleton] at hz
    rcases hz with (rfl|hz)|rfl
    · exact ⟨a,b⟩
    · obtain ⟨j,_,hz⟩ := List.mem_flatMap.mp hz
      simp only [List.mem_append,List.mem_singleton] at hz
      rcases hz with ((zl|rfl)|zr)|rfl
      · exact ih _ c e z zl
      · simp [a,b]
      · exact ih _ g u z zr
      · simp [a,b]
    · exact ⟨a,b⟩

lemma plan_len (d : ℕ) (P : ℕ → ℕ → List (ℕ × ℕ))
    (p0 : ∀ i, P 0 i = [(i,0)])
    (ps : ∀ r i, P (r+1) i = ((i,2) :: (List.range d).flatMap fun j =>
      P r (2*i) ++ [(i,2*j+3)] ++ P r (2*i+1) ++ [(i,2*j+4)]) ++ [(i,1)])
    (r i : ℕ) : (P r i).length ≤ (4*d+2)^r := by
  induction r generalizing i with
  | zero => simp [p0]
  | succ r ih =>
    rw [ps]
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_flatMap,
      List.map_const',List.sum_replicate,smul_eq_mul,List.length_range]
    have hh : 1 ≤ (4*d+2)^r := by exact Nat.one_le_pow r _ (by omega)
    rw [pow_succ]
    have l := ih (2*i)
    have u := ih (2*i+1)
    nlinarith [Nat.mul_le_mul_left d l, Nat.mul_le_mul_left d u, Nat.mul_le_mul_left d hh]

lemma cap_height (n h a e : ℕ) (hn : 2^h ≤ n) (he : a ≤ e) :
    a^h < (n+2)^e.succ := by
  calc
    a^h ≤ (2^a)^h := Nat.pow_le_pow_left (Nat.lt_pow_self (by decide)).le _
    _ = (2^h)^a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (n+2)^a := Nat.pow_le_pow_left (by omega) _
    _ < (n+2)^e.succ := Nat.pow_lt_pow_right (by omega) (by omega)

lemma program_unique (d : ℕ) (P : ℕ → ℕ → List (ℕ × ℕ))
    (p0 : ∀ i, P 0 i = [(i,0)])
    (ps : ∀ r i, P (r+1) i = ((i,2) :: (List.range d).flatMap fun j =>
      P r (2*i) ++ [(i,2*j+3)] ++ P r (2*i+1) ++ [(i,2*j+4)]) ++ [(i,1)])
    (b : ℕ) (G : ℕ → ℕ → List Bool → ℕ → ℕ → ℕ × ℕ) :
    let R := fun (x : List Bool) (v : ℕ) (p : List (ℕ × ℕ → ℕ × ℕ)) =>
    ∃ h k l f u, ValidInstance h k l f ∧ x = encode h k l f ++ code u ∧ u < k ∧
    if h = 0 then u = l 0 ∧ v = 0 ∧ p = [] else v = u ∧
      p = (P h 1).map
        (fun (z s : ℕ × ℕ) =>
          let i := z.1
          let j := z.2
          if j = 0 then ((G k 0 (code (l (i-2^h))) s.1 0).1,s.2)
          else if j = 1 then (s.1,s.2/b)
          else
            let w := (List.range k).flatMap fun a =>
              (List.range k).flatMap fun y => code (f i a y)
            let t := G k (j-1) w s.1 (if j = 2 then 0 else s.2 % b)
            (t.1, b * (if j = 2 then s.2 else s.2/b) + t.2))
    ∀ x v p y q, R x v p → R x y q → v = y ∧ p = q := by
  intro R x v p y q hv hy
  obtain ⟨h,k,l,f,u,_,rfl,_,hp⟩ := hv
  obtain ⟨h',k',m,g,u',_,eq,_,hq⟩ := hy
  obtain ⟨rfl,rfl⟩ := same_header _ _ _ _ _ _ _ _ _ _ eq
  obtain ⟨rfl,hl,hf⟩ := unique_fields _ _ _ _ _ _ _ _ eq
  by_cases hh : h = 0
  · rw [if_pos hh] at hp hq
    exact ⟨hp.2.1.trans hq.2.1.symm,hp.2.2.trans hq.2.2.symm⟩
  rw [if_neg hh] at hp hq
  refine ⟨hp.1.trans hq.1.symm, hp.2.trans (Eq.trans ?_ hq.2.symm)⟩
  apply List.map_congr_left
  intro z hz
  have hv := plan_valid d P p0 ps h h 1 (by simp) (by rw [show 1+1=2 by rfl,mul_comm]) z hz
  funext s
  by_cases hj : z.2 = 0
  · rw [if_pos hj] at hv
    simp only [hj, if_true, hl _ hv]
  · rw [if_neg hj] at hv
    simp only [if_neg hj, hf _ hv.1 hv.2]

-- The unused r stack positions are reserved by b^r*(t+1) ≤ N.
lemma frame_budget (b r t z N : ℕ) (hz : z < b) (ht : b^(r+1)*(t+1) ≤ N) :
    b^r*((b*t+z)+1) ≤ N := by
  apply le_trans _ ht
  rw [pow_succ, mul_assoc]
  apply Nat.mul_le_mul_left
  rw [mul_add, mul_one]
  omega

lemma frame_fits (b r t N : ℕ) (hb : 0 < b) (ht : b^r*(t+1) ≤ N) : t < N :=
  (Nat.le_mul_of_pos_left (t+1) (show 0 < b^r by positivity)).trans ht

lemma clip_ok (N : ℕ) (g : ℕ × ℕ → ℕ × ℕ) (a : ℕ × ℕ)
    (u v : ℕ) (e : g a = (u,v)) (hu : u < N) (hv : v < N) :
    (if (g a).1 < N ∧ (g a).2 < N then g a else (0,0)) = (u,v) := by
  rw [e,if_pos ⟨hu,hv⟩]

-- Executing a subtree applies the encoded value to every admissible
-- register and restores the exact incoming stack. This also shows the
-- overflow branch of the bounded interpreter is never taken here.
set_option maxHeartbeats 1600000 in
lemma run_program (d : ℕ) (P : ℕ → ℕ → List (ℕ × ℕ))
    (p0 : ∀ i, P 0 i = [(i,0)])
    (ps : ∀ r i, P (r+1) i = ((i,2) :: (List.range d).flatMap fun j =>
      P r (2*i) ++ [(i,2*j+3)] ++ P r (2*i+1) ++ [(i,2*j+4)]) ++ [(i,1)])
    (h k b W N : ℕ) (l : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (V : ValidInstance h k l f) (hb : 0 < b) (hw : W ≤ N)
    (E : ℕ → ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ)
    (eb : ∀ x s, E x s < W)
    (ab : ∀ i j s t, (A i j s t).1 < W ∧ (A i j s t).2 < b)
    (gate : ∀ i, 1 ≤ i → i < 2^h → ∀ x < k, ∀ y < k, ∀ a < W,
      ((List.range d).foldl (fun p j =>
        let u := A i (2*j+2) (E x p.1) p.2
        A i (2*j+3) (E y u.1) u.2) (A i 1 a 0)).1 = E (f i x y) a)
    (op : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ)
    (leaf : ∀ i a t, op (i,0) (a,t) = (E (l (i-2^h)) a,t))
    (pop : ∀ i a t, op (i,1) (a,t) = (a,t/b))
    (push : ∀ i a t, op (i,2) (a,t) = ((A i 1 a 0).1,b*t+(A i 1 a 0).2))
    (next : ∀ i j a t, op (i,j+3) (a,t) =
      ((A i (j+2) a (t%b)).1,b*(t/b)+(A i (j+2) a (t%b)).2))
    (r i : ℕ) (lo : 2^h ≤ 2^r*i) (hi : 2^r*(i+1) ≤ 2*2^h)
    (a t : ℕ) (ha : a < W) (ht : b^r*(t+1) ≤ N) :
    ((P r i).map op).foldl (fun s g => if (g s).1 < N ∧ (g s).2 < N then g s else (0,0)) (a,t) =
      (E (nodeValue h l f r i) a,t) := by
  let step := fun (s : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) =>
    if (g s).1 < N ∧ (g s).2 < N then g s else (0,0)
  change ((P r i).map op).foldl step (a,t) = _
  induction r generalizing i a t with
  | zero =>
    rw [p0,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,nodeValue]
    exact clip_ok N _ _ _ _ (leaf _ _ _) (lt_of_lt_of_le (eb _ _) hw) (frame_fits _ _ _ _ hb ht)
  | succ r ih =>
    obtain ⟨ip,il,lc,ld,rc,rd⟩ := heap_step h r i lo hi
    let x := nodeValue h l f r (2*i)
    let y := nodeValue h l f r (2*i+1)
    let attach := fun (p : ℕ × ℕ) => (p.1,b*t+p.2)
    let localStep := fun (p : ℕ × ℕ) (j : ℕ) =>
      let u := A i (2*j+2) (E x p.1) p.2
      A i (2*j+3) (E y u.1) u.2
    let start := A i 1 a 0
    let block := fun j => P r (2*i) ++ [(i,2*j+3)] ++ P r (2*i+1) ++ [(i,2*j+4)]
    have pack (z : ℕ) (hz : z < b) : b*t+z < N :=
      frame_fits _ _ _ _ hb (frame_budget _ _ _ _ _ hz ht)
    have store (j a' z : ℕ) (hz : z < b) :
        step (a',b*t+z) (op (i,j+3)) = attach (A i (j+2) a' z) := by
      apply clip_ok
      · simp only [next, Nat.mul_add_mod, Nat.mod_eq_of_lt hz, Nat.mul_add_div hb,
          Nat.div_eq_of_lt hz, Nat.add_zero]
      · exact lt_of_lt_of_le (ab _ _ _ _).1 hw
      · exact pack _ (ab _ _ _ _).2
    have enter : step (a,t) (op (i,2)) = attach start :=
      clip_ok _ _ _ _ _ (push _ _ _) (lt_of_lt_of_le (ab _ _ _ _).1 hw)
        (pack _ (ab _ _ _ _).2)
    have part (j : ℕ) (p : ℕ × ℕ) (hp : p.1 < W) (hz : p.2 < b) :
        ((block j).map op).foldl step (attach p) = attach (localStep p j) := by
      simp only [block, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      have L : ((P r (2*i)).map op).foldl step (attach p) = (E x p.1,b*t+p.2) :=
        ih (2*i) lc ld _ _ hp (frame_budget _ _ _ _ _ hz ht)
      let u := A i (2*j+2) (E x p.1) p.2
      have H : ((P r (2*i+1)).map op).foldl step (attach u) = (E y u.1,b*t+u.2) :=
        ih (2*i+1) rc rd _ _ (ab _ _ _ _).1 (frame_budget _ _ _ _ _ (ab _ _ _ _).2 ht)
      rw [L,store _ _ _ hz,H]
      exact store (2*j+1) _ _ (ab _ _ _ _).2
    have loop (m : ℕ) :
        let p := (List.range m).foldl localStep start
        p.1 < W ∧ p.2 < b ∧
          (((List.range m).flatMap block).map op).foldl step (attach start) = attach p := by
      induction m with
      | zero => exact ⟨(ab _ _ _ _).1,(ab _ _ _ _).2,rfl⟩
      | succ m hloop =>
        obtain ⟨u,v,eq⟩ := hloop
        rw [List.range_succ]
        simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.flatMap_append,
          List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append]
        refine ⟨(ab _ _ _ _).1,(ab _ _ _ _).2,?_⟩
        rw [eq]
        exact part m _ u v
    let p := (List.range d).foldl localStep start
    have out : p.1 = E (f i x y) a :=
      gate i ip il x (heap_value h k _ _ V r _ lc ld) y (heap_value h k _ _ V r _ rc rd) a ha
    have done : step (attach p) (op (i,1)) = (p.1,t) := by
      apply clip_ok
      · have hp : p.2 < b := (loop d).2.1
        simp only [attach,pop,Nat.mul_add_div hb,Nat.div_eq_of_lt hp,Nat.add_zero]
      · exact lt_of_lt_of_le (loop d).1 hw
      · exact frame_fits _ _ _ _ hb ht
    rw [ps,List.map_append,List.foldl_append,List.map_cons,List.foldl_cons,enter]
    change step ((((List.range d).flatMap block).map op).foldl step (attach start)) (op (i,1)) = _
    rw [(loop d).2.2,done,out]
    rfl

-- At positive height the input includes at least one full table.
-- This makes both the width and the schedule polynomial in input length.
set_option maxHeartbeats 1200000 in
lemma root_exec (d : ℕ) (P : ℕ → ℕ → List (ℕ × ℕ))
    (p0 : ∀ i, P 0 i = [(i,0)])
    (ps : ∀ r i, P (r+1) i = ((i,2) :: (List.range d).flatMap fun j =>
      P r (2*i) ++ [(i,2*j+3)] ++ P r (2*i+1) ++ [(i,2*j+4)]) ++ [(i,1)])
    (b c : ℕ) (G : ℕ → ℕ → List Bool → ℕ → ℕ → ℕ × ℕ) (hb : 0 < b)
    (gb : (∀ k j w a t, (G k j w a t).1 < (k+1)^c ∧ (G k j w a t).2 < b))
    (localGate : ∀ k > 0, let W := (k+1)^c
           let E := fun x a => (G k 0 (code x) a 0).1
           (∀ x < k, E x 0 = x) ∧
           ∀ f : ℕ → ℕ → ℕ, (∀ x < k, ∀ y < k, f x y < k) →
             let w := (List.range k).flatMap fun x => (List.range k).flatMap fun y => code (f x y)
             ∀ x < k, ∀ y < k, ∀ a < W,
               ((List.range d).foldl (fun p j =>
                 let u := G k (2*j+2) w (E x p.1) p.2
                 G k (2*j+3) w (E y u.1) u.2) (G k 1 w a 0)).1 = E (f x y) a)
    (h k : ℕ) (l : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (V : ValidInstance h k l f) (hh : h ≠ 0) (v : ℕ) (hv : v < k) :
    let x := encode h k l f ++ code v
    let p := (P h 1).map (fun (z s : ℕ × ℕ) =>
          let i := z.1
          let j := z.2
          if j = 0 then ((G k 0 (code (l (i-2^h))) s.1 0).1,s.2)
          else if j = 1 then (s.1,s.2/b)
          else
            let w := (List.range k).flatMap fun a =>
              (List.range k).flatMap fun y => code (f i a y)
            let t := G k (j-1) w s.1 (if j = 2 then 0 else s.2 % b)
            (t.1, b * (if j = 2 then s.2 else s.2/b) + t.2))
    (let N := (x.length+2)^(4*d+2+b+c).succ
     v < N ∧ p.length < N ∧
      (p.foldl (fun s g => if (g s).1 < N ∧ (g s).2 < N then g s else (0,0)) (0,0)).1 = v) ↔ rootValue h l f = v := by
  intro x p
  let N := (x.length+2)^(4*d+2+b+c).succ
  have hk : 0 < k := Nat.zero_lt_of_lt hv
  have hs : 2^h ≤ x.length ∧ k ≤ x.length := size_bounds h k l f v hh hk
  have hn : k < N := lt_of_lt_of_le (show k < x.length+2 by omega)
    (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have hw : (k+1)^c ≤ N := le_trans
    (Nat.pow_le_pow_left (show k+1 ≤ x.length+2 by omega) c)
    (Nat.pow_le_pow_right (by omega) (show c ≤ (4*d+2+b+c).succ by omega))
  have ht : b^h < N := cap_height _ _ _ _ hs.1 (by omega)
  have hp : p.length < N := by
    dsimp only [p]
    rw [List.length_map]
    exact lt_of_le_of_lt (plan_len d P p0 ps _ _) (cap_height _ _ _ _ hs.1 (by omega))
  let E := fun x a => (G k 0 (code x) a 0).1
  let A := fun (i j : ℕ) => G k j ((List.range k).flatMap (fun a => (List.range k).flatMap fun y => code (f i a y)))
  let op := fun (z s : ℕ × ℕ) =>
          let i := z.1
          let j := z.2
          if j = 0 then ((G k 0 (code (l (i-2^h))) s.1 0).1,s.2)
          else if j = 1 then (s.1,s.2/b)
          else
            let w := (List.range k).flatMap fun a =>
              (List.range k).flatMap fun y => code (f i a y)
            let t := G k (j-1) w s.1 (if j = 2 then 0 else s.2 % b)
            (t.1, b * (if j = 2 then s.2 else s.2/b) + t.2)
  have hr : p.foldl (fun s g => if (g s).1 < N ∧ (g s).2 < N then g s else (0,0)) (0,0) = (E (rootValue h l f) 0,0) := by
    refine run_program d P p0 ps h k b ((k+1)^c) N l f V hb hw E A
      (fun x s => (gb k 0 (code x) s 0).1) (fun i j s t => gb _ _ _ _ _)
      (fun i hi hj => (localGate k hk).2 (f i) (V.2 i hi hj)) op
      (by intros; rfl) (by intros; rfl) (by intros; rfl) ?_ h 1 (by simp)
      (by rw [show 1+1=2 by rfl,mul_comm]) 0 0 (by positivity) (by simpa using ht.le)
    intro i j a t
    simp [op,A]
  have he : E (rootValue h l f) 0 = rootValue h l f := (localGate k hk).1 _ (root_bound _ _ _ _ V)
  change (v < N ∧ p.length < N ∧ (p.foldl (fun s g => if (g s).1 < N ∧ (g s).2 < N then g s else (0,0)) (0,0)).1 = v) ↔ _
  rw [hr,he]
  exact ⟨fun r => r.2.2,fun r => ⟨hv.trans hn,hp,r⟩⟩

set_option maxHeartbeats 1600000 in
lemma finish_tree (h1 : H1) (h2 : H2) (h3 : H3) : InL TreeEval := by
  obtain ⟨d,b,c,G,hd,hb,graph,gb,gate⟩ := h1
  let P : ℕ → ℕ → List (ℕ × ℕ) := Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ))
        (fun i => [(i,0)])
        (fun _ r i => ((i,2) :: (List.range d).flatMap fun j =>
          r (2*i) ++ [(i,2*j+3)] ++ r (2*i+1) ++ [(i,2*j+4)]) ++ [(i,1)])
  let R := fun (x : List Bool) (v : ℕ) (p : List (ℕ × ℕ → ℕ × ℕ)) =>
    ∃ h k l f u, ValidInstance h k l f ∧ x = encode h k l f ++ code u ∧ u < k ∧
    if h = 0 then u = l 0 ∧ v = 0 ∧ p = [] else v = u ∧
      p = (P h 1).map
        (fun (z s : ℕ × ℕ) =>
          let i := z.1
          let j := z.2
          if j = 0 then ((G k 0 (code (l (i-2^h))) s.1 0).1,s.2)
          else if j = 1 then (s.1,s.2/b)
          else
            let w := (List.range k).flatMap fun a =>
              (List.range k).flatMap fun y => code (f i a y)
            let t := G k (j-1) w s.1 (if j = 2 then 0 else s.2 % b)
            (t.1, b * (if j = 2 then s.2 else s.2/b) + t.2))
  have hu := program_unique d P (fun _ => rfl) (fun _ _ => rfl) b G
  have result := h2 R hu (h3 d b c G hd hb graph gb) (4*d+2+b+c).succ
  convert result using 1
  funext x
  apply propext
  constructor
  · rintro ⟨h,k,l,f,u,V,rfl,eq⟩
    have hu : u < k := eq ▸ root_bound _ _ _ _ V
    by_cases hh : h = 0
    · subst h
      refine ⟨0,[],⟨0,k,l,f,u,V,rfl,hu,?_⟩,?_⟩
      · rw [if_pos rfl]
        exact ⟨eq.symm,rfl,rfl⟩
      · exact ⟨by positivity,by simp,rfl⟩
    · have root := root_exec d P (fun _ => rfl) (fun _ _ => rfl) b c G hb gb gate
        h k l f V hh u hu
      refine ⟨u,_,⟨h,k,l,f,u,V,rfl,hu,?_⟩,root.mpr eq⟩
      rw [if_neg hh]
      exact ⟨rfl,rfl⟩
  · rintro ⟨v,p,⟨h,k,l,f,u,V,rfl,hu,hp⟩,ok⟩
    refine ⟨h,k,l,f,u,V,rfl,?_⟩
    by_cases hh : h = 0
    · subst h
      rw [if_pos rfl] at hp
      exact hp.1.symm
    · rw [if_neg hh] at hp
      obtain ⟨rfl,rfl⟩ := hp
      exact (root_exec d P (fun _ => rfl) (fun _ _ => rfl) b c G hb gb gate
        h k l f V hh _ hu).mp ok

theorem main : H1 → H2 → H3 → type_of% @OMA.S_tree_evaluation_in_l.main := by
  exact finish_tree

end OMA.R_tree_evaluation_in_l_R1
