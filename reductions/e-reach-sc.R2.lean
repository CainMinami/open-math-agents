import OMAStatements.S_e_reach_sc
import Mathlib

-- Reduction e-reach-sc.R2 of Directed reachability in polynomial time and polylog space simultaneously (NL ⊆ SC?)
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_e_reach_sc_R2

open OMA.S_e_reach_sc Finset

/- The midpoint weighting is inspired by W. M. Hoza, NL = UL,
   https://eccc.weizmann.ac.il/report/2026/323/ section 2.
   Here we use lazy squaring, a multiplier and base-16 digits.
   Counting pairs of multipliers and seeds together avoids the need
   to compute or fix a code of large minimum distance. -/

/-- One exact score query, encoded by a unary prefix.
F lists the walks of length 2^i with stays allowed, retaining multiplicity.
Accept a unique minimum when all nonempty subproblems at all levels
also have a unique minimum. Reject an absent score or invalid graph.
On other scores either answer is allowed. The clock applies throughout. -/
def H1 : Prop :=
  ∃ (P : Bits → Prop), (∃ (M : Machine) (a k c : ℕ), ∀ u : Bits, ∃ (b : Bool) (w : ℕ),
    run M u ((c+1)*(u.length+2)^(a+1)) = some (b,w) ∧
    w ≤ (c+1)*((u.length+1).log2+1)^(k+1) ∧ (b = true ↔ P u)) ∧
  ∀ (u : Bits) (z : ℕ),
    let h := (u.length+1).log2+1
    let L := 5*h
    let a := z % 8^L
    let x := fun j : Fin L => (⟨z/8^L/16^j.val%16, Nat.mod_lt _ (by decide)⟩ : Fin 16)
    let b := z/8^L/16^L
    let query := List.replicate z true ++ [false] ++ u
    let W := fun (n : ℕ) (g : Fin n → Fin n → Bool) (s t : Fin n) =>
      let F := Nat.rec (motive := fun _ => Fin n → Fin n → List (Fin L → ℕ))
        (fun i j => if i = j ∨ g i j = true then [0] else [])
        (fun i f s t => (List.finRange n).flatMap fun v =>
          (f s v).flatMap fun p => (f v t).map fun q j =>
            4096^i * (a*v.val/16^j.val%16) + p j + q j)
      let S := fun p : Fin L → ℕ => ∑ j, 4096^j.val * ((x j).val*p j)
      let C := fun i y w d => ((F i y w).filter (fun p => decide (S p = d))).length
      (C h s t b = 1 ∧ (∀ z ∈ F h s t, b ≤ S z) ∧
        ∀ i ≤ h, ∀ y w z, z ∈ F i y w → (∀ r ∈ F i y w, S z ≤ S r) →
          C i y w (S z) = 1, 0 < C h s t b)
    ((∃ n g s t, u = encodeGraph g s t ∧ (W n g s t).1) → P query) ∧
    (P query → ∃ n g s t, u = encodeGraph g s t ∧ (W n g s t).2)

/-- Closure of the machine model under a bounded existential search
over a unary prefix. The prefix can be supplied by a counter. -/
def H2 : Prop :=
  ∀ (P : Bits → Prop), (∃ (M : Machine) (a k c : ℕ), ∀ u : Bits, ∃ (b : Bool) (w : ℕ),
    run M u ((c+1)*(u.length+2)^(a+1)) = some (b,w) ∧
    w ≤ (c+1)*((u.length+1).log2+1)^(k+1) ∧ (b = true ↔ P u)) →
    ∃ (M : Machine) (r k c : ℕ), ∀ u : Bits, ∃ (ans : Bool) (w : ℕ),
    run M u ((c+1)*(u.length+2)^(r+1)) = some (ans,w) ∧
    w ≤ (c+1)*((u.length+1).log2+1)^(k+1) ∧
    (ans = true ↔ ∃ z ≤ (2*(u.length+1))^108,
      P (List.replicate z true ++ [false] ++ u))

/-- Until the target is reached, a reachable set must grow at every step. -/
lemma padded {n : ℕ} (g : Fin n → Fin n → Bool)
    (P : ℕ → Fin n → Fin n → Prop)
    (p0 : ∀ s t, P 0 s t ↔ s = t)
    (ps : ∀ k s t, P (k+1) s t ↔ P k s t ∨ ∃ u, P k s u ∧ g u t = true)
    (s t : Fin n) (m : ℕ) (hm : n ≤ m) :
    P m s t ↔ Relation.ReflTransGen (fun i j => g i j = true) s t := by
  classical
  constructor
  · clear hm
    induction m generalizing t with
    | zero => intro h; rw [(p0 s t).mp h]
    | succ m ih =>
      intro ht
      rcases (ps m s t).mp ht with h | ⟨u,h,e⟩
      · exact ih t h
      · exact .tail (ih u h) e
  intro path
  by_contra miss
  let S := fun i => univ.filter (P i s)
  have mem (i : ℕ) (v : Fin n) : v ∈ S i ↔ P i s v := by simp [S]
  have mono : Monotone S := by
    apply monotone_nat_of_le_succ
    intro i v hv
    exact (mem _ _).mpr ((ps _ _ _).mpr (.inl ((mem _ _).mp hv)))
  have big (i : ℕ) (hi : i ≤ m) : i < (S i).card := by
    induction i with
    | zero => exact card_pos.mpr ⟨s, (mem _ _).mpr ((p0 s s).mpr rfl)⟩
    | succ i ih =>
      have inc : S i ⊂ S (i+1) := by
        refine ⟨mono (by omega), ?_⟩
        intro back
        apply miss
        apply (mem _ _).mp
        apply mono (show i ≤ m by omega)
        clear miss hi
        induction path with
        | refl => exact mono (Nat.zero_le i) ((mem 0 s).mpr ((p0 s s).mpr rfl))
        | tail h e old =>
          exact back ((mem _ _).mpr ((ps _ _ _).mpr (.inr ⟨_, (mem _ _).mp old, e⟩)))
      exact lt_of_le_of_lt (ih (by omega)) (card_lt_card inc)
  have top : (S m).card ≤ n := by simpa using card_le_univ (S m)
  exact (not_lt_of_ge (top.trans hm)) (big m le_rfl)

lemma splitSteps {n : ℕ} (g : Fin n → Fin n → Bool)
    (P : ℕ → Fin n → Fin n → Prop)
    (p0 : ∀ s t, P 0 s t ↔ s = t)
    (ps : ∀ k s t, P (k+1) s t ↔ P k s t ∨ ∃ u, P k s u ∧ g u t = true)
    (i j : ℕ) (s t : Fin n) :
    P (i+j) s t ↔ ∃ u, P i s u ∧ P j u t := by
  induction j generalizing t with
  | zero => simp [p0]
  | succ j ih =>
    rw [← Nat.add_assoc, ps, ih]
    constructor
    · rintro (⟨u, a, b⟩ | ⟨v, c, d⟩)
      · exact ⟨u, a, (ps _ _ _).mpr (.inl b)⟩
      · obtain ⟨u, a, b⟩ := (ih v).mp c
        exact ⟨u, a, (ps _ _ _).mpr (.inr ⟨v, b, d⟩)⟩
    · rintro ⟨u, a, b⟩
      rcases (ps _ _ _).mp b with c | ⟨v, c, d⟩
      · exact .inl ⟨u,a,c⟩
      · exact .inr ⟨v, (ih v).mpr ⟨u,a,c⟩,d⟩

/-- Support of the iterated lists is independent of the weights. -/
lemma supports {n L : ℕ} (g : Fin n → Fin n → Bool)
    (F : ℕ → Fin n → Fin n → List (Fin L → ℕ))
    (join : ℕ → Fin n → (Fin L → ℕ) → (Fin L → ℕ) → Fin L → ℕ)
    (f0 : ∀ s t, F 0 s t = if s = t ∨ g s t = true then [0] else [])
    (fs : ∀ i s t, F (i+1) s t = (List.finRange n).flatMap fun v =>
      (F i s v).flatMap fun p => (F i v t).map (join i v p))
    (s t : Fin n) (h : ℕ) (hn : n ≤ 2 ^ h) :
    (∃ p, p ∈ F h s t) ↔ Relation.ReflTransGen (fun i j => g i j = true) s t := by
  let P : ℕ → Fin n → Fin n → Prop := Nat.rec
    (motive := fun _ => Fin n → Fin n → Prop) (fun s t => s = t)
    (fun _ R s t => R s t ∨ ∃ u, R s u ∧ g u t = true)
  have p0 (s t) : P 0 s t ↔ s = t := Iff.rfl
  have ps (i s t) : P (i+1) s t ↔ P i s t ∨ ∃ u, P i s u ∧ g u t = true := Iff.rfl
  rw [← padded g P p0 ps s t _ hn]
  clear hn
  induction h generalizing s t with
  | zero =>
    rw [f0, pow_zero]
    have one : P 1 s t ↔ s = t ∨ g s t = true := by
      simpa [p0] using ps 0 s t
    rw [one]
    by_cases e : s = t ∨ g s t = true <;> simp [e]
  | succ i ih =>
    rw [fs, pow_succ, mul_two, splitSteps g P p0 ps]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hz
      obtain ⟨p,hp,hp'⟩ := List.mem_flatMap.mp hv
      obtain ⟨q,hq,_⟩ := List.mem_map.mp hp'
      exact ⟨v, (ih _ _).mp ⟨p,hp⟩, (ih _ _).mp ⟨q,hq⟩⟩
    · rintro ⟨v, hv, hv'⟩
      obtain ⟨p,hp⟩ := (ih _ _).mpr hv
      obtain ⟨q,hq⟩ := (ih _ _).mpr hv'
      exact ⟨_, List.mem_flatMap.mpr ⟨v, List.mem_finRange _, List.mem_flatMap.mpr
        ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩⟩⟩

/-- Restrict an outer loop without disturbing the multiplicities that survive. -/
lemma focus {α β : Type} (l : List α) (f : α → List β)
    (P : β → Bool) (C : α → Bool)
    (only : ∀ x ∈ l, ∀ y ∈ f x, P y = true → C x = true) :
    (l.flatMap f).filter P = ((l.filter C).flatMap f).filter P := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    specialize ih (fun x hx => only x (List.mem_cons_of_mem a hx))
    by_cases ha : C a = true
    · simp only [List.filter_cons, ha, if_true, List.flatMap_cons, List.filter_append, ih]
    · have emp : (f a).filter P = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hy
        have hy' := List.mem_filter.mp hy
        exact ha (only a List.mem_cons_self y hy'.1 hy'.2)
      simp only [List.filter_cons, ha, Bool.false_eq_true, if_false, List.flatMap_cons, List.filter_append,
        emp, List.nil_append, ih]

lemma digitBalance (L a b c d : ℕ)
    (ha : a < 16^L) (hb : b < 16^L) (hc : c < 16^L) (hd : d < 16^L)
    (e : ∀ j < L, a / 16^j % 16 + b / 16^j % 16 =
      c / 16^j % 16 + d / 16^j % 16) : a+b = c+d := by
  induction L generalizing a b c d with
  | zero => simp only [pow_zero] at *; omega
  | succ L ih =>
    have el := e 0 (by omega)
    simp only [pow_zero, Nat.div_one] at el
    have eh : a/16 + b/16 = c/16 + d/16 := by
      apply ih <;> try (rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; assumption)
      intro j hj
      simpa only [Nat.div_div_eq_div_mul, pow_succ'] using e (j+1) (by omega)
    omega

lemma scaleUnique (L u v a b : ℕ)
    (hu : u < 2^L) (hv : v < 2^L) (ha : a < 8^L) (hb : b < 8^L) (ne : u ≠ v)
    (e : ∀ j < L, a*u/16^j%16 + b*v/16^j%16 =
      b*u/16^j%16 + a*v/16^j%16) : a = b := by
  have lm {x y : ℕ} (hx : x < 8^L) (hy : y < 2^L) : x*y < 16^L := by
    simpa only [← mul_pow, Nat.reduceMul] using Nat.mul_lt_mul_of_lt_of_lt hx hy
  have eq := digitBalance L _ _ _ _ (lm ha hu) (lm hb hv) (lm hb hu) (lm ha hv) e
  have z : ((a : ℤ) - b) * (u - (v : ℤ)) = 0 := by
    zify at eq
    linarith
  rcases mul_eq_zero.mp z with h | h <;> omega

lemma budget (K d : ℕ) :
    8 * (∑ j ∈ range d, 4096^j * (240*K)) ≤ 4096^d * K := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, pow_succ]
    linarith [Nat.zero_le (4096^d*K)]

lemma tagEq (a b c d r s : ℕ) (ha : a < 16) (hb : b < 16)
    (hc : c < 16) (hd : d < 16)
    (ht : (if a = b then 32+r else a+16-b) =
          (if c = d then 32+s else c+16-d)) :
    a+d = c+b ∧ (a = b → r = s) := by
  split_ifs at ht <;> omega

lemma allowance {L : ℕ} (j : Fin L) (K : ℕ) :
    2 * (∑ k : Fin L, if k < j then 4 * (4096^k.val * (240*K)) else 0) ≤
      4096^j.val * K := by
  rw [sum_fin_eq_sum_range]
  have e : (∑ i ∈ range L, if hi : i < L then
      (if (⟨i,hi⟩ : Fin L) < j then 4 * (4096^i * (240*K)) else 0) else 0) =
      ∑ i ∈ range L, if i ∈ range j.val then 4 * (4096^i * (240*K)) else 0 := by
    refine sum_congr rfl fun i hi => ?_
    rw [dif_pos (mem_range.mp hi)]
    simp only [mem_range]
    rfl
  rw [e, ← sum_filter]
  have f : (range L).filter (fun i => i ∈ range j.val) = range j.val := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [f, ← mul_sum, ← mul_assoc]
  exact budget K j.val

lemma pivotGain (p q x y K : ℕ)
    (hpq : 2*q+K ≤ 2*p) (hxy : y < x) :
    2*(x*q + y*p) + K ≤ 2*(x*p + y*q) := by
  have h : q ≤ p := by omega
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show y+1 ≤ x by omega)
  linarith [Nat.mul_le_mul_left z h]

/-- A leading difference cannot be cancelled by lower digits.
Compare the same two walks under both seeds, even when optimizers change. -/
lemma impossible {L : ℕ} (p q : Fin L → ℕ) (x y : Fin L → Fin 16) (K : ℕ)
    (j : Fin L) (pos : 0 < K) (hp : ∀ k, p k ≤ 16*K) (hq : ∀ k, q k ≤ 16*K)
    (gap : 2*q j+K ≤ 2*p j) (xy : y j < x j) (same : ∀ k, j < k → x k = y k)
    (a : (∑ k, 4096^k.val * ((x k).val*p k)) ≤ ∑ k, 4096^k.val * ((x k).val*q k))
    (b : (∑ k, 4096^k.val * ((y k).val*q k)) ≤ ∑ k, 4096^k.val * ((y k).val*p k)) : False := by
  let f := fun (v : Fin L → Fin 16) (r : Fin L → ℕ) (k : Fin L) => 4096^k.val * ((v k).val*r k)
  let slack := fun k : Fin L => if k < j then 4 * (4096^k.val * (240*K)) else 0
  have step (k : Fin L) :
      2 * (f x q k + f y p k) + (if k = j then 4096^j.val*K else 0) ≤
      2 * (f x p k + f y q k) + slack k := by
    rcases lt_trichotomy k j with h | rfl | h
    · have ub (v : Fin L → Fin 16) (r : ℕ) (hr : r ≤ 16*K) :
          4096^k.val*((v k).val*r) ≤ 4096^k.val*(240*K) := by
        apply Nat.mul_le_mul_left
        have h' := Nat.mul_le_mul (show (v k).val ≤ 15 by omega) hr
        linarith only [h']
      simp only [f, slack, h, if_true, ne_of_lt h, if_false]
      have u := ub x _ (hq k)
      have v := ub y _ (hp k)
      omega
    · simp only [f, slack, lt_self_iff_false, if_false, if_true, add_zero]
      have hg := Nat.mul_le_mul_left (4096^k.val) (pivotGain _ _ _ _ _ gap xy)
      linarith only [hg]
    · simp only [f, slack, not_lt_of_ge h.le, if_false, ne_of_gt h, same _ h, add_zero]
      rw [add_comm]
  have sum := sum_le_sum (s := univ) (fun k _ => step k)
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true] at sum
  have err : 2 * (∑ k, slack k) ≤ 4096^j.val*K := allowance j K
  change (∑ k, f x p k) ≤ ∑ k, f x q k at a
  change (∑ k, f y q k) ≤ ∑ k, f y p k at b
  have z : 0 < 4096^j.val * K := by positivity
  omega

/-- A nonzero digit difference is stored with offset 16.
For a zero difference we store the seed digit with offset 32 instead.
The word determines the multiplier because the two vertices differ. -/
lemma recoverScale {n L : ℕ} (hn : n ≤ 2^L)
    (u v : Fin n) (huv : u ≠ v)
    (D : ℕ → Fin n → Fin L → ℕ)
    (digit : ∀ a w j, D a w j = a*w.val/16^j.val%16)
    (T : Fin (8^L) × (Fin L → Fin 16) → Fin L → Fin 64)
    (tag : ∀ w j, (T w j).val = if D w.1.val u j = D w.1.val v j
       then 32 + (w.2 j).val else D w.1.val u j + 16 - D w.1.val v j)
    (a b : Fin (8^L)) (x y : Fin L → Fin 16)
    (ht : T (a,x) = T (b,y)) :
    a = b ∧ ∀ j, D a.val u j = D a.val v j → x j = y j := by
  have bd (c w j) : D c w j < 16 := by rw [digit]; exact Nat.mod_lt _ (by decide)
  have allj (j : Fin L) := tagEq _ _ _ _ (x j).val (y j).val (bd a.val u j) (bd a.val v j)
    (bd b.val u j) (bd b.val v j)
    ((tag (a,x) j).symm.trans ((congrArg Fin.val (congrFun ht j)).trans (tag (b,y) j)))
  constructor
  · apply Fin.ext
    refine scaleUnique L u.val v.val a.val b.val (u.isLt.trans_le hn)
      (v.isLt.trans_le hn) a.isLt b.isLt (mt Fin.ext huv) ?_
    intro j hj
    simpa only [digit] using (allj ⟨j,hj⟩).1
  · exact fun j h => Fin.ext ((allj j).2 h)

lemma digitBound {n L : ℕ} (D : Fin n → Fin L → ℕ)
    (hd : ∀ v j, D v j < 16)
    (F : ℕ → Fin n → Fin n → List (Fin L → ℕ))
    (join : ℕ → Fin n → (Fin L → ℕ) → (Fin L → ℕ) → Fin L → ℕ)
    (hj : ∀ i v p q k, join i v p q k = 4096^i * D v k + p k + q k)
    (f0 : ∀ s t, ∀ z ∈ F 0 s t, z = 0)
    (fs : ∀ i s t, F (i+1) s t = (List.finRange n).flatMap fun v =>
      (F i s v).flatMap fun p => (F i v t).map (join i v p))
    (i : ℕ) (s t : Fin n) (z : Fin L → ℕ) (hz : z ∈ F i s t) (k : Fin L) :
    256*z k ≤ 4096^i := by
  induction i generalizing s t z with
  | zero => simp [f0 s t z hz]
  | succ i ih =>
    rw [fs] at hz
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hz
    obtain ⟨p,hp,hp'⟩ := List.mem_flatMap.mp hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp'
    rw [hj, pow_succ]
    have a := Nat.mul_le_mul_left (4096^i) (show D v k ≤ 15 from Nat.le_of_lt_succ (hd v k))
    linarith only [ih _ _ _ hp, ih _ _ _ hq, a, Nat.zero_le (4096^i)]

lemma scoreBound {L : ℕ} (x : Fin L → Fin 16) (z : Fin L → ℕ) (i : ℕ)
    (hz : ∀ j, 256*z j ≤ 4096^i) :
    (∑ j, 4096^j.val * ((x j).val*z j)) ≤ 4096^(L+i) := by
  have h : (∑ j, 4096^j.val * ((x j).val*z j)) ≤
      ∑ j : Fin L, 4096^j.val * (240*4096^i) := by
    apply sum_le_sum
    intro j _
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul (show (x j).val ≤ 240 by omega) (by have := hz j; omega)
  rw [Fin.sum_univ_eq_sum_range (fun j => 4096^j*(240*4096^i))] at h
  rw [pow_add]
  have e := budget (4096^i) L
  omega

lemma sumJoin {L : ℕ} (w : Fin L → Fin 16) (d p q : Fin L → ℕ) (K : ℕ) :
    (∑ j, 4096^j.val * ((w j).val * (K*d j + p j + q j))) =
    (∑ j, 4096^j.val * ((w j).val * (K*d j))) +
    (∑ j, 4096^j.val * ((w j).val * p j)) +
    (∑ j, 4096^j.val * ((w j).val * q j)) := by
  simp only [Nat.mul_add, sum_add_distrib]

lemma filterVertex {n : ℕ} (v : Fin n) :
    (List.finRange n).filter (fun u => decide (u = v)) = [v] := by
  have hn := (List.nodup_finRange n).filter (fun u => decide (u = v))
  have mem (u : Fin n) : u ∈ (List.finRange n).filter (fun w => decide (w = v)) ↔ u = v :=
    by simp [List.mem_finRange]
  generalize (List.finRange n).filter (fun w => decide (w = v)) = l at hn mem ⊢
  cases l with
  | nil => exact False.elim (List.not_mem_nil ((mem v).mpr rfl))
  | cons a l =>
    have ha : a = v := (mem a).mp List.mem_cons_self
    have hl : l = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b hb
      have h := (mem b).mp (List.mem_cons_of_mem _ hb)
      exact (List.nodup_cons.mp hn).1 ((h.trans ha.symm) ▸ hb)
    rw [ha, hl]

/-- A unique optimal midpoint at every level forces multiplicity one.
Even equal list entries are counted separately. -/
lemma uniqueMinimum {n L : ℕ}
    (F : ℕ → Fin n → Fin n → List (Fin L → ℕ))
    (J : ℕ → Fin n → (Fin L → ℕ) → (Fin L → ℕ) → Fin L → ℕ)
    (S : (Fin L → ℕ) → ℕ)
    (C : ℕ → Fin n → ℕ)
    (add : ∀ i v p q, S (J i v p q) = C i v + S p + S q)
    (f0 : ∀ s t, F 0 s t = [0] ∨ F 0 s t = [])
    (fs : ∀ i s t, F (i+1) s t = (List.finRange n).flatMap fun v =>
      (F i s v).flatMap fun p => (F i v t).map (J i v p))
    (h : ℕ)
    (B : ℕ → Fin n → Fin n → Fin n → Prop)
    (opt : ∀ i s t v, B i s t v ↔ ∃ p ∈ F i s v, ∃ q ∈ F i v t,
      ∀ z ∈ F (i+1) s t, S (J i v p q) ≤ S z)
    (ok : ∀ i < h, ∀ s t u v, B i s t u → B i s t v → u = v)
    (s t : Fin n) (z : Fin L → ℕ) (hz : z ∈ F h s t)
    (best : ∀ y ∈ F h s t, S z ≤ S y) :
    (F h s t).filter (fun y => decide (S y = S z)) = [z] := by
  induction h generalizing s t z with
  | zero =>
    rcases f0 s t with e | e
    · rw [e] at hz ⊢
      obtain rfl := List.mem_singleton.mp hz
      simp
    · simp [e] at hz
  | succ i ih =>
    have mem (v p q) (hp : p ∈ F i s v) (hq : q ∈ F i v t) :
        J i v p q ∈ F (i+1) s t := by
      rw [fs]
      exact List.mem_flatMap.mpr ⟨v,List.mem_finRange _,List.mem_flatMap.mpr
        ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩⟩
    rw [fs] at hz
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hz
    obtain ⟨p,hp,hp'⟩ := List.mem_flatMap.mp hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp'
    have tok := (opt i s t v).mpr ⟨p,hp,q,hq,best⟩
    have left (r) (hr : r ∈ F i s v) : S p ≤ S r := by
      have m := best _ (mem v r q hr hq)
      rw [add,add] at m
      omega
    have right (r) (hr : r ∈ F i v t) : S q ≤ S r := by
      have m := best _ (mem v p r hp hr)
      rw [add,add] at m
      omega
    specialize ih (fun j hj => ok j (by omega))
    rw [fs]
    rw [focus _ _ _ (fun u => decide (u = v)), filterVertex, List.flatMap_singleton]
    · rw [focus _ _ _ (fun r => decide (S r = S p)), ih s v p hp left, List.flatMap_singleton]
      · rw [List.filter_map]
        have eq : ((fun y => decide (S y = S (J i v p q))) ∘ J i v p) =
            fun r => decide (S r = S q) := by
          funext r
          simp [add]
        rw [eq, ih v t q hq right]
        rfl
      · intro r hr y hy e
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
        have a := of_decide_eq_true e
        rw [add, add] at a
        have hl := left r hr
        have hrw := right w hw
        exact decide_eq_true (by omega)
    · intro u _ y hy e
      obtain ⟨r, hr, hr'⟩ := List.mem_flatMap.mp hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr'
      apply decide_eq_true
      apply ok i (by omega) s t u v _ tok
      apply (opt _ _ _ _).mpr
      exact ⟨r,hr,w,hw,fun y hy => (of_decide_eq_true e).le.trans (best y hy)⟩

/-- There are 128^L seed pairs. Each of fewer than 2^L tie events
accounts for at most 64^L of them. -/
lemma avoidTies {h n L : ℕ} (hn : n < 2^h) (e : L = 5*h)
    (Bad : (Fin h × Fin n × Fin n × Fin n × Fin n) →
      Fin (8^L) × (Fin L → Fin 16) → Prop)
    (small : ∀ t, ∃ f : Fin (8^L) × (Fin L → Fin 16) → Fin L → Fin 64,
      ∀ x y, Bad t x → Bad t y → f x = f y → x = y) :
    ∃ w, ∀ t, ¬Bad t w := by
  classical
  let A := fun t => univ.filter (Bad t)
  have bound (t) : (A t).card ≤ 64^L := by
    obtain ⟨f,hf⟩ := small t
    have j : Set.InjOn f ↑(A t) :=
      fun {x} hx {y} hy eq => hf x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 eq
    simpa [Fintype.card_fun] using
      card_le_card_of_injOn f (t := univ) (fun _ _ => mem_univ _) j
  have cnt : h * (n * (n * (n * n))) < 2^L := by
    rw [e, mul_comm 5 h, pow_mul]
    have a := Nat.lt_two_pow_self (n := h)
    have q := Nat.mul_lt_mul_of_lt_of_lt hn hn
    have p := Nat.mul_lt_mul_of_lt_of_lt a (Nat.mul_lt_mul_of_lt_of_lt hn
      (Nat.mul_lt_mul_of_lt_of_lt hn q))
    convert p using 1
    ring
  have lim : #(univ.biUnion A) < Fintype.card (Fin (8^L) × (Fin L → Fin 16)) := by
    refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum (fun t _ => bound t))) ?_
    simp only [sum_const, card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin]
    rw [← mul_pow, show 8*16 = 2*64 by decide, mul_pow]
    exact Nat.mul_lt_mul_of_pos_right cnt (by positivity)
  by_contra! bad
  have all : univ.biUnion A = univ := by
    ext w
    simp [A, bad w]
  rw [all, card_univ] at lim
  exact (lt_irrefl _ lim)

/-- If two seeds tie the same two midpoints and agree on all coordinates
of equal midpoint digits, their last differing coordinate gives a contradiction. -/
lemma collapse {L : ℕ} (x y : Fin L → Fin 16) (d e : Fin L → ℕ)
    (S : (Fin L → Fin 16) → (Fin L → ℕ) → ℕ)
    (sc : ∀ r z, S r z = ∑ j, 4096^j.val * ((r j).val*z j))
    (K : ℕ) (pos : 0 < K)
    (U V : (Fin L → ℕ) → Prop)
    (u : ∀ p, U p → ∀ k, p k ≤ 16*K ∧ K*d k ≤ p k ∧ 128*p k ≤ 128*(K*d k)+K)
    (v : ∀ p, V p → ∀ k, p k ≤ 16*K ∧ K*e k ≤ p k ∧ 128*p k ≤ 128*(K*e k)+K)
    (xu : ∃ p, U p ∧ ∀ q, V q → S x p ≤ S x q)
    (xv : ∃ p, V p ∧ ∀ q, U q → S x p ≤ S x q)
    (yu : ∃ p, U p ∧ ∀ q, V q → S y p ≤ S y q)
    (yv : ∃ p, V p ∧ ∀ q, U q → S y p ≤ S y q)
    (ht : ∀ j, d j = e j → x j = y j) : x = y := by
  by_contra ne
  have dif : (univ.filter (fun j => x j ≠ y j)).Nonempty := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  obtain ⟨j,hj,mj⟩ := exists_max_image _ id dif
  have nd := (mem_filter.mp hj).2
  have hi (k) (hk : j < k) : x k = y k := by
    by_contra h
    exact hk.not_ge (mj k (mem_filter.mpr ⟨mem_univ _,h⟩))
  have aux (p q : Fin L → ℕ) (hp : U p) (hq : V q) :
      (e j < d j → 2*q j+K ≤ 2*p j) ∧ (d j < e j → 2*p j+K ≤ 2*q j) := by
    obtain ⟨_,a,b⟩ := u p hp j
    obtain ⟨_,c,f⟩ := v q hq j
    constructor <;> intro h
    · have z := Nat.mul_le_mul_left K (show e j+1 ≤ d j from h)
      rw [Nat.mul_add,Nat.mul_one] at z
      omega
    · have z := Nat.mul_le_mul_left K (show d j+1 ≤ e j from h)
      rw [Nat.mul_add,Nat.mul_one] at z
      omega
  obtain ⟨p,hp,px⟩ := xu
  obtain ⟨q,hq,qx⟩ := xv
  obtain ⟨r,hr,ry⟩ := yu
  obtain ⟨s,hs,sy⟩ := yv
  simp only [sc] at px qx ry sy
  rcases lt_or_gt_of_ne nd with l | l <;>
    rcases lt_or_gt_of_ne (mt (ht j) nd) with m | m
  · exact impossible s p y x K j pos (fun k => (v s hs k).1) (fun k => (u p hp k).1)
      ((aux p s hp hs).2 m) l (fun k h => (hi k h).symm) (sy p hp) (px s hs)
  · exact impossible r q y x K j pos (fun k => (u r hr k).1) (fun k => (v q hq k).1)
      ((aux r q hr hq).1 m) l (fun k h => (hi k h).symm) (ry q hq) (qx r hr)
  · exact impossible q r x y K j pos (fun k => (v q hq k).1) (fun k => (u r hr k).1)
      ((aux r q hr hq).2 m) l hi (qx r hr) (ry q hq)
  · exact impossible p s x y K j pos (fun k => (u p hp k).1) (fun k => (v s hs k).1)
      ((aux p s hp hs).1 m) l hi (px s hs) (sy p hp)

lemma optimalWitness {n L : ℕ}
    (F : ℕ → Fin n → Fin n → List (Fin L → ℕ))
    (J : ℕ → Fin n → (Fin L → ℕ) → (Fin L → ℕ) → Fin L → ℕ)
    (fs : ∀ i s t, F (i+1) s t = (List.finRange n).flatMap fun v =>
      (F i s v).flatMap fun p => (F i v t).map (J i v p))
    (i : ℕ) (s t u v : Fin n) (S : (Fin L → ℕ) → ℕ)
    (via : Fin n → (Fin L → ℕ) → Prop)
    (ha : ∀ w z, via w z ↔ ∃ p ∈ F i s w, ∃ q ∈ F i w t, J i w p q = z)
    (best : ∃ p ∈ F i s u, ∃ q ∈ F i u t, ∀ z ∈ F (i+1) s t, S (J i u p q) ≤ S z) :
    ∃ p, via u p ∧ ∀ q, via v q → S p ≤ S q := by
  obtain ⟨p,hp,q,hq,le⟩ := best
  refine ⟨_,(ha _ _).mpr ⟨p,hp,q,hq,rfl⟩,?_⟩
  intro z hz
  obtain ⟨r,hr,w,hw,rfl⟩ := (ha _ _).mp hz
  apply le
  rw [fs]
  exact List.mem_flatMap.mpr ⟨v,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨r,hr,List.mem_map.mpr ⟨w,hw,rfl⟩⟩⟩

/- A single choice of multiplier and seed isolates every dyadic subproblem.
In particular the desired minimum has a polynomially bounded score. -/
set_option maxHeartbeats 1600000 in
lemma isolate {n L h : ℕ} (hn : n < 2^h) (e : L = 5*h)
    (g : Fin n → Fin n → Bool)
    (D : ℕ → Fin n → Fin L → ℕ)
    (digit : ∀ a w j, D a w j = a*w.val/16^j.val%16)
    (J : ℕ → ℕ → Fin n → (Fin L → ℕ) → (Fin L → ℕ) → Fin L → ℕ)
    (hj : ∀ a i v p q k, J a i v p q k = 4096^i * D a v k + p k + q k)
    (F : ℕ → ℕ → Fin n → Fin n → List (Fin L → ℕ))
    (f0 : ∀ a s t, F a 0 s t = if s = t ∨ g s t = true then [0] else [])
    (fs : ∀ a i s t, F a (i+1) s t = (List.finRange n).flatMap fun v =>
      (F a i s v).flatMap fun p => (F a i v t).map (J a i v p))
    (S : (Fin L → Fin 16) → (Fin L → ℕ) → ℕ)
    (sc : ∀ r z, S r z = ∑ j, 4096^j.val * ((r j).val*z j))
    (s t : Fin n) (path : Relation.ReflTransGen (fun i j => g i j = true) s t) :
    ∃ (a : Fin (8^L)) (x : Fin L → Fin 16) (b : ℕ), b ≤ 4096^(L+h) ∧
      ((F a.val h s t).filter (fun p => decide (S x p = b))).length = 1 ∧
      (∀ z ∈ F a.val h s t, b ≤ S x z) ∧
      ∀ i ≤ h, ∀ y w z, z ∈ F a.val i y w → (∀ r ∈ F a.val i y w, S x z ≤ S x r) →
        ((F a.val i y w).filter (fun r => decide (S x r = S x z))).length = 1 := by
  classical
  have bd (a w j) : D a w j < 16 := by rw [digit]; exact Nat.mod_lt _ (by decide)
  have init (a s t) : F a 0 s t = [0] ∨ F a 0 s t = [] := by
    rw [f0]; split <;> simp
  have bound (a) := digitBound (D a) (bd a) (F a) (J a) (hj a)
    (fun s t z hz => by
      rcases init a s t with r | r
      · simpa [r] using hz
      · simp [r] at hz) (fs a)
  let B := fun (a : ℕ) (x : Fin L → Fin 16) (i : ℕ) (s t v : Fin n) =>
    ∃ p ∈ F a i s v, ∃ q ∈ F a i v t,
      ∀ z ∈ F a (i+1) s t, S x (J a i v p q) ≤ S x z
  let Bad := fun (r : Fin h × Fin n × Fin n × Fin n × Fin n)
      (w : Fin (8^L) × (Fin L → Fin 16)) =>
    let (i,s,t,u,v) := r
    u ≠ v ∧ B w.1.val w.2 i.val s t u ∧ B w.1.val w.2 i.val s t v
  have small : ∀ r, ∃ f : Fin (8^L) × (Fin L → Fin 16) → Fin L → Fin 64,
      ∀ x y, Bad r x → Bad r y → f x = f y → x = y := by
    rintro ⟨i,s,t,u,v⟩
    let f := fun (w : Fin (8^L) × (Fin L → Fin 16)) (j : Fin L) =>
      (⟨if D w.1.val u j = D w.1.val v j then 32 + (w.2 j).val
        else D w.1.val u j + 16 - D w.1.val v j, by
        have b := bd w.1.val u j
        split <;> omega⟩ : Fin 64)
    refine ⟨f, ?_⟩
    rintro ⟨a,x⟩ ⟨b,y⟩ ⟨hne,xu,xv⟩ ⟨_,yu,yv⟩ eq
    have hl : n ≤ 2^L := hn.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨rfl, agree⟩ := recoverScale hl u v hne D digit f (fun _ _ => rfl) a b x y eq
    let via := fun w z => ∃ p ∈ F a.val i.val s w, ∃ q ∈ F a.val i.val w t,
      J a.val i.val w p q = z
    have close (w z) (hz : via w z) (k : Fin L) :
        z k ≤ 16*4096^i.val ∧ 4096^i.val*D a.val w k ≤ z k ∧
        128*z k ≤ 128*(4096^i.val*D a.val w k)+4096^i.val := by
      obtain ⟨p,hp,q,hq,rfl⟩ := hz
      have one := bound _ _ _ _ _ hp k
      have two := bound _ _ _ _ _ hq k
      have d := Nat.mul_le_mul_left (4096^i.val)
        (show D a.val w k ≤ 15 by have := bd a.val w k; omega)
      rw [Nat.mul_comm _ 15] at d
      rw [hj]
      omega
    have opt := fun u v R => optimalWitness (F a.val) (J a.val) (fs a.val)
      i.val s t u v (S R) via (fun _ _ => Iff.rfl)
    have same := collapse x y (D a.val u) (D a.val v) S sc (4096^i.val)
      (by positivity) (via u) (via v) (close u) (close v)
      (opt u v x xu) (opt v u x xv) (opt u v y yu) (opt v u y yv) agree
    exact Prod.ext rfl same
  obtain ⟨⟨a,x⟩,safe⟩ := avoidTies hn e Bad small
  have ok (i) (hi : i < h) (s t u v) (hu : B a.val x i s t u) (hv : B a.val x i s t v) :
      u = v := by
    by_contra ne
    exact safe (⟨i,hi⟩,s,t,u,v) ⟨ne,hu,hv⟩
  obtain ⟨z,hz⟩ := (supports g (F a.val) (J a.val) (f0 a.val) (fs a.val) s t h hn.le).mpr path
  obtain ⟨p,hp,minp⟩ := exists_min_image (F a.val h s t).toFinset (S x)
    ⟨z,List.mem_toFinset.mpr hz⟩
  have mem := List.mem_toFinset.mp hp
  refine ⟨a,x,S x p,?_,?_⟩
  · rw [sc]
    exact scoreBound x p h (bound _ _ _ _ _ mem)
  let C := fun i v => ∑ j, 4096^j.val * ((x j).val*(4096^i * D a.val v j))
  have add (i v p q) : S x (J a.val i v p q) = C i v + S x p + S x q := by
    simp only [sc, hj]
    exact sumJoin x (D a.val v) p q (4096^i)
  have clean (i : ℕ) (hi : i ≤ h) (y w : Fin n) (z : Fin L → ℕ)
      (hz : z ∈ F a.val i y w) (best : ∀ r ∈ F a.val i y w, S x z ≤ S x r) :
      ((F a.val i y w).filter (fun r => decide (S x r = S x z))).length = 1 := by
    rw [uniqueMinimum (F a.val) (J a.val) (S x) C add (init a.val) (fs a.val)
      i (B a.val x) (fun _ _ _ _ => Iff.rfl) (fun j hj => ok j (hj.trans_le hi)) y w z hz best]
    rfl
  have least := fun y hy => minp y (List.mem_toFinset.mpr hy)
  exact ⟨clean h le_rfl s t p mem least, least, clean⟩

/-- Pack the seed with its least significant digit first. -/
lemma packDigits (L : ℕ) (x : Fin L → Fin 16) :
    ∃ r : ℕ, r < 16^L ∧ ∀ j : Fin L, r/16^j.val%16 = (x j).val := by
  induction L with
  | zero => exact ⟨0,by decide, fun j => Fin.elim0 j⟩
  | succ L ih =>
    obtain ⟨r,hr,e⟩ := ih (fun j => x j.succ)
    refine ⟨(x 0).val + 16*r,?_,?_⟩
    · rw [pow_succ]
      omega
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [Nat.mod_eq_of_lt (x 0).isLt]
      · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
        have hd : ((x 0).val + 16*r)/16 = r := by omega
        rw [hd]
        exact e k

/-- The multiplier, seed and score fit in a polynomially bounded index. -/
lemma packQuery {N h L : ℕ} (hh : h = (N+1).log2+1) (hl : L = 5*h)
    (a : Fin (8^L)) (x : Fin L → Fin 16) (b : ℕ) (hb : b ≤ 4096^(L+h)) :
    ∃ z ≤ (2*(N+1))^108, z%8^L = a.val ∧
      (fun j : Fin L => (⟨z/8^L/16^j.val%16, Nat.mod_lt _ (by decide)⟩ : Fin 16)) = x ∧
      z/8^L/16^L = b := by
  obtain ⟨r,small,dr⟩ := packDigits L x
  let v := r+16^L*b
  let z := a.val + 8^L*v
  have ha : a.val < 8^L := a.isLt
  have div8 : z/8^L = v := by
    unfold z
    rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ha,zero_add]
  have div16 : v/16^L = b := by
    unfold v
    rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt small,zero_add]
  refine ⟨z,?_,?_,?_,by rw [div8,div16]⟩
  · have pos : 0 < 4096^(L+h) := by positivity
    have hb' : b+1 ≤ 2*4096^(L+h) := by omega
    have vv : v < 16^L * (2*4096^(L+h)) := by
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (16^L) hb')
      unfold v
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have logBound : 2^(N+1).log2 ≤ N+1 := by
      by_contra! tooSmall
      exact (lt_irrefl _ ((Nat.log2_lt (by omega : N+1 ≠ 0)).mpr tooSmall))
    have gt : 2 ≤ 2^h := by
      exact le_trans (show 2 ≤ 2^1 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    calc
      z ≤ 8^L * (v+1) := by unfold z; rw [Nat.mul_add (8^L) v 1, Nat.mul_one]; omega
      _ ≤ 8^L * (16^L * (2*4096^(L+h))) := Nat.mul_le_mul_left _ vv
      _ ≤ 8^L * (16^L * (2^h*4096^(L+h))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ gt))
      _ = (2^h)^108 := by
        rw [show (8:ℕ) = 2^3 by decide,show (16:ℕ) = 2^4 by decide,
          show (4096:ℕ) = 2^12 by decide, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          ← pow_add, ← pow_add, ← pow_add]
        congr 1
        omega
      _ ≤ (2*(N+1))^108 := by
        apply Nat.pow_le_pow_left
        rw [hh, pow_succ']
        exact Nat.mul_le_mul_left _ logBound
  · unfold z
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · funext j
    apply Fin.ext
    change z/8^L/16^j.val%16 = (x j).val
    rw [div8, ← dr j]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le j.isLt
    have hv : v = r + 16^j.val * (16 * (16^k * b)) := by
      unfold v
      rw [show 16^L = (16:ℕ)^(j.val+1+k) by rw [← hk], pow_add, pow_succ]
      ring
    rw [hv, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → type_of% @OMA.S_e_reach_sc.main := by
  rintro ⟨P,decP,spec⟩ closure
  obtain ⟨M,r,k,c,alg⟩ := closure P decP
  refine ⟨M,r,k,c,?_⟩
  intro u
  obtain ⟨ans,w,runOk,size,iffP⟩ := alg u
  refine ⟨ans,w,runOk,size,?_⟩
  let h := (u.length+1).log2+1
  let L := 5*h
  have big (n : ℕ) (g : Fin n → Fin n → Bool) (s t : Fin n)
      (code : u = encodeGraph g s t) : n < 2^h := by
    have len : n ≤ u.length := by
      rw [code]
      simp only [encodeGraph, List.length_append, List.length_replicate]
      omega
    exact lt_trans (show n < u.length+1 by omega) Nat.lt_log2_self
  let D := fun (n a : ℕ) (v : Fin n) (j : Fin L) => a*v.val/16^j.val%16
  let J := fun (n a i : ℕ) (v : Fin n) (p q : Fin L → ℕ) (j : Fin L) =>
    4096^i * D n a v j + p j + q j
  let F := fun (n : ℕ) (g : Fin n → Fin n → Bool) (a : ℕ) =>
    Nat.rec (motive := fun _ => Fin n → Fin n → List (Fin L → ℕ))
      (fun i j => if i = j ∨ g i j = true then [0] else [])
      (fun i f s t => (List.finRange n).flatMap fun v =>
        (f s v).flatMap fun p => (f v t).map (J n a i v p))
  let S := fun (x : Fin L → Fin 16) (p : Fin L → ℕ) =>
    ∑ j, 4096^j.val * ((x j).val*p j)
  constructor
  · intro accepted
    obtain ⟨z,_,hq⟩ := iffP.mp accepted
    let a := z % 8^L
    let x := fun j : Fin L => (⟨z/8^L/16^j.val%16, Nat.mod_lt _ (by decide)⟩ : Fin 16)
    let b := z/8^L/16^L
    obtain ⟨n,g,s,t,code,nonzero⟩ := (spec u z).2 hq
    refine ⟨n,g,s,t,code,?_⟩
    apply (supports g (F n g a) (J n a) (fun _ _ => rfl) (fun _ _ _ => rfl)
      s t h (big n g s t code).le).mp
    change 0 < ((F n g a h s t).filter (fun p => decide (S x p = b))).length at nonzero
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos nonzero)
    exact ⟨z,(List.mem_filter.mp hz).1⟩
  · rintro ⟨n,g,s,t,code,path⟩
    obtain ⟨a,x,b,hb,good⟩ := isolate (big n g s t code) (show L = 5*h from rfl) g
      (D n) (fun _ _ _ => rfl) (J n) (fun _ _ _ _ _ _ => rfl)
      (F n g) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) S (fun _ _ => rfl) s t path
    obtain ⟨z,hz,ha,hx,he⟩ := packQuery (N := u.length) (h := h) rfl rfl a x b hb
    refine iffP.mpr ⟨z,hz,(spec u z).1 ⟨n,g,s,t,code,?_⟩⟩
    rw [← ha, ← hx, ← he] at good
    exact good

end OMA.R_e_reach_sc_R2

