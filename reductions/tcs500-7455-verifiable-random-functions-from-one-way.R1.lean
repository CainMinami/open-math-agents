import OMAStatements.S_tcs500_7455_verifiable_random_functions_from_one_way

-- Reduction tcs500-7455-verifiable-random-functions-from-one-way.R1 of Verifiable random functions from one-way functions alone
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_tcs500_7455_verifiable_random_functions_from_one_way_R1

open OMA.S_tcs500_7455_verifiable_random_functions_from_one_way
open Filter
open scoped Classical

-- The masked experiment and two-of-three openings are inspired by Nir Bitansky,
-- Verifiable Random Functions from Non-Interactive Witness-Indistinguishable Proofs,
-- https://eccc.weizmann.ac.il/report/2017/005/ . No existence result is imported.
-- H1 asks for constrained pseudorandomness against a pair of ordinary samplers.
-- Outside a chosen mask, the restricted key agrees with the original key.
-- The sampler chooses a challenge after seeing the restricted key.
def H1 : Prop :=
  premise → ∃ (K : Coins ℕ Bits) (F M : MapBits) (L : ℕ → Finset Bits)
      (R : ℕ → Bits → Bits → Bits) (b c d : ℕ),
    feasible K marks id ∧ fast F ∧ fast M ∧
    (∀ n (r : Bits), r.length = width K marks n → (K.run n r).length = budget b c n) ∧
    (∀ n (k x : Bits), k.length = budget b c n → x.length = n → (F (pack [marks n,k,x])).length = n) ∧
    (∀ n u, u ∈ L n → u.length ≤ budget d d n ∧
      ∀ r : Draw (width K marks n), let k := K.run n (List.ofFn r)
      (R n u k).length = budget b c n ∧
        ∀ x : Bits, x.length = n → M (pack [u,x]) ≠ [true] →
          F (pack [marks n,R n u k,x]) = F (pack [marks n,k,x])) ∧
    (∀ e : ℕ, ∃ f : ℕ, ∀ᶠ (n : ℕ) in atTop, ∃ (m : ℕ) (U : Draw m → Bits) (p : ℝ),
      1 / (n:ℝ)^f ≤ p ∧ p ≤ 1 / (n:ℝ)^e ∧ (∀ r, U r ∈ L n) ∧
      let B := fun r x => M (pack [U r,x]) = [true]
      ∀ x : Bits, x.length = n → average m (fun r => if B r x then 1 else 0) = p ∧
        ∀ y, y ≠ x → average m (fun r => if B r x ∧ B r y then 1 else 0) ≤ p^2) ∧
    ∀ (A : Coins Bits (Bits × Bits)) (D : Coins Bits Bits) ad,
      feasible A id pairCode → feasible D id id → shortAdvice ad →
      ∀ e : ℕ, 1 ≤ e → ∀ᶠ n in atTop, ∀ u ∈ L n,
      let G := fun (i : Bool) => toss K marks n fun k =>
        let j := R n u k
        let Y := fun x (y : Draw n) => if i then List.ofFn y else F (pack [marks n,k,x])
        toss A id (pack [marks n,u,j,ad n]) fun z =>
        if z.1.length = n ∧ M (pack [u,z.1]) = [true] then
          average n fun y => toss D id (pack [z.2,Y z.1 y]) fun b => if b = [true] then 1 else 0
        else 0
      |G true - G false| ≤ 1/(n:ℝ)^e

-- H2 asks for private certified evaluation of a fixed efficient function.
-- Two fixed equal-length keys agreeing off the mask must hide which key was used.
-- Only transcripts opening points off the mask count. Both experiments use
-- the same challenge value. Each acceptance must match two of three fixed slots.
def H2 : Prop :=
  premise → ∀ F b c, fast F →
    ∃ C V P D,
    feasible C id pairCode ∧ fast V ∧ feasible P id id ∧ fast D ∧
    (∀ n ≥ 1, ∀ pk x:Bits, x.length=n → ∃ v : Fin 3 → Bits, ∀ y w,
      D (pack [marks n,pk,x,y,w])=[true] → ∃ i, ∀ j, j ≠ i → v j=y) ∧
    (∀ n (j x r:Bits), j.length=budget b c n → x.length=n →
      r.length=width C id (pack [marks n,j]) →
      let z := C.run (pack [marks n,j]) r
      let t := pack [marks n,z.2,x]
      V t=F (pack [marks n,j,x]) ∧
      ∀ w : Draw (width P id t), D (pack [marks n,z.1,x,V t,P.run t (List.ofFn w)])=[true]) ∧
    ∀ M (a : Strategy) ad, fast M → fast a.first → fast a.selectInput →
    fast a.second → fast a.finalBit → shortAdvice ad →
    ∀ d e:ℕ, 1 ≤ e → ∀ᶠ n in atTop, ∀ u k l:Bits, u.length ≤ budget d d n →
    k.length=budget b c n → l.length=budget b c n →
    (∀ x:Bits, x.length=n → M (pack [u,x]) ≠ [true] →
      F (pack [marks n,l,x])=F (pack [marks n,k,x])) →
    ∀ i : Bool,
    let G := fun j =>
      let t := budget a.c a.d n
      let B := fun x => M (pack [u,x])=[true]
      toss C id (pack [marks n,j]) fun z => average t fun r =>
      let w := List.ofFn r
      let p := pack [marks n,z.1,ad n]
      let O : Reply := fun x f => if x.length=n then
        let b := pack [marks n,z.2,x]
        toss P id b fun c => f (pack [V b,c]) else f []
      conversation a.first O p w t (fun h =>
        let l := pack [p,w,encoded h]
        let x := a.selectInput l
        if x.length ≠ n ∨ x ∈ h.map Prod.fst then 0 else
        average n fun y =>
        let v := pack [l,x,if i then List.ofFn y else F (pack [marks n,k,x])]
        conversation a.second (fun q f => if q=x then f [] else O q f) v w t
          (fun g => if B x ∧ (∀ q ∈ (h++g).map Prod.fst, q=x ∨ ¬ B q) ∧
            a.finalBit (pack [v,encoded g])=[true] then 1 else 0) t []) t []
    |G k - G l| ≤ 1/(n:ℝ)^e

-- H3 is deterministic machine closure for two framed calls on slices of a tape.
def H3 : Prop :=
  ∀ f g, fast f → fast g → ∀ a b c d : ℕ, ∃ h, fast h ∧
      ∀ (n : ℕ) (r : Bits),
        let m := budget a b n
        let w := pack [marks n,f (pack [marks n,r.take m])]
        h (pack [marks n,r]) = g (pack [w,(r.drop m).take (budget c d w.length)])

-- H4 asks to simulate a bounded interaction by two efficient samplers.
-- The first saves its state and selects the input. The second gets the state
-- and one answer. This is a distribution identity for arbitrary answer rules.
def H4 : Prop :=
  ∀ (C : Coins Bits (Bits × Bits)) V (P : Coins Bits Bits) M (a : Strategy),
    feasible C id pairCode → fast V → feasible P id id → fast M →
    fast a.first → fast a.selectInput → fast a.second → fast a.finalBit →
    ∃ (A : Coins Bits (Bits × Bits)) (D : Coins Bits Bits),
    feasible A id pairCode ∧ feasible D id id ∧
    ∀ (ad : ℕ → Bits) (n : ℕ) (u j : Bits) (Y : Bits → Draw n → Bits),
    (toss A id (pack [marks n,u,j,ad n]) fun z =>
      if z.1.length = n ∧ M (pack [u,z.1]) = [true] then
        average n fun y => toss D id (pack [z.2,Y z.1 y]) fun b => if b = [true] then 1 else 0
      else 0) =
      let t := budget a.c a.d n
      let B := fun x => M (pack [u,x]) = [true]
      toss C id (pack [marks n,j]) fun z => average t fun r =>
      let w := List.ofFn r
      let p := pack [marks n,z.1,ad n]
      let O : Reply := fun x f => if x.length = n then
        let b := pack [marks n,z.2,x]
        toss P id b fun c => f (pack [V b,c]) else f []
      conversation a.first O p w t (fun h =>
        let l := pack [p,w,encoded h]
        let x := a.selectInput l
        if x.length ≠ n ∨ x ∈ h.map Prod.fst then 0 else
        average n fun y =>
        let v := pack [l,x,Y x y]
        conversation a.second (fun q f => if q = x then f [] else O q f) v w t
          (fun g => if B x ∧ (∀ q ∈ (h++g).map Prod.fst, q = x ∨ ¬ B q) ∧
            a.finalBit (pack [v,encoded g]) = [true] then 1 else 0) t []) t []

lemma overlap3 (v : Fin 3 → Bits) (y z : Bits)
    (a b : Fin 3) (h : ∀ i, i ≠ a → v i = y) (k : ∀ i, i ≠ b → v i = z) :
    y = z := by
  obtain ⟨i, ha, hb⟩ : ∃ i : Fin 3, i ≠ a ∧ i ≠ b := by
    exact (by decide : ∀ a b : Fin 3, ∃ i : Fin 3, i ≠ a ∧ i ≠ b) a b
  exact (h i ha).symm.trans (k i hb)

lemma av_const (n : ℕ) (c : ℝ) : average n (fun _ => c) = c := by
  simp [average, Draw, mul_div_cancel_left₀]

lemma av_le {n : ℕ} {f g : Draw n → ℝ} (h : ∀ x, f x ≤ g x) :
    average n f ≤ average n g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

lemma av_abs {n : ℕ} {f : Draw n → ℝ} {c : ℝ} (h : ∀ x, |f x| ≤ c) :
    |average n f| ≤ c := by
  apply abs_le.mpr
  constructor
  · calc
      -c = average n (fun _ => -c) := (av_const _ _).symm
      _ ≤ _ := av_le fun i => (abs_le.mp (h i)).1
  · exact (av_le (g := fun _ => c) fun i => (abs_le.mp (h i)).2).trans_eq (av_const n c)

lemma av_sub (n : ℕ) (f g : Draw n → ℝ) :
    average n f - average n g = average n fun r => f r - g r := by
  simp only [average, Finset.sum_sub_distrib, sub_div]

lemma av_mul (n : ℕ) (p : ℝ) (f : Draw n → ℝ) :
    p * average n f = average n fun r => p * f r := by
  simp only [average, Finset.mul_sum, ← mul_div_assoc]

lemma av_swap (m n : ℕ) (g : Draw m → Draw n → ℝ) :
    (average m fun u => average n (g u)) = average n fun r => average m fun u => g u r := by
  simp only [average, ← Finset.sum_div]
  rw [Finset.sum_comm, div_right_comm]

lemma av_transfer {n m : ℕ} {p c : ℝ}
    (f : Draw n → ℝ) (g : Draw m → Draw n → ℝ)
    (h : ∀ r, |p * f r - average m (fun u => g u r)| ≤ c) :
    |p * average n f - average m (fun u => average n (g u))| ≤ c := by
  rw [av_swap m n g, av_mul, av_sub]
  exact av_abs h

-- Union bound over the queried list, counting duplicates conservatively.
lemma isolate {m : ℕ} (B : Draw m → Bits → Prop)
    [∀ u x, Decidable (B u x)] (x : Bits) (p : ℝ)
    (hx : average m (fun r => if B r x then 1 else 0) = p)
    (hxy : ∀ y, y ≠ x → average m (fun r => if B r x ∧ B r y then 1 else 0) ≤ p^2)
    (qs : List Bits) :
    |p - average m (fun r => if B r x ∧ (∀ q ∈ qs, q = x ∨ ¬ B r q) then 1 else 0)| ≤
      qs.length * p^2 := by
  have bound : (average m (fun r =>
      if B r x ∧ (∀ q ∈ qs, q = x ∨ ¬ B r q) then 1 else 0)) ≤ p := by
    rw [← hx]
    apply av_le
    intro r
    split_ifs <;> norm_num; tauto
  rw [abs_of_nonneg (sub_nonneg.mpr bound)]
  clear bound
  induction qs with
  | nil => simp [hx]
  | cons y ys ih =>
    let A := fun (zs : List Bits) r => if B r x ∧ (∀ q ∈ zs, q = x ∨ ¬ B r q) then (1:ℝ) else 0
    change p - average m (A ys) ≤ _ at ih
    change p - average m (A (y :: ys)) ≤ _
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases e : y = x
    · have he : A (y :: ys) = A ys := by ext r; simp [A, e]
      rw [he]
      nlinarith [sq_nonneg p]
    · have h : average m (A ys) - average m (A (y :: ys)) ≤ p^2 := by
        rw [av_sub]
        refine le_trans (av_le ?_) (hxy y e)
        intro r
        simp only [A, List.forall_mem_cons, e, false_or]
        split_ifs <;> norm_num; tauto
      linarith

lemma history_sub (A : MapBits) (O : Reply) (info tape : Bits) (cap : ℕ)
    (ho : ∀ x, ∃ (d : ℕ) (v : Draw d → Bits), ∀ f, O x f = average d fun r => f (v r))
    (f g : Logbook → ℝ) (j : ℕ) (h : Logbook) :
    conversation A O info tape cap f j h - conversation A O info tape cap g j h =
      conversation A O info tape cap (fun l => f l - g l) j h := by
  induction j generalizing h with
  | zero => rfl
  | succ j ih =>
    simp only [conversation]
    split
    · rename_i tail he
      obtain ⟨d,v,hv⟩ := ho (tail.take cap)
      simp only [hv, av_sub, ih]
    · rfl

lemma history_transfer {m : ℕ} {p c : ℝ}
    (A : MapBits) (O : Reply) (info tape : Bits) (cap : ℕ)
    (ho : ∀ x, ∃ (d : ℕ) (v : Draw d → Bits), ∀ f, O x f = average d fun r => f (v r))
    (f : Logbook → ℝ) (g : Draw m → Logbook → ℝ)
    (j : ℕ) (h : Logbook)
    (hs : ∀ l : Logbook, l.length ≤ h.length + j →
        |p * f l - average m (fun u => g u l)| ≤ c) :
    |p * conversation A O info tape cap f j h -
      average m (fun u => conversation A O info tape cap (g u) j h)| ≤ c := by
  induction j generalizing h with
  | zero => exact hs h (by simp)
  | succ j ih =>
    simp only [conversation]
    split
    · rename_i tail he
      obtain ⟨d,v,hv⟩ := ho (tail.take cap)
      simp only [hv]
      apply av_transfer
      intro r
      apply ih
      intro l hl
      apply hs
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      omega
    · exact hs h (by omega)

lemma support_transfer {G : Coins ℕ (Bits × Bits)} {K : Coins ℕ Bits}
    {C : Coins Bits (Bits × Bits)} (n : ℕ)
    (law : ∀ f : Bits × Bits → ℝ, toss G marks n f =
      toss K marks n (fun k => toss C id (pack [marks n,k]) f))
    (Q : Bits × Bits → Prop)
    (h : ∀ r : Draw (width K marks n), let w := pack [marks n,K.run n (List.ofFn r)]
      ∀ u : Draw (width C id w), Q (C.run w (List.ofFn u)))
    (b : Draw (width G marks n)) : Q (G.run n (List.ofFn b)) := by
  let f : Bits × Bits → ℝ := fun z => if Q z then 0 else 1
  have hz : toss G marks n f = 0 := by
    rw [law]
    have t : ∀ r : Draw (width K marks n),
        toss C id (pack [marks n,K.run n (List.ofFn r)]) f = 0 := by
      intro r
      unfold toss
      have q := h r
      simp only [f, q, if_true, av_const]
    unfold toss at t ⊢
    simp only [t, av_const]
  unfold toss average at hz
  have he := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
  have hf : f (G.run n (List.ofFn b)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => show 0 ≤ f (G.run n (List.ofFn i)) from
      by unfold f; split <;> norm_num)).mp he b (Finset.mem_univ b)
  simpa [f] using hf

-- Take differences before bounding the loss. This cancels the 1/2 on invalid challenges.
set_option maxHeartbeats 1000000 in
lemma transcript (a : Strategy) (pub w : Bits) (O : Reply) (n m t : ℕ)
    (Y Z : Bool → Bits → Draw n → Bits) (B : Draw m → Bits → Prop)
    [∀ u x, Decidable (B u x)] (p : ℝ)
    (hYZ : ∀ (x : Bits), x.length = n → ∀ i y, Z i x y = Y i x y)
    (ho : ∀ x, ∃ (d : ℕ) (v : Draw d → Bits), ∀ f, O x f = average d fun r => f (v r))
    (hb : ∀ x : Bits, x.length = n →
      average m (fun r => if B r x then 1 else 0) = p ∧
      ∀ y, y ≠ x → average m (fun r => if B r x ∧ B r y then 1 else 0) ≤ p^2) :
    let play := fun (i : Bool) h =>
      let l := pack [pub,w,encoded h]
      let x := a.selectInput l
      if x.length ≠ n ∨ x ∈ h.map Prod.fst then (1/2:ℝ) else
      average n fun y =>
        let v := pack [l,x,Y i x y]
        conversation a.second (fun q f => if q = x then f [] else O q f) v w t
          (fun g => if a.finalBit (pack [v,encoded g]) = [true] then 1 else 0) t []
    let cut := fun r (i : Bool) h =>
      let l := pack [pub,w,encoded h]
      let x := a.selectInput l
      if x.length ≠ n ∨ x ∈ h.map Prod.fst then (0:ℝ) else
      average n fun y =>
        let v := pack [l,x,Z i x y]
        conversation a.second (fun q f => if q = x then f [] else O q f) v w t
          (fun g => if B r x ∧ (∀ q ∈ (h++g).map Prod.fst, q = x ∨ ¬ B r q) ∧
            a.finalBit (pack [v,encoded g]) = [true] then 1 else 0) t []
    let E := fun f => conversation a.first O pub w t f t []
    |p * (E (play true) - E (play false)) -
      average m (fun r => E (cut r true) - E (cut r false))| ≤ 4 * t * p^2 := by
  intro play cut E
  unfold E
  simp only [history_sub a.first O pub w t ho]
  apply history_transfer a.first O pub w t ho
  intro h hh
  simp only [List.length_nil, zero_add] at hh
  let l := pack [pub,w,encoded h]
  let x := a.selectInput l
  by_cases bad : x.length ≠ n ∨ x ∈ h.map Prod.fst
  · dsimp only [x,l] at bad
    simp only [play, cut, if_pos bad, sub_self, av_const, mul_zero, abs_zero]
    positivity
  have len : x.length = n := by tauto
  have hr : ∀ q, ∃ (d : ℕ) (v : Draw d → Bits), ∀ f,
      (if q = x then f [] else O q f) = average d fun r => f (v r) := by
    intro q
    by_cases e : q = x
    · exact ⟨0, fun _ => [], fun f => by rw [if_pos e, av_const]⟩
    · simp only [if_neg e]
      exact ho q
  have one : ∀ i, |p * play i h - average m (fun r => cut r i h)| ≤ 2 * t * p^2 := by
    intro i
    dsimp only [x,l] at bad
    have eq := hYZ x len
    dsimp only [x,l] at eq
    simp only [play, cut, if_neg bad, eq]
    apply av_transfer
    intro y
    apply history_transfer a.second (fun q f => if q = x then f [] else O q f) _ w t hr
    intro g hg
    simp only [List.length_nil, zero_add] at hg
    by_cases ok : a.finalBit (pack [pack [l,x,Y i x y],encoded g]) = [true]
    · dsimp only [x,l] at ok
      simp only [ok, if_true, and_true, mul_one]
      refine (isolate B x p (hb x len).1 (hb x len).2 ((h++g).map Prod.fst)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg p)
      simp only [List.length_map, List.length_append, Nat.cast_add]
      have h' : (h.length:ℝ) ≤ t := by exact_mod_cast hh
      have g' : (g.length:ℝ) ≤ t := by exact_mod_cast hg
      linarith
    · dsimp only [x,l] at ok
      simp only [ok, if_false, and_false, mul_zero, av_const, sub_self, abs_zero]
      positivity
  rw [← av_sub, mul_sub, sub_sub_sub_comm]
  have ha := abs_le.mp (one true)
  have hd := abs_le.mp (one false)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma budget_bound (c d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (budget c d n : ℝ) ≤ (n:ℝ)^(d+1) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (c * 2^d)] with n hn h
  suffices budget c d n ≤ n^(d+1) by exact_mod_cast this
  calc
    budget c d n ≤ c * (2 * n)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
    _ = (c * 2^d) * n^d := by rw [mul_pow, mul_assoc]
    _ ≤ n * n^d := Nat.mul_le_mul_right _ h
    _ = _ := by rw [pow_succ, mul_comm]

lemma close_gap {N p t gap : ℝ} {d b f : ℕ} (hN : 7 ≤ N)
    (ht : t ≤ N^b) (lo : 1 / N^f ≤ p) (hi : p ≤ 1 / N^(b+(d+1)))
    (hg : |p * gap| ≤ 4 * t * p^2 + 3 * (1 / N^(f+(d+1)))) :
    |gap| ≤ 1 / N^d := by
  have hn : 0 < N := by linarith
  have hp : 0 < p := lt_of_lt_of_le (by positivity) lo
  have h1 : t * p ≤ 1 / N^(d+1) := calc
    _ ≤ N^b * p := mul_le_mul_of_nonneg_right ht hp.le
    _ ≤ N^b * (1 / N^(b+(d+1))) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by rw [pow_add]; field_simp
  have h2 : 1 / N^(f+(d+1)) ≤ p * (1 / N^(d+1)) := calc
    _ = 1 / N^f * (1 / N^(d+1)) := by rw [pow_add]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right lo (by positivity)
  rw [abs_mul, abs_of_pos hp] at hg
  apply le_of_mul_le_mul_left _ hp
  have h3 : 7 * (1 / N^(d+1)) ≤ 1 / N^d := by
    rw [pow_succ]
    field_simp
    exact hN
  linarith only [hg, mul_le_mul_of_nonneg_left h1 hp.le, h2, mul_le_mul_of_nonneg_left h3 hp.le]

lemma hybrids {m j : ℕ} {p v e c : ℝ} (A D : Draw m → Bool → Draw j → ℝ)
    (he : |p * v - average m (fun u =>
      average j (A u true) - average j (A u false))| ≤ c)
    (hs : ∀ u i r, |A u i r - D u i r| ≤ e)
    (hd : ∀ u, |average j (D u true) - average j (D u false)| ≤ e) :
    |p * v| ≤ c + 3 * e := by
  have h : |average m (fun u => average j (A u true) - average j (A u false))| ≤ 3 * e := by
    apply av_abs
    intro u
    have one : ∀ i, |average j (A u i) - average j (D u i)| ≤ e := by
      intro i
      rw [av_sub]
      exact av_abs (hs u i)
    have ht := abs_le.mp (one true)
    have hf := abs_le.mp (one false)
    have hk := abs_le.mp (hd u)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ha := abs_le.mp he
  have hb := abs_le.mp h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

-- Concatenating independent tapes, and discarding unused padding, preserve the exact laws.
lemma av_append (a b : ℕ) (f : Bits → ℝ) :
    (average (a+b) fun r => f (List.ofFn r)) =
    average a fun s => average b fun t => f (List.ofFn s ++ List.ofFn t) := by
  have eq : (∑ r : Draw (a+b), f (List.ofFn r)) =
      ∑ s : Draw a, ∑ t : Draw b, f (List.ofFn s ++ List.ofFn t) := by
    rw [← Fintype.sum_prod_type']
    symm
    apply Fintype.sum_equiv (Fin.appendEquiv a b)
    intro x
    change f (List.ofFn x.1 ++ List.ofFn x.2) = f (List.ofFn (Fin.append x.1 x.2))
    rw [List.ofFn_fin_append]
  simp only [average, eq, ← Finset.sum_div, pow_add]
  field_simp

lemma av_take {a b : ℕ} (hab : a ≤ b) (f : Bits → ℝ) :
    (average b fun r => f ((List.ofFn r).take a)) = average a fun s => f (List.ofFn s) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [av_append a d (fun r => f (r.take a))]
  have tt (s : Draw a) (t : Draw d) : (List.ofFn s ++ List.ofFn t).take a = List.ofFn s := by
    simpa only [List.length_ofFn] using @List.take_left Bool (List.ofFn s) (List.ofFn t)
  simp only [tt, av_const]

lemma pack_budget {n b c : ℕ} {k : Bits} (hk : k.length = budget b c n) :
    (pack [marks n,k]).length + 1 ≤ (3 + 2*b) * (n+1)^(c+1) := by
  have h₁ : n+1 ≤ (n+1)^(c+1) :=
    by simpa using (Nat.pow_le_pow_right (show 0 < n+1 by omega) (show 1 ≤ c+1 by omega))
  have h₂ := Nat.mul_le_mul_left b
    (Nat.pow_le_pow_right (show 0 < n+1 by omega) (show c ≤ c+1 by omega))
  simp [pack, marks, hk, budget]
  nlinarith

lemma joint_budget (K : Coins ℕ Bits) (C : Coins Bits (Bits × Bits))
    {n b c : ℕ} {k : Bits} (hk : k.length = budget b c n) :
    width K marks n + width C id (pack [marks n,k]) ≤
      budget (K.c + C.c * (3+2*b)^C.d) (K.d + (c+1)*C.d) n := by
  have bound := Nat.pow_le_pow_left (pack_budget hk) C.d
  rw [mul_pow, ← pow_mul] at bound
  have ha := Nat.mul_le_mul_left K.c
    (Nat.pow_le_pow_right (show 0 < n+1 by omega) (Nat.le_add_right K.d ((c+1)*C.d)))
  have hb := Nat.mul_le_mul_left (C.c * (3+2*b)^C.d)
    (Nat.pow_le_pow_right (show 0 < n+1 by omega) (Nat.le_add_left ((c+1)*C.d) K.d))
  have hw : width K marks n = K.c * (n+1)^K.d := by simp [width, budget, marks]
  rw [hw, budget, add_mul]
  exact Nat.add_le_add ha ((Nat.mul_le_mul_left C.c bound).trans (by rw [← mul_assoc]; exact hb))

lemma sample_pair (h : H3) (K : Coins ℕ Bits) (C : Coins Bits (Bits × Bits))
    (hK : feasible K marks id) (hC : feasible C id pairCode)
    (b c : ℕ) (hsize : ∀ n (r : Bits), r.length = width K marks n →
      (K.run n r).length = budget b c n) :
    ∃ G : Coins ℕ (Bits × Bits), feasible G marks pairCode ∧
      ∀ n (f : Bits × Bits → ℝ), toss G marks n f =
        toss K marks n (fun k => toss C id (pack [marks n,k]) f) := by
  obtain ⟨f,hf,ef⟩ := hK
  obtain ⟨g,hg,eg⟩ := hC
  obtain ⟨j,hj,ej⟩ := h f g hf hg K.c K.d C.c C.d
  let u := fun n => width K marks n
  let v := fun n => budget (K.c + C.c * (3+2*b)^C.d) (K.d + (c+1)*C.d) n
  let y := fun n r => pack [marks n,K.run n r]
  let G : Coins ℕ (Bits × Bits) :=
    ⟨K.c + C.c * (3+2*b)^C.d, K.d + (c+1)*C.d, fun n r =>
      let w := y n (r.take (u n))
      C.run w ((r.drop (u n)).take (width C id w))⟩
  have wG (n : ℕ) : width G marks n = v n := by simp [width, G, v, marks]
  have hu (n : ℕ) : u n = budget K.c K.d n := by simp [u,width,marks]
  have hsum (n : ℕ) (r : Bits) (hr : r.length = u n) :
      u n + width C id (y n r) ≤ v n := joint_budget K C (hsize n r hr)
  have huv (n : ℕ) : u n ≤ v n :=
    (Nat.le_add_right _ _).trans (hsum n (marks (u n)) (by simp [marks]))
  refine ⟨G,⟨j,hj,?_⟩,?_⟩
  · intro n r hr
    rw [wG] at hr
    have h₁ : (r.take (u n)).length = u n := by
      rw [List.length_take, hr, min_eq_left (huv n)]
    have h₂ : ((r.drop (u n)).take (width C id (y n (r.take (u n))))).length =
        width C id (y n (r.take (u n))) := by
      rw [List.length_take, List.length_drop, hr,
        min_eq_left (Nat.le_sub_of_add_le' (hsum n _ h₁))]
    have e := ej n r
    dsimp only at e
    rw [← hu, ef n _ h₁] at e
    exact e.trans (eg (y n (r.take (u n))) _ h₂)
  · intro n F
    let d := v n - u n
    have hd : u n + d = v n := Nat.add_sub_of_le (huv n)
    unfold toss
    rw [wG, ← hd, av_append (u n) d (fun r => F (G.run n r))]
    apply congrArg (average (u n))
    funext i
    have tt (t : Draw d) : (List.ofFn i ++ List.ofFn t).take (u n) = List.ofFn i :=
      by simpa only [List.length_ofFn] using @List.take_left Bool (List.ofFn i) (List.ofFn t)
    have dd (t : Draw d) : (List.ofFn i ++ List.ofFn t).drop (u n) = List.ofFn t :=
      by simpa only [List.length_ofFn] using @List.drop_left Bool (List.ofFn i) (List.ofFn t)
    simp only [G, tt, dd]
    exact av_take (Nat.le_sub_of_add_le' (hsum n _ List.length_ofFn))
      (fun t => F (C.run (y n (List.ofFn i)) t))

set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_tcs500_7455_verifiable_random_functions_from_one_way.main := by
  intro h1 h2 h3 h4 h
  obtain ⟨K,F,M,L,R,b,c,d,hK,hF,hM,hsize,hlen,hR,hpart,hpr⟩ := h1 h
  obtain ⟨C,V,P,W,hC,hV,hP,hW,hsound,hvalid,hhide⟩ := h2 h F b c hF
  obtain ⟨G,hG,law⟩ := sample_pair h3 K C hK hC b c hsize
  let s : Scheme := ⟨G,V,P,W⟩
  refine ⟨s,hG,hV,hP,hW,?_,?_,?_⟩
  · intro n hn r x
    let Q := fun z : Bits × Bits =>
      let w := pack [marks n,z.2,List.ofFn x]
      (V w).length = n ∧ ∀ a : Draw (width P id w),
        W (pack [marks n,z.1,List.ofFn x,V w,P.run w (List.ofFn a)]) = [true]
    refine support_transfer n (law n) Q ?_ r
    intro i w j
    let k := K.run n (List.ofFn i)
    have hk := hsize n (List.ofFn i) (List.length_ofFn)
    have hx : (List.ofFn x).length = n := List.length_ofFn
    obtain ⟨ve,ce⟩ := hvalid n k (List.ofFn x) (List.ofFn j) hk hx List.length_ofFn
    exact ⟨(congrArg List.length ve).trans (hlen n k _ hk hx),ce⟩
  · intro n hn pk x y z r t h₁ h₂
    obtain ⟨v,hv⟩ := hsound n hn pk (List.ofFn x) List.length_ofFn
    obtain ⟨a,ha⟩ := hv y r h₁
    obtain ⟨b',hb⟩ := hv z t h₂
    exact overlap3 v y z a b' ha hb
  intro a ha hb hc hd ad had
  obtain ⟨A,D,hA,hD,sim⟩ := h4 C V P M a hC hV hP hM ha hb hc hd
  intro e he
  obtain ⟨f,hf⟩ := hpart ((a.d+1)+(e+1))
  let E := f+(e+1)
  have hE : 1 ≤ E := by unfold E; omega
  have hsec := hpr A D ad hA hD had E hE
  have hpriv := hhide M a ad hM ha hb hc hd had d E hE
  apply eventually_atTop.mp
  filter_upwards [hf,hsec,hpriv,budget_bound a.c a.d,eventually_ge_atTop 7]
    with n hn hsn hpn hbn hn7
  obtain ⟨m,U,p,hlo,hhi,hU,hB⟩ := hn
  let key := fun i : Draw (width K marks n) => K.run n (List.ofFn i)
  let Y := fun k (i : Bool) x (y : Draw n) => if i then List.ofFn y else F (pack [marks n,k,x])
  let game := fun u j (Y : Bits → Draw n → Bits) =>
    let t := budget a.c a.d n
    let B := fun x => M (pack [u,x]) = [true]
    toss C id (pack [marks n,j]) fun z => average t fun r =>
    let w := List.ofFn r
    let p := pack [marks n,z.1,ad n]
    let O : Reply := fun x f => if x.length = n then
      let b := pack [marks n,z.2,x]
      toss P id b fun c => f (pack [V b,c]) else f []
    conversation a.first O p w t (fun h =>
      let l := pack [p,w,encoded h]
      let x := a.selectInput l
      if x.length ≠ n ∨ x ∈ h.map Prod.fst then 0 else
      average n fun y =>
      let v := pack [l,x,Y x y]
      conversation a.second (fun q f => if q = x then f [] else O q f) v w t
        (fun g => if B x ∧ (∀ q ∈ (h++g).map Prod.fst, q = x ∨ ¬ B q) ∧
          a.finalBit (pack [v,encoded g]) = [true] then 1 else 0) t []) t []
  let real := fun r i z => game (U r) (key z) (Y (key z) i)
  let rest := fun r i z => game (U r) (R n (U r) (key z)) (Y (key z) i)
  apply close_gap (by exact_mod_cast hn7) hbn hlo hhi
  refine hybrids real rest ?_ ?_ ?_
  · unfold probability
    dsimp only [s]
    rw [law n, law n]
    simp only [real, game, toss, av_sub]
    apply av_transfer
    intro z
    apply av_transfer
    intro r
    apply av_transfer
    intro w
    let j := key z
    let keys := C.run (pack [marks n,j]) (List.ofFn r)
    let t := budget a.c a.d n
    let pub := pack [marks n,keys.1,ad n]
    let arg := fun x => pack [marks n,keys.2,x]
    let O : Reply := fun x f => if x.length = n then
      toss P id (arg x) fun c => f (pack [V (arg x),c]) else f []
    let B := fun r x => M (pack [U r,x]) = [true]
    let Z := fun (i : Bool) x (y : Draw n) =>
      if i then List.ofFn y else V (arg x)
    have ho : ∀ x, ∃ (d : ℕ) (v : Draw d → Bits), ∀ f, O x f = average d fun r => f (v r) := by
      intro x
      by_cases ex : x.length = n
      · refine ⟨width P id (arg x), fun r => pack [V (arg x),P.run (arg x) (List.ofFn r)],?_⟩
        intro f
        simp only [O, if_pos ex, toss]
      · exact ⟨0,fun _ => [],fun f => by simp only [O, if_neg ex, av_const]⟩
    have heq : ∀ (x : Bits), x.length = n → ∀ i y, Y j i x y = Z i x y := by
      intro x ex i y
      have hv := (hvalid n j x (List.ofFn r) (hsize n _ List.length_ofFn) ex List.length_ofFn).1
      change V (arg x) = _ at hv
      simp only [Y,Z,hv]
    exact transcript a pub (List.ofFn w) O n m t Z (Y j) B p heq ho hB
  · intro r i z
    obtain ⟨hu,hk⟩ := hR n _ (hU r)
    have hz := hk z
    exact hpn (U r) (key z) (R n (U r) (key z)) hu (hsize n _ List.length_ofFn)
      hz.1 hz.2 i
  · intro r
    have htest := hsn (U r) (hU r)
    have hs : ∀ j (Y : Bits → Draw n → Bits), (toss A id (pack [marks n,U r,j,ad n]) fun z =>
        if z.1.length = n ∧ M (pack [U r,z.1]) = [true] then
          average n fun y => toss D id (pack [z.2,Y z.1 y]) fun b => if b = [true] then 1 else 0
        else 0) = game (U r) j Y := sim ad n (U r)
    unfold rest
    simp only [← hs]
    exact htest

end OMA.R_tcs500_7455_verifiable_random_functions_from_one_way_R1
