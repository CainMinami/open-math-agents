import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1
import Mathlib

/-!
# Goldreich-Levin (1989) Hard-Core Predicate Reduction

Reduces the existence of a length-preserving injective one-way permutation with a hard-core
predicate (`ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1`) to the existence of a plain
non-uniform one-way permutation (`H1`), together with two polynomial-time closure hypotheses
(`H2`, `H3`).

Given `g : List Bool -> List Bool`, we define `f(x || s) = g(x) || s` on even-length inputs
(and the identity on odd-length inputs) with hard-core bit `bit(x || s) = <x, s> mod 2`.
Any polynomial-time predictor `P` with advantage `1 / (2 * (2*m + 1))` yields a polynomial-time
list-decoding inverter `glInv g P` using `k = Nat.log 2 (8*m*(2*m+1)^2 + 1) + 1` pairwise-
independent random vectors and Chebyshev's inequality.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1

open ComplexityTheory Finset
open scoped BigOperators

private def ip (a b : List Bool) : Bool :=
  (List.zipWith (fun u w => u && w) a b).foldl xor false

private def xorL (a b : List Bool) : List Bool :=
  List.zipWith xor a b

private def flipAt (s : List Bool) (i : ℕ) : List Bool :=
  s.take i ++ [!(s[i]?.getD false)] ++ s.drop (i + 1)

private def allBits (k : ℕ) : List (List Bool) :=
  (fun ls : List (List Bool) => ls.map (false :: ·) ++ ls.map (true :: ·))^[k] [[]]

private def chunkVecs (m k : ℕ) (v : List Bool) : List (List Bool) :=
  ((fun st : List (List Bool) × List Bool =>
    (st.1 ++ [st.2.take m], st.2.drop m))^[k] ([], v)).1

private def xorSub (vs : List (List Bool)) (j : List Bool) (m : ℕ) : List Bool :=
  (List.zip vs j).foldl (fun acc p =>
    if p.2 then List.zipWith xor acc p.1 else acc) (List.replicate m false)

private def fnXorSub {k m : ℕ} (v : Fin k → Fin m → Bool) (J : Fin k → Bool) : Fin m → Bool :=
  fun l => (List.ofFn fun j : Fin k => if J j then v j l else false).foldl xor false

private def fnFlip {m : ℕ} (i : Fin m) (s : Fin m → Bool) : Fin m → Bool :=
  Function.update s i (!(s i))

private def glK (m : ℕ) : ℕ :=
  Nat.log 2 (8 * m * (2 * m + 1) ^ 2 + 1) + 1

private def glF (g : List Bool → List Bool) (z : List Bool) : List Bool :=
  if z.length % 2 = 0 then g (z.take (z.length / 2)) ++ z.drop (z.length / 2) else z

private def glBit (z : List Bool) : Bool :=
  ip (z.take (z.length / 2)) (z.drop (z.length / 2))

private def glInv (g : List Bool → List Bool) (P : List Bool × List Bool → Bool)
    (inp : (List Bool × List Bool) × List Bool) : List Bool :=
  let y := inp.1.1
  let r := inp.1.2
  let v := inp.2
  let m := y.length
  let k := Nat.log 2 (8 * m * (2 * m + 1) ^ 2 + 1) + 1
  let vs := ((fun st : List (List Bool) × List Bool =>
    (st.1 ++ [st.2.take m], st.2.drop m))^[k] ([], v)).1
  let bs := ((fun ls : List (List Bool) =>
    ls.map (false :: ·) ++ ls.map (true :: ·))^[k] [[]])
  let js := bs.tail
  let zero := List.replicate m false
  let cands := bs.map (fun b =>
    (List.range m).map (fun i =>
      let votes := (js.filter (fun j =>
        let s := (List.zip vs j).foldl (fun acc p =>
          if p.2 then List.zipWith xor acc p.1 else acc) zero
        let si := s.take i ++ [!(s[i]?.getD false)] ++ s.drop (i + 1)
        let bj := (List.zipWith (fun u w => u && w) b j).foldl xor false
        xor (P (y ++ si, r)) bj)).length
      decide (js.length < 2 * votes)))
  (cands.filter (fun c => decide (g c = y))).headD []

/- ### Basic `Bool` XOR and `ip` lemmas -/

private lemma foldl_xor_init (l : List Bool) (b : Bool) :
    l.foldl xor b = xor b (l.foldl xor false) := by
  induction l generalizing b with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor b a), ih a, Bool.xor_assoc]

private lemma foldl_xor_append (l₁ l₂ : List Bool) :
    (l₁ ++ l₂).foldl xor false = xor (l₁.foldl xor false) (l₂.foldl xor false) := by
  rw [List.foldl_append, foldl_xor_init]

private lemma foldl_xor_cons (a : Bool) (l : List Bool) :
    (a :: l).foldl xor false = xor a (l.foldl xor false) := by
  simp only [List.foldl_cons, Bool.false_xor]
  exact foldl_xor_init l a

private lemma ip_nil_left (b : List Bool) : ip [] b = false := rfl

private lemma ip_nil_right (a : List Bool) : ip a [] = false := by
  cases a <;> rfl

private lemma ip_cons (a b : Bool) (xs ys : List Bool) :
    ip (a :: xs) (b :: ys) = xor (a && b) (ip xs ys) := by
  simp only [ip, List.zipWith_cons_cons, foldl_xor_cons]

private lemma ip_append (x₁ x₂ y₁ y₂ : List Bool) (h : x₁.length = y₁.length) :
    ip (x₁ ++ x₂) (y₁ ++ y₂) = xor (ip x₁ y₁) (ip x₂ y₂) := by
  unfold ip
  rw [List.zipWith_append h, foldl_xor_append]

private lemma ip_replicate_false (x : List Bool) (m : ℕ) :
    ip x (List.replicate m false) = false := by
  induction x generalizing m with
  | nil => rfl
  | cons a xs ih =>
    cases m with
    | zero => rfl
    | succ m =>
      simp only [List.replicate_succ, ip_cons, Bool.and_false, Bool.false_xor, ih]

private lemma ip_xorL (x a b : List Bool) (ha : a.length = x.length) (hb : b.length = x.length) :
    ip x (xorL a b) = xor (ip x a) (ip x b) := by
  induction x generalizing a b with
  | nil => simp [ip, xorL]
  | cons u xs ih =>
    cases a with
    | nil => simp at ha
    | cons v as =>
      cases b with
      | nil => simp at hb
      | cons w bs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
        simp only [xorL, List.zipWith_cons_cons, ip_cons]
        rw [show List.zipWith xor as bs = xorL as bs from rfl, ih as bs ha hb]
        cases u <;> cases v <;> cases w <;> simp

private lemma xorL_length (a b : List Bool) (h : a.length = b.length) :
    (xorL a b).length = a.length := by
  simp [xorL, h]

private lemma flipAt_length (s : List Bool) (i : ℕ) (hi : i < s.length) :
    (flipAt s i).length = s.length := by
  simp only [flipAt, List.length_append, List.length_take, List.length_singleton, List.length_drop]
  omega

private lemma flipAt_ofFn {m : ℕ} (s : Fin m → Bool) (i : Fin m) :
    flipAt (List.ofFn s) i.val = List.ofFn (fnFlip i s) := by
  have hbit : (List.ofFn s)[i.val]?.getD false = s i := by
    rw [List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]
  have hflip_eq : flipAt (List.ofFn s) i.val =
      (List.ofFn s).take i.val ++ [!(s i)] ++ (List.ofFn s).drop (i.val + 1) := by
    unfold flipAt
    rw [hbit]
  rw [hflip_eq]
  apply List.ext_getElem
  · simp; omega
  · intro j hj₁ hj₂
    simp only [List.length_ofFn] at hj₂
    simp only [List.getElem_ofFn, fnFlip]
    by_cases hlt : j < i.val
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp [List.getElem_take, Function.update, Fin.ext_iff, hlt.ne]
    · by_cases heq : j = i.val
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        have hlen : ((List.ofFn s).take i.val).length = i.val := by simp
        simp [heq, hlen, Function.update]
      · have hgt : i.val < j := by omega
        have hlen : ((List.ofFn s).take i.val ++ [!s i]).length = i.val + 1 := by simp
        rw [List.getElem_append_right (by omega), List.getElem_drop, List.getElem_ofFn]
        have hne : (⟨j, hj₂⟩ : Fin m) ≠ i := by intro h; exact heq (congrArg Fin.val h)
        simp only [Function.update, dif_neg hne]
        congr 1
        apply Fin.ext
        dsimp only
        omega

private lemma ip_flipAt (x s : List Bool) (i : ℕ) (hxs : x.length = s.length) (hi : i < x.length) :
    ip x (flipAt s i) = xor (ip x s) (x[i]'hi) := by
  have his : i < s.length := by omega
  have hx_eq : x = x.take i ++ [x[i]'hi] ++ x.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i x]
    rw [List.append_assoc]
    congr 1
    rw [← List.cons_getElem_drop_succ (h := hi)]
    rfl
  have hs_eq : s = s.take i ++ [s[i]'his] ++ s.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i s]
    rw [List.append_assoc]
    congr 1
    rw [← List.cons_getElem_drop_succ (h := his)]
    rfl
  have htake : (x.take i).length = (s.take i).length := by simp; omega
  have htake1 : (x.take i ++ [x[i]'hi]).length = (s.take i ++ [!(s[i]'his)]).length := by
    simp; omega
  have htake2 : (x.take i ++ [x[i]'hi]).length = (s.take i ++ [s[i]'his]).length := by
    simp; omega
  unfold flipAt
  rw [List.getElem?_eq_getElem his, Option.getD_some]
  conv_lhs => rw [hx_eq]
  rw [ip_append _ _ _ _ htake1, ip_append _ _ _ _ htake]
  conv_rhs => arg 1; rw [hx_eq, hs_eq]
  rw [ip_append _ _ _ _ htake2, ip_append _ _ _ _ htake]
  simp only [ip_cons, ip_nil_left, Bool.xor_false]
  cases x[i]'hi <;> cases s[i]'his <;> cases ip (x.take i) (s.take i) <;>
    cases ip (x.drop (i + 1)) (s.drop (i + 1)) <;> decide

/- ### `xorSub`, `fnXorSub`, `chunkVecs`, `allBits` lemmas -/

private lemma xorSub_fold_aux (x acc : List Bool) (vs : List (List Bool)) (j : List Bool)
    (hacc : acc.length = x.length) (hvs : ∀ u ∈ vs, u.length = x.length) :
    ip x ((List.zip vs j).foldl (fun a p => if p.2 then xorL a p.1 else a) acc) =
      xor (ip x acc) (ip (vs.map (ip x)) j) := by
  induction vs generalizing j acc with
  | nil => simp [ip]
  | cons u vs ih =>
    cases j with
    | nil => simp [ip_nil_right]
    | cons b j =>
      simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons, ip_cons]
      have hu : u.length = x.length := hvs u (by simp)
      have hvs' : ∀ w ∈ vs, w.length = x.length := fun w hw => hvs w (by simp [hw])
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_xor]
        exact ih acc j hacc hvs'
      | true =>
        simp only [↓reduceIte, Bool.and_true]
        rw [ih (xorL acc u) j (by rw [xorL_length _ _ (by omega), hacc]) hvs']
        rw [ip_xorL x acc u hacc hu, Bool.xor_assoc]

private lemma ip_xorSub (x : List Bool) (vs : List (List Bool)) (j : List Bool) (m : ℕ)
    (hx : x.length = m) (hvs : ∀ u ∈ vs, u.length = m) :
    ip x (xorSub vs j m) = ip (vs.map (ip x)) j := by
  unfold xorSub
  have h := xorSub_fold_aux x (List.replicate m false) vs j (by simp [hx])
    (fun u hu => (hvs u hu).trans hx.symm)
  change ip x ((List.zip vs j).foldl (fun a p => if p.2 then xorL a p.1 else a)
    (List.replicate m false)) = _
  rw [h, ip_replicate_false, Bool.false_xor]

private lemma xorSub_fold_length (acc : List Bool) (vs : List (List Bool)) (j : List Bool) (m : ℕ)
    (hacc : acc.length = m) (hvs : ∀ u ∈ vs, u.length = m) :
    ((List.zip vs j).foldl (fun a p => if p.2 then List.zipWith xor a p.1 else a) acc).length = m := by
  induction vs generalizing j acc with
  | nil => simpa using hacc
  | cons u vs ih =>
    cases j with
    | nil => simpa using hacc
    | cons b j =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      have hu : u.length = m := hvs u (by simp)
      have hvs' : ∀ w ∈ vs, w.length = m := fun w hw => hvs w (by simp [hw])
      cases b with
      | false => exact ih acc j hacc hvs'
      | true =>
        exact ih (List.zipWith xor acc u) j (by simp [hacc, hu]) hvs'

private lemma xorSub_fold_getElem (acc : List Bool) (vs : List (List Bool)) (j : List Bool) (m l : ℕ)
    (hacc : acc.length = m) (hvs : ∀ u ∈ vs, u.length = m) (hl : l < m) :
    ((List.zip vs j).foldl (fun a p => if p.2 then List.zipWith xor a p.1 else a) acc)[l]'(by
      rw [xorSub_fold_length acc vs j m hacc hvs]; exact hl) =
      ((List.zip vs j).map (fun p => if p.2 then p.1[l]?.getD false else false)).foldl xor
        (acc[l]'(by omega)) := by
  induction vs generalizing j acc with
  | nil => simp
  | cons u vs ih =>
    cases j with
    | nil => simp
    | cons b j =>
      simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons]
      have hu : u.length = m := hvs u (by simp)
      have hvs' : ∀ w ∈ vs, w.length = m := fun w hw => hvs w (by simp [hw])
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
        exact ih acc j hacc hvs'
      | true =>
        simp only [↓reduceIte]
        have hlen' : (List.zipWith xor acc u).length = m := by simp [hacc, hu]
        rw [ih (List.zipWith xor acc u) j hlen' hvs']
        congr 1
        rw [List.getElem_zipWith, List.getElem?_eq_getElem (by omega), Option.getD_some]

private lemma xorSub_ofFn {k m : ℕ} (v : Fin k → Fin m → Bool) (J : Fin k → Bool) :
    xorSub (List.ofFn fun j : Fin k => List.ofFn (v j)) (List.ofFn J) m =
      List.ofFn (fnXorSub v J) := by
  have hvs : ∀ u ∈ (List.ofFn fun j : Fin k => List.ofFn (v j)), u.length = m := by
    intro u hu
    rw [List.mem_ofFn] at hu
    obtain ⟨j, rfl⟩ := hu
    simp
  unfold xorSub
  apply List.ext_getElem
  · rw [xorSub_fold_length _ _ _ m (by simp) hvs, List.length_ofFn]
  · intro l hl₁ hl₂
    simp only [List.length_ofFn] at hl₂
    rw [xorSub_fold_getElem _ _ _ m l (by simp) hvs hl₂]
    simp only [List.getElem_replicate, List.getElem_ofFn, fnXorSub]
    congr 1
    apply List.ext_getElem
    · simp
    · intro j hj₁ hj₂
      simp only [List.length_map, List.length_zip, List.length_ofFn, min_self] at hj₁
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
      rw [List.getElem?_ofFn, dif_pos hl₂, Option.getD_some]

private lemma chunkVecs_iterate (m k : ℕ) (acc : List (List Bool)) (v : List Bool) :
    ((fun st : List (List Bool) × List Bool =>
      (st.1 ++ [st.2.take m], st.2.drop m))^[k] (acc, v)).1 =
      acc ++ chunkVecs m k v := by
  induction k generalizing acc v with
  | zero => simp [chunkVecs]
  | succ k ih =>
    unfold chunkVecs
    simp only [Function.iterate_succ_apply, List.nil_append]
    rw [ih (acc ++ [v.take m]) (v.drop m), ih [v.take m] (v.drop m)]
    simp [List.append_assoc]

private lemma chunkVecs_ofFn {m k : ℕ} (v : Fin k → Fin m → Bool) :
    chunkVecs m k ((List.ofFn fun j : Fin k => List.ofFn (v j)).flatten) =
      List.ofFn fun j : Fin k => List.ofFn (v j) := by
  induction k with
  | zero => simp [chunkVecs]
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    unfold chunkVecs
    rw [Function.iterate_succ_apply]
    simp only [List.nil_append]
    rw [List.take_left' (by simp), List.drop_left' (by simp)]
    have h := chunkVecs_iterate m k [List.ofFn (v 0)]
      ((List.ofFn fun j : Fin k => List.ofFn (v j.succ)).flatten)
    rw [h, ih (fun j => v j.succ)]
    rfl

private lemma flatten_ofFn_length {m k : ℕ} (v : Fin k → Fin m → Bool) :
    ((List.ofFn fun j : Fin k => List.ofFn (v j)).flatten).length = k * m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn, ih (fun j => v j.succ)]
    ring

private lemma allBits_succ (k : ℕ) :
    allBits (k + 1) = (allBits k).map (false :: ·) ++ (allBits k).map (true :: ·) := by
  unfold allBits
  rw [Function.iterate_succ_apply']

private lemma allBits_length (k : ℕ) : (allBits k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [allBits_succ, List.length_append, List.length_map, List.length_map, ih]
    ring

private lemma allBits_nodup (k : ℕ) : (allBits k).Nodup := by
  induction k with
  | zero => simp [allBits]
  | succ k ih =>
    rw [allBits_succ, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
      ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro a ha b hb hab
    rw [List.mem_map] at ha hb
    obtain ⟨x, _, rfl⟩ := ha
    obtain ⟨y, _, rfl⟩ := hb
    cases hab

private lemma mem_allBits (k : ℕ) (l : List Bool) : l ∈ allBits k ↔ l.length = k := by
  induction k generalizing l with
  | zero =>
    simp [allBits]
  | succ k ih =>
    rw [allBits_succ, List.mem_append, List.mem_map, List.mem_map]
    cases l with
    | nil => simp
    | cons b t =>
      cases b <;> simp [ih]

private lemma allBits_head (k : ℕ) : ∃ rest, allBits k = List.replicate k false :: rest := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨rest, hr⟩ := ih
    rw [allBits_succ, hr]
    exact ⟨rest.map (false :: ·) ++ (List.replicate k false :: rest).map (true :: ·),
      by simp [List.replicate_succ]⟩

private lemma tail_allBits_nodup (k : ℕ) : (allBits k).tail.Nodup := by
  obtain ⟨rest, hr⟩ := allBits_head k
  have hnd := allBits_nodup k
  rw [hr] at hnd ⊢
  exact (List.nodup_cons.mp hnd).2

private lemma tail_allBits_length (k : ℕ) : (allBits k).tail.length = 2 ^ k - 1 := by
  rw [List.length_tail, allBits_length]

private lemma mem_tail_allBits (k : ℕ) (l : List Bool) :
    l ∈ (allBits k).tail ↔ l.length = k ∧ l ≠ List.replicate k false := by
  obtain ⟨rest, hr⟩ := allBits_head k
  have hnd := allBits_nodup k
  rw [hr] at hnd
  rw [hr, List.tail_cons]
  constructor
  · intro h
    have hmem : l ∈ allBits k := by rw [hr]; exact List.mem_cons_of_mem _ h
    refine ⟨(mem_allBits k l).mp hmem, ?_⟩
    rintro rfl
    exact (List.nodup_cons.mp hnd).1 h
  · rintro ⟨hlen, hne⟩
    have hmem : l ∈ allBits k := (mem_allBits k l).mpr hlen
    rw [hr, List.mem_cons] at hmem
    exact hmem.resolve_left hne

private lemma filter_tail_allBits_length {k : ℕ} (Q : List Bool → Bool) :
    ((allBits k).tail.filter Q).length =
      (univ.filter fun J : Fin k → Bool =>
        J ≠ (fun _ => false) ∧ Q (List.ofFn J) = true).card := by
  have hnd : ((allBits k).tail.filter Q).Nodup := (tail_allBits_nodup k).filter Q
  rw [← List.toFinset_card_of_nodup hnd]
  symm
  refine Finset.card_bij (fun J _ => List.ofFn J) ?_ ?_ ?_
  · intro J hJ
    rw [Finset.mem_filter] at hJ
    rw [List.mem_toFinset, List.mem_filter, mem_tail_allBits]
    refine ⟨⟨by simp, ?_⟩, hJ.2.2⟩
    intro heq
    apply hJ.2.1
    funext j
    have h1 := congrArg (fun l : List Bool => l[j.val]?) heq
    simp [j.isLt] at h1
    exact h1
  · intro J₁ _ J₂ _ h
    exact List.ofFn_injective h
  · intro l hl
    rw [List.mem_toFinset, List.mem_filter, mem_tail_allBits] at hl
    refine ⟨fun j => l[j.val]'(by omega), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨mem_univ _, ?_, ?_⟩
      · intro heq
        apply hl.1.2
        apply List.ext_getElem
        · simp [hl.1.1]
        · intro i hi _
          have := congrFun heq ⟨i, by omega⟩
          simpa using this
      · have hlof : List.ofFn (fun j : Fin k => l[j.val]'(by omega)) = l := by
          apply List.ext_getElem
          · simp [hl.1.1]
          · intro i _ _; simp
        rw [hlof]
        exact hl.2
    · apply List.ext_getElem
      · simp [hl.1.1]
      · intro i _ _; simp

/- ### Uniformity and pairwise independence of `fnXorSub` -/

private lemma foldl_xor_update {k : ℕ} (f : Fin k → Bool) (j₀ : Fin k) (d : Bool) :
    (List.ofFn (Function.update f j₀ (xor (f j₀) d))).foldl xor false =
      xor ((List.ofFn f).foldl xor false) d := by
  induction k with
  | zero => exact Fin.elim0 j₀
  | succ k ih =>
    refine Fin.cases ?_ ?_ j₀
    · rw [List.ofFn_succ, List.ofFn_succ, foldl_xor_cons, foldl_xor_cons]
      have htail : (fun i : Fin k => Function.update f 0 (xor (f 0) d) i.succ) =
          (fun i : Fin k => f i.succ) := by
        funext i
        exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
      rw [Function.update_self, htail]
      cases f 0 <;> cases d <;> cases (List.ofFn fun i : Fin k => f i.succ).foldl xor false <;> decide
    · intro j'
      rw [List.ofFn_succ, List.ofFn_succ, foldl_xor_cons, foldl_xor_cons]
      rw [Function.update_of_ne (Fin.succ_ne_zero j').symm]
      have htail : (fun i : Fin k => Function.update f j'.succ (xor (f j'.succ) d) i.succ) =
          Function.update (fun i : Fin k => f i.succ) j' (xor (f j'.succ) d) := by
        funext i
        by_cases h : i = j'
        · subst h; simp
        · simp [Function.update, Fin.succ_inj, h]
      rw [htail, ih (fun i => f i.succ) j', Bool.xor_assoc]

private lemma fnXorSub_shift_true {k m : ℕ} (v : Fin k → Fin m → Bool) (J : Fin k → Bool)
    (j₀ : Fin k) (hJ : J j₀ = true) (u : Fin m → Bool) :
    fnXorSub (Function.update v j₀ (fun l => xor (v j₀ l) (u l))) J =
      fun l => xor (fnXorSub v J l) (u l) := by
  funext l
  unfold fnXorSub
  have heq : (fun j : Fin k => if J j then Function.update v j₀ (fun l => xor (v j₀ l) (u l)) j l else false) =
      Function.update (fun j : Fin k => if J j then v j l else false) j₀
        (xor (if J j₀ then v j₀ l else false) (u l)) := by
    funext j
    by_cases hj : j = j₀
    · subst hj; simp [hJ]
    · simp [Function.update, hj]
  rw [heq, foldl_xor_update]

private lemma fnXorSub_shift_false {k m : ℕ} (v : Fin k → Fin m → Bool) (J : Fin k → Bool)
    (j₀ : Fin k) (hJ : J j₀ = false) (u : Fin m → Bool) :
    fnXorSub (Function.update v j₀ (fun l => xor (v j₀ l) (u l))) J = fnXorSub v J := by
  funext l
  unfold fnXorSub
  congr 2
  funext j
  by_cases hj : j = j₀
  · subst hj; simp [hJ]
  · simp [Function.update, hj]

private lemma shiftVec_invol {k m : ℕ} (j₀ : Fin k) (u : Fin m → Bool) :
    Function.Involutive (fun v : Fin k → Fin m → Bool =>
      Function.update v j₀ (fun l => xor (v j₀ l) (u l))) := by
  intro v
  funext j l
  by_cases hj : j = j₀
  · subst hj; simp
  · simp [Function.update, hj]

private lemma xorVec_invol {m : ℕ} (s : Fin m → Bool) :
    Function.Involutive (fun u : Fin m → Bool => fun l => xor (s l) (u l)) := by
  intro u
  funext l
  dsimp only
  cases s l <;> cases u l <;> decide

private lemma expect_fnXorSub {k m : ℕ} (J : Fin k → Bool) (j₀ : Fin k) (hJ : J j₀ = true)
    (Φ : (Fin m → Bool) → ℚ) :
    (𝔼 v : Fin k → Fin m → Bool, Φ (fnXorSub v J)) = 𝔼 s : Fin m → Bool, Φ s := by
  have h1 : ∀ u : Fin m → Bool,
      (𝔼 v : Fin k → Fin m → Bool, Φ (fnXorSub v J)) =
        𝔼 v : Fin k → Fin m → Bool, Φ (fun l => xor (fnXorSub v J l) (u l)) := by
    intro u
    symm
    refine Fintype.expect_equiv (shiftVec_invol j₀ u).toPerm _ _ ?_
    intro v
    exact (congrArg Φ (fnXorSub_shift_true v J j₀ hJ u)).symm
  calc
    (𝔼 v : Fin k → Fin m → Bool, Φ (fnXorSub v J))
        = 𝔼 u : Fin m → Bool, (𝔼 v : Fin k → Fin m → Bool, Φ (fnXorSub v J)) := by
            rw [Fintype.expect_const]
    _ = 𝔼 u : Fin m → Bool, 𝔼 v : Fin k → Fin m → Bool, Φ (fun l => xor (fnXorSub v J l) (u l)) :=
          Finset.expect_congr rfl (fun u _ => h1 u)
    _ = 𝔼 v : Fin k → Fin m → Bool, 𝔼 u : Fin m → Bool, Φ (fun l => xor (fnXorSub v J l) (u l)) := by
          rw [Finset.expect_comm]
    _ = 𝔼 v : Fin k → Fin m → Bool, 𝔼 s : Fin m → Bool, Φ s := by
          refine Finset.expect_congr rfl (fun v _ => ?_)
          exact Fintype.expect_equiv (xorVec_invol (fnXorSub v J)).toPerm _ _ (fun _ => rfl)
    _ = 𝔼 s : Fin m → Bool, Φ s := by
          rw [Fintype.expect_const]

private lemma expect_fnXorSub_pair_aux {k m : ℕ} (J₁ J₂ : Fin k → Bool)
    (j₁ j₂ : Fin k) (h11 : J₁ j₁ = true) (h21 : J₂ j₁ = false) (h22 : J₂ j₂ = true)
    (Φ₁ Φ₂ : (Fin m → Bool) → ℚ) :
    (𝔼 v : Fin k → Fin m → Bool, Φ₁ (fnXorSub v J₁) * Φ₂ (fnXorSub v J₂)) =
      (𝔼 s : Fin m → Bool, Φ₁ s) * (𝔼 s : Fin m → Bool, Φ₂ s) := by
  have hne : j₁ ≠ j₂ := by
    intro h; subst h; rw [h21] at h22; cases h22
  let sh1 := fun (u : Fin m → Bool) (v : Fin k → Fin m → Bool) =>
    Function.update v j₁ (fun l => xor (v j₁ l) (u l))
  let sh2 := fun (u : Fin m → Bool) (v : Fin k → Fin m → Bool) =>
    Function.update v j₂ (fun l => xor (v j₂ l) (u l))
  have hinv : ∀ u₁ u₂ : Fin m → Bool, Function.Involutive (fun v => sh1 u₁ (sh2 u₂ v)) := by
    intro u₁ u₂ v
    funext j l
    by_cases hj1 : j = j₁
    · subst hj1
      simp [sh1, sh2, Function.update, hne]
    · by_cases hj2 : j = j₂
      · subst hj2
        simp [sh1, sh2, Function.update, hne.symm]
      · simp [sh1, sh2, Function.update, hj1, hj2]
  have h1 : ∀ u₁ u₂ : Fin m → Bool,
      (𝔼 v : Fin k → Fin m → Bool, Φ₁ (fnXorSub v J₁) * Φ₂ (fnXorSub v J₂)) =
        𝔼 v : Fin k → Fin m → Bool,
          Φ₁ (fun l => xor (fnXorSub (sh2 u₂ v) J₁ l) (u₁ l)) *
          Φ₂ (fun l => xor (fnXorSub v J₂ l) (u₂ l)) := by
    intro u₁ u₂
    symm
    refine Fintype.expect_equiv (hinv u₁ u₂).toPerm _ _ ?_
    intro v
    dsimp only [Function.Involutive.coe_toPerm]
    rw [fnXorSub_shift_true (sh2 u₂ v) J₁ j₁ h11 u₁,
        fnXorSub_shift_false (sh2 u₂ v) J₂ j₁ h21 u₁,
        fnXorSub_shift_true v J₂ j₂ h22 u₂]
  calc
    (𝔼 v : Fin k → Fin m → Bool, Φ₁ (fnXorSub v J₁) * Φ₂ (fnXorSub v J₂))
        = 𝔼 u₂ : Fin m → Bool, 𝔼 u₁ : Fin m → Bool,
            (𝔼 v : Fin k → Fin m → Bool, Φ₁ (fnXorSub v J₁) * Φ₂ (fnXorSub v J₂)) := by
            rw [Fintype.expect_const, Fintype.expect_const]
    _ = 𝔼 u₂ : Fin m → Bool, 𝔼 u₁ : Fin m → Bool, 𝔼 v : Fin k → Fin m → Bool,
          Φ₁ (fun l => xor (fnXorSub (sh2 u₂ v) J₁ l) (u₁ l)) *
          Φ₂ (fun l => xor (fnXorSub v J₂ l) (u₂ l)) := by
          refine Finset.expect_congr rfl (fun u₂ _ => Finset.expect_congr rfl (fun u₁ _ => h1 u₁ u₂))
    _ = 𝔼 u₂ : Fin m → Bool, 𝔼 v : Fin k → Fin m → Bool, 𝔼 u₁ : Fin m → Bool,
          Φ₁ (fun l => xor (fnXorSub (sh2 u₂ v) J₁ l) (u₁ l)) *
          Φ₂ (fun l => xor (fnXorSub v J₂ l) (u₂ l)) := by
          refine Finset.expect_congr rfl (fun _ _ => ?_)
          rw [Finset.expect_comm]
    _ = 𝔼 u₂ : Fin m → Bool, 𝔼 v : Fin k → Fin m → Bool,
          (𝔼 s : Fin m → Bool, Φ₁ s) * Φ₂ (fun l => xor (fnXorSub v J₂ l) (u₂ l)) := by
          refine Finset.expect_congr rfl (fun u₂ _ => Finset.expect_congr rfl (fun v _ => ?_))
          rw [← Finset.expect_mul]
          congr 1
          exact Fintype.expect_equiv (xorVec_invol (fnXorSub (sh2 u₂ v) J₁)).toPerm _ _ (fun _ => rfl)
    _ = 𝔼 v : Fin k → Fin m → Bool, 𝔼 u₂ : Fin m → Bool,
          (𝔼 s : Fin m → Bool, Φ₁ s) * Φ₂ (fun l => xor (fnXorSub v J₂ l) (u₂ l)) := by
          rw [Finset.expect_comm]
    _ = 𝔼 v : Fin k → Fin m → Bool,
          (𝔼 s : Fin m → Bool, Φ₁ s) * (𝔼 s : Fin m → Bool, Φ₂ s) := by
          refine Finset.expect_congr rfl (fun v _ => ?_)
          rw [← Finset.mul_expect]
          congr 1
          exact Fintype.expect_equiv (xorVec_invol (fnXorSub v J₂)).toPerm _ _ (fun _ => rfl)
    _ = (𝔼 s : Fin m → Bool, Φ₁ s) * (𝔼 s : Fin m → Bool, Φ₂ s) := by
          rw [Fintype.expect_const]

private lemma exists_true_of_ne_false {k : ℕ} {J : Fin k → Bool} (h : J ≠ fun _ => false) :
    ∃ j : Fin k, J j = true := by
  by_contra hall
  push Not at hall
  apply h
  funext j
  cases hj : J j
  · rfl
  · exact (hall j hj).elim

private lemma expect_fnXorSub_pair {k m : ℕ} {J₁ J₂ : Fin k → Bool}
    (h1 : J₁ ≠ fun _ => false) (h2 : J₂ ≠ fun _ => false) (hne : J₁ ≠ J₂)
    (Φ₁ Φ₂ : (Fin m → Bool) → ℚ) :
    (𝔼 v : Fin k → Fin m → Bool, Φ₁ (fnXorSub v J₁) * Φ₂ (fnXorSub v J₂)) =
      (𝔼 s : Fin m → Bool, Φ₁ s) * (𝔼 s : Fin m → Bool, Φ₂ s) := by
  have hdiff : ∃ j : Fin k, J₁ j ≠ J₂ j := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨j, hj⟩ := hdiff
  cases hj1 : J₁ j <;> cases hj2 : J₂ j
  · rw [hj1, hj2] at hj; exact (hj rfl).elim
  · obtain ⟨j₁, hj₁⟩ := exists_true_of_ne_false h1
    have hswap := expect_fnXorSub_pair_aux J₂ J₁ j j₁ hj2 hj1 hj₁ Φ₂ Φ₁
    simpa only [mul_comm] using hswap
  · obtain ⟨j₂, hj₂⟩ := exists_true_of_ne_false h2
    exact expect_fnXorSub_pair_aux J₁ J₂ j j₂ hj1 hj2 hj₂ Φ₁ Φ₂
  · rw [hj1, hj2] at hj; exact (hj rfl).elim

/- ### Second-moment Chebyshev bound and union bound for Goldreich-Levin -/

private lemma gl_chebyshev_coord {k m : ℕ} (hk : 0 < k) (i : Fin m)
    (T : (Fin m → Bool) → Bool) (ε : ℚ) (hε : 0 < ε)
    (hμ : (1 / 2 : ℚ) + ε / 2 ≤ 𝔼 s : Fin m → Bool, if T s then (1 : ℚ) else 0) :
    let JSet : Finset (Fin k → Bool) := univ.filter (fun J => J ≠ fun _ => false)
    let M : ℕ := 2 ^ k - 1
    let Z := fun v : Fin k → Fin m → Bool =>
      (JSet.filter fun J => T (fnFlip i (fnXorSub v J)) = true).card
    (𝔼 v : Fin k → Fin m → Bool, if 2 * Z v ≤ M then (1 : ℚ) else 0) ≤
      1 / ((M : ℚ) * ε ^ 2) := by
  intro JSet M Z
  have hM_card : JSet.card = M := by
    have hsub : JSet = univ.erase (fun _ => false) := by
      ext J; simp [JSet, and_comm]
    rw [hsub, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  have hM_pos : (0 : ℚ) < M := by
    have h1 : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
    have h2 : 0 < M := by dsimp [M]; omega
    exact_mod_cast h2
  let μ : ℚ := 𝔼 s : Fin m → Bool, if T s then (1 : ℚ) else 0
  let Φ : (Fin m → Bool) → ℚ := fun s => (if T (fnFlip i s) then (1 : ℚ) else 0) - μ
  have hflip_invol : Function.Involutive (fnFlip i) := by
    intro s; funext l
    by_cases hl : l = i
    · subst hl; simp [fnFlip]
    · simp [fnFlip, hl]
  have hΦ_mean : (𝔼 s : Fin m → Bool, Φ s) = 0 := by
    dsimp only [Φ]
    rw [expect_sub_distrib, Fintype.expect_const]
    have heq : (𝔼 s : Fin m → Bool, if T (fnFlip i s) then (1 : ℚ) else 0) = μ :=
      Fintype.expect_equiv hflip_invol.toPerm _ _ (fun _ => rfl)
    linarith
  have hΦ_var : (𝔼 s : Fin m → Bool, Φ s * Φ s) = μ * (1 - μ) := by
    have hsq : ∀ s : Fin m → Bool,
        Φ s * Φ s = (1 - 2 * μ) * (if T (fnFlip i s) then (1 : ℚ) else 0) + μ ^ 2 := by
      intro s
      dsimp only [Φ]
      cases T (fnFlip i s) <;> simp <;> ring
    simp_rw [hsq]
    rw [expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
    have heq : (𝔼 s : Fin m → Bool, if T (fnFlip i s) then (1 : ℚ) else 0) = μ :=
      Fintype.expect_equiv hflip_invol.toPerm _ _ (fun _ => rfl)
    rw [heq]; ring
  have hZ_diff : ∀ v : Fin k → Fin m → Bool,
      (Z v : ℚ) - (M : ℚ) * μ = ∑ J ∈ JSet, Φ (fnXorSub v J) := by
    intro v
    dsimp only [Φ, Z]
    rw [sum_sub_distrib, sum_const, hM_card, nsmul_eq_mul, card_filter]
    push_cast
    rfl
  have hvar : (𝔼 v : Fin k → Fin m → Bool, ((Z v : ℚ) - (M : ℚ) * μ) ^ 2) =
      (M : ℚ) * (μ * (1 - μ)) := by
    have h1 : ∀ v, ((Z v : ℚ) - (M : ℚ) * μ) ^ 2 =
        ∑ J₁ ∈ JSet, ∑ J₂ ∈ JSet, Φ (fnXorSub v J₁) * Φ (fnXorSub v J₂) := by
      intro v
      rw [hZ_diff, sq, sum_mul_sum]
    simp_rw [h1]
    rw [expect_sum_comm]
    have hinner : ∀ J₁ ∈ JSet,
        (𝔼 v : Fin k → Fin m → Bool, ∑ J₂ ∈ JSet, Φ (fnXorSub v J₁) * Φ (fnXorSub v J₂)) =
          μ * (1 - μ) := by
      intro J₁ hJ₁
      rw [expect_sum_comm]
      rw [Finset.sum_eq_single J₁]
      · obtain ⟨j₀, hj₀⟩ := exists_true_of_ne_false (mem_filter.mp hJ₁).2
        have hu := expect_fnXorSub J₁ j₀ hj₀ (fun s => Φ s * Φ s)
        exact hu.trans hΦ_var
      · intro J₂ hJ₂ hne
        rw [expect_fnXorSub_pair (mem_filter.mp hJ₁).2 (mem_filter.mp hJ₂).2 hne.symm Φ Φ,
          hΦ_mean, mul_zero]
      · intro hnot; exact (hnot hJ₁).elim
    rw [sum_congr rfl hinner, sum_const, hM_card, nsmul_eq_mul]
  have hvar_le : (𝔼 v : Fin k → Fin m → Bool, ((Z v : ℚ) - (M : ℚ) * μ) ^ 2) ≤ (M : ℚ) / 4 := by
    rw [hvar]
    have hquad : μ * (1 - μ) ≤ 1 / 4 := by nlinarith [sq_nonneg (μ - 1 / 2)]
    nlinarith
  have hmarkov :
      ((M : ℚ) * ε / 2) ^ 2 *
        (𝔼 v : Fin k → Fin m → Bool, if 2 * Z v ≤ M then (1 : ℚ) else 0) ≤
        𝔼 v : Fin k → Fin m → Bool, ((Z v : ℚ) - (M : ℚ) * μ) ^ 2 := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect (fun v _ => ?_)
    split_ifs with hbad
    · rw [mul_one]
      have hbad' : 2 * (Z v : ℚ) ≤ (M : ℚ) := by exact_mod_cast hbad
      have hgap : (M : ℚ) * ε / 2 ≤ (M : ℚ) * μ - (Z v : ℚ) := by nlinarith
      have hpos : (0 : ℚ) ≤ (M : ℚ) * ε / 2 := by positivity
      have hsq_eq : ((Z v : ℚ) - (M : ℚ) * μ) ^ 2 = ((M : ℚ) * μ - (Z v : ℚ)) ^ 2 := by ring
      rw [hsq_eq]
      nlinarith
    · rw [mul_zero]
      exact sq_nonneg _
  have hden_pos : (0 : ℚ) < ((M : ℚ) * ε / 2) ^ 2 := by positivity
  have hle : (𝔼 v : Fin k → Fin m → Bool, if 2 * Z v ≤ M then (1 : ℚ) else 0) ≤
      ((M : ℚ) / 4) / ((M : ℚ) * ε / 2) ^ 2 := by
    rw [le_div_iff₀ hden_pos]
    linarith
  have hsimp : ((M : ℚ) / 4) / ((M : ℚ) * ε / 2) ^ 2 = 1 / ((M : ℚ) * ε ^ 2) := by
    field_simp
    ring
  linarith

private lemma ind_exists_le_sum {ι : Type*} [Fintype ι] (P : ι → Prop)
    [DecidablePred P] [Decidable (∃ i : ι, P i)] :
    (if ∃ i : ι, P i then (1 : ℚ) else 0) ≤ ∑ i : ι, if P i then (1 : ℚ) else 0 := by
  split_ifs with hex
  · obtain ⟨i₀, hi₀⟩ := hex
    have hle := Finset.single_le_sum (f := fun i : ι => if P i then (1 : ℚ) else 0)
      (fun i _ => by split_ifs <;> norm_num) (mem_univ i₀)
    simpa [hi₀] using hle
  · exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)

private lemma gl_union_good_prob {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (T : (Fin m → Bool) → Bool) (ε : ℚ) (hε : 0 < ε)
    (hMeps : 1 / (((2 ^ k - 1 : ℕ) : ℚ) * ε ^ 2) ≤ 1 / (2 * (m : ℚ)))
    (hμ : (1 / 2 : ℚ) + ε / 2 ≤ 𝔼 s : Fin m → Bool, if T s then (1 : ℚ) else 0) :
    (1 / 2 : ℚ) ≤ 𝔼 v : Fin k → Fin m → Bool,
      if ∀ i : Fin m,
        2 ^ k - 1 < 2 * ((univ.filter fun J : Fin k → Bool =>
          J ≠ (fun _ => false) ∧ T (fnFlip i (fnXorSub v J)) = true).card)
        then (1 : ℚ) else 0 := by
  let JSet : Finset (Fin k → Bool) := univ.filter (fun J => J ≠ fun _ => false)
  let M : ℕ := 2 ^ k - 1
  let Z : Fin m → (Fin k → Fin m → Bool) → ℕ := fun i v =>
    (JSet.filter fun J => T (fnFlip i (fnXorSub v J)) = true).card
  have hbad_i : ∀ i : Fin m,
      (𝔼 v : Fin k → Fin m → Bool, if 2 * Z i v ≤ M then (1 : ℚ) else 0) ≤
        1 / (2 * (m : ℚ)) :=
    fun i => (gl_chebyshev_coord hk i T ε hε hμ).trans hMeps
  have hunion :
      (𝔼 v : Fin k → Fin m → Bool, if ∃ i : Fin m, 2 * Z i v ≤ M then (1 : ℚ) else 0) ≤
        1 / 2 := by
    calc
      (𝔼 v : Fin k → Fin m → Bool, if ∃ i : Fin m, 2 * Z i v ≤ M then (1 : ℚ) else 0)
          ≤ 𝔼 v : Fin k → Fin m → Bool, ∑ i : Fin m, (if 2 * Z i v ≤ M then (1 : ℚ) else 0) :=
            Finset.expect_le_expect (fun v _ => ind_exists_le_sum (fun i : Fin m => 2 * Z i v ≤ M))
      _ = ∑ i : Fin m, 𝔼 v : Fin k → Fin m → Bool, (if 2 * Z i v ≤ M then (1 : ℚ) else 0) := by
            rw [expect_sum_comm]
      _ ≤ ∑ _i : Fin m, (1 / (2 * (m : ℚ))) :=
            Finset.sum_le_sum (fun i _ => hbad_i i)
      _ = 1 / 2 := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
            field_simp
  have hZ_eq : ∀ (i : Fin m) (v : Fin k → Fin m → Bool),
      Z i v = (univ.filter fun J : Fin k → Bool =>
        J ≠ (fun _ => false) ∧ T (fnFlip i (fnXorSub v J)) = true).card := by
    intro i v
    dsimp only [Z, JSet]
    congr 1
    ext J
    simp
  have hcomp :
      (𝔼 v : Fin k → Fin m → Bool,
        ((1 : ℚ) - (if ∃ i : Fin m, 2 * Z i v ≤ M then (1 : ℚ) else 0))) =
      𝔼 v : Fin k → Fin m → Bool,
        if ∀ i : Fin m,
          2 ^ k - 1 < 2 * ((univ.filter fun J : Fin k → Bool =>
            J ≠ (fun _ => false) ∧ T (fnFlip i (fnXorSub v J)) = true).card)
          then (1 : ℚ) else 0 := by
    refine Finset.expect_congr rfl (fun v _ => ?_)
    by_cases hex : ∃ i : Fin m, 2 * Z i v ≤ M
    · have hnot : ¬ ∀ i : Fin m,
          2 ^ k - 1 < 2 * ((univ.filter fun J : Fin k → Bool =>
            J ≠ (fun _ => false) ∧ T (fnFlip i (fnXorSub v J)) = true).card) := by
        obtain ⟨i₀, hi₀⟩ := hex
        intro hall
        have := hall i₀
        rw [← hZ_eq i₀ v] at this
        dsimp only [M] at hi₀
        omega
      simp [hex, hnot]
    · have hall : ∀ i : Fin m,
          2 ^ k - 1 < 2 * ((univ.filter fun J : Fin k → Bool =>
            J ≠ (fun _ => false) ∧ T (fnFlip i (fnXorSub v J)) = true).card) := by
        intro i
        rw [← hZ_eq i v]
        have hnot_i : ¬ (2 * Z i v ≤ M) := fun hi => hex ⟨i, hi⟩
        dsimp only [M] at hnot_i
        omega
      simp [hex, hall]
  rw [← hcomp, expect_sub_distrib, Fintype.expect_const]
  linarith

/- ### Product splitting for `Fin (2 * m) → Bool` -/

private lemma expect_split_double (m : ℕ) (F : List Bool → ℚ) :
    (𝔼 z : Fin (2 * m) → Bool, F (List.ofFn z)) =
      𝔼 x : Fin m → Bool, 𝔼 s : Fin m → Bool, F (List.ofFn x ++ List.ofFn s) := by
  let e : (Fin m → Bool) × (Fin m → Bool) ≃ (Fin (2 * m) → Bool) :=
    { toFun := fun p j => if h : j.val < m then p.1 ⟨j.val, h⟩ else p.2 ⟨j.val - m, by omega⟩
      invFun := fun z =>
        (fun i => z ⟨i.val, by omega⟩, fun i => z ⟨m + i.val, by omega⟩)
      left_inv := by
        rintro ⟨x, s⟩
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (m + i.val < m) := by omega
          simp [hnot]
      right_inv := by
        intro z
        funext j
        by_cases h : j.val < m
        · simp [h]
        · simp only [dif_neg h]
          congr 1
          apply Fin.ext
          dsimp only
          omega }
  have hof : ∀ p : (Fin m → Bool) × (Fin m → Bool),
      List.ofFn (e p) = List.ofFn p.1 ++ List.ofFn p.2 := by
    rintro ⟨x, s⟩
    apply List.ext_getElem
    · simp; omega
    · intro j hj₁ hj₂
      simp only [List.getElem_ofFn]
      by_cases h : j < m
      · rw [List.getElem_append_left (by simp; omega)]
        simp [e, h]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [e, h]
  calc
    (𝔼 z : Fin (2 * m) → Bool, F (List.ofFn z))
        = 𝔼 p : (Fin m → Bool) × (Fin m → Bool), F (List.ofFn (e p)) := by
          symm
          exact Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ = 𝔼 x : Fin m → Bool, 𝔼 s : Fin m → Bool, F (List.ofFn (e (x, s))) := by
          rw [← univ_product_univ, expect_product]
    _ = 𝔼 x : Fin m → Bool, 𝔼 s : Fin m → Bool, F (List.ofFn x ++ List.ofFn s) := by
          exact Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun s _ => by rw [hof (x, s)]

private lemma prob_eq_expect (n : ℕ) (T : (Fin n → Bool) → Prop) [DecidablePred T] :
    ((univ.filter T).card : ℚ) / 2 ^ n =
      𝔼 x : Fin n → Bool, if T x then (1 : ℚ) else 0 := by
  rw [Fintype.expect_eq_sum_div_card, card_filter]
  simp

/- ### Correctness of `glInv` on a good seed `v` -/

private lemma glInv_correct (g : List Bool → List Bool) (P : List Bool × List Bool → Bool)
    (hg_inj : Function.Injective g) (hg_len : ∀ x, (g x).length = x.length)
    (m k : ℕ) (hk : k = glK m) (r : List Bool) (x : Fin m → Bool) (v : Fin k → Fin m → Bool)
    (hgood : ∀ i : Fin m,
      2 ^ k - 1 <
        2 * ((univ.filter fun J : Fin k → Bool =>
          J ≠ (fun _ => false) ∧
          P (g (List.ofFn x) ++ List.ofFn (fnFlip i (fnXorSub v J)), r) =
            ip (List.ofFn x) (List.ofFn (fnFlip i (fnXorSub v J)))).card)) :
    glInv g P ((g (List.ofFn x), r), (List.ofFn fun j : Fin k => List.ofFn (v j)).flatten) =
      List.ofFn x := by
  set y := g (List.ofFn x)
  have hy_len : y.length = m := by simp [y, hg_len]
  set vFlat := (List.ofFn fun j : Fin k => List.ofFn (v j)).flatten
  set vs := chunkVecs m k vFlat
  have hvs_eq : vs = List.ofFn fun j : Fin k => List.ofFn (v j) := chunkVecs_ofFn v
  have hvs_len : ∀ u ∈ vs, u.length = m := by
    rw [hvs_eq]
    intro u hu
    rw [List.mem_ofFn] at hu
    obtain ⟨j, rfl⟩ := hu
    simp
  set bVec : Fin k → Bool := fun j => ip (List.ofFn x) (List.ofFn (v j))
  set bList : List Bool := List.ofFn bVec
  have hb_mem : bList ∈ allBits k := (mem_allBits k bList).mpr (by simp [bList])
  have hb_eq_map : vs.map (ip (List.ofFn x)) = bList := by
    rw [hvs_eq]
    apply List.ext_getElem
    · simp [bList]
    · intro j hj₁ hj₂
      simp [bList, bVec]
  let makeCand := fun b : List Bool =>
    (List.range m).map (fun i =>
      let votes := ((allBits k).tail.filter (fun j =>
        let s := xorSub vs j m
        let si := flipAt s i
        let bj := ip b j
        xor (P (y ++ si, r)) bj)).length
      decide ((allBits k).tail.length < 2 * votes))
  have hcand_eq : makeCand bList = List.ofFn x := by
    apply List.ext_getElem
    · simp [makeCand]
    · intro i hi₁ hi₂
      simp only [List.length_ofFn] at hi₂
      simp only [makeCand, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      let iFin : Fin m := ⟨i, hi₂⟩
      let M : ℕ := 2 ^ k - 1
      have hM_len : (allBits k).tail.length = M := tail_allBits_length k
      rw [hM_len]
      have hvotes_card :
          ((allBits k).tail.filter (fun j =>
            xor (P (y ++ flipAt (xorSub vs j m) i, r)) (ip bList j))).length =
          (univ.filter fun J : Fin k → Bool =>
            J ≠ (fun _ => false) ∧
            xor (P (y ++ List.ofFn (fnFlip iFin (fnXorSub v J)), r))
              (ip bList (List.ofFn J)) = true).card := by
        rw [filter_tail_allBits_length]
        congr 1
        ext J
        simp only [mem_filter, mem_univ, true_and]
        have hxs : xorSub vs (List.ofFn J) m = List.ofFn (fnXorSub v J) := by
          rw [hvs_eq]; exact xorSub_ofFn v J
        have hfl : flipAt (List.ofFn (fnXorSub v J)) i = List.ofFn (fnFlip iFin (fnXorSub v J)) :=
          flipAt_ofFn (fnXorSub v J) iFin
        rw [hxs, hfl]
      have hvote_iff : ∀ J : Fin k → Bool,
          xor (P (y ++ List.ofFn (fnFlip iFin (fnXorSub v J)), r))
            (ip bList (List.ofFn J)) = x iFin ↔
          P (y ++ List.ofFn (fnFlip iFin (fnXorSub v J)), r) =
            ip (List.ofFn x) (List.ofFn (fnFlip iFin (fnXorSub v J))) := by
        intro J
        have hxs : xorSub vs (List.ofFn J) m = List.ofFn (fnXorSub v J) := by
          rw [hvs_eq]; exact xorSub_ofFn v J
        have h1 : ip (List.ofFn x) (List.ofFn (fnXorSub v J)) = ip bList (List.ofFn J) := by
          rw [← hxs, ip_xorSub (List.ofFn x) vs (List.ofFn J) m (by simp) hvs_len, hb_eq_map]
        have h2 : ip (List.ofFn x) (List.ofFn (fnFlip iFin (fnXorSub v J))) =
            xor (ip (List.ofFn x) (List.ofFn (fnXorSub v J))) (x iFin) := by
          rw [← flipAt_ofFn, ip_flipAt (List.ofFn x) (List.ofFn (fnXorSub v J)) i (by simp) (by simp; omega)]
          simp [iFin]
        rw [h2, h1]
        cases P (y ++ List.ofFn (fnFlip iFin (fnXorSub v J)), r) <;>
          cases ip bList (List.ofFn J) <;> cases x iFin <;> decide
      have hgood_i := hgood iFin
      let JSet : Finset (Fin k → Bool) := univ.filter (fun J => J ≠ fun _ => false)
      have hJSet_card : JSet.card = M := by
        have hsub : JSet = univ.erase (fun _ => false) := by ext J; simp [JSet, and_comm]
        rw [hsub, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_bool]
      cases hxi : x iFin with
      | true =>
        rw [decide_eq_true_eq]
        rw [hvotes_card]
        have hfilt : (univ.filter fun J : Fin k → Bool =>
            J ≠ (fun _ => false) ∧
            xor (P (y ++ List.ofFn (fnFlip iFin (fnXorSub v J)), r))
              (ip bList (List.ofFn J)) = true) =
          (univ.filter fun J : Fin k → Bool =>
            J ≠ (fun _ => false) ∧
            P (y ++ List.ofFn (fnFlip iFin (fnXorSub v J)), r) =
              ip (List.ofFn x) (List.ofFn (fnFlip iFin (fnXorSub v J)))) := by
          ext J
          simp only [mem_filter, mem_univ, true_and]
          have hv := hvote_iff J
          rw [hxi] at hv
          exact and_congr_right (fun _ => hv)
        rw [hfilt]
        exact hgood_i
      | false =>
        rw [decide_eq_false_iff_not]
        rw [hvotes_card]
        have hdisj :
            (univ.filter fun J : Fin k → Bool =>
              J ≠ (fun _ => false) ∧
              xor (P (y ++ List.ofFn (fnFlip iFin (fnXorSub v J)), r))
                (ip bList (List.ofFn J)) = true).card +
            (univ.filter fun J : Fin k → Bool =>
              J ≠ (fun _ => false) ∧
              P (y ++ List.ofFn (fnFlip iFin (fnXorSub v J)), r) =
                ip (List.ofFn x) (List.ofFn (fnFlip iFin (fnXorSub v J)))).card = M := by
          have hfilt1 : (univ.filter fun J : Fin k → Bool =>
              J ≠ (fun _ => false) ∧
              xor (P (y ++ List.ofFn (fnFlip iFin (fnXorSub v J)), r))
                (ip bList (List.ofFn J)) = true) =
            (JSet.filter fun J =>
              xor (P (y ++ List.ofFn (fnFlip iFin (fnXorSub v J)), r))
                (ip bList (List.ofFn J)) = true) := by
            ext J; simp [JSet]
          have hfilt2 : (univ.filter fun J : Fin k → Bool =>
              J ≠ (fun _ => false) ∧
              P (y ++ List.ofFn (fnFlip iFin (fnXorSub v J)), r) =
                ip (List.ofFn x) (List.ofFn (fnFlip iFin (fnXorSub v J)))) =
            (JSet.filter fun J =>
              ¬ (xor (P (y ++ List.ofFn (fnFlip iFin (fnXorSub v J)), r))
                (ip bList (List.ofFn J)) = true)) := by
            ext J
            simp only [JSet, mem_filter, mem_univ, true_and]
            have hv := hvote_iff J
            rw [hxi] at hv
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨h1, ?_⟩
              have := hv.mpr h2
              simp [this]
            · rintro ⟨h1, h2⟩
              refine ⟨h1, hv.mp ?_⟩
              cases hval : xor (P (y ++ List.ofFn (fnFlip iFin (fnXorSub v J)), r))
                (ip bList (List.ofFn J))
              · rfl
              · exact (h2 hval).elim
          rw [hfilt1, hfilt2]
          have hdisj_s : Disjoint
              (JSet.filter fun J => xor (P (y ++ List.ofFn (fnFlip iFin (fnXorSub v J)), r))
                (ip bList (List.ofFn J)) = true)
              (JSet.filter fun J => ¬ (xor (P (y ++ List.ofFn (fnFlip iFin (fnXorSub v J)), r))
                (ip bList (List.ofFn J)) = true)) :=
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
          have hunion_s :
              (JSet.filter fun J => xor (P (y ++ List.ofFn (fnFlip iFin (fnXorSub v J)), r))
                (ip bList (List.ofFn J)) = true) ∪
              (JSet.filter fun J => ¬ (xor (P (y ++ List.ofFn (fnFlip iFin (fnXorSub v J)), r))
                (ip bList (List.ofFn J)) = true)) = JSet := by
            ext J
            simp only [mem_union, mem_filter]
            tauto
          rw [← Finset.card_union_of_disjoint hdisj_s, hunion_s, hJSet_card]
        omega
  have hmem_cands : List.ofFn x ∈ (allBits k).map makeCand := by
    rw [← hcand_eq]
    exact List.mem_map_of_mem hb_mem
  have hgl_eq : glInv g P ((y, r), vFlat) =
      (((allBits k).map makeCand).filter (fun c => decide (g c = y))).headD [] := by
    unfold glInv
    dsimp only
    rw [hy_len]
    change (((allBits (glK m)).map (fun b =>
      (List.range m).map (fun i =>
        let votes := ((allBits (glK m)).tail.filter (fun j =>
          let s := xorSub (chunkVecs m (glK m) vFlat) j m
          let si := flipAt s i
          let bj := ip b j
          xor (P (y ++ si, r)) bj)).length
        decide ((allBits (glK m)).tail.length < 2 * votes)))).filter
      (fun c => decide (g c = y))).headD [] = _
    rw [← hk]
  rw [hgl_eq]
  have hmem_filt : List.ofFn x ∈ ((allBits k).map makeCand).filter (fun c => decide (g c = y)) := by
    rw [List.mem_filter]
    exact ⟨hmem_cands, decide_eq_true rfl⟩
  cases hfilt : ((allBits k).map makeCand).filter (fun c => decide (g c = y)) with
  | nil =>
    rw [hfilt] at hmem_filt
    cases hmem_filt
  | cons c rest =>
    have hc_mem : c ∈ ((allBits k).map makeCand).filter (fun c => decide (g c = y)) := by
      rw [hfilt]; exact List.mem_cons_self
    have hgc : g c = y := of_decide_eq_true (List.mem_filter.mp hc_mem).2
    exact hg_inj hgc

private lemma gl_good_inv_prob (g : List Bool → List Bool) (P : List Bool × List Bool → Bool)
    (hg_inj : Function.Injective g) (hg_len : ∀ x, (g x).length = x.length)
    (m k : ℕ) (hk_eq : k = glK m) (hk : 0 < k) (hm : 0 < m)
    (r : List Bool) (x : Fin m → Bool) (ε : ℚ) (hε : 0 < ε)
    (hMeps : 1 / (((2 ^ k - 1 : ℕ) : ℚ) * ε ^ 2) ≤ 1 / (2 * (m : ℚ)))
    (hpx : (1 / 2 : ℚ) + ε / 2 ≤ 𝔼 s : Fin m → Bool,
      if P (g (List.ofFn x) ++ List.ofFn s, r) = ip (List.ofFn x) (List.ofFn s)
        then (1 : ℚ) else 0) :
    (1 / 2 : ℚ) ≤ 𝔼 v : Fin k → Fin m → Bool,
      if glInv g P ((g (List.ofFn x), r),
        (List.ofFn fun j : Fin k => List.ofFn (v j)).flatten) = List.ofFn x
        then (1 : ℚ) else 0 := by
  let T : (Fin m → Bool) → Bool := fun s =>
    decide (P (g (List.ofFn x) ++ List.ofFn s, r) = ip (List.ofFn x) (List.ofFn s))
  have hT_mean : (1 / 2 : ℚ) + ε / 2 ≤ 𝔼 s : Fin m → Bool, if T s then (1 : ℚ) else 0 := by
    simpa [T] using hpx
  have hgood := gl_union_good_prob hk hm T ε hε hMeps hT_mean
  refine hgood.trans (Finset.expect_le_expect fun v _ => ?_)
  split_ifs with hall hinv
  · exact le_rfl
  · exfalso
    apply hinv
    apply glInv_correct g P hg_inj hg_len m k hk_eq r x v
    intro i
    simpa [T] using hall i
  · norm_num
  · exact le_rfl

/- ### Reduction Hypotheses H1, H2, H3 and `theorem main` -/

/-- Non-uniform one-way permutation against polynomial-time inverters with `O(m log m)` advice. -/
def H1 : Prop :=
  ∃ g : List Bool → List Bool,
    IsPolyTime g ∧ Function.Injective g ∧ (∀ x, (g x).length = x.length) ∧
    ∀ Inv : (List Bool × List Bool) × List Bool → List Bool, IsPolyTime Inv →
      ∃ m : ℕ, 0 < m ∧ ∀ r v : List Bool,
        r.length ≤ 2 * m + 2 →
        v.length = (Nat.log 2 (8 * m * (2 * m + 1) ^ 2 + 1) + 1) * m →
        ((univ.filter fun x : Fin m → Bool =>
          Inv ((g (List.ofFn x), r), v) = List.ofFn x).card : ℚ) / 2 ^ m <
            1 / (4 * (2 * (m : ℚ) + 1))

/-- Polynomial-time computability of the Goldreich-Levin augmented permutation and inner-product bit. -/
def H2 : Prop :=
  ∀ g : List Bool → List Bool, IsPolyTime g →
    IsPolyTime (fun z : List Bool =>
      let h := z.length / 2
      let a := z.take h
      let b := z.drop h
      let bit := (List.zipWith (fun u v => u && v) a b).foldl xor false
      let out := if z.length % 2 = 0 then g a ++ b else z
      bit :: out)

/-- Polynomial-time computability of the Goldreich-Levin list-decoding inverter. -/
def H3 : Prop :=
  ∀ (g : List Bool → List Bool) (P : List Bool × List Bool → Bool),
    IsPolyTime g → IsPolyTime P →
    IsPolyTime (fun inp : (List Bool × List Bool) × List Bool =>
      let y := inp.1.1
      let r := inp.1.2
      let v := inp.2
      let m := y.length
      let k := Nat.log 2 (8 * m * (2 * m + 1) ^ 2 + 1) + 1
      let vs := ((fun st : List (List Bool) × List Bool =>
        (st.1 ++ [st.2.take m], st.2.drop m))^[k] ([], v)).1
      let bs := ((fun ls : List (List Bool) =>
        ls.map (false :: ·) ++ ls.map (true :: ·))^[k] [[]])
      let js := bs.tail
      let zero := List.replicate m false
      let cands := bs.map (fun b =>
        (List.range m).map (fun i =>
          let votes := (js.filter (fun j =>
            let s := (List.zip vs j).foldl (fun acc p =>
              if p.2 then List.zipWith xor acc p.1 else acc) zero
            let si := s.take i ++ [!(s[i]?.getD false)] ++ s.drop (i + 1)
            let bj := (List.zipWith (fun u w => u && w) b j).foldl xor false
            xor (P (y ++ si, r)) bj)).length
          decide (js.length < 2 * votes)))
      (cands.filter (fun c => decide (g c = y))).headD [])

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1.H1 := by
  rintro ⟨g, hg_poly, hg_inj, hg_len, hg_hard⟩ hPolyF hPolyInv
  have hlenF : ∀ z : List Bool, (glF g z).length = z.length := by
    intro z
    unfold glF
    split_ifs with heven
    · simp only [List.length_append, hg_len, List.length_take, List.length_drop]
      omega
    · rfl
  have hinjF : Function.Injective (glF g) := by
    intro z₁ z₂ heq
    have hlen : z₁.length = z₂.length := by
      have := congrArg List.length heq
      rwa [hlenF, hlenF] at this
    unfold glF at heq
    by_cases heven : z₁.length % 2 = 0
    · have heven₂ : z₂.length % 2 = 0 := by omega
      simp only [heven₂, ↓reduceIte, hlen] at heq
      have htlen : (g (z₁.take (z₂.length / 2))).length = (g (z₂.take (z₂.length / 2))).length := by
        simp [hg_len, hlen]
      obtain ⟨h1, h2⟩ := List.append_inj heq htlen
      have ht : z₁.take (z₂.length / 2) = z₂.take (z₂.length / 2) := hg_inj h1
      calc
        z₁ = z₁.take (z₂.length / 2) ++ z₁.drop (z₂.length / 2) :=
          (List.take_append_drop (z₂.length / 2) z₁).symm
        _ = z₂.take (z₂.length / 2) ++ z₂.drop (z₂.length / 2) := by rw [ht, h2]
        _ = z₂ := List.take_append_drop (z₂.length / 2) z₂
    · have heven₂ : ¬ (z₂.length % 2 = 0) := by omega
      simpa only [heven, heven₂, ↓reduceIte] using heq
  refine ⟨glF g, glBit, hPolyF g hg_poly, hinjF, hlenF, ?_⟩
  intro P hP
  obtain ⟨m, hm_pos, hInv⟩ := hg_hard (glInv g P) (hPolyInv g P hg_poly hP)
  refine ⟨2 * m, ?_⟩
  intro r hr
  by_contra hge
  push Not at hge
  set ε : ℚ := 1 / (2 * (2 * (m : ℚ) + 1))
  have hε_pos : 0 < ε := by positivity
  have hge' : 1 / 2 + ε ≤
      ((univ.filter fun z : Fin (2 * m) → Bool =>
        P (glF g (List.ofFn z), r) = glBit (List.ofFn z)).card : ℚ) / 2 ^ (2 * m) := by
    simpa [ε] using hge
  let p : (Fin m → Bool) → ℚ := fun x =>
    𝔼 s : Fin m → Bool,
      if P (g (List.ofFn x) ++ List.ofFn s, r) = ip (List.ofFn x) (List.ofFn s) then (1 : ℚ) else 0
  have havg_p : 1 / 2 + ε ≤ 𝔼 x : Fin m → Bool, p x := by
    rw [prob_eq_expect] at hge'
    have hsp := expect_split_double m (fun z => if P (glF g z, r) = glBit z then (1 : ℚ) else 0)
    rw [hsp] at hge'
    refine hge'.trans_eq (Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun s _ => ?_)
    have hlen_xs : (List.ofFn x ++ List.ofFn s).length = 2 * m := by simp; omega
    have hglF : glF g (List.ofFn x ++ List.ofFn s) = g (List.ofFn x) ++ List.ofFn s := by
      unfold glF
      rw [hlen_xs]
      have hdiv : 2 * m / 2 = m := by omega
      have hmod : 2 * m % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte, hdiv]
      rw [List.take_left' (by simp), List.drop_left' (by simp)]
    have hglBit : glBit (List.ofFn x ++ List.ofFn s) = ip (List.ofFn x) (List.ofFn s) := by
      unfold glBit
      rw [hlen_xs]
      have hdiv : 2 * m / 2 = m := by omega
      rw [hdiv, List.take_left' (by simp), List.drop_left' (by simp)]
    rw [hglF, hglBit]
  let Good : Finset (Fin m → Bool) := univ.filter (fun x => 1 / 2 + ε / 2 ≤ p x)
  have hp_le_one : ∀ x : Fin m → Bool, p x ≤ 1 := by
    intro x
    dsimp only [p]
    calc
      (𝔼 s : Fin m → Bool,
          if P (g (List.ofFn x) ++ List.ofFn s, r) = ip (List.ofFn x) (List.ofFn s)
            then (1 : ℚ) else 0)
          ≤ 𝔼 _s : Fin m → Bool, (1 : ℚ) :=
            Finset.expect_le_expect (fun s _ => by split_ifs <;> norm_num)
      _ = 1 := by rw [Fintype.expect_const]
  have hGood_prob : ε ≤ (Good.card : ℚ) / 2 ^ m := by
    have hbound : (𝔼 x : Fin m → Bool, p x) ≤
        𝔼 x : Fin m → Bool,
          ((1 / 2 + ε / 2) + (1 / 2 - ε / 2) * (if x ∈ Good then (1 : ℚ) else 0)) := by
      refine Finset.expect_le_expect (fun x _ => ?_)
      split_ifs with hx
      · linarith [hp_le_one x]
      · have hlt : p x < 1 / 2 + ε / 2 := by
          by_contra h
          push Not at h
          exact hx (mem_filter.mpr ⟨mem_univ _, h⟩)
        linarith
    rw [expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at hbound
    have hge_ind : (𝔼 x : Fin m → Bool, if x ∈ Good then (1 : ℚ) else 0) = (Good.card : ℚ) / 2 ^ m := by
      rw [← prob_eq_expect]
      have hset : univ.filter (fun x : Fin m → Bool => x ∈ Good) = Good := by
        ext x; simp
      rw [hset]
    rw [hge_ind] at hbound
    have hnonneg : (0 : ℚ) ≤ (Good.card : ℚ) / 2 ^ m := by positivity
    nlinarith
  obtain ⟨k, hk_eq⟩ : ∃ k, k = glK m := ⟨glK m, rfl⟩
  have hk_pos : 0 < k := by rw [hk_eq]; unfold glK; omega
  have hM_ge : 8 * m * (2 * m + 1) ^ 2 + 1 ≤ 2 ^ k - 1 := by
    have hlt : 8 * m * (2 * m + 1) ^ 2 + 1 < 2 ^ k := by
      rw [hk_eq]; exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (8 * m * (2 * m + 1) ^ 2 + 1)
    omega
  have hMeps : 1 / (((2 ^ k - 1 : ℕ) : ℚ) * ε ^ 2) ≤ 1 / (2 * (m : ℚ)) := by
    have hm_q : (0 : ℚ) < m := by exact_mod_cast hm_pos
    have hM_pos_q : (0 : ℚ) < (2 ^ k - 1 : ℕ) := by
      have : 0 < 2 ^ k - 1 := by omega
      exact_mod_cast this
    have hM_q : (8 * (m : ℚ) * (2 * (m : ℚ) + 1) ^ 2 : ℚ) ≤ (2 ^ k - 1 : ℕ) := by
      have : 8 * m * (2 * m + 1) ^ 2 ≤ 2 ^ k - 1 := by omega
      exact_mod_cast this
    have hmul : 2 * (m : ℚ) ≤ ((2 ^ k - 1 : ℕ) : ℚ) * ε ^ 2 := by
      have heq : 8 * (m : ℚ) * (2 * (m : ℚ) + 1) ^ 2 * ε ^ 2 = 2 * (m : ℚ) := by
        dsimp only [ε]
        field_simp
        ring
      nlinarith [sq_nonneg ε]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have htotal : ε / 2 ≤
      𝔼 v : Fin k → Fin m → Bool, 𝔼 x : Fin m → Bool,
        if glInv g P ((g (List.ofFn x), r),
          (List.ofFn fun j : Fin k => List.ofFn (v j)).flatten) = List.ofFn x
          then (1 : ℚ) else 0 := by
    rw [Finset.expect_comm]
    calc
      ε / 2 ≤ ((Good.card : ℚ) / 2 ^ m) * (1 / 2) := by linarith
      _ = 𝔼 x : Fin m → Bool, (if x ∈ Good then (1 / 2 : ℚ) else 0) := by
            have h1 : (𝔼 x : Fin m → Bool, if x ∈ Good then (1 / 2 : ℚ) else 0) =
                (1 / 2 : ℚ) * (𝔼 x : Fin m → Bool, if x ∈ Good then (1 : ℚ) else 0) := by
              rw [Finset.mul_expect]
              refine Finset.expect_congr rfl (fun x _ => ?_)
              split_ifs <;> ring
            rw [h1, ← prob_eq_expect]
            have hset : univ.filter (fun x : Fin m → Bool => x ∈ Good) = Good := by
              ext x; simp
            rw [hset]; ring
      _ ≤ 𝔼 x : Fin m → Bool, 𝔼 v : Fin k → Fin m → Bool,
            if glInv g P ((g (List.ofFn x), r),
              (List.ofFn fun j : Fin k => List.ofFn (v j)).flatten) = List.ofFn x
              then (1 : ℚ) else 0 := by
            refine Finset.expect_le_expect (fun x _ => ?_)
            split_ifs with hx
            · exact gl_good_inv_prob g P hg_inj hg_len m k hk_eq hk_pos hm_pos r x ε hε_pos
                hMeps (mem_filter.mp hx).2
            · exact Finset.expect_nonneg (fun v _ => by split_ifs <;> norm_num)
  have hstrict :
      (𝔼 v : Fin k → Fin m → Bool, 𝔼 x : Fin m → Bool,
        if glInv g P ((g (List.ofFn x), r),
          (List.ofFn fun j : Fin k => List.ofFn (v j)).flatten) = List.ofFn x
          then (1 : ℚ) else 0) < ε / 2 := by
    have hlt_v : ∀ v : Fin k → Fin m → Bool,
        (𝔼 x : Fin m → Bool,
          if glInv g P ((g (List.ofFn x), r),
            (List.ofFn fun j : Fin k => List.ofFn (v j)).flatten) = List.ofFn x
            then (1 : ℚ) else 0) < ε / 2 := by
      intro v
      rw [← prob_eq_expect]
      have hvlen : ((List.ofFn fun j : Fin k => List.ofFn (v j)).flatten).length = glK m * m := by
        rw [← hk_eq]
        exact flatten_ofFn_length v
      have hbd := hInv r ((List.ofFn fun j : Fin k => List.ofFn (v j)).flatten) hr hvlen
      have heps2 : 1 / (4 * (2 * (m : ℚ) + 1)) = ε / 2 := by
        dsimp only [ε]; field_simp; ring
      rwa [heps2] at hbd
    exact Finset.expect_lt (fun v _ => (hlt_v v).le)
      ⟨fun _ _ => false, mem_univ _, hlt_v _⟩
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1
