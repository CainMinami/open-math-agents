import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R1.H1.R3 of step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R1.H1
-- Credit: @Zauberio

/-!
# Damgård (CRYPTO 1987) Claw-Free Injective Pair to Keyed 3:1 CRHF Reduction (`R4.H1.R1.H2.R1.H1.R3`)

Reduces existence of a keyed 3:1 collision-resistant hash function `h` (`(h z).length = z.length / 3`)
against polynomial-advice collision finders (`ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R1.H1`) to
existence of a keyed **claw-free injective function pair** `(f₀, f₁)` (Damgård, CRYPTO 1987;
Goldreich, Foundations of Cryptography, Vol. 1, §2.4.3):

Given `f₀, f₁ : List Bool → List Bool` with `(f_b w).length = w.length / 2` such that for every
key `s`, both `u ↦ f₀ (s ++ u)` and `u ↦ f₁ (s ++ u)` are injective on `s.length`-bit strings,
define the Damgård hash on `z = s ++ x` (`m = z.length / 3`, `s = z.take m`, `x = z.drop m`) by:
  `u₀ := x.take m`, `u_{i+1} := if b_i then f₁ (s ++ u_i) else f₀ (s ++ u_i)` over `b_i ∈ x.drop m`.

Whenever two distinct messages `x₁ ≠ x₂` of equal length `n - m` collide under key `s`, stepping
through `x₁.drop m` and `x₂.drop m` deterministically finds an index where `u' = v'` with opposite
message bits `b₁ ≠ b₂` (since `b₁ = b₂` forces `u = v` by injectivity of `f_{b₁}(s ++ ·)`), yielding
a genuine claw `f₀ (s ++ u) = f₁ (s ++ v)` with zero probability loss and zero advice overhead.

* `H1`: Hard core — existence of a keyed claw-free injective function pair `(f₀, f₁)` against
  polynomial-advice claw finders.
* `H2`: Polynomial-time (`TM2`) closure of the Damgård hash `cfHash f₀ f₁`.
* `H3`: Polynomial-time (`TM2`) closure of the deterministic claw extractor `cfExt f₀ f₁ coll`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1_H1_R3

open Turing

private def cfStep (f₀ f₁ : List Bool → List Bool) (s : List Bool)
    (q : (List Bool × List Bool) × (List Bool × List Bool)) (b1 : Bool) :
    (List Bool × List Bool) × (List Bool × List Bool) :=
  let u := q.1.1
  let v := q.1.2
  let rem2 := q.2.1
  let best := q.2.2
  let b2 := rem2.headD false
  let u' := if b1 then f₁ (s ++ u) else f₀ (s ++ u)
  let v' := if b2 then f₁ (s ++ v) else f₀ (s ++ v)
  let best' :=
    if decide (u' = v') then
      if decide (b1 = false ∧ b2 = true) then u ++ v
      else if decide (b1 = true ∧ b2 = false) then v ++ u
      else best
    else best
  ((u', v'), (rem2.tail, best'))

private def isValidClaw (f₀ f₁ : List Bool → List Bool) (s : List Bool) (m : ℕ) (best : List Bool) :
    Prop :=
  let u := best.take m
  let v := (best.drop m).take m
  u.length = m ∧ v.length = m ∧ f₀ (s ++ u) = f₁ (s ++ v)

private lemma cfFold_len (f₀ f₁ : List Bool → List Bool)
    (h0len : ∀ w, (f₀ w).length = w.length / 2)
    (h1len : ∀ w, (f₁ w).length = w.length / 2)
    (s : List Bool) (m : ℕ) (hs : s.length = m) :
    ∀ (rem u : List Bool), u.length = m →
      (rem.foldl (fun acc b => if b then f₁ (s ++ acc) else f₀ (s ++ acc)) u).length = m := by
  intro rem
  induction rem with
  | nil => intro u hu; exact hu
  | cons b rest ih =>
    intro u hu
    simp only [List.foldl_cons]
    apply ih
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, h0len, List.length_append, hs, hu]; omega
    · simp only [↓reduceIte, h1len, List.length_append, hs, hu]; omega

private lemma cfStep_cons (f₀ f₁ : List Bool → List Bool) (s u v : List Bool) (b1 b2 : Bool)
    (t2 best : List Bool) :
    cfStep f₀ f₁ s ((u, v), (b2 :: t2, best)) b1 =
      let u' := if b1 then f₁ (s ++ u) else f₀ (s ++ u)
      let v' := if b2 then f₁ (s ++ v) else f₀ (s ++ v)
      ((u', v'), (t2,
        if decide (u' = v') then
          if decide (b1 = false ∧ b2 = true) then u ++ v
          else if decide (b1 = true ∧ b2 = false) then v ++ u
          else best
        else best)) := rfl

private lemma cfStep_preserves_valid (f₀ f₁ : List Bool → List Bool)
    (h0len : ∀ w, (f₀ w).length = w.length / 2)
    (h1len : ∀ w, (f₁ w).length = w.length / 2)
    (s : List Bool) (m : ℕ) (hs : s.length = m) :
    ∀ (r1 r2 u v best : List Bool),
      r1.length = r2.length → u.length = m → v.length = m →
      isValidClaw f₀ f₁ s m best →
      isValidClaw f₀ f₁ s m (r1.foldl (cfStep f₀ f₁ s) ((u, v), (r2, best))).2.2 := by
  intro r1
  induction r1 with
  | nil => intro r2 u v best _ _ _ hval; exact hval
  | cons b1 t1 ih =>
    intro r2 u v best hlen hu hv hval
    rcases r2 with _ | ⟨b2, t2⟩
    · simp at hlen
    · rw [List.foldl_cons, cfStep_cons]
      dsimp only
      have htlen : t1.length = t2.length := by simpa using hlen
      have hu' : (if b1 then f₁ (s ++ u) else f₀ (s ++ u)).length = m := by
        cases b1 <;> simp [h0len, h1len, hs, hu] <;> omega
      have hv' : (if b2 then f₁ (s ++ v) else f₀ (s ++ v)).length = m := by
        cases b2 <;> simp [h0len, h1len, hs, hv] <;> omega
      apply ih t2 _ _ _ htlen hu' hv'
      by_cases heq : (if b1 then f₁ (s ++ u) else f₀ (s ++ u)) =
          (if b2 then f₁ (s ++ v) else f₀ (s ++ v))
      · rw [if_pos (decide_eq_true heq)]
        cases b1 <;> cases b2
        · simp [hval]
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq
          simp only [and_self, decide_true, ↓reduceIte]
          unfold isValidClaw; dsimp only
          rw [List.take_left' hu, List.drop_left' hu, List.take_of_length_le hv.le]
          exact ⟨hu, hv, heq⟩
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq
          simp only [Bool.true_eq_false, Bool.false_eq_true, false_and, decide_false, and_self, decide_true, ↓reduceIte]
          unfold isValidClaw; dsimp only
          rw [List.take_left' hv, List.drop_left' hv, List.take_of_length_le hu.le]
          exact ⟨hv, hu, heq.symm⟩
        · simp [hval]
      · rw [if_neg (by simpa using heq)]
        exact hval

private lemma cfStep_extract (f₀ f₁ : List Bool → List Bool)
    (h0len : ∀ w, (f₀ w).length = w.length / 2)
    (h1len : ∀ w, (f₁ w).length = w.length / 2)
    (h0inj : ∀ s u v : List Bool, u.length = s.length → v.length = s.length →
      f₀ (s ++ u) = f₀ (s ++ v) → u = v)
    (h1inj : ∀ s u v : List Bool, u.length = s.length → v.length = s.length →
      f₁ (s ++ u) = f₁ (s ++ v) → u = v)
    (s : List Bool) (m : ℕ) (hs : s.length = m) :
    ∀ (r1 r2 u v best : List Bool),
      r1.length = r2.length → u.length = m → v.length = m →
      (u ≠ v ∨ r1 ≠ r2) →
      r1.foldl (fun acc b => if b then f₁ (s ++ acc) else f₀ (s ++ acc)) u =
        r2.foldl (fun acc b => if b then f₁ (s ++ acc) else f₀ (s ++ acc)) v →
      isValidClaw f₀ f₁ s m (r1.foldl (cfStep f₀ f₁ s) ((u, v), (r2, best))).2.2 := by
  intro r1
  induction r1 with
  | nil =>
    intro r2 u v best hlen _ _ hdiff hfin
    rcases r2 with _ | ⟨_, _⟩
    · simp only [List.foldl_nil] at hfin
      rcases hdiff with hne | hne
      · exact absurd hfin hne
      · exact absurd rfl hne
    · simp at hlen
  | cons b1 t1 ih =>
    intro r2 u v best hlen hu hv hdiff hfin
    rcases r2 with _ | ⟨b2, t2⟩
    · simp at hlen
    · have htlen : t1.length = t2.length := by simpa using hlen
      simp only [List.foldl_cons] at hfin
      rw [List.foldl_cons, cfStep_cons]
      dsimp only
      have hu' : (if b1 then f₁ (s ++ u) else f₀ (s ++ u)).length = m := by
        cases b1 <;> simp [h0len, h1len, hs, hu] <;> omega
      have hv' : (if b2 then f₁ (s ++ v) else f₀ (s ++ v)).length = m := by
        cases b2 <;> simp [h0len, h1len, hs, hv] <;> omega
      by_cases heq : (if b1 then f₁ (s ++ u) else f₀ (s ++ u)) =
          (if b2 then f₁ (s ++ v) else f₀ (s ++ v))
      · cases b1 <;> cases b2
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq hu' hv' hfin
          have huv : u = v := h0inj s u v (by omega) (by omega) heq
          simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> (
            apply ih t2 _ _ _ htlen hu' hv' _ hfin
            refine Or.inr (fun ht => ?_)
            rcases hdiff with h1 | h2
            · exact h1 huv
            · exact h2 (by rw [ht]))
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq hu' hv'
          simp only [Bool.false_eq_true, ↓reduceIte, decide_true, and_self]
          rw [if_pos (decide_eq_true heq)]
          apply cfStep_preserves_valid f₀ f₁ h0len h1len s m hs t1 t2 _ _ _ htlen hu' hv'
          unfold isValidClaw; dsimp only
          rw [List.take_left' hu, List.drop_left' hu, List.take_of_length_le hv.le]
          exact ⟨hu, hv, heq⟩
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq hu' hv'
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false, and_self, false_and,
            decide_false, decide_true]
          rw [if_pos (decide_eq_true heq)]
          apply cfStep_preserves_valid f₀ f₁ h0len h1len s m hs t1 t2 _ _ _ htlen hu' hv'
          unfold isValidClaw; dsimp only
          rw [List.take_left' hv, List.drop_left' hv, List.take_of_length_le hu.le]
          exact ⟨hv, hu, heq.symm⟩
        · simp only [↓reduceIte] at heq hu' hv' hfin
          have huv : u = v := h1inj s u v (by omega) (by omega) heq
          simp only [↓reduceIte]
          split_ifs <;> (
            apply ih t2 _ _ _ htlen hu' hv' _ hfin
            refine Or.inr (fun ht => ?_)
            rcases hdiff with h1 | h2
            · exact h1 huv
            · exact h2 (by rw [ht]))
      · exact ih t2 _ _ _ htlen hu' hv' (Or.inl heq) hfin

/-- Hard core: existence of a keyed claw-free injective function pair `(f₀, f₁)` mapping
`(key s of length m, input u of length m)` to `m`-bit outputs, secure against polynomial-time
claw finders with polynomial advice. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ f₀ f₁ : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id f₀) ∧
    Nonempty (TM2ComputableInPolyTime id id f₁) ∧
    (∀ w : List Bool, (f₀ w).length = w.length / 2) ∧
    (∀ w : List Bool, (f₁ w).length = w.length / 2) ∧
    (∀ s u v : List Bool, u.length = s.length → v.length = s.length →
      f₀ (s ++ u) = f₀ (s ++ v) → u = v) ∧
    (∀ s u v : List Bool, u.length = s.length → v.length = s.length →
      f₁ (s ++ u) = f₁ (s ++ v) → u = v) ∧
    ∀ (claw : ℕ × List Bool × List Bool → List Bool) (advice : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc id claw) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ r : Fin (advice.eval n) → Bool,
        (((Finset.univ.filter fun s : Fin (n / 3) → Bool =>
          let out := claw (n, List.ofFn s, List.ofFn r)
          let u := out.take (n / 3)
          let v := (out.drop (n / 3)).take (n / 3)
          u.length = n / 3 ∧ v.length = n / 3 ∧
          f₀ (List.ofFn s ++ u) = f₁ (List.ofFn s ++ v)).card : ℚ) /
          (2 : ℚ) ^ (n / 3)) < 1 / (n : ℚ) ^ k

/-- Polynomial-time closure of the Damgård claw-free hash function built from `(f₀, f₁)`. -/
def H2 : Prop :=
  ∀ f₀ f₁ : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id f₀) →
    Nonempty (TM2ComputableInPolyTime id id f₁) →
    (∀ w : List Bool, (f₀ w).length = w.length / 2) →
    (∀ w : List Bool, (f₁ w).length = w.length / 2) →
    Nonempty (TM2ComputableInPolyTime id id
      (fun z : List Bool =>
        let m := z.length / 3
        let s := z.take m
        let x := z.drop m
        (x.drop m).foldl (fun u b => if b then f₁ (s ++ u) else f₀ (s ++ u)) (x.take m)))

/-- Polynomial-time closure of the deterministic Damgård claw extractor built from `(f₀, f₁)`
and a collision finder `coll`. -/
def H3 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (f₀ f₁ : List Bool → List Bool) (coll : ℕ × List Bool × List Bool → List Bool),
    Nonempty (TM2ComputableInPolyTime id id f₀) →
    Nonempty (TM2ComputableInPolyTime id id f₁) →
    (∀ w : List Bool, (f₀ w).length = w.length / 2) →
    (∀ w : List Bool, (f₁ w).length = w.length / 2) →
    Nonempty (TM2ComputableInPolyTime enc id coll) →
    Nonempty (TM2ComputableInPolyTime enc id
      (fun p : ℕ × List Bool × List Bool =>
        let n := p.1
        let s := p.2.1
        let m := n / 3
        let L := n - m
        let out := coll (n, s, p.2.2)
        let x1 := out.take L
        let x2 := (out.drop L).take L
        let a1 := x1.take m
        let r1 := x1.drop m
        let a2 := x2.take m
        let r2 := x2.drop m
        let st := r1.foldl (fun (q : (List Bool × List Bool) × (List Bool × List Bool)) (b1 : Bool) =>
          let u := q.1.1
          let v := q.1.2
          let rem2 := q.2.1
          let best := q.2.2
          let b2 := rem2.headD false
          let u' := if b1 then f₁ (s ++ u) else f₀ (s ++ u)
          let v' := if b2 then f₁ (s ++ v) else f₀ (s ++ v)
          let best' :=
            if decide (u' = v') then
              if decide (b1 = false ∧ b2 = true) then u ++ v
              else if decide (b1 = true ∧ b2 = false) then v ++ u
              else best
            else best
          ((u', v'), (rem2.tail, best')))
          ((a1, a2), (r2, []))
        st.2.2))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1.H1 := by
  rintro ⟨f₀, f₁, hf0, hf1, h0len, h1len, h0inj, h1inj, hcf⟩ hpoly_h hpoly_ext
  let h : List Bool → List Bool := fun z =>
    let m := z.length / 3
    let s := z.take m
    let x := z.drop m
    (x.drop m).foldl (fun u b => if b then f₁ (s ++ u) else f₀ (s ++ u)) (x.take m)
  refine ⟨h, hpoly_h f₀ f₁ hf0 hf1 h0len h1len, ?_, ?_⟩
  · intro z
    dsimp only [h]
    have hs : (z.take (z.length / 3)).length = z.length / 3 := by
      simp only [List.length_take]; omega
    have hu : ((z.drop (z.length / 3)).take (z.length / 3)).length = z.length / 3 := by
      simp only [List.length_take, List.length_drop]; omega
    exact cfFold_len f₀ f₁ h0len h1len _ (z.length / 3) hs _ _ hu
  · intro coll advice hcoll k
    let ext : ℕ × List Bool × List Bool → List Bool := fun p =>
      let n := p.1
      let s := p.2.1
      let m := n / 3
      let L := n - m
      let out := coll (n, s, p.2.2)
      let x1 := out.take L
      let x2 := (out.drop L).take L
      let a1 := x1.take m
      let r1 := x1.drop m
      let a2 := x2.take m
      let r2 := x2.drop m
      (r1.foldl (cfStep f₀ f₁ s) ((a1, a2), (r2, []))).2.2
    have hext : Nonempty (TM2ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
        id ext) := hpoly_ext f₀ f₁ coll hf0 hf1 h0len h1len hcoll
    obtain ⟨N, hN, hcf_lt⟩ := hcf ext advice hext k
    refine ⟨N, hN, fun n hn r => ?_⟩
    have hlt := hcf_lt n hn r
    have hsub :
        (Finset.univ.filter fun s : Fin (n / 3) → Bool =>
          let out := coll (n, List.ofFn s, List.ofFn r)
          let x1 := out.take (n - n / 3)
          let x2 := (out.drop (n - n / 3)).take (n - n / 3)
          x1.length = n - n / 3 ∧ x2.length = n - n / 3 ∧
          x1 ≠ x2 ∧ h (List.ofFn s ++ x1) = h (List.ofFn s ++ x2)) ⊆
        (Finset.univ.filter fun s : Fin (n / 3) → Bool =>
          let out := ext (n, List.ofFn s, List.ofFn r)
          let u := out.take (n / 3)
          let v := (out.drop (n / 3)).take (n / 3)
          u.length = n / 3 ∧ v.length = n / 3 ∧
          f₀ (List.ofFn s ++ u) = f₁ (List.ofFn s ++ v)) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      obtain ⟨hx1len, hx2len, hxne, hheq⟩ := hs
      let S : List Bool := List.ofFn s
      let m := n / 3
      let L := n - m
      let out := coll (n, S, List.ofFn r)
      let x1 := out.take L
      let x2 := (out.drop L).take L
      let a1 := x1.take m
      let r1 := x1.drop m
      let a2 := x2.take m
      let r2 := x2.drop m
      have hSlen : S.length = m := List.length_ofFn
      have hx1len' : x1.length = L := hx1len
      have hx2len' : x2.length = L := hx2len
      have hlen1 : (S ++ x1).length = n := by
        simp only [List.length_append, hSlen, hx1len', m, L]; omega
      have hlen2 : (S ++ x2).length = n := by
        simp only [List.length_append, hSlen, hx2len', m, L]; omega
      have hh1 : h (S ++ x1) = r1.foldl (fun acc b => if b then f₁ (S ++ acc) else f₀ (S ++ acc)) a1 := by
        dsimp only [h]
        rw [hlen1, List.take_left' hSlen, List.drop_left' hSlen]
      have hh2 : h (S ++ x2) = r2.foldl (fun acc b => if b then f₁ (S ++ acc) else f₀ (S ++ acc)) a2 := by
        dsimp only [h]
        rw [hlen2, List.take_left' hSlen, List.drop_left' hSlen]
      have ha1 : a1.length = m := by simp only [a1, List.length_take, hx1len', L, m]; omega
      have ha2 : a2.length = m := by simp only [a2, List.length_take, hx2len', L, m]; omega
      have hrlen : r1.length = r2.length := by
        simp only [r1, r2, List.length_drop, hx1len', hx2len']
      have hdiff : a1 ≠ a2 ∨ r1 ≠ r2 := by
        by_contra hboth
        push Not at hboth
        apply hxne
        calc x1 = a1 ++ r1 := (List.take_append_drop m x1).symm
          _ = a2 ++ r2 := by rw [hboth.1, hboth.2]
          _ = x2 := List.take_append_drop m x2
      exact cfStep_extract f₀ f₁ h0len h1len h0inj h1inj S m hSlen r1 r2 a1 a2 [] hrlen ha1 ha2 hdiff
        (by rw [← hh1, ← hh2]; exact hheq)
    have hcard :
        ((Finset.univ.filter fun s : Fin (n / 3) → Bool =>
          let out := coll (n, List.ofFn s, List.ofFn r)
          let x1 := out.take (n - n / 3)
          let x2 := (out.drop (n - n / 3)).take (n - n / 3)
          x1.length = n - n / 3 ∧ x2.length = n - n / 3 ∧
          x1 ≠ x2 ∧ h (List.ofFn s ++ x1) = h (List.ofFn s ++ x2)).card : ℚ) /
          (2 : ℚ) ^ (n / 3) ≤
        ((Finset.univ.filter fun s : Fin (n / 3) → Bool =>
          let out := ext (n, List.ofFn s, List.ofFn r)
          let u := out.take (n / 3)
          let v := (out.drop (n / 3)).take (n / 3)
          u.length = n / 3 ∧ v.length = n / 3 ∧
          f₀ (List.ofFn s ++ u) = f₁ (List.ofFn s ++ v)).card : ℚ) /
          (2 : ℚ) ^ (n / 3) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card hsub
    exact lt_of_le_of_lt hcard hlt

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1_H1_R3
