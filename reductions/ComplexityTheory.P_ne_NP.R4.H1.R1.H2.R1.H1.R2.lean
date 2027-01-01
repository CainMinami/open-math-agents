import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R1.H1.R2 of step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R1.H1
-- Credit: @Zauberio

/-!
# Full Iterative 1-Bit-Message-Compression Merkle-Damgård Reduction (`R4.H1.R1.H2.R1.H1.R2`)

Reduces existence of a keyed 3:1 collision-resistant hash function `h` (`(h z).length = z.length / 3`)
against polynomial-advice collision finders (`ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R1.H1`) all the
way down to a keyed **1-bit-message-compressing** CRHF `g` (`(g w).length = (w.length - 1) / 2`,
mapping a key `s` of length `m = n / 3` and a message `y` of length `m + 1` to an `m`-bit digest)
via the classical iterative Merkle-Damgård construction (Merkle 1989 / Damgård 1989):

Given `z = s ++ x` (`m = z.length / 3`, `s = z.take m`, `x = z.drop m`), initialize `u₀ = x.take m`
and iterate `u_{i+1} = g (s ++ u_i ++ [b_i])` across the remaining bits `b_i` of `x.drop m`.
Any collision `x₁ ≠ x₂` for `h` under key `s` yields a deterministic 1-bit collision
`y₁ ≠ y₂` (`y₁.length = y₂.length = m + 1`, `g (s ++ y₁) = g (s ++ y₂)`) extracted in a single
pass over `x₁.drop m` and `x₂.drop m`, with zero probability loss and zero advice overhead.

* `H1`: Hard core — existence of a keyed 1-bit-message-compressing CRHF `g` against polynomial-advice
  collision finders.
* `H2`: Polynomial-time (`TM2`) closure of the iterative Merkle-Damgård hash `md1Hash g`.
* `H3`: Polynomial-time (`TM2`) closure of the deterministic 1-bit collision extractor `md1Ext g coll`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1_H1_R2

open Turing

private def md1Step (g : List Bool → List Bool) (s : List Bool)
    (q : (List Bool × List Bool) × (List Bool × List Bool)) (b1 : Bool) :
    (List Bool × List Bool) × (List Bool × List Bool) :=
  let u := q.1.1
  let v := q.1.2
  let rem2 := q.2.1
  let best := q.2.2
  let b2 := rem2.headD false
  let y1 := u ++ [b1]
  let y2 := v ++ [b2]
  let u' := g (s ++ y1)
  let v' := g (s ++ y2)
  ((u', v'), (rem2.tail, if decide (y1 ≠ y2) && decide (u' = v') then y1 ++ y2 else best))

private def isValidColl (g : List Bool → List Bool) (s : List Bool) (m : ℕ) (best : List Bool) :
    Prop :=
  let y1 := best.take (m + 1)
  let y2 := (best.drop (m + 1)).take (m + 1)
  y1.length = m + 1 ∧ y2.length = m + 1 ∧ y1 ≠ y2 ∧ g (s ++ y1) = g (s ++ y2)

private lemma md1Fold_len (g : List Bool → List Bool)
    (hglen : ∀ w, (g w).length = (w.length - 1) / 2)
    (s : List Bool) (m : ℕ) (hs : s.length = m) :
    ∀ (rem u : List Bool), u.length = m →
      (rem.foldl (fun acc b => g (s ++ acc ++ [b])) u).length = m := by
  intro rem
  induction rem with
  | nil => intro u hu; exact hu
  | cons b rest ih =>
    intro u hu
    simp only [List.foldl_cons]
    apply ih
    rw [hglen]
    simp only [List.length_append, List.length_singleton, hs, hu]
    omega

private lemma md1Step_cons (g : List Bool → List Bool) (s u v : List Bool) (b1 b2 : Bool)
    (t2 best : List Bool) :
    md1Step g s ((u, v), (b2 :: t2, best)) b1 =
      ((g (s ++ (u ++ [b1])), g (s ++ (v ++ [b2]))),
       (t2, if decide (u ++ [b1] ≠ v ++ [b2]) && decide (g (s ++ (u ++ [b1])) = g (s ++ (v ++ [b2])))
            then (u ++ [b1]) ++ (v ++ [b2]) else best)) := rfl

private lemma md1Step_preserves_valid (g : List Bool → List Bool)
    (hglen : ∀ w, (g w).length = (w.length - 1) / 2)
    (s : List Bool) (m : ℕ) (hs : s.length = m) :
    ∀ (r1 r2 u v best : List Bool),
      r1.length = r2.length → u.length = m → v.length = m →
      isValidColl g s m best →
      isValidColl g s m (r1.foldl (md1Step g s) ((u, v), (r2, best))).2.2 := by
  intro r1
  induction r1 with
  | nil =>
    intro r2 u v best _ _ _ hval
    exact hval
  | cons b1 t1 ih =>
    intro r2 u v best hlen hu hv hval
    rcases r2 with _ | ⟨b2, t2⟩
    · simp at hlen
    · rw [List.foldl_cons, md1Step_cons]
      have htlen : t1.length = t2.length := by simpa using hlen
      have hu' : (g (s ++ (u ++ [b1]))).length = m := by
        rw [hglen]; simp only [List.length_append, List.length_singleton, hs, hu]; omega
      have hv' : (g (s ++ (v ++ [b2]))).length = m := by
        rw [hglen]; simp only [List.length_append, List.length_singleton, hs, hv]; omega
      apply ih t2 _ _ _ htlen hu' hv'
      split_ifs with hhit
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hhit
        obtain ⟨hne, heq⟩ := hhit
        have hy1 : (u ++ [b1]).length = m + 1 := by simp [hu]
        have hy2 : (v ++ [b2]).length = m + 1 := by simp [hv]
        unfold isValidColl
        dsimp only
        rw [List.take_left' hy1, List.drop_left' hy1, List.take_of_length_le hy2.le]
        exact ⟨hy1, hy2, hne, heq⟩
      · exact hval

private lemma md1Step_extract (g : List Bool → List Bool)
    (hglen : ∀ w, (g w).length = (w.length - 1) / 2)
    (s : List Bool) (m : ℕ) (hs : s.length = m) :
    ∀ (r1 r2 u v best : List Bool),
      r1.length = r2.length → u.length = m → v.length = m →
      (u ≠ v ∨ r1 ≠ r2) →
      r1.foldl (fun acc b => g (s ++ acc ++ [b])) u =
        r2.foldl (fun acc b => g (s ++ acc ++ [b])) v →
      isValidColl g s m (r1.foldl (md1Step g s) ((u, v), (r2, best))).2.2 := by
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
      rw [List.foldl_cons, md1Step_cons]
      have hu' : (g (s ++ (u ++ [b1]))).length = m := by
        rw [hglen]; simp only [List.length_append, List.length_singleton, hs, hu]; omega
      have hv' : (g (s ++ (v ++ [b2]))).length = m := by
        rw [hglen]; simp only [List.length_append, List.length_singleton, hs, hv]; omega
      have hfin' : t1.foldl (fun acc b => g (s ++ acc ++ [b])) (g (s ++ (u ++ [b1]))) =
          t2.foldl (fun acc b => g (s ++ acc ++ [b])) (g (s ++ (v ++ [b2]))) := by
        simpa only [List.append_assoc] using hfin
      split_ifs with hhit
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hhit
        apply md1Step_preserves_valid g hglen s m hs t1 t2 _ _ _ htlen hu' hv'
        have hy1 : (u ++ [b1]).length = m + 1 := by simp [hu]
        have hy2 : (v ++ [b2]).length = m + 1 := by simp [hv]
        unfold isValidColl
        dsimp only
        rw [List.take_left' hy1, List.drop_left' hy1, List.take_of_length_le hy2.le]
        exact ⟨hy1, hy2, hhit.1, hhit.2⟩
      · apply ih t2 _ _ _ htlen hu' hv' _ hfin'
        by_cases hne_uv : g (s ++ (u ++ [b1])) ≠ g (s ++ (v ++ [b2]))
        · exact Or.inl hne_uv
        · push Not at hne_uv
          have heq_y : u ++ [b1] = v ++ [b2] := by
            by_contra hne_y
            apply hhit
            simp [hne_y, hne_uv]
          have ⟨huv, hb12⟩ := List.append_inj heq_y (hu.trans hv.symm)
          have hb_eq : b1 = b2 := by simpa using hb12
          refine Or.inr (fun ht_eq => ?_)
          rcases hdiff with h1 | h2
          · exact h1 huv
          · exact h2 (by rw [hb_eq, ht_eq])

/-- Hard core: existence of a keyed 1-bit-message-compressing collision-resistant hash function `g`
(`(g w).length = (w.length - 1) / 2`, compressing key `n / 3` + message `n / 3 + 1` to `n / 3` bits)
secure against polynomial-time collision finders with polynomial advice. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ g : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id g) ∧
    (∀ w : List Bool, (g w).length = (w.length - 1) / 2) ∧
    ∀ (coll : ℕ × List Bool × List Bool → List Bool) (advice : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc id coll) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ r : Fin (advice.eval n) → Bool,
        (((Finset.univ.filter fun s : Fin (n / 3) → Bool =>
          let out := coll (n, List.ofFn s, List.ofFn r)
          let y1 := out.take (n / 3 + 1)
          let y2 := (out.drop (n / 3 + 1)).take (n / 3 + 1)
          y1.length = n / 3 + 1 ∧ y2.length = n / 3 + 1 ∧
          y1 ≠ y2 ∧ g (List.ofFn s ++ y1) = g (List.ofFn s ++ y2)).card : ℚ) /
          (2 : ℚ) ^ (n / 3)) < 1 / (n : ℚ) ^ k

/-- Polynomial-time closure of the iterative 1-bit Merkle-Damgård hash function built from `g`. -/
def H2 : Prop :=
  ∀ g : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id g) →
    (∀ w : List Bool, (g w).length = (w.length - 1) / 2) →
    Nonempty (TM2ComputableInPolyTime id id
      (fun z : List Bool =>
        let m := z.length / 3
        let s := z.take m
        let x := z.drop m
        (x.drop m).foldl (fun u b => g (s ++ u ++ [b])) (x.take m)))

/-- Polynomial-time closure of the deterministic 1-bit Merkle-Damgård collision extractor built
from `g` and a collision finder `coll`. -/
def H3 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (g : List Bool → List Bool) (coll : ℕ × List Bool × List Bool → List Bool),
    Nonempty (TM2ComputableInPolyTime id id g) →
    (∀ w : List Bool, (g w).length = (w.length - 1) / 2) →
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
          let y1 := u ++ [b1]
          let y2 := v ++ [b2]
          let u' := g (s ++ y1)
          let v' := g (s ++ y2)
          ((u', v'), (rem2.tail, if decide (y1 ≠ y2) && decide (u' = v') then y1 ++ y2 else best)))
          ((a1, a2), (r2, []))
        st.2.2))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1.H1 := by
  rintro ⟨g, hg, hglen, hcr⟩ hpoly_h hpoly_ext
  let h : List Bool → List Bool := fun z =>
    let m := z.length / 3
    let s := z.take m
    let x := z.drop m
    (x.drop m).foldl (fun u b => g (s ++ u ++ [b])) (x.take m)
  refine ⟨h, hpoly_h g hg hglen, ?_, ?_⟩
  · intro z
    dsimp only [h]
    have hs : (z.take (z.length / 3)).length = z.length / 3 := by
      simp only [List.length_take]; omega
    have hu : ((z.drop (z.length / 3)).take (z.length / 3)).length = z.length / 3 := by
      simp only [List.length_take, List.length_drop]; omega
    exact md1Fold_len g hglen _ (z.length / 3) hs _ _ hu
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
      (r1.foldl (md1Step g s) ((a1, a2), (r2, []))).2.2
    have hext : Nonempty (TM2ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
        id ext) := hpoly_ext g coll hg hglen hcoll
    obtain ⟨N, hN, hcr_lt⟩ := hcr ext advice hext k
    refine ⟨N, hN, fun n hn r => ?_⟩
    have hlt := hcr_lt n hn r
    have hsub :
        (Finset.univ.filter fun s : Fin (n / 3) → Bool =>
          let out := coll (n, List.ofFn s, List.ofFn r)
          let x1 := out.take (n - n / 3)
          let x2 := (out.drop (n - n / 3)).take (n - n / 3)
          x1.length = n - n / 3 ∧ x2.length = n - n / 3 ∧
          x1 ≠ x2 ∧ h (List.ofFn s ++ x1) = h (List.ofFn s ++ x2)) ⊆
        (Finset.univ.filter fun s : Fin (n / 3) → Bool =>
          let out := ext (n, List.ofFn s, List.ofFn r)
          let y1 := out.take (n / 3 + 1)
          let y2 := (out.drop (n / 3 + 1)).take (n / 3 + 1)
          y1.length = n / 3 + 1 ∧ y2.length = n / 3 + 1 ∧
          y1 ≠ y2 ∧ g (List.ofFn s ++ y1) = g (List.ofFn s ++ y2)) := by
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
      have hh1 : h (S ++ x1) = r1.foldl (fun acc b => g (S ++ acc ++ [b])) a1 := by
        dsimp only [h]
        rw [hlen1, List.take_left' hSlen, List.drop_left' hSlen]
      have hh2 : h (S ++ x2) = r2.foldl (fun acc b => g (S ++ acc ++ [b])) a2 := by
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
      exact md1Step_extract g hglen S m hSlen r1 r2 a1 a2 [] hrlen ha1 ha2 hdiff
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
          let y1 := out.take (n / 3 + 1)
          let y2 := (out.drop (n / 3 + 1)).take (n / 3 + 1)
          y1.length = n / 3 + 1 ∧ y2.length = n / 3 + 1 ∧
          y1 ≠ y2 ∧ g (List.ofFn s ++ y1) = g (List.ofFn s ++ y2)).card : ℚ) /
          (2 : ℚ) ^ (n / 3) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card hsub
    exact lt_of_le_of_lt hcard hlt

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1_H1_R2
