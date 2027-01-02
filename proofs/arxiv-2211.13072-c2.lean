import OMAStatements.S_arxiv_2211_13072_c2
import Mathlib

/-!
Proof of arxiv-2211.13072-c2.
Source of the statements: R. Singh and H. Wankhede, https://arxiv.org/abs/2211.13072 (Proposition 2.3), and
W. Yan and F. Zhang, On the permanental polynomials of some graphs, J. Math. Chem. 35 (2004), 175-188.
The proof below is self-contained.
Necessity: if all roots are purely imaginary then the values of the polynomial at 1 and at -1 have the same modulus;
the second one is the number of edge-respecting permutations, so all of them move an even number of vertices, and an
odd cycle would give one that moves an odd number.
Orientation: edges are added one at a time. Orientations are functions S to ZMod 2 with S y x = S x y + 1, and W is the
sum of S along a path. The invariant is: for every edge x y, every path from x to y has W equal to S x y. When the edge
x y is added, two paths from x to y are compared by exchanging one detour at a time; the two sides of a detour and
the rest of the path closed by x y form a theta graph, which is not an even subdivision of K_{2,3}, hence the
exchange does not change W.
-/

namespace YZ


variable {V : Type*}

def W (S : V → V → ZMod 2) : List V → ZMod 2
  | [] => 0
  | [_] => 0
  | x :: y :: l => S x y + W S (y :: l)


theorem W_append (S : V → V → ZMod 2) (A : List V) (a b : V) (B : List V) :
    W S (A ++ a :: b :: B) = W S (A ++ [a]) + S a b + W S (b :: B) := by
  induction A with
  | nil => simp [W]
  | cons x A ih =>
    cases A with
    | nil => simp [W]; ring
    | cons y A => simp only [List.cons_append, W] at ih ⊢; rw [ih]; ring

theorem W_split (S : V → V → ZMod 2) (A : List V) (a : V) (B : List V) :
    W S (A ++ a :: B) = W S (A ++ [a]) + W S (a :: B) := by
  cases B with
  | nil => simp [W]
  | cons b B => rw [W_append]; simp only [W]; ring

theorem two0 : (2 : ZMod 2) = 0 := by decide

theorem W_rev (S : V → V → ZMod 2) (R : V → V → Prop) (hS : ∀ x y, R x y → S y x = S x y + 1)
    (l : List V) (hl : l.IsChain R) (hne : l ≠ []) :
    W S l.reverse = W S l + l.length + 1 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x l ih =>
    cases l with
    | nil => simp [W]; decide
    | cons y l =>
      have h1 := ih (List.IsChain.of_cons hl) (by simp)
      rw [List.isChain_cons_cons] at hl
      have h2 : (x :: y :: l).reverse = l.reverse ++ y :: x :: [] := by simp
      have h3 : (y :: l).reverse = l.reverse ++ [y] := by simp
      rw [h2, W_append, ← h3, h1, hS x y hl.1]
      simp only [W, List.length_cons]
      push_cast
      ring

theorem W_congr (S S' : V → V → ZMod 2) (R : V → V → Prop) (hS : ∀ x y, R x y → S' x y = S x y)
    (l : List V) (hl : l.IsChain R) : W S' l = W S l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      have h1 := ih (List.IsChain.of_cons hl)
      rw [List.isChain_cons_cons] at hl
      simp only [W, h1, hS x y hl.1]

theorem par (c : V → ZMod 2) (R : V → V → Prop) (hc : ∀ x y, R x y → c y = c x + 1)
    (M : List V) (x y : V) (h : (x :: M ++ [y]).IsChain R) : c y = c x + M.length + 1 := by
  induction M generalizing x with
  | nil => simp at h; simp [hc x y h]
  | cons z M ih =>
    simp only [List.cons_append, List.isChain_cons_cons] at h
    rw [ih z h.2, hc x z h.1]
    push_cast [List.length_cons]; ring

def Good (H : SimpleGraph V) (S : V → V → ZMod 2) : Prop :=
  ∀ u v M, H.Adj u v → (u :: M ++ [v]).IsChain H.Adj → (u :: M ++ [v]).Nodup →
    W S (u :: M ++ [v]) = S u v

def Anti (H : SimpleGraph V) (S : V → V → ZMod 2) : Prop := ∀ x y, H.Adj x y → S y x = S x y + 1

def Theta (H : SimpleGraph V) : Prop :=
  ∃ a b M N R, (a :: M ++ [b]).IsChain H.Adj ∧ (a :: N ++ [b]).IsChain H.Adj ∧
    (a :: R ++ [b]).IsChain H.Adj ∧ (a :: M ++ [b]).Nodup ∧ (a :: N ++ [b]).Nodup ∧
    (a :: R ++ [b]).Nodup ∧ M.Disjoint N ∧ N.Disjoint R ∧ M.Disjoint R ∧
    Odd M.length ∧ Odd N.length ∧ Odd R.length

theorem chain_rev {H : SimpleGraph V} {l : List V} (h : l.IsChain H.Adj) :
    l.reverse.IsChain H.Adj := by
  rw [List.isChain_reverse]; exact h.imp fun _ _ h => h.symm

theorem cast_even {n : ℕ} : (n : ZMod 2) = 0 ↔ Even n := by
  rw [even_iff_two_dvd]; exact ZMod.natCast_eq_zero_iff n 2

theorem cast_odd {n : ℕ} : (n : ZMod 2) = 1 ↔ Odd n := by
  rw [← Nat.not_even_iff_odd, ← cast_even]
  generalize (n : ZMod 2) = z
  revert z; decide

/-- two internally disjoint paths with even interiors have the same weight -/
theorem swap {H' : SimpleGraph V} {S : V → V → ZMod 2} (hA : Anti H' S) (hG : Good H' S)
    {a b : V} {M N : List V} (h1 : (a :: M ++ [b]).IsChain H'.Adj) (h2 : (a :: N ++ [b]).IsChain H'.Adj)
    (n1 : (a :: M ++ [b]).Nodup) (n2 : (a :: N ++ [b]).Nodup) (hd : M.Disjoint N)
    (hN : Even N.length) : W S (a :: M ++ [b]) = W S (a :: N ++ [b]) := by
  cases N with
  | nil =>
    have hab : H'.Adj a b := by simpa using h2
    rw [hG a b M hab h1 n1]; simp [W]
  | cons m N =>
    have ham : H'.Adj a m := by
      simp only [List.cons_append, List.isChain_cons_cons] at h2; exact h2.1
    have h2' : (m :: N ++ [b]).IsChain H'.Adj := by
      simp only [List.cons_append, List.isChain_cons_cons] at h2 ⊢; exact h2.2
    have hr := chain_rev h2'
    have e1 : (m :: N ++ [b]).reverse = b :: (N.reverse ++ [m]) := by simp
    rw [e1] at hr
    have key := hG a m (M ++ b :: N.reverse) ham
      (by
        have : a :: (M ++ b :: N.reverse) ++ [m] = (a :: M) ++ b :: (N.reverse ++ [m]) := by simp
        rw [this, List.isChain_split]
        exact ⟨by simpa using h1, hr⟩)
      (by
        simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append,
          List.mem_cons, List.mem_reverse, List.nodup_reverse, List.append_assoc] at *
        grind [List.Disjoint])
    have e2 : a :: (M ++ b :: N.reverse) ++ [m] = (a :: M) ++ b :: (N.reverse ++ [m]) := by simp
    rw [e2, W_split, ← e1, W_rev S H'.Adj hA _ h2' (by simp)] at key
    have e3 : W S (a :: (m :: N) ++ [b]) = S a m + W S (m :: N ++ [b]) := by simp [W]
    rw [e3, key.symm]
    have hl : ((m :: N ++ [b]).length : ZMod 2) = 1 := by
      rw [cast_odd]; simp only [List.length_append, List.length_cons, List.length_nil] at hN ⊢
      exact hN.add_one
    rw [hl]
    generalize W S (m :: N ++ [b]) = p
    generalize W S (a :: M ++ [b]) = q
    revert p q; decide

/-- all `x`-`y` paths of `H'` have the same weight -/
theorem indep {H H' : SimpleGraph V} {S : V → V → ZMod 2} (hle : H' ≤ H) (hA : Anti H' S)
    (hG : Good H' S) (c : V → ZMod 2) (hc : ∀ x y, H.Adj x y → c y = c x + 1) (hT : ¬ Theta H)
    {x y : V} (hxy : H.Adj x y) :
    ∀ (n : ℕ) (P : List V) (a : V) (t t' : List V), t'.length ≤ n →
      (P ++ [a]).head? = some x → (a :: t).getLast? = some y → (a :: t').getLast? = some y →
      (P ++ a :: t).IsChain H'.Adj → (P ++ a :: t').IsChain H'.Adj →
      (P ++ a :: t).Nodup → (P ++ a :: t').Nodup → W S (a :: t) = W S (a :: t') := by
  classical
  intro n
  induction n with
  | zero =>
    intro P a t t' hn hx hy hy' c1 c2 n1 n2
    have : t' = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    have hay : a = y := by simpa using hy'
    subst hay
    cases t with
    | nil => rfl
    | cons z t =>
      exfalso
      rw [List.getLast?_cons_cons] at hy
      have := List.mem_of_getLast? hy
      rw [List.nodup_append] at n1
      exact (List.nodup_cons.mp n1.2.1).1 this
  | succ n ih =>
    intro P a t t' hn hx hy hy' c1 c2 n1 n2
    have hna : a ∉ t := (List.nodup_cons.mp (List.nodup_append.mp n1).2.1).1
    have hna' : a ∉ t' := (List.nodup_cons.mp (List.nodup_append.mp n2).2.1).1
    by_cases hay : a = y
    · have h1 : t = [] := by
        cases t with
        | nil => rfl
        | cons z t =>
          rw [List.getLast?_cons_cons] at hy
          exact absurd (hay ▸ List.mem_of_getLast? hy) hna
      have h2 : t' = [] := by
        cases t' with
        | nil => rfl
        | cons z t =>
          rw [List.getLast?_cons_cons] at hy'
          exact absurd (hay ▸ List.mem_of_getLast? hy') hna'
      rw [h1, h2]
    have hyt : y ∈ t := by
      have := List.mem_of_getLast? hy
      rcases List.mem_cons.mp this with h | h
      · exact absurd h.symm hay
      · exact h
    have hyt' : y ∈ t' := by
      have := List.mem_of_getLast? hy'
      rcases List.mem_cons.mp this with h | h
      · exact absurd h.symm hay
      · exact h
    -- first vertex of t' on t
    obtain ⟨M', b, B', rfl, hbt, hM'⟩ : ∃ M' b B', t' = M' ++ b :: B' ∧ b ∈ t ∧ ∀ w ∈ M', w ∉ t := by
      clear hn hy' c2 n2 hna'
      induction t' with
      | nil => simp at hyt'
      | cons z s ihs =>
        by_cases hz : z ∈ t
        · exact ⟨[], z, s, rfl, hz, by simp⟩
        · have : y ∈ s := by
            rcases List.mem_cons.mp hyt' with h | h
            · exact absurd (h ▸ hyt) hz
            · exact h
          obtain ⟨M', b, B', e, h1, h2⟩ := ihs this
          exact ⟨z :: M', b, B', by rw [e]; rfl, h1, by
            intro w hw
            rcases List.mem_cons.mp hw with h | h
            · exact h ▸ hz
            · exact h2 w h⟩
    obtain ⟨M, B, rfl⟩ := List.append_of_mem hbt
    have yB : (b :: B).getLast? = some y := by
      have : a :: (M ++ b :: B) = (a :: M) ++ b :: B := by simp
      rw [this, List.getLast?_append] at hy
      simpa [List.getLast?_cons] using hy
    have yB' : (b :: B').getLast? = some y := by
      have : a :: (M' ++ b :: B') = (a :: M') ++ b :: B' := by simp
      rw [this, List.getLast?_append] at hy'
      simpa [List.getLast?_cons] using hy'
    have e1 : P ++ a :: (M ++ b :: B) = P ++ (a :: M ++ b :: B) := by simp
    have e2 : P ++ a :: (M' ++ b :: B') = P ++ (a :: M' ++ b :: B') := by simp
    obtain ⟨cP, cQ⟩ := List.isChain_split.mp c1
    obtain ⟨-, cQ'⟩ := List.isChain_split.mp c2
    rw [← List.cons_append] at cQ cQ'
    obtain ⟨cM, cB⟩ := List.isChain_split.mp cQ
    obtain ⟨cM', cB'⟩ := List.isChain_split.mp cQ'
    have nM : (a :: M ++ [b]).Nodup := by
      clear * - n1 n2 hM'
      simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
        List.mem_reverse, List.nodup_reverse, List.not_mem_nil, List.nodup_nil, or_false] at *
      grind
    have nM' : (a :: M' ++ [b]).Nodup := by
      clear * - n1 n2 hM'
      simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
        List.mem_reverse, List.nodup_reverse, List.not_mem_nil, List.nodup_nil, or_false] at *
      grind
    have hdis : M.Disjoint M' := by
      intro w hw hw'
      exact hM' w hw' (by simp [hw])
    have ihB : W S (b :: B) = W S (b :: B') := by
      refine ih (P ++ a :: M') b B B' (by simp at hn; omega) ?_ yB yB' ?_ ?_ ?_ ?_
      · cases P with
        | nil => simpa using hx
        | cons p P => simpa using hx
      · rw [List.isChain_split]
        refine ⟨?_, cB⟩
        rw [List.append_assoc, List.cons_append, List.isChain_split]
        exact ⟨cP, cM'⟩
      · simpa using c2
      · clear * - n1 n2 hM'
        simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
          List.mem_reverse, List.nodup_reverse, List.not_mem_nil, List.nodup_nil, or_false] at *
        grind
      · simpa using n2
    have hev : Even M'.length := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      apply hT
      have cR : (a :: (P.reverse ++ B.reverse) ++ [b]).IsChain H.Adj := by
        have e : a :: (P.reverse ++ B.reverse) ++ [b] = (P ++ [a]).reverse ++ (b :: B).reverse := by simp
        rw [e, List.isChain_append]
        refine ⟨chain_rev (cP.imp fun _ _ h => hle h), chain_rev (cB.imp fun _ _ h => hle h), ?_⟩
        intro u hu v hv
        rw [List.getLast?_reverse, hx] at hu
        rw [List.head?_reverse, yB] at hv
        simp only [Option.mem_def, Option.some.injEq] at hu hv
        rw [← hu, ← hv]; exact hxy
      have pM := par c H.Adj hc M a b (cM.imp fun _ _ h => hle h)
      have pM' := par c H.Adj hc M' a b (cM'.imp fun _ _ h => hle h)
      have pR := par c H.Adj hc _ a b cR
      have q' := cast_odd.mpr hodd
      refine ⟨a, b, M, M', P.reverse ++ B.reverse, cM.imp fun _ _ h => hle h,
        cM'.imp fun _ _ h => hle h, cR, nM, nM', ?_, hdis, ?_, ?_, ?_, hodd, ?_⟩
      · clear * - n1 n2 hM'
        simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
          List.mem_reverse, List.nodup_reverse, List.not_mem_nil, List.nodup_nil, or_false] at *
        grind
      · intro w hw hw'
        clear * - n1 n2 hM' hw hw'
        simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
          List.mem_reverse, List.nodup_reverse, List.not_mem_nil, List.nodup_nil, or_false] at *
        grind
      · intro w hw hw'
        clear * - n1 n2 hM' hw hw'
        simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
          List.mem_reverse, List.nodup_reverse, List.not_mem_nil, List.nodup_nil, or_false] at *
        grind
      · rw [← cast_odd]; rw [q'] at pM'; rw [pM'] at pM
        have := add_right_cancel pM; exact (add_left_cancel this).symm
      · rw [← cast_odd]; rw [q'] at pM'; rw [pM'] at pR
        have := add_right_cancel pR; exact (add_left_cancel this).symm
    have hsw := swap hA hG cM cM' nM nM' hdis hev
    have f1 : W S (a :: (M ++ b :: B)) = W S (a :: M ++ [b]) + W S (b :: B) := by
      rw [← List.cons_append, W_split]
    have f2 : W S (a :: (M' ++ b :: B')) = W S (a :: M' ++ [b]) + W S (b :: B') := by
      rw [← List.cons_append, W_split]
    rw [f1, f2, hsw, ihB]

theorem dich {H H' : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v → H'.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) (l : List V)
    (hl : l.IsChain H.Adj) (hn : l.Nodup) : l.IsChain H'.Adj ∨
      (∃ P B, l = P ++ x :: y :: B ∧ (P ++ [x]).IsChain H'.Adj ∧ (y :: B).IsChain H'.Adj) ∨
      (∃ P B, l = P ++ y :: x :: B ∧ (P ++ [y]).IsChain H'.Adj ∧ (x :: B).IsChain H'.Adj) := by
  induction l with
  | nil => left; simp
  | cons a l ih =>
    cases l with
    | nil => left; simp
    | cons b l =>
      rw [List.isChain_cons_cons] at hl
      have hn' := (List.nodup_cons.mp hn).2
      have han := (List.nodup_cons.mp hn).1
      have ih' := ih hl.2 hn'
      rcases hH a b hl.1 with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih' with h | ⟨P, B, e, h1, h2⟩ | ⟨P, B, e, h1, h2⟩
        · left; exact List.isChain_cons_cons.mpr ⟨hab, h⟩
        · right; left
          refine ⟨a :: P, B, by rw [e]; rfl, ?_, h2⟩
          cases P with
          | nil => simp at e ⊢; rw [← e.1]; exact hab
          | cons p P => simp at e h1 ⊢; rw [← e.1] at h1 ⊢; exact ⟨hab, h1⟩
        · right; right
          refine ⟨a :: P, B, by rw [e]; rfl, ?_, h2⟩
          cases P with
          | nil => simp at e ⊢; rw [← e.1]; exact hab
          | cons p P => simp at e h1 ⊢; rw [← e.1] at h1 ⊢; exact ⟨hab, h1⟩
      · right; left
        rcases ih' with h | ⟨P, B, e, h1, h2⟩ | ⟨P, B, e, h1, h2⟩
        · exact ⟨[], l, rfl, by simp, h⟩
        · exact absurd (by rw [e]; simp) han
        · exact absurd (by rw [e]; simp) han
      · right; right
        rcases ih' with h | ⟨P, B, e, h1, h2⟩ | ⟨P, B, e, h1, h2⟩
        · exact ⟨[], l, rfl, by simp, h⟩
        · exact absurd (by rw [e]; simp) han
        · exact absurd (by rw [e]; simp) han

theorem par2 (c : V → ZMod 2) (R : V → V → Prop) (hc : ∀ x y, R x y → c y = c x + 1)
    (M : List V) (x y : V) (h : (x :: M ++ [y]).IsChain R) (hxy : R x y) :
    (M.length : ZMod 2) = 0 := by
  have h1 := par c R hc M x y h
  rw [hc x y hxy] at h1
  have := add_right_cancel h1
  simpa using this.symm

/-- a path through the new edge -/
theorem use_edge {H H' : SimpleGraph V} {S S' : V → V → ZMod 2} (hle : H' ≤ H) (hA : Anti H' S)
    (hSS : ∀ u v, H'.Adj u v → S' u v = S u v)
    (c : V → ZMod 2) (hc : ∀ x y, H.Adj x y → c y = c x + 1)
    {x y : V} {q : ZMod 2} (hq : S' x y = q)
    (hK : ∀ M, (x :: M ++ [y]).IsChain H'.Adj → (x :: M ++ [y]).Nodup → W S (x :: M ++ [y]) = q)
    {u v : V} {M : List V} (huv : H.Adj u v)
    (h1 : (u :: M ++ [v]).IsChain H.Adj) (h2 : (u :: M ++ [v]).Nodup) {P B : List V}
    (e : u :: M ++ [v] = P ++ x :: y :: B) (hP : (P ++ [x]).IsChain H'.Adj)
    (hB : (y :: B).IsChain H'.Adj) (h' : H'.Adj u v ∨ (P = [] ∧ B = [])) :
    W S' (u :: M ++ [v]) = S' u v := by
  have hu : (P ++ [x]).head? = some u := by
    have : (u :: M ++ [v]).head? = some u := by simp
    rw [e] at this
    cases P with
    | nil => simpa using this
    | cons p P => simpa using this
  have hv : (y :: B).getLast? = some v := by
    have : (u :: M ++ [v]).getLast? = some v := by rw [List.getLast?_append]; simp
    have e' : P ++ x :: y :: B = (P ++ [x]) ++ y :: B := by simp
    rw [e, e', List.getLast?_append] at this
    simpa [List.getLast?_cons] using this
  rcases h' with h' | ⟨rfl, rfl⟩
  · have hpar := par2 c H.Adj hc M u v h1 huv
    have hlen : ((P ++ [x]).length : ZMod 2) + (y :: B).length = 0 := by
      have h3 := congrArg List.length e
      simp only [List.length_append, List.length_cons, List.length_nil] at h3 ⊢
      have h4 : ((P.length + (0 + 1) : ℕ) : ZMod 2) + ((B.length + 1 : ℕ) : ZMod 2) =
          ((M.length + 1 + (0 + 1) : ℕ) : ZMod 2) := by rw [h3]; push_cast; ring
      rw [h4]; push_cast; rw [hpar]; decide
    have e2 : x :: (P.reverse ++ B.reverse) ++ [y] = (P ++ [x]).reverse ++ (y :: B).reverse := by simp
    have hju : ∃ L, (P ++ [x]).reverse = L ++ [u] := by
      cases P with
      | nil => simp at hu; exact ⟨[], by simp [hu]⟩
      | cons p P => simp at hu; exact ⟨(P ++ [x]).reverse, by simp [hu]⟩
    have hjv : ∃ L, (y :: B).reverse = v :: L := by
      have h5 : (y :: B).reverse.head? = some v := by rw [List.head?_reverse, hv]
      cases h6 : (y :: B).reverse with
      | nil => simp at h6
      | cons z L => rw [h6] at h5; simp at h5; exact ⟨L, by rw [h5]⟩
    obtain ⟨L1, hL1⟩ := hju
    obtain ⟨L2, hL2⟩ := hjv
    have r1 := W_rev S H'.Adj hA _ hP (by simp)
    have r2 := W_rev S H'.Adj hA _ hB (by simp)
    have c1 := chain_rev hP
    have c2 := chain_rev hB
    have k := hK (P.reverse ++ B.reverse)
      (by
        rw [e2, hL1, hL2, List.append_assoc, List.singleton_append, List.isChain_append_cons_cons]
        exact ⟨hL1 ▸ c1, h', hL2 ▸ c2⟩)
      (by
        rw [e2, ← List.reverse_append, List.nodup_reverse] 
        rw [e] at h2
        have : P ++ x :: y :: B = (P ++ [x]) ++ y :: B := by simp
        rw [this] at h2
        rw [List.nodup_append] at h2 ⊢
        exact ⟨h2.2.1, h2.1, fun a ha b hb h => h2.2.2 b hb a ha h.symm⟩)
    rw [e2, hL1, hL2, List.append_assoc, List.singleton_append, W_append, ← hL1, ← hL2, r1, r2] at k
    rw [e, W_append, hq, W_congr S S' H'.Adj hSS _ hP, W_congr S S' H'.Adj hSS _ hB, hSS u v h', ← k]
    generalize W S (P ++ [x]) = a1 at *
    generalize W S (y :: B) = a2 at *
    generalize ((P ++ [x]).length : ZMod 2) = a3 at *
    generalize ((y :: B).length : ZMod 2) = a4 at *
    generalize S u v = a5 at *
    clear * - hlen
    revert a1 a2 a3 a4 a5; decide
  · simp at hu hv
    subst hu hv
    rw [e]; simp [W]

theorem extend {H H' : SimpleGraph V} {S : V → V → ZMod 2} (hle : H' ≤ H) (hA : Anti H' S)
    (hG : Good H' S) (c : V → ZMod 2) (hc : ∀ x y, H.Adj x y → c y = c x + 1) (hT : ¬ Theta H)
    {x y : V} (hxy : H.Adj x y) (hxy' : ¬ H'.Adj x y)
    (hH : ∀ u v, H.Adj u v → H'.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) :
    ∃ S', Anti H S' ∧ Good H S' := by
  classical
  have hne : x ≠ y := hxy.ne
  obtain ⟨q, hq⟩ : ∃ q : ZMod 2, ∀ M, (x :: M ++ [y]).IsChain H'.Adj → (x :: M ++ [y]).Nodup →
      W S (x :: M ++ [y]) = q := by
    by_cases hex : ∃ M, (x :: M ++ [y]).IsChain H'.Adj ∧ (x :: M ++ [y]).Nodup
    · obtain ⟨M0, h1, h2⟩ := hex
      refine ⟨W S (x :: M0 ++ [y]), fun M h3 h4 => ?_⟩
      exact indep hle hA hG c hc hT hxy _ [] x (M ++ [y]) (M0 ++ [y]) le_rfl (by simp)
        (by rw [← List.cons_append, List.getLast?_append]; simp)
        (by rw [← List.cons_append, List.getLast?_append]; simp) h3 h1 h4 h2
    · exact ⟨0, fun M h1 h2 => absurd ⟨M, h1, h2⟩ hex⟩
  have hq' : ∀ M, (y :: M ++ [x]).IsChain H'.Adj → (y :: M ++ [x]).Nodup →
      W S (y :: M ++ [x]) = q + 1 := by
    intro M h1 h2
    have e : (y :: M ++ [x]).reverse = x :: M.reverse ++ [y] := by simp
    have h3 := hq M.reverse (e ▸ chain_rev h1) (e ▸ List.nodup_reverse.mpr h2)
    rw [← e, W_rev S H'.Adj hA _ h1 (by simp)] at h3
    have h4 := par2 c H.Adj hc M y x (h1.imp fun _ _ h => hle h) hxy.symm
    rw [← h3]
    simp only [List.length_append, List.length_cons, List.length_nil]
    push_cast
    rw [h4]
    generalize W S (y :: M ++ [x]) = a
    revert a; decide
  let S' : V → V → ZMod 2 := fun u v =>
    if u = x ∧ v = y then q else if u = y ∧ v = x then q + 1 else S u v
  have s1 : S' x y = q := by simp [S']
  have s2 : S' y x = q + 1 := by simp [S', hne, hne.symm]
  have hSS : ∀ u v, H'.Adj u v → S' u v = S u v := by
    intro u v h
    have g1 : ¬ (u = x ∧ v = y) := by rintro ⟨rfl, rfl⟩; exact hxy' h
    have g2 : ¬ (u = y ∧ v = x) := by rintro ⟨rfl, rfl⟩; exact hxy' h.symm
    simp [S', g1, g2]
  refine ⟨S', ?_, ?_⟩
  · intro u v h
    rcases hH u v h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hSS u v h, hSS v u h.symm, hA u v h]
    · rw [s1, s2]
    · rw [s1, s2]; have h2 : ∀ q : ZMod 2, q = q + 1 + 1 := by decide
      exact h2 q
  · intro u v M huv h1 h2
    have hxne : ∀ {a b : V} {P B : List V}, a ≠ b → u = a → v = b → u :: M ++ [v] = P ++ a :: b :: B →
        P = [] ∧ B = [] := by
      intro a b P B _ hu hv e
      rw [e] at h2
      have hP : P = [] := by
        cases P with
        | nil => rfl
        | cons p P =>
          simp at e
          have : p = a := by rw [← e.1, hu]
          subst this
          simp at h2
      subst hP
      refine ⟨rfl, ?_⟩
      cases B using List.reverseRecOn with
      | nil => rfl
      | append_singleton B z =>
        have e' := congrArg List.getLast? e
        have e3 : ([] ++ a :: b :: (B ++ [z])) = (a :: b :: B) ++ [z] := by simp
        rw [e3, List.getLast?_append, List.getLast?_append] at e'
        simp at e'
        have : b = z := by rw [← hv, e']
        subst this
        simp at h2
    rcases dich hH _ h1 h2 with h | ⟨P, B, e, hP, hB⟩ | ⟨P, B, e, hP, hB⟩
    · rw [W_congr S S' H'.Adj hSS _ h]
      rcases hH u v huv with h3 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hG u v M h3 h h2, hSS u v h3]
      · rw [hq M h h2, s1]
      · rw [hq' M h h2, s2]
    · refine use_edge hle hA hSS c hc s1 hq huv h1 h2 e hP hB ?_
      rcases hH u v huv with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl h3
      · exact Or.inr (hxne hne h3 h4 e)
      · exfalso
        rw [e] at h2
        have hu := congrArg List.head? e
        subst h3 h4
        cases P with
        | nil => simp at hu; exact hne hu.symm
        | cons p P => simp at hu; subst hu; simp at h2
    · refine use_edge hle hA hSS c hc s2 hq' huv h1 h2 e hP hB ?_
      rcases hH u v huv with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl h3
      · exfalso
        rw [e] at h2
        have hu := congrArg List.head? e
        subst h3 h4
        cases P with
        | nil => simp at hu; exact hne hu
        | cons p P => simp at hu; subst hu; simp at h2
      · exact Or.inr (hxne hne.symm h3 h4 e)

theorem Theta.mono {H H' : SimpleGraph V} (hle : H' ≤ H) (h : Theta H') : Theta H := by
  obtain ⟨a, b, M, N, R, h1, h2, h3, h4⟩ := h
  exact ⟨a, b, M, N, R, h1.imp fun _ _ h => hle h, h2.imp fun _ _ h => hle h,
    h3.imp fun _ _ h => hle h, h4⟩

theorem exists_good [Finite V] (c : V → ZMod 2) (H : SimpleGraph V) :
    (∀ x y, H.Adj x y → c y = c x + 1) → ¬ Theta H → ∃ S, Anti H S ∧ Good H S := by
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    intro hc hT
    by_cases hb : H = ⊥
    · subst hb
      exact ⟨fun _ _ => 0, fun x y h => absurd h (by simp), fun u v M h => absurd h (by simp)⟩
    · obtain ⟨x, y, hxy⟩ : ∃ x y, H.Adj x y := by
        by_contra hno
        push Not at hno
        exact hb (by ext x y; simp [hno x y])
      have hle : H.deleteEdges {s(x, y)} ≤ H := SimpleGraph.deleteEdges_le _
      have hxy' : ¬ (H.deleteEdges {s(x, y)}).Adj x y := by simp
      have hlt : H.deleteEdges {s(x, y)} < H := lt_of_le_of_ne hle (fun h => hxy' (h.ge hxy))
      obtain ⟨S, hA, hG⟩ := ih _ hlt (fun u v h => hc u v (hle h)) (fun h => hT (h.mono hle))
      refine extend hle hA hG c hc hT hxy hxy' ?_
      intro u v h
      by_cases h1 : s(u, v) = s(x, y)
      · right
        rcases Sym2.eq_iff.mp h1 with h | h
        · exact Or.inl h
        · exact Or.inr h
      · left; simp [h]; simpa using h1



/-- an odd closed vertex list contains an odd closed vertex list without repetition -/
theorem odd_cycle {G : SimpleGraph V} : ∀ (n : ℕ) (a : V) (t : List V), t.length ≤ n → Even t.length →
    (a :: t ++ [a]).IsChain G.Adj →
    ∃ (b : V) (s : List V), Even s.length ∧ (b :: s ++ [b]).IsChain G.Adj ∧ (b :: s).Nodup := by
  classical
  intro n
  induction n with
  | zero =>
    intro a t hn he hc
    have : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    simp at hc
  | succ n ih =>
    intro a t hn he hc
    by_cases hnd : (a :: t).Nodup
    · exact ⟨a, t, he, hc, hnd⟩
    · obtain ⟨b, hb⟩ := List.exists_duplicate_iff_not_nodup.mpr hnd
      obtain ⟨A, B, C, e⟩ : ∃ A B C, a :: t = A ++ b :: (B ++ b :: C) := by
        have h1 := List.duplicate_iff_two_le_count.mp hb
        obtain ⟨A, R, e, hA⟩ := List.append_of_mem hb.mem |>.elim fun A h => h.elim fun R h =>
          (⟨A, R, h, trivial⟩ : ∃ A R, a :: t = A ++ b :: R ∧ True)
        by_cases hR : b ∈ R
        · obtain ⟨B, C, e'⟩ := List.append_of_mem hR
          exact ⟨A, B, C, by rw [e, e']⟩
        · have hA : b ∈ A := by
            rw [e, List.count_append, List.count_cons_self, List.count_eq_zero_of_not_mem hR] at h1
            exact List.count_pos_iff.mp (by omega)
          obtain ⟨B, C, e'⟩ := List.append_of_mem hA
          exact ⟨B, C, R, by rw [e, e']; simp⟩
      have hlen := congrArg List.length e
      simp only [List.length_append, List.length_cons] at hlen
      rw [e] at hc
      have e1 : A ++ b :: (B ++ b :: C) ++ [a] = A ++ b :: (B ++ b :: (C ++ [a])) := by simp
      rw [e1] at hc
      obtain ⟨c1, c2⟩ := List.isChain_split.mp hc
      rw [← List.cons_append] at c2
      obtain ⟨c3, c4⟩ := List.isChain_split.mp c2
      by_cases hB : Even B.length
      · exact ih b B (by omega) hB c3
      · cases A with
        | nil =>
          simp at e
          refine ih b C (by simp at hlen; omega) ?_ (by rw [← e.1] at c4 ⊢; simpa using c4)
          rw [Nat.not_even_iff_odd] at hB
          simp at hlen
          rw [hlen] at he
          grind
        | cons p A =>
          simp at e
          obtain ⟨rfl, -⟩ := e
          refine ih a (A ++ b :: C) (by simp at hlen ⊢; omega) ?_ ?_
          · rw [Nat.not_even_iff_odd] at hB
            simp at hlen ⊢
            have h7 : t.length = A.length + 1 + (B.length + (C.length + 1)) := by omega
            rw [h7] at he
            grind
          · have : a :: (A ++ b :: C) ++ [a] = (a :: A) ++ b :: (C ++ [a]) := by simp
            rw [this]
            exact List.isChain_split.mpr ⟨c1, by simpa using c4⟩

theorem exists_odd_cycle {G : SimpleGraph V} (h : ¬ G.IsBipartite) :
    ∃ (b : V) (s : List V), Even s.length ∧ (b :: s ++ [b]).IsChain G.Adj ∧ (b :: s).Nodup := by
  rw [SimpleGraph.IsBipartite, SimpleGraph.two_colorable_iff_forall_loop_even] at h
  push Not at h
  obtain ⟨u, w, hw⟩ := h
  have hc := w.isChain_adj_support
  have hl := w.length_support
  cases w with
  | nil => simp at hw
  | @cons _ v _ h p =>
    obtain ⟨L, hL⟩ : ∃ L, p.support = L ++ [u] := by
      have h1 := p.getLast_support
      exact ⟨p.support.dropLast, by
        conv_lhs => rw [← List.dropLast_append_getLast p.support_ne_nil, h1]⟩
    rw [SimpleGraph.Walk.support_cons, hL] at hc hl
    refine odd_cycle _ u L le_rfl ?_ (by simpa using hc)
    simp at hl hw
    rw [hl] 
    grind

/-- an edge-respecting permutation of odd support -/
theorem odd_perm [Fintype V] [DecidableEq V] {G : SimpleGraph V} (h : ¬ G.IsBipartite) :
    ∃ σ : Equiv.Perm V, (∀ i, σ i ≠ i → G.Adj (σ i) i) ∧ Odd σ.support.card := by
  obtain ⟨b, s, he, hc, hn⟩ := exists_odd_cycle h
  have hs : s ≠ [] := by rintro rfl; simp at hc
  refine ⟨(b :: s).formPerm, ?_, ?_⟩
  · intro i hi
    have hm := List.mem_of_formPerm_apply_ne hi
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    rw [List.formPerm_apply_getElem _ hn]
    have hh := List.isChain_iff_getElem.mp hc k (by simp at hk ⊢; omega)
    have e1 : (b :: s ++ [b])[k]'(by simp at hk ⊢; omega) = (b :: s)[k] := List.getElem_append_left _
    have e2 : (b :: s ++ [b])[k+1]'(by simp at hk ⊢; omega) =
        (b :: s)[(k+1) % (b :: s).length]'(Nat.mod_lt _ (by simp)) := by
      by_cases hk' : k + 1 < (b :: s).length
      · rw [List.getElem_append_left hk']
        simp only [Nat.mod_eq_of_lt hk']
      · have : k + 1 = (b :: s).length := by omega
        simp only [this, Nat.mod_self]
        simp
    rw [e1, e2] at hh
    exact hh.symm
  · rw [List.support_formPerm_of_nodup _ hn (by intro x hx; simp at hx; exact hs hx.2),
      List.toFinset_card_of_nodup hn]
    simpa using he.add_one

section perm
open Polynomial

theorem perm_poly [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Matrix.charmatrix (G.adjMatrix ℂ)).permanent =
      ∑ σ : Equiv.Perm V, if (∀ i, σ i ≠ i → G.Adj (σ i) i) then
        (-1) ^ σ.support.card * X ^ (Fintype.card V - σ.support.card) else 0 := by
  rw [Matrix.permanent]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · have h1 : ∀ i, Matrix.charmatrix (G.adjMatrix ℂ) (σ i) i = if i ∈ σ.support then -1 else X := by
      intro i
      by_cases hi : σ i = i
      · simp [hi, Matrix.charmatrix_apply]
      · have := h i hi
        simp [hi, Matrix.charmatrix_apply, this, Matrix.diagonal_apply_ne]
    simp_rw [h1]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · congr 1; ext i; simp
    · rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  · push Not at h
    obtain ⟨i, hi, hni⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hi, hni]

theorem bip_of_pi [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hp : ∀ z : ℂ, ((Matrix.charmatrix (G.adjMatrix ℂ)).permanent).IsRoot z → z.re = 0) :
    G.IsBipartite := by
  by_contra hb
  obtain ⟨σ₀, h0, hodd⟩ := odd_perm hb
  set p := (Matrix.charmatrix (G.adjMatrix ℂ)).permanent with hpdef
  have hsum := perm_poly G
  rw [← hpdef] at hsum
  let Adm := Finset.univ.filter fun σ : Equiv.Perm V => ∀ i, σ i ≠ i → G.Adj (σ i) i
  have hle : ∀ σ : Equiv.Perm V, σ.support.card ≤ Fintype.card V := fun σ => Finset.card_le_univ _
  have hone : p.eval 1 = ((∑ σ ∈ Adm, (-1 : ℤ) ^ σ.support.card : ℤ) : ℂ) := by
    rw [hsum, eval_finsetSum]
    push_cast
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp
  have hmone : p.eval (-1) = (-1) ^ Fintype.card V * (Adm.card : ℂ) := by
    rw [hsum, eval_finsetSum, Finset.card_eq_sum_ones, Finset.sum_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs
    · simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_X, mul_one]
      rw [← pow_add, Nat.add_sub_cancel' (hle σ)]
    · simp
  have hnorm : ‖p.eval 1‖ = ‖p.eval (-1)‖ := by
    have hs := IsAlgClosed.splits p
    have hev : ∀ x : ℂ, p.eval x = p.leadingCoeff * (p.roots.map fun a => x - a).prod := by
      intro x
      conv_lhs => rw [hs.eq_prod_roots]
      rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
      congr 2
      exact Multiset.map_congr rfl fun a _ => by simp
    have hnn : ∀ x : ℂ, ‖p.eval x‖ = ‖p.leadingCoeff‖ * (p.roots.map fun a => ‖x - a‖).prod := by
      intro x
      rw [hev, norm_mul]
      congr 1
      have h8 := map_multiset_prod (normHom : ℂ →*₀ ℝ) (p.roots.map fun a => x - a)
      rw [Multiset.map_map] at h8
      exact h8
    rw [hnn, hnn]
    congr 2
    refine Multiset.map_congr rfl fun a ha => ?_
    have h1 := hp a (isRoot_of_mem_roots ha)
    rw [Complex.norm_def, Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply, h1]
  rw [hone, hmone, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
    Complex.norm_intCast] at hnorm
  have hnorm' : |∑ σ ∈ Adm, (-1 : ℤ) ^ σ.support.card| = (Adm.card : ℤ) := by exact_mod_cast hnorm
  have hmem1 : (1 : Equiv.Perm V) ∈ Adm := by simp [Adm]
  have hmem0 : σ₀ ∈ Adm := by simp only [Adm, Finset.mem_filter, Finset.mem_univ, true_and]; exact h0
  have hb1 : ∀ σ ∈ Adm, (-1 : ℤ) ^ σ.support.card ≤ 1 := fun σ _ => by
    rcases neg_one_pow_eq_or ℤ σ.support.card with h | h <;> rw [h] <;> norm_num
  have hb2 : ∀ σ ∈ Adm, -1 ≤ (-1 : ℤ) ^ σ.support.card := fun σ _ => by
    rcases neg_one_pow_eq_or ℤ σ.support.card with h | h <;> rw [h] ; norm_num
  have u1 : ∑ σ ∈ Adm, (-1 : ℤ) ^ σ.support.card < ∑ σ ∈ Adm, (1 : ℤ) :=
    Finset.sum_lt_sum hb1 ⟨σ₀, hmem0, by rw [hodd.neg_one_pow]; norm_num⟩
  have u2 : ∑ σ ∈ Adm, (-1 : ℤ) < ∑ σ ∈ Adm, (-1 : ℤ) ^ σ.support.card :=
    Finset.sum_lt_sum hb2 ⟨1, hmem1, by simp⟩
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at u1 u2
  have := abs_lt.mpr ⟨u2, u1⟩
  omega

end perm

section det
open Polynomial
open scoped ComplexOrder

noncomputable def sg (z : ZMod 2) : ℂ := if z = 0 then 1 else -1

theorem sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [sg, two0, one_add_one_eq_two]

theorem sg_sum (l : List V) (g : V → ZMod 2) : sg (l.map g).sum = (l.map fun i => sg (g i)).prod := by
  induction l with
  | nil => simp [sg]
  | cons a l ih => simp [sg_add, ih]

open Classical in
noncomputable def T (G : SimpleGraph V) (S : V → V → ZMod 2) : Matrix V V ℂ :=
  fun i j => if G.Adj i j then sg (S i j) else 0

theorem sum_chain (S : V → V → ZMod 2) (f : V → V) (L : List V) (b : V)
    (h : (L ++ [b]).IsChain fun x y => f x = y) :
    ((L ++ [b]).map fun i => S i (f i)).sum = W S (L ++ [b]) + S b (f b) := by
  induction L with
  | nil => simp [W]
  | cons a L ih =>
    cases L with
    | nil => simp at h; simp [W, h]
    | cons z L =>
      simp only [List.cons_append, List.isChain_cons_cons] at h ih ⊢
      rw [List.map_cons, List.sum_cons, ih h.2]
      simp only [W, h.1]; ring

theorem cyc_list [Fintype V] [DecidableEq V] {σ : Equiv.Perm V} (hσ : σ.IsCycle) :
    ∃ a M b, (a :: M ++ [b]).Nodup ∧ ((a :: M ++ [b]).IsChain fun x y => σ x = y) ∧ σ b = a ∧
      σ.support = (a :: M ++ [b]).toFinset := by
  obtain ⟨x, hx, -⟩ := id hσ
  have hf := Equiv.Perm.formPerm_toList σ x
  rw [hσ.cycleOf_eq hx] at hf
  have hn := Equiv.Perm.nodup_toList σ x
  have hl : 2 ≤ (Equiv.Perm.toList σ x).length :=
    (Equiv.Perm.two_le_length_toList_iff_mem_support).mpr (Equiv.Perm.mem_support.mpr hx)
  generalize Equiv.Perm.toList σ x = l at *
  obtain ⟨a, M, b, rfl⟩ : ∃ a M b, l = a :: M ++ [b] := by
    cases l with
    | nil => simp at hl
    | cons a l =>
      cases l using List.reverseRecOn with
      | nil => simp at hl
      | append_singleton M b => exact ⟨a, M, b, by simp⟩
  refine ⟨a, M, b, hn, ?_, ?_, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    rw [← hf]
    exact List.formPerm_apply_lt_getElem _ hn i hi
  · rw [← hf]
    have := List.formPerm_apply_getLast a (M ++ [b])
    simpa using this
  · rw [← hf]
    exact List.support_formPerm_of_nodup _ hn (by intro z hz; simp at hz)

theorem phi [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : V → V → ZMod 2} (hA : Anti G S)
    (hG : Good G S) (c : V → ZMod 2) (hc : ∀ x y, G.Adj x y → c y = c x + 1) (σ : Equiv.Perm V) :
    (∀ i, σ i ≠ i → G.Adj (σ i) i) →
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i ∈ σ.support, T G S (σ i) i = 1 := by
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one => intro _; simp
  | base_cycles σ hσ =>
    intro hadm
    obtain ⟨a, M, b, hn, hch, hba, hsup⟩ := cyc_list hσ
    have hne : ∀ x ∈ a :: M ++ [b], σ x ≠ x := by
      intro x hx
      rw [← Equiv.Perm.mem_support, hsup]; exact List.mem_toFinset.mpr hx
    have hchG : (a :: M ++ [b]).IsChain G.Adj := by
      rw [List.isChain_iff_getElem] at hch ⊢
      intro i hi
      have h1 := hadm _ (hne _ (List.getElem_mem (show i < (a :: M ++ [b]).length by omega)))
      rw [hch i hi] at h1
      exact h1.symm
    have hab : G.Adj a b := by
      have := hadm b (hne b (by simp))
      rwa [hba] at this
    have hpar := par2 c G.Adj hc M a b hchG hab
    have hcard : σ.support.card = M.length + 2 := by
      rw [hsup, List.toFinset_card_of_nodup hn]; simp
    have hev : Even σ.support.card := by
      rw [hcard]; exact (cast_even.mp hpar).add (by decide)
    have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) = -1 := by
      rw [hσ.sign, hev.neg_one_pow]; simp
    have hprod : ∏ i ∈ σ.support, T G S (σ i) i = -1 := by
      have h1 : ∏ i ∈ σ.support, T G S (σ i) i =
          (-1) ^ σ.support.card * ∏ i ∈ σ.support, sg (S i (σ i)) := by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i hi => ?_
        have h2 := hadm i (Equiv.Perm.mem_support.mp hi)
        have h3 := hA _ _ h2.symm
        simp only [T, if_pos h2]
        rw [h3, sg_add]
        have h4 : sg 1 = -1 := by simp [sg]
        rw [h4]; ring
      rw [h1, hev.neg_one_pow, one_mul, hsup, List.prod_toFinset _ hn, ← sg_sum,
        sum_chain S σ (a :: M) b hch, hG a b M hab hchG hn, hba, hA a b hab]
      have : ∀ z : ZMod 2, z + (z + 1) = 1 := by decide
      rw [this]; simp [sg]
    rw [hsign, hprod]; norm_num
  | induction_disjoint σ τ hd hσ h1 h2 =>
    intro hadm
    have hs : ∀ i, σ i ≠ i → (σ * τ) i = σ i := by
      intro i hi
      have : τ i = i := (hd i).resolve_left hi
      simp [this]
    have ht : ∀ i, τ i ≠ i → (σ * τ) i = τ i := by
      intro i hi
      have h3 : τ (τ i) ≠ τ i := fun h => hi (τ.injective h)
      have : σ (τ i) = τ i := (hd (τ i)).resolve_right h3
      simp [this]
    have a1 : ∀ i, σ i ≠ i → G.Adj (σ i) i := fun i hi => by
      have := hadm i (by rw [hs i hi]; exact hi)
      rwa [hs i hi] at this
    have a2 : ∀ i, τ i ≠ i → G.Adj (τ i) i := fun i hi => by
      have := hadm i (by rw [ht i hi]; exact hi)
      rwa [ht i hi] at this
    have h1 := h1 a1
    have h2 := h2 a2
    rw [hd.support_mul, Finset.prod_union hd.disjoint_support, map_mul]
    have e1 : ∏ i ∈ σ.support, T G S ((σ * τ) i) i = ∏ i ∈ σ.support, T G S (σ i) i :=
      Finset.prod_congr rfl fun i hi => by rw [hs i (Equiv.Perm.mem_support.mp hi)]
    have e2 : ∏ i ∈ τ.support, T G S ((σ * τ) i) i = ∏ i ∈ τ.support, T G S (τ i) i :=
      Finset.prod_congr rfl fun i hi => by rw [ht i (Equiv.Perm.mem_support.mp hi)]
    rw [e1, e2]
    push_cast
    calc _ = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i ∈ σ.support, T G S (σ i) i) *
          (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i ∈ τ.support, T G S (τ i) i) := by push_cast; ring
      _ = 1 := by rw [h1, h2, one_mul]

theorem per_eq_charpoly [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : V → V → ZMod 2} (hA : Anti G S)
    (hG : Good G S) (c : V → ZMod 2) (hc : ∀ x y, G.Adj x y → c y = c x + 1) :
    (Matrix.charmatrix (G.adjMatrix ℂ)).permanent = (T G S).charpoly := by
  rw [perm_poly, Matrix.charpoly, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · have h1 : ∀ i, Matrix.charmatrix (T G S) (σ i) i =
        if i ∈ σ.support then -C (T G S (σ i) i) else X := by
      intro i
      by_cases hi : σ i = i
      · simp [hi, Matrix.charmatrix_apply, T]
      · simp [hi, Matrix.charmatrix_apply, Matrix.diagonal_apply_ne]
    simp_rw [h1]
    rw [Finset.prod_ite, Finset.prod_const]
    have e1 : (Finset.univ.filter fun i => i ∈ σ.support) = σ.support := by ext i; simp
    have e2 : (Finset.univ.filter fun i => i ∉ σ.support).card = Fintype.card V - σ.support.card := by
      rw [Finset.filter_not, e1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    rw [e1, e2, Finset.prod_neg, ← map_prod, ← mul_assoc]
    congr 1
    have h2 := congrArg (C : ℂ →+* ℂ[X]) (phi hA hG c hc σ h)
    rw [map_mul, map_one] at h2
    have h3 : (C ((Equiv.Perm.sign σ : ℤ) : ℂ) : ℂ[X]) = ((Equiv.Perm.sign σ : ℤ) : ℂ[X]) := by simp
    rw [h3] at h2
    calc (-1 : ℂ[X]) ^ σ.support.card = (-1) ^ σ.support.card * 1 := by ring
      _ = _ := by rw [← h2]; ring
  · push Not at h
    obtain ⟨i, hi, hni⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hi, hni, T]

theorem skew_roots [Fintype V] [DecidableEq V] {A : Matrix V V ℂ} (hA : A.conjTranspose = -A) (z : ℂ)
    (hz : A.charpoly.IsRoot z) : z.re = 0 := by
  rw [IsRoot.def, Matrix.eval_charpoly] at hz
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have h1 : A.mulVec v = z • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv0
    rw [← hv0]; simp
  have hN : star v ⬝ᵥ v ≠ 0 := by
    intro h; exact hv (dotProduct_star_self_eq_zero.mp h)
  have h2 : star v ⬝ᵥ A.mulVec v = z * (star v ⬝ᵥ v) := by rw [h1, dotProduct_smul, smul_eq_mul]
  have h3 : star (A.mulVec v) ⬝ᵥ v = star z * (star v ⬝ᵥ v) := by
    rw [h1, star_smul, smul_dotProduct, smul_eq_mul]
  have h4 : star (A.mulVec v) ⬝ᵥ v = -(star v ⬝ᵥ A.mulVec v) := by
    rw [Matrix.star_mulVec, hA, ← Matrix.dotProduct_mulVec, Matrix.neg_mulVec, dotProduct_neg]
  rw [h3, h2, ← neg_mul] at h4
  have h5 := mul_right_cancel₀ hN h4
  have h6 := congrArg Complex.re h5
  simp at h6
  linarith

end det

theorem to_walk {G : SimpleGraph V} (M : List V) (a b : V) (h : (a :: M ++ [b]).IsChain G.Adj) :
    ∃ p : G.Walk a b, p.support = a :: M ++ [b] := by
  induction M generalizing a with
  | nil =>
    have h' : G.Adj a b := by simpa using h
    exact ⟨h'.toWalk, by simp⟩
  | cons z M ih =>
    simp only [List.cons_append, List.isChain_cons_cons] at h
    obtain ⟨p, hp⟩ := ih z h.2
    exact ⟨SimpleGraph.Walk.cons h.1 p, by rw [SimpleGraph.Walk.support_cons, hp]; rfl⟩

end YZ

open OMA.S_arxiv_2211_13072_c2 in
theorem YZ.of_theta {V : Type*} {G : SimpleGraph V} (h : YZ.Theta G) : ContainsEvenSubdivisionK23 G := by
  obtain ⟨a, b, M, N, R, c1, c2, c3, n1, n2, n3, d1, d2, d3, o1, o2, o3⟩ := h
  obtain ⟨p, hp⟩ := YZ.to_walk M a b c1
  obtain ⟨q, hq⟩ := YZ.to_walk N a b c2
  obtain ⟨r, hr⟩ := YZ.to_walk R a b c3
  have hab : a ≠ b := by rintro rfl; simp at n1
  have lp := p.length_support
  have lq := q.length_support
  have lr := r.length_support
  rw [hp] at lp; rw [hq] at lq; rw [hr] at lr
  simp at lp lq lr
  refine ⟨a, b, p, q, r, hab, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, hp]; exact n1
  · rw [SimpleGraph.Walk.isPath_def, hq]; exact n2
  · rw [SimpleGraph.Walk.isPath_def, hr]; exact n3
  · rw [← lp]; exact o1.add_one
  · rw [← lq]; exact o2.add_one
  · rw [← lr]; exact o3.add_one
  · intro w h1 h2
    rw [hp] at h1; rw [hq] at h2
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h1 h2
    have := @d1 w
    tauto
  · intro w h1 h2
    rw [hq] at h1; rw [hr] at h2
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h1 h2
    have := @d2 w
    tauto
  · intro w h1 h2
    rw [hp] at h1; rw [hr] at h2
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h1 h2
    have := @d3 w
    tauto

open OMA.S_arxiv_2211_13072_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_13072_c2.main := by
  intro V _ _ G _
  refine ⟨fun h => YZ.bip_of_pi G h, fun hb hT => ?_⟩
  obtain ⟨C⟩ := hb
  let c : V → ZMod 2 := fun v => if C v = 0 then 0 else 1
  have hc : ∀ x y, G.Adj x y → c y = c x + 1 := by
    intro x y h
    have h1 := C.valid h
    simp only [c]
    generalize C x = u at *
    generalize C y = v at *
    revert u v; decide
  obtain ⟨S, hA, hG⟩ := YZ.exists_good c G hc (fun h => hT (YZ.of_theta h))
  have hsk : IsSkewAdjacencyMatrix G (YZ.T G S) := by
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    refine ⟨fun i j h => ?_, fun i j h => by simp [YZ.T, h]⟩
    have h1 := hA i j h
    simp only [YZ.T, if_pos h, if_pos h.symm, h1]
    rcases h01 (S i j) with h2 | h2 <;> rw [h2] <;> simp [YZ.sg, one_add_one_eq_two, YZ.two0]
  have heq : permanentalPolynomial G = (YZ.T G S).charpoly := YZ.per_eq_charpoly hA hG c hc
  refine ⟨⟨_, hsk, heq⟩, fun z hz => ?_⟩
  rw [heq] at hz
  refine YZ.skew_roots ?_ z hz
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply]
  by_cases h : G.Adj i j
  · rcases hsk.1 i j h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp
  · rw [hsk.2 i j h, hsk.2 j i (fun h' => h h'.symm)]; simp
