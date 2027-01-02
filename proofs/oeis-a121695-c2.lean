import OMAStatements.S_oeis_a121695_c2
import Mathlib

/-!
Structure of deco polyominoes: for n >= 1 the deco polyominoes of height n + 1 are exactly the
images g j Q of the deco polyominoes Q of height n, for 0 <= j <= n, without repetition, where
g 0 Q adds one cell at the bottom of the first column (all other columns move up by one row) and
g j Q (j >= 1) glues a new first column of j cells in front of Q. The number o(n) of deco polyominoes with an odd first column then satisfies o(n+1) + o(n) = n! (1 + floor((n+1)/2)), and the conjuncts follow by algebra.
-/

open OMA.S_oeis_a121695_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121695_c2.main := by
  -- unfolding facts for the definitions of the statement
  have hL1 : ∀ c : ℕ × ℕ, Linked [c] := fun _ => trivial
  have hL2 : ∀ (b l b' l' : ℕ) (t : List (ℕ × ℕ)),
      Linked ((b, l) :: (b', l') :: t) ↔ ((b ≤ b' ∧ b' < b + l) ∧ Linked ((b', l') :: t)) :=
    fun _ _ _ _ _ => Iff.rfl
  have hT0 : ∀ i : ℕ, diagTops i [] = [] := fun _ => rfl
  have hT1 : ∀ (i b l : ℕ) (t : List (ℕ × ℕ)),
      diagTops i ((b, l) :: t) = (i + b + l) :: diagTops (i + 1) t := fun _ _ _ _ => rfl
  -- W i n P: P is a deco polyomino of height n, except that its first column has index i and
  -- may start in any row
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ → List (ℕ × ℕ) → Prop, ∀ i n P, W i n P ↔
      (((∀ c ∈ P, 1 ≤ c.2) ∧ Linked P) ∧ (diagTops i P).getLast? = some n ∧
        ∀ h ∈ (diagTops i P).dropLast, h < n) :=
    ⟨fun i n P => ((∀ c ∈ P, 1 ≤ c.2) ∧ Linked P) ∧ (diagTops i P).getLast? = some n ∧
        ∀ h ∈ (diagTops i P).dropLast, h < n, fun _ _ _ => Iff.rfl⟩
  have hD : ∀ n P, IsDeco n P ↔ (P.head?.map Prod.fst = some 0 ∧ W 0 n P) := by
    intro n P
    unfold IsDeco IsDCC
    rw [hW]
    exact ⟨fun ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ⟨h1, ⟨h2, h3⟩, h4, h5⟩,
      fun ⟨h1, ⟨h2, h3⟩, h4, h5⟩ => ⟨⟨h1, h2, h3⟩, h4, h5⟩⟩
  -- recursive description of W
  have K0 : ∀ i n, ¬ W i n [] := by
    intro i n h
    rw [hW, hT0] at h
    exact absurd h.2.1 (by simp)
  have K1 : ∀ i n b l, W i n [(b, l)] ↔ (1 ≤ l ∧ i + b + l = n) := by
    intro i n b l
    rw [hW, hT1, hT0]
    constructor
    · rintro ⟨⟨h1, -⟩, h2, -⟩
      exact ⟨h1 (b, l) (List.mem_singleton.2 rfl), by simpa using h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, hL1 _⟩, ?_, ?_⟩
      · intro c hc
        rw [List.mem_singleton] at hc
        rw [hc]
        exact h1
      · rw [← h2]
        rfl
      · intro h hh
        simp at hh
  have K2 : ∀ i n b l b' l' t, W i n ((b, l) :: (b', l') :: t) ↔
      (1 ≤ l ∧ b ≤ b' ∧ b' < b + l ∧ i + b + l < n ∧ W (i + 1) n ((b', l') :: t)) := by
    intro i n b l b' l' t
    simp only [hW, hT1, hL2, List.forall_mem_cons, List.getLast?_cons_cons,
      List.dropLast_cons_cons]
    tauto
  have hD0 : ∀ n, ¬ IsDeco n [] := fun n h => K0 0 n ((hD n []).1 h).2
  have hDc : ∀ n b l t, IsDeco n ((b, l) :: t) ↔ (b = 0 ∧ W 0 n ((b, l) :: t)) := by
    intro n b l t
    rw [hD]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa using h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by subst h1; rfl, h2⟩
  -- the maps: up moves every column one row up, dn one row down, phi adds a cell at the bottom
  -- of the first column, g 0 = phi and g j glues a new first column of j cells
  obtain ⟨up, hup0, hup1⟩ : ∃ up : List (ℕ × ℕ) → List (ℕ × ℕ), up [] = [] ∧
      ∀ b l t, up ((b, l) :: t) = (b + 1, l) :: up t :=
    ⟨List.map (fun d : ℕ × ℕ => (d.1 + 1, d.2)), rfl, fun _ _ _ => rfl⟩
  obtain ⟨dn, hdn0, hdn1⟩ : ∃ dn : List (ℕ × ℕ) → List (ℕ × ℕ), dn [] = [] ∧
      ∀ b l t, dn ((b, l) :: t) = (b - 1, l) :: dn t :=
    ⟨List.map (fun d : ℕ × ℕ => (d.1 - 1, d.2)), rfl, fun _ _ _ => rfl⟩
  obtain ⟨phi, hphi0, hphi1⟩ : ∃ phi : List (ℕ × ℕ) → List (ℕ × ℕ), phi [] = [] ∧
      ∀ b l t, phi ((b, l) :: t) = (b, l + 1) :: up t :=
    ⟨fun P => match P with
      | [] => []
      | c :: t => (c.1, c.2 + 1) :: up t, rfl, fun _ _ _ => rfl⟩
  obtain ⟨g, hg0, hg1⟩ : ∃ g : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ), (∀ Q, g 0 Q = phi Q) ∧
      ∀ j Q, 1 ≤ j → g j Q = (0, j) :: Q :=
    ⟨fun j Q => if j = 0 then phi Q else (0, j) :: Q, fun _ => if_pos rfl,
      fun _ _ hj => if_neg (by omega)⟩
  have hdu : ∀ T, dn (up T) = T := by
    intro T
    induction T with
    | nil => rw [hup0, hdn0]
    | cons c t ih =>
      obtain ⟨b, l⟩ := c
      rw [hup1, hdn1, ih, Nat.add_sub_cancel]
  -- shifting the index of the first column
  have hsh : ∀ P i n, W (i + 1) (n + 1) P ↔ W i n P := by
    intro P
    induction P with
    | nil =>
      intro i n
      exact ⟨fun h => absurd h (K0 _ _), fun h => absurd h (K0 _ _)⟩
    | cons c t ih =>
      intro i n
      obtain ⟨b, l⟩ := c
      cases t with
      | nil =>
        rw [K1, K1]
        omega
      | cons d t =>
        obtain ⟨b', l'⟩ := d
        rw [K2, K2, ih (i + 1) n]
        have e : i + 1 + b + l < n + 1 ↔ i + b + l < n := by omega
        rw [e]
  -- moving all columns one row up
  have hupW : ∀ T i n, W i (n + 1) (up T) ↔ W i n T := by
    intro T
    induction T with
    | nil =>
      intro i n
      rw [hup0]
      exact ⟨fun h => absurd h (K0 _ _), fun h => absurd h (K0 _ _)⟩
    | cons c t ih =>
      intro i n
      obtain ⟨b, l⟩ := c
      cases t with
      | nil =>
        rw [hup1, hup0, K1, K1]
        omega
      | cons d t =>
        obtain ⟨b', l'⟩ := d
        have ih' := ih (i + 1) n
        rw [hup1] at ih'
        rw [hup1, hup1, K2, K2, ih']
        constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;>
          exact ⟨h1, by omega, by omega, by omega, h5⟩
  have hC : ∀ t b l i n, W i n ((b, l) :: t) → 1 ≤ b → up (dn ((b, l) :: t)) = (b, l) :: t := by
    intro t
    induction t with
    | nil =>
      intro b l i n _ hb
      rw [hdn1, hdn0, hup1, hup0, Nat.sub_add_cancel hb]
    | cons d t ih =>
      intro b l i n h hb
      obtain ⟨b', l'⟩ := d
      rw [K2] at h
      obtain ⟨-, h2, -, -, h5⟩ := h
      rw [hdn1, hup1, ih b' l' (i + 1) n h5 (by omega), Nat.sub_add_cancel hb]
  -- the structural lemma: deco polyominoes of height n + 1 are the g j Q
  have hM : ∀ n, 1 ≤ n → ∀ P, IsDeco (n + 1) P ↔ ∃ j Q, j ≤ n ∧ IsDeco n Q ∧ g j Q = P := by
    intro n hn P
    constructor
    · intro hP
      cases P with
      | nil => exact absurd hP (hD0 _)
      | cons c t =>
        obtain ⟨b, l⟩ := c
        rw [hDc] at hP
        obtain ⟨rfl, h⟩ := hP
        cases t with
        | nil =>
          rw [K1] at h
          refine ⟨0, [(0, n)], Nat.zero_le _,
            (hDc _ _ _ _).2 ⟨rfl, (K1 _ _ _ _).2 ⟨hn, by omega⟩⟩, ?_⟩
          rw [hg0, hphi1, hup0]
          have e : l = n + 1 := by omega
          rw [e]
        | cons d t =>
          obtain ⟨b', l'⟩ := d
          rw [K2] at h
          obtain ⟨h1, -, h3, h4, h5⟩ := h
          by_cases hb : b' = 0
          · subst hb
            exact ⟨l, (0, l') :: t, by omega, (hDc _ _ _ _).2 ⟨rfl, (hsh _ 0 n).1 h5⟩,
              hg1 _ _ h1⟩
          · have hc := hC t b' l' (0 + 1) (n + 1) h5 (by omega)
            have hB : W (0 + 1) n (dn ((b', l') :: t)) :=
              (hupW _ _ n).1 (by rw [hc]; exact h5)
            rw [hdn1] at hB hc
            refine ⟨0, (0, l - 1) :: (b' - 1, l') :: dn t, Nat.zero_le _,
              (hDc _ _ _ _).2 ⟨rfl, (K2 _ _ _ _ _ _ _).2
                ⟨by omega, by omega, by omega, by omega, hB⟩⟩, ?_⟩
            have e : l - 1 + 1 = l := by omega
            rw [hg0, hphi1, hc, e]
    · rintro ⟨j, Q, hj, hQ, rfl⟩
      cases Q with
      | nil => exact absurd hQ (hD0 _)
      | cons c t =>
        obtain ⟨b, l⟩ := c
        rw [hDc] at hQ
        obtain ⟨rfl, h⟩ := hQ
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [hg0, hphi1, hDc]
          refine ⟨rfl, ?_⟩
          cases t with
          | nil =>
            rw [K1] at h
            rw [hup0, K1]
            omega
          | cons d t =>
            obtain ⟨b', l'⟩ := d
            rw [K2] at h
            obtain ⟨-, -, h3, h4, h5⟩ := h
            have hB := (hupW ((b', l') :: t) (0 + 1) n).2 h5
            rw [hup1] at hB
            rw [hup1, K2]
            exact ⟨by omega, by omega, by omega, by omega, hB⟩
        · rw [hg1 _ _ hj0, hDc, K2]
          exact ⟨rfl, hj0, le_refl _, by omega, by omega, (hsh _ 0 n).2 h⟩
  -- injectivity of (j, Q) ↦ g j Q
  have hX : ∀ n Q j Q', IsDeco n Q' → phi Q ≠ (0, j) :: Q' := by
    intro n Q j Q' hQ' he
    cases Q' with
    | nil => exact hD0 _ hQ'
    | cons c' t' =>
      obtain ⟨b', l'⟩ := c'
      rw [hDc] at hQ'
      obtain ⟨rfl, -⟩ := hQ'
      cases Q with
      | nil =>
        rw [hphi0] at he
        exact List.cons_ne_nil _ _ he.symm
      | cons c t =>
        obtain ⟨b, l⟩ := c
        cases t with
        | nil =>
          rw [hphi1, hup0, List.cons.injEq] at he
          exact List.cons_ne_nil _ _ he.2.symm
        | cons d t =>
          obtain ⟨b2, l2⟩ := d
          rw [hphi1, hup1, List.cons.injEq, List.cons.injEq, Prod.mk.injEq, Prod.mk.injEq] at he
          exact Nat.succ_ne_zero _ he.2.1.1
  have hI : ∀ n j Q j' Q', IsDeco n Q → IsDeco n Q' → g j Q = g j' Q' → j = j' ∧ Q = Q' := by
    intro n j Q j' Q' hQ hQ' he
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rcases Nat.eq_zero_or_pos j' with rfl | hj'
      · refine ⟨rfl, ?_⟩
        rw [hg0, hg0] at he
        cases Q with
        | nil => exact absurd hQ (hD0 _)
        | cons c t =>
          cases Q' with
          | nil => exact absurd hQ' (hD0 _)
          | cons c' t' =>
            obtain ⟨b, l⟩ := c
            obtain ⟨b', l'⟩ := c'
            rw [hphi1, hphi1, List.cons.injEq, Prod.mk.injEq] at he
            obtain ⟨⟨e1, e2⟩, e3⟩ := he
            have e4 : t = t' := by rw [← hdu t, e3, hdu]
            have e5 : l = l' := by omega
            rw [e1, e4, e5]
      · rw [hg0, hg1 _ _ hj'] at he
        exact absurd he (hX n _ _ _ hQ')
    · rcases Nat.eq_zero_or_pos j' with rfl | hj'
      · rw [hg0, hg1 _ _ hj] at he
        exact absurd he.symm (hX n _ _ _ hQ)
      · rw [hg1 _ _ hj, hg1 _ _ hj', List.cons.injEq, Prod.mk.injEq] at he
        exact ⟨he.1.2, he.2⟩
  -- height 1
  have hbase : ∀ P, P ∈ ({[(0, 1)]} : Finset (List (ℕ × ℕ))) ↔ IsDeco 1 P := by
    intro P
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact (hDc _ _ _ _).2 ⟨rfl, (K1 _ _ _ _).2 ⟨le_refl _, rfl⟩⟩
    · intro hP
      cases P with
      | nil => exact absurd hP (hD0 _)
      | cons c t =>
        obtain ⟨b, l⟩ := c
        rw [hDc] at hP
        obtain ⟨rfl, h⟩ := hP
        cases t with
        | nil =>
          rw [K1] at h
          have e : l = 1 := by omega
          rw [e]
        | cons d t =>
          obtain ⟨b', l'⟩ := d
          rw [K2] at h
          obtain ⟨h1, -, -, h4, -⟩ := h
          omega
  -- the finite sets of deco polyominoes and the sum formula
  have hSum : ∀ n, 1 ≤ n → ∀ D : Finset (List (ℕ × ℕ)), (∀ P, P ∈ D ↔ IsDeco n P) →
      ∃ D' : Finset (List (ℕ × ℕ)), (∀ P, P ∈ D' ↔ IsDeco (n + 1) P) ∧
        ∀ F : List (ℕ × ℕ) → ℕ,
          ∑ P ∈ D', F P = ∑ j ∈ Finset.range (n + 1), ∑ Q ∈ D, F (g j Q) := by
    intro n hn D hD'
    have hinj : Set.InjOn (fun p : ℕ × List (ℕ × ℕ) => g p.1 p.2)
        ↑(Finset.range (n + 1) ×ˢ D) := by
      rintro ⟨j, Q⟩ hx ⟨j', Q'⟩ hy hxy
      rw [Finset.mem_coe, Finset.mem_product] at hx hy
      obtain ⟨e1, e2⟩ := hI n j Q j' Q' ((hD' Q).1 hx.2) ((hD' Q').1 hy.2) hxy
      rw [e1, e2]
    refine ⟨(Finset.range (n + 1) ×ˢ D).image (fun p : ℕ × List (ℕ × ℕ) => g p.1 p.2), ?_, ?_⟩
    · intro P
      rw [hM n hn P, Finset.mem_image]
      constructor
      · rintro ⟨⟨j, Q⟩, hp, rfl⟩
        rw [Finset.mem_product, Finset.mem_range] at hp
        exact ⟨j, Q, Nat.lt_succ_iff.1 hp.1, (hD' Q).1 hp.2, rfl⟩
      · rintro ⟨j, Q, hj, hQ, rfl⟩
        exact ⟨(j, Q), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), (hD' Q).2 hQ⟩, rfl⟩
    · intro F
      rw [Finset.sum_image hinj]
      exact Finset.sum_product _ _ _
  have hE : ∀ n, 1 ≤ n → ∃ D : Finset (List (ℕ × ℕ)), ∀ P, P ∈ D ↔ IsDeco n P := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨_, hbase⟩
    | succ n hn ih =>
      obtain ⟨D, hD'⟩ := ih
      obtain ⟨D', hD'', -⟩ := hSum n hn D hD'
      exact ⟨D', hD''⟩
  choose! D hDm using hE
  have hD1 : D 1 = {[(0, 1)]} := Finset.ext fun P => by rw [hDm 1 le_rfl, hbase]
  have hRec : ∀ n, 1 ≤ n → ∀ F : List (ℕ × ℕ) → ℕ, ∑ P ∈ D (n + 1), F P =
      ∑ Q ∈ D n, F (g 0 Q) + ∑ j ∈ Finset.range n, ∑ Q ∈ D n, F (g (j + 1) Q) := by
    intro n hn F
    obtain ⟨D', hm, hs⟩ := hSum n hn (D n) (hDm n hn)
    have e : D (n + 1) = D' := Finset.ext fun P => by rw [hDm (n + 1) (by omega), hm]
    rw [e, hs F, Finset.sum_range_succ', add_comm]
  have hcard : ∀ n, 1 ≤ n → (D n).card = n.factorial := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [hD1, Finset.card_singleton, Nat.factorial_one]
    | succ n hn ih =>
      have h := hRec n hn (fun _ => 1)
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h
      rw [h, ih, Nat.factorial_succ]
      ring
  -- the statistic: 1 when the first column is odd
  obtain ⟨wt, hwt⟩ : ∃ wt : List (ℕ × ℕ) → ℕ, ∀ P, wt P =
      if Odd ((P.head?.map Prod.snd).getD 0) then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hA : ∀ n, 1 ≤ n → a n = ∑ P ∈ D n, wt P := by
    intro n hn
    have e : {P : List (ℕ × ℕ) | IsDeco n P ∧ Odd ((P.head?.map Prod.snd).getD 0)} =
        (↑((D n).filter (fun P => Odd ((P.head?.map Prod.snd).getD 0))) :
          Set (List (ℕ × ℕ))) := by
      refine Set.ext fun P => ⟨fun h => ?_, fun h => ?_⟩
      · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(hDm n hn P).2 h.1, h.2⟩)
      · have h' := Finset.mem_filter.1 (Finset.mem_coe.1 h)
        exact ⟨(hDm n hn P).1 h'.1, h'.2⟩
    have e2 : a n = Set.ncard
        {P : List (ℕ × ℕ) | IsDeco n P ∧ Odd ((P.head?.map Prod.snd).getD 0)} := rfl
    rw [e2, e, Set.ncard_coe_finset, Finset.card_filter]
    exact Finset.sum_congr rfl (fun P _ => (hwt P).symm)
  have w0 : ∀ n Q, IsDeco n Q → wt (g 0 Q) + wt Q = 1 := by
    intro n Q hQ
    cases Q with
    | nil => exact absurd hQ (hD0 _)
    | cons c t =>
      obtain ⟨b, l⟩ := c
      have e1 : wt (g 0 ((b, l) :: t)) = if Odd (l + 1) then 1 else 0 := by
        calc wt (g 0 ((b, l) :: t)) = wt ((b, l + 1) :: up t) := by rw [hg0, hphi1]
          _ = _ := hwt _
      have e2 : wt ((b, l) :: t) = if Odd l then 1 else 0 := hwt _
      rw [e1, e2]
      by_cases h : Odd l <;> simp [h, Nat.odd_add_one]
  have wj : ∀ j Q, wt (g (j + 1) Q) = if Odd (j + 1) then 1 else 0 := by
    intro j Q
    calc wt (g (j + 1) Q) = wt ((0, j + 1) :: Q) := by rw [hg1 _ _ (Nat.le_add_left 1 j)]
      _ = _ := hwt _
  have hev : ∀ n, ∑ j ∈ Finset.range n, (if Odd (j + 1) then 1 else 0 : ℕ) = (n + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases h : Odd (n + 1)
      · rw [if_pos h]
        obtain ⟨k, hk⟩ := h
        omega
      · rw [if_neg h]
        rw [Nat.not_odd_iff_even] at h
        obtain ⟨k, hk⟩ := h
        omega
  have hE1 : ∀ k k' : ℕ, k' = k + 1 → 1 ≤ k → a k' + a k = k.factorial * (1 + k' / 2) := by
    intro k k' hk' hk
    subst hk'
    have h2 : ∑ Q ∈ D k, wt (g 0 Q) + ∑ Q ∈ D k, wt Q = k.factorial := by
      have h : ∀ Q ∈ D k, wt (g 0 Q) + wt Q = 1 := fun Q hQ => w0 k Q ((hDm k hk Q).1 hQ)
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul,
        mul_one, hcard k hk]
    have h3 : ∑ j ∈ Finset.range k, ∑ Q ∈ D k, wt (g (j + 1) Q) =
        k.factorial * ((k + 1) / 2) := by
      have h : ∀ j ∈ Finset.range k, ∑ Q ∈ D k, wt (g (j + 1) Q) =
          k.factorial * (if Odd (j + 1) then 1 else 0) := by
        intro j _
        rw [Finset.sum_congr rfl (fun Q _ => wj j Q), Finset.sum_const, smul_eq_mul,
          hcard k hk]
      rw [Finset.sum_congr rfl h, ← Finset.mul_sum, hev k]
    rw [hA (k + 1) (by omega), hA k hk, hRec k hk wt, h3, mul_add, mul_one]
    omega
  have hw1 : wt [(0, 1)] = 1 := (hwt _).trans (by simp)
  have ha1 : a 1 = 1 := by rw [hA 1 le_rfl, hD1, Finset.sum_singleton, hw1]
  have hZ : ∀ k k' : ℕ, k' = k + 1 → 1 ≤ k →
      (a k' : ℤ) = (k.factorial : ℤ) * (1 + ((k' / 2 : ℕ) : ℤ)) - (a k : ℤ) := by
    intro k k' hk' hk
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, hE1 k k' hk' hk, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
  have hf : ∀ k k' : ℕ, k' = k + 1 → (k'.factorial : ℤ) = (k' : ℤ) * (k.factorial : ℤ) := by
    intro k k' hk'
    subst hk'
    rw [Nat.factorial_succ, Nat.cast_mul]
  refine ⟨ha1, ?_, ?_, ?_⟩
  · have h := hE1 1 2 rfl le_rfl
    rw [ha1, Nat.factorial_one] at h
    omega
  · intro n hn
    have h1 := hZ (n - 1) n (by omega) (by omega)
    have h2 := hZ (n - 2) (n - 1) (by omega) (by omega)
    have f1 := hf (n - 2) (n - 1) (by omega)
    have e1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hq : (((n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) - 1 - ((n / 2 : ℕ) : ℤ) := by omega
    rw [h1, h2, f1, e1, hq]
    ring
  · intro n hn
    have h1 := hZ (n - 1) n (by omega) (by omega)
    have h2 := hZ (n - 2) (n - 1) (by omega) (by omega)
    have h3 := hZ (n - 3) (n - 2) (by omega) (by omega)
    have h4 := hZ (n - 4) (n - 3) (by omega) (by omega)
    have f1 := hf (n - 2) (n - 1) (by omega)
    have f2 := hf (n - 3) (n - 2) (by omega)
    have f3 := hf (n - 4) (n - 3) (by omega)
    have e1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have e2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    have e3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    have hqa : ((n / 2 : ℕ) : ℤ) = (((n - 2) / 2 : ℕ) : ℤ) + 1 := by omega
    have hqb : (((n - 1) / 2 : ℕ) : ℤ) = (((n - 3) / 2 : ℕ) : ℤ) + 1 := by omega
    have hqc : (((n - 2) / 2 : ℕ) : ℤ) = (n : ℤ) - 3 - (((n - 3) / 2 : ℕ) : ℤ) := by omega
    rw [h1, h2, h3, h4, f1, f2, f3, e1, e2, e3, hqa, hqb, hqc]
    ring
