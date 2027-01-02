import OMAReductions.R_oeis_a094913_R1

/-!
A directed de Bruijn graph has a vertex for every word of length `k` and
an edge for every word of length `k + 1`. A trail with `m` edges is recorded
here as a bit sequence whose first `m` windows of length `k + 1` are distinct.
A trail with unused edges can be extended by one edge, rotating it first if it
is closed and its endpoint is exhausted. An Euler trail in order `k - 1` yields
a path through all vertices in order `k`. The resulting word contains all
length-`k` factors and has distinct length-`k + 1` windows. This attains the
upper bound at every factor length.

The de Bruijn construction is from Flaxman, Harrow and Sorkin,
“Strings with Maximally Many Distinct Subsequences and Substrings,”
The Electronic Journal of Combinatorics 11 (2004), R8, Theorem 8.
-/

/-- The window of length `l` at position `i`. -/
def OMA.win (f : ℕ → Bool) (i l : ℕ) : Fin l → Bool := fun j => f (i + j)

lemma OMA.win_succ (f : ℕ → Bool) (i k : ℕ) :
    win f i (k+1) = Fin.snoc (win f i k) (f (i+k)) := by
  ext j; induction j using Fin.lastCases <;> simp [win]

/-- Appending an unused edge. -/
lemma OMA.win_app {k m : ℕ} {f : ℕ → Bool} {b : Bool}
    (h : Set.InjOn (win f · (k+1)) (Set.Iio m))
    (hb : ∀ i < m, win f i (k+1) ≠ Fin.snoc (win f m k) b) :
    ∃ g, Set.InjOn (win g · (k+1)) (Set.Iio (m+1)) ∧ ∀ i ≤ m, win g i k = win f i k := by
  let g := Function.update f (m+k) b
  have hg : ∀ i l, i + l ≤ m + k → win g i l = win f i l := fun i l hl =>
    funext fun j => Function.update_of_ne (by have := j.isLt; omega) _ _
  have hm : win g m (k+1) = Fin.snoc (win f m k) b := by
    rw [win_succ, hg m k le_rfl, show g (m+k) = b from Function.update_self ..]
  refine ⟨g, ?_, fun i hi => hg i k (by omega)⟩
  rw [show Set.Iio (m+1) = _ from Order.Iio_succ_eq_insert m, Set.injOn_insert (show m ∉ Set.Iio m from lt_irrefl m)]
  refine ⟨h.congr fun i (hi : i < m) => (hg i _ (by omega)).symm, fun ⟨i, (hi : i < m), e⟩ => ?_⟩
  exact hb i hi ((hg i _ (by omega)).symm.trans (e.trans hm))

/-- A trail with unused edges gets longer and keeps its vertices. -/
lemma OMA.win_step {k m : ℕ} {f : ℕ → Bool}
    (h : Set.InjOn (win f · (k+1)) (Set.Iio m)) (hm : m < 2^(k+1)) :
    ∃ g, Set.InjOn (win g · (k+1)) (Set.Iio (m+1)) ∧ ∀ i ≤ m, ∃ j ≤ m, win g j k = win f i k := by
  by_cases hA : ∃ b, ∀ i < m, win f i (k+1) ≠ Fin.snoc (win f m k) b
  · obtain ⟨b, hb⟩ := hA
    obtain ⟨g, hg, e⟩ := win_app h hb
    exact ⟨g, hg, fun i hi => ⟨i, hi, e i hi⟩⟩
  push Not at hA
  obtain ⟨i, hi, ei⟩ := hA false
  obtain ⟨j, hj, ej⟩ := hA true
  have hc : win f m k = win f 0 k := by
    by_contra h0
    have key : ∀ p q, p ≤ m → q ≤ m → win f p k = win f m k → win f q k = win f m k →
        f (p-1) = f (q-1) → p = q := fun p q hpm hqm ep eq e => by
      have pos : ∀ r, win f r k = win f m k → 0 < r := fun r er =>
        Nat.pos_of_ne_zero fun c => h0 (er.symm.trans (by rw [c]))
      have hp := pos p ep
      have hq := pos q eq
      have cons : ∀ r, 0 < r → win f (r-1) (k+1) = Fin.cons (f (r-1)) (win f r k) := fun r hr => by
        ext t
        induction t using Fin.cases with
        | zero => simp [win]
        | succ t => exact congrArg f (by simp; omega)
      have := h (show p-1 < m by omega) (show q-1 < m by omega)
        (show win f (p-1) (k+1) = win f (q-1) (k+1) by rw [cons p hp, cons q hq, e, ep, eq])
      omega
    have vi : win f i k = win f m k := (congrArg Fin.init ei).trans (Fin.init_snoc ..)
    have vj : win f j k = win f m k := (congrArg Fin.init ej).trans (Fin.init_snoc ..)
    have hij : i ≠ j := fun c => by
      subst c
      simpa using congrFun (ei.symm.trans ej) (Fin.last k)
    rcases (by decide : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c) (f (i-1)) (f (j-1)) (f (m-1))
      with e | e | e
    · exact hij (key i j hi.le hj.le vi vj e)
    · exact hi.ne (key i m hi.le le_rfl vi rfl e)
    · exact hj.ne (key j m hj.le le_rfl vj rfl e)
  have : ∃ p < m, ∃ b, ∀ i < m, win f i (k+1) ≠ Fin.snoc (win f p k) b := by
    by_contra! hB
    replace hB : ∀ p ≤ m, ∀ b, ∃ i < m, win f i (k+1) = Fin.snoc (win f p k) b := fun p hp => by
      rcases hp.lt_or_eq with hp | rfl
      exacts [hB p hp, hA]
    have reach : ∀ g, win g 0 k = win f 0 k → ∀ t, ∃ p ≤ m, win f p k = win g t k := by
      intro g hg t
      induction t with
      | zero => exact ⟨0, Nat.zero_le _, hg.symm⟩
      | succ t ih =>
        obtain ⟨p, hp, e⟩ := ih
        obtain ⟨i, hi, ei⟩ := hB p hp (g (t+k))
        rw [e, ← win_succ] at ei
        refine ⟨i+1, hi, funext fun j => ?_⟩
        show f (i+1+j) = g (t+1+j)
        rw [add_right_comm i, add_right_comm t]
        exact congrFun ei j.succ
    have all : (Finset.univ : Finset (Fin (k+1) → Bool)) ⊆
        (Finset.range m).image (win f · (k+1)) := fun x _ => by
      let g := fun i => if i < k then f i else x (Fin.ofNat (k+1) (i-k))
      obtain ⟨p, hp, e⟩ := reach g (funext fun j => by simp [win, g]) k
      obtain ⟨i, hi, ei⟩ := hB p hp (g (k+k))
      rw [e, ← win_succ] at ei
      exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, ei.trans (funext fun j => by simp [win, g])⟩
    have := (Finset.card_le_card all).trans Finset.card_image_le
    simp at this
    omega
  obtain ⟨p, hp, b, hb⟩ := this
  have per : ∀ i < m+k, f (i % m) = f i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hik
      rcases lt_or_ge i m with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]
      · have e := congrFun hc ⟨i-m, by omega⟩
        simp [win, Nat.add_sub_cancel' hge] at e
        rw [Nat.mod_eq_sub_mod hge, ih _ (by omega) (by omega), e]
  let g := fun i => f ((p + i) % m)
  have rot : ∀ i l, l ≤ k+1 → win g i l = win f ((p+i) % m) l := fun i l hl => funext fun t => by
    have := t.isLt
    have := Nat.mod_lt (p+i) (show 0 < m by omega)
    show f ((p + (i + t)) % m) = f ((p+i) % m + t)
    rw [← per ((p+i) % m + t) (by omega), Nat.mod_add_mod, add_assoc]
  have inj : Set.InjOn (win g · (k+1)) (Set.Iio m) := fun i hi j hj e => by
    simp only [rot _ _ le_rfl] at e
    have := h (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' p this) hi hj
  obtain ⟨g', hg', e'⟩ := win_app inj (b := b) fun i _ => by
    rw [rot _ _ le_rfl, rot m _ (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hp]
    exact hb _ (Nat.mod_lt _ (by omega))
  refine ⟨g', hg', fun t ht => ⟨(t + (m - p)) % m, (Nat.mod_lt _ (by omega)).le, ?_⟩⟩
  rw [e' _ (Nat.mod_lt _ (by omega)).le, rot _ _ (by omega), Nat.add_mod_mod,
    show p + (t + (m - p)) = t + m by omega, Nat.add_mod_right]
  refine funext fun s => ?_
  have := s.isLt
  have := Nat.mod_lt t (show 0 < m by omega)
  show f (t % m + s) = f (t + s)
  rw [← per (t % m + s) (by omega), Nat.mod_add_mod, per (t + s) (by omega)]

lemma OMA.win_grow {k n m : ℕ} {f : ℕ → Bool}
    (h0 : Set.InjOn (win f · (k+1)) (Set.Iio n)) (h : n ≤ m) (hm : m ≤ 2^(k+1)) :
    ∃ g, Set.InjOn (win g · (k+1)) (Set.Iio m) ∧ ∀ i ≤ n, ∃ j ≤ m, win g j k = win f i k := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨f, h0, fun i hi => ⟨i, hi, rfl⟩⟩
  | succ m _ ih =>
    obtain ⟨g, hg, hv⟩ := ih (by omega)
    obtain ⟨g', hg', hv'⟩ := win_step hg (by omega)
    refine ⟨g', hg', fun i hi => ?_⟩
    obtain ⟨j, hj, e⟩ := hv i hi
    obtain ⟨j', hj', e'⟩ := hv' j hj
    exact ⟨j', by omega, e'.trans e⟩

/-- A path through all vertices, from an Euler trail of order one less. -/
lemma OMA.win_ham (k : ℕ) : ∃ f, Set.InjOn (win f · (k+1)) (Set.Iio (2^k-1)) ∧
    ∀ v : Fin k → Bool, ∃ i ≤ 2^k-1, win f i k = v := by
  cases k with
  | zero => exact ⟨fun _ => false, by simp, fun v => ⟨0, Nat.zero_le _, Subsingleton.elim _ _⟩⟩
  | succ k =>
    obtain ⟨f, hf, -⟩ := win_grow (k := k) (n := 0) (f := fun _ => false) (by simp) (Nat.zero_le _) le_rfl
    refine ⟨f, fun i (hi : i < _) j (hj : j < _) e =>
      hf (show i < 2^(k+1) by omega) (show j < 2^(k+1) by omega) (congrArg Fin.init e), fun v => ?_⟩
    have : (Finset.range (2^(k+1))).image (win f · (k+1)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn (by simpa using hf)]; simp)
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 (this ▸ Finset.mem_univ v)
    exact ⟨i, by simp at hi; omega, e⟩

theorem OMA.solution : OMA.R_oeis_a094913_R1.H1 :=
  by
  intro n
  have h : ∃ k, n < 2^(k+1)+k := ⟨n, by have := (n+1).lt_two_pow_self; omega⟩
  obtain ⟨k, up, low⟩ : ∃ k, n < 2^(k+1)+k ∧ 2^k+k ≤ n+1 := by
    refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
    rcases e : Nat.find h with _ | j
    · simp
    · have := Nat.find_min h (show j < Nat.find h by omega)
      omega
  have := k.one_le_two_pow
  obtain ⟨f0, h0, v0⟩ := win_ham k
  obtain ⟨f, hf, hv⟩ := win_grow h0 (show 2^k-1 ≤ n-k by omega) (by omega)
  have visit : ∀ v : Fin k → Bool, ∃ i ≤ n-k, win f i k = v := fun v => by
    obtain ⟨i, hi, e⟩ := v0 v
    obtain ⟨j, hj, e'⟩ := hv i hi
    exact ⟨j, hj, e'.trans e⟩
  refine ⟨fun i => f i, ?_⟩
  let S := fun l => (Finset.range (n-l+1)).image fun i => List.ofFn (win f i l)
  have len : ∀ l, ∀ x ∈ S l, x.length = l := by simp [S]
  calc _ ≤ ∑ l ∈ Finset.Icc 1 n, (S l).card := Finset.sum_le_sum fun l hl => ?_
    _ = ((Finset.Icc 1 n).biUnion S).card := (Finset.card_biUnion fun a _ b _ hab =>
          Finset.disjoint_left.2 fun x ha hb => hab (len a x ha ▸ len b x hb)).symm
    _ ≤ _ := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ ((List.ofFn fun i : Fin n => f i).sublists.finite_toSet.subset
        fun v hv => List.mem_sublists.2 hv.2.sublist)
      intro x hx
      simp [S] at hx
      obtain ⟨l, ⟨h1, h2⟩, i, hi, rfl⟩ := hx
      refine ⟨by simp; omega, ?_⟩
      have : List.ofFn (win f i l) = ((List.ofFn fun i : Fin n => f i).drop i).take l := by
        apply List.ext_getElem
        · simp; omega
        · simp [win]
      rw [this]
      exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  rcases le_or_gt l k with hlk | hlk
  · refine (min_le_left _ _).trans ?_
    have : (Finset.univ : Finset (Fin l → Bool)).image List.ofFn ⊆ S l := fun x hx => by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨z, rfl⟩ := (Fin.castLE_injective hlk).surjective_comp_right y
      obtain ⟨i, hi, rfl⟩ := visit z
      exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
    simpa [Finset.card_image_of_injective _ List.ofFn_injective] using Finset.card_le_card this
  · refine (min_le_right _ _).trans_eq ?_
    have := (Finset.mem_Icc.1 hl).2
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    simp at hi hj
    exact hf (show i < n-k by omega) (show j < n-k by omega)
      (congrArg (· ∘ Fin.castLE (show k+1 ≤ l by omega)) (List.ofFn_injective e))
