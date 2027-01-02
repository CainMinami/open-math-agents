import OMAStatements.S_oeis_a289352

-- Problem: A289352: Irregular triangle read by rows: T(n,k) = the number of Dyck paths of semilength n with floor((n+2)/2) up movements in odd numbered positions and k returns to the x axis.
-- Upstream: statements/oeis-a289352.lean (declaration OMA.S_oeis_a289352.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)

/-!
Proof of the conjectured formula of OEIS A289352 (Roger Ford, 2017), together with the three
listed initial values. AI-assisted (Claude).

Method. Count suffixes of Dyck paths: `N L h x y r` is the number of step sequences of length `L`
which start at height `h`, never go below `0`, end at `0`, have `x` up steps at even indices and
`y` at odd indices, and have `r` up steps from height `0`. Splitting off the first step gives the
recurrence defining `N`, and the recurrence is solved by a two by two determinant of binomial
coefficients (theorem `key`), which satisfies it term by term by Pascal's rule.
-/

namespace OMA.P_oeis_a289352

open OMA.S_oeis_a289352

/-- Returns to height `0`, when starting from height `z`. -/
def R (z : ℤ) (p : List Bool) : ℕ :=
  Nat.count (fun i => p[i]? = some false ∧ z + height (p.take (i + 1)) = 0) p.length

/-- The suffix predicate. -/
def S (z x y r : ℤ) (p : List Bool) : Prop :=
  (∀ i : ℕ, 0 ≤ z + height (p.take i)) ∧ z + height p = 0 ∧ oddUps p = x ∧ oddUps p.tail = y ∧
    R z p = r + min z 1

/-- The number of suffixes, by the recurrence. -/
def N : ℕ → ℕ → ℤ → ℤ → ℤ → ℕ
  | 0, h, x, y, r => if h = 0 ∧ x = 0 ∧ y = 0 ∧ r = 0 then 1 else 0
  | L+1, 0, x, y, r => N L 1 y (x-1) (r-1)
  | L+1, h+1, x, y, r => N L (h+2) y (x-1) r + N L h y x r

theorem oddUps_cons (b : Bool) (q : List Bool) : oddUps (b :: q) = oddUps q.tail + b.toNat := by
  cases q <;> cases b <;> simp only [List.tail_cons, List.tail_nil] <;>
    simp [oddUps, List.range_succ_eq_map, List.filter_map, Function.comp_def, add_assoc]

theorem S_cons (z x y r : ℤ) (b : Bool) (q : List Bool) : S z x y r (b :: q) ↔ 0 ≤ z ∧
    S (z + if b then 1 else -1) y (x - b.toNat) (r - if b ∧ z = 0 then 1 else 0) q := by
  have h (l) : height (b :: l) = (if b then 1 else -1) + height l := by
    cases b <;> simp [height] <;> ring
  have h2 : R z (b :: q) =
      R (z + if b then 1 else -1) q + if b = false ∧ z = 1 then 1 else 0 := by
    have : z + -1 = 0 ↔ z = 1 := by omega
    unfold R
    rw [List.length_cons, Nat.count_succ']
    cases b <;> simp [h, ← add_assoc, this, show height [] = 0 from rfl]
  unfold S
  rw [← Nat.and_forall_add_one]
  simp only [List.take_zero, List.take_succ_cons, h, h2, oddUps_cons, List.tail_cons,
    ← add_assoc, show height [] = 0 from rfl]
  have h0 : (∀ i, 0 ≤ z + -1 + height (q.take i)) → 1 ≤ z := fun hz => by
    have := hz 0
    simp [height] at this
    omega
  cases b <;> simp <;> grind

theorem count (L : ℕ) : ∀ (h : ℕ) x y r,
    {p : List Bool | p.length = L ∧ S h x y r p}.ncard = N L h x y r := by
  induction L with
  | zero =>
    intro h x y r
    have : {p : List Bool | p.length = 0 ∧ S h x y r p} =
        {p | p = [] ∧ h = 0 ∧ x = 0 ∧ y = 0 ∧ r = 0} := by
      ext (_ | ⟨b, q⟩) <;> simp [S, height, oddUps, R] <;> omega
    rw [this, N]
    split_ifs <;> simp [*]
  | succ L ih =>
    intro h x y r
    have f (b) : {q : List Bool | q.length = L ∧ S h x y r (b :: q)}.Finite :=
      (List.finite_length_eq Bool L).subset fun _ => And.left
    have : {p : List Bool | p.length = L+1 ∧ S h x y r p} =
        List.cons true '' {q | q.length = L ∧ S h x y r (true :: q)} ∪
        List.cons false '' {q | q.length = L ∧ S h x y r (false :: q)} := by
      ext (_ | ⟨_|_, q⟩) <;> simp
    rw [this, Set.ncard_union_eq (Set.disjoint_image_image (by simp)) ((f _).image _)
        ((f _).image _),
      Set.ncard_image_of_injective _ List.cons_injective,
      Set.ncard_image_of_injective _ List.cons_injective]
    simp only [S_cons]
    cases h with
    | zero =>
      have : ∀ x y r q, ¬S (-1) x y r q := fun _ _ _ _ h => by simpa [height] using h.1 0
      rw [N, ← ih]
      simp [this]
    | succ h =>
      rw [N, ← ih, ← ih]
      simp [add_assoc, show (0:ℤ) ≤ h+1 by omega, show (h:ℤ)+1 ≠ 0 by omega]

theorem T_eq (n k : ℕ) (x y : ℤ) (hx : x = ((n+2)/2 : ℕ)) (hy : x + y = n) :
    T n k = N (2*n) 0 x y k := by
  rw [← count]
  unfold T
  congr 1
  ext p
  have ups : oddUps p + oddUps p.tail = p.count true := by
    induction p with
    | nil => rfl
    | cons b q ih => cases b <;> simp [oddUps_cons, ← ih] <;> omega
  have := List.count_true_add_count_false p
  have : R 0 p = returns p := by simp [R, returns, Nat.count, List.countP_eq_length_filter]
  simp only [Set.mem_ofPred_eq, S, IsDyck, Nat.cast_zero, this, zero_add]
  unfold height
  grind

/-- Binomial coefficient with integer arguments. -/
def B (a d : ℤ) : ℤ := if d < 0 then 0 else Ring.choose a d.toNat

theorem B_nat (n k : ℕ) : B n k = n.choose k := by simp [B, Ring.choose_natCast]

theorem B_neg (a d : ℤ) (h : d < 0) : B a d = 0 := if_pos h

theorem B_succ (a d : ℤ) : B (a+1) d = B a d + B a (d-1) := by
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg <;> cases n <;>
    simp [B, Ring.choose_succ_succ, add_comm] <;> split_ifs <;> omega

theorem B_symm (a b n : ℤ) (h : a + b = n) (hn : 0 ≤ n) : B n a = B n b := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  unfold B
  split_ifs <;> simp only [Ring.choose_natCast] <;> norm_cast
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · exact Nat.choose_symm_of_eq_add (by omega)

theorem N_neg (L : ℕ) : ∀ h x y r, r < 0 → N L h x y r = 0 := by
  induction L <;> intro h x y r hr
  · simp [N]; omega
  · cases h <;> simp (disch := omega) [N, *]

/-- The closed form for suffixes from even heights `2j` and odd heights `2j+1`. -/
theorem key (L : ℕ) : ∀ (j k : ℕ) (d e a c : ℤ), a = j+e+d-1 →
    ((L:ℤ) = 2*(e+d+k+j) → c = j+e+d+k-1 →
      (N L (2*j) (d+k) e k : ℤ) = B a d * B c e - B a (d-1) * B c (e-1)) ∧
    ((L:ℤ) = 2*(e+d+k+j)+1 → c = j+e+d+k →
      (N L (2*j+1) e (d+k) k : ℤ) = B a d * B c e - B a (d-1) * B c (e-1)) := by
  induction L with
  | zero =>
    intro j k d e a c ha
    refine ⟨fun hL hc => ?_, fun hL => by omega⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ | h : (d = 0 ∧ e = 0 ∧ j = 0 ∧ k = 0) ∨ (d < 0 ∨ e < 0) := by
      omega
    · simp [ha, hc, N, B]
    · rw [N, if_neg (by omega)]
      rcases h with h | h <;> simp (disch := omega) [B_neg]
  | succ L ih =>
    intro j k d e a c ha
    constructor
    · intro hL hc
      cases j with
      | zero =>
        rw [mul_zero, N]
        cases k with
        | zero =>
          obtain rfl : c = a := by omega
          rw [N_neg _ _ _ _ _ (by omega), B_symm d (e-1) c (by omega) (by omega),
            B_symm e (d-1) c (by omega) (by omega), Nat.cast_zero, mul_comm, sub_self]
        | succ k =>
          convert (ih 0 k d e a c ha).2 (by omega) (by omega) using 3 <;> omega
      | succ j =>
        obtain rfl : a = (j+e+d-1)+1 := by omega
        have h1 := (ih (j+1) k (d-1) e (j+e+d-1) c (by omega)).2 (by omega) (by omega)
        have h2 := (ih j k d e _ c rfl).2 (by omega) (by omega)
        rw [show 2*(j+1) = (2*j+1)+1 from rfl, N, B_succ, B_succ]
        push_cast at h1 ⊢
        linear_combination (norm := ring_nf) h1 + h2
    · intro hL hc
      obtain rfl : c = (j+e+d+k-1)+1 := by omega
      have h1 := (ih (j+1) k d (e-1) a (j+e+d+k-1) (by omega)).1 (by omega) (by omega)
      have h2 := (ih j k d e a _ ha).1 (by omega) rfl
      rw [N, B_succ, B_succ]
      push_cast at h1 ⊢
      linear_combination (norm := ring_nf) h1 + h2

end OMA.P_oeis_a289352

open OMA.S_oeis_a289352 OMA.P_oeis_a289352 in
theorem OMA.solution : type_of% @OMA.S_oeis_a289352.main := by
  refine ⟨T_eq 1 1 1 0 rfl rfl, T_eq 2 1 2 0 rfl rfl, T_eq 2 2 2 0 rfl rfl,
    fun n k hn hk hk2 => ?_⟩
  obtain ⟨e, he⟩ : ∃ e, (n-3)/2 = e := ⟨_, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m+k+1 := ⟨n-k-1, by omega⟩
  have h := (key (2*(m+k+1)) 0 k (m-e) (e+1) m (m+k) (by omega)).1 (by omega) (by omega)
  rw [B_symm _ e m (by omega) (by omega), B_symm (m-e-1) (e+1) m (by omega) (by omega),
    add_sub_cancel_right, ← Nat.cast_add, ← Nat.cast_add_one] at h
  simp only [B_nat, mul_zero] at h
  have h1 := Nat.choose_succ_right_eq (m+k) e
  have h2 := Nat.choose_succ_right_eq m e
  zify [show e ≤ m by omega, show e ≤ m+k by omega] at h1 h2
  rw [T_eq (m+k+1) k (m-e+k) (e+1) (by omega) (by omega),
    show (m+k+1-1)/2 = e+1 by omega, he, show m+k+1-1-k = m by omega, Nat.add_sub_cancel]
  push_cast at h ⊢
  field_simp
  have : (N (2*(m+k+1)) 0 (m-e+k) (e+1) k : ℤ) * (e+1) = (m+k).choose e * m.choose e * k := by
    linear_combination (e+1 : ℤ) * h + m.choose e * h1 - (m+k).choose e * h2
  exact_mod_cast this
