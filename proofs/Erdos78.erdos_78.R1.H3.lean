import OMAReductions.R_Erdos78_erdos_78_R1

-- Step Erdos78.erdos_78.R1.H3: hypothesis H3 of reduction Erdos78.erdos_78.R1
-- Credit: @vincentkoc
-- H3: (xs, u, v) ↦ (List.replicate (2 ^ Nat.size xs.length) true, u, v) is polynomial time.
-- A hand-built five-stack TM2 machine. The step-budget bookkeeping (`q0`) follows the
-- style of @adammcarter's padding machine for the strongly explicit variant.

namespace Erdos78R1Pad

open Turing BitstringEncoding

-- The machine. Stack 0 holds input and output; 1, 2 halve the element count, 3, 4 double
-- a unary counter. Labels: 0 read, 1 halve, 2 restore, 3 double, 4 restore and test, 5 write.

abbrev q2 := TM2.Stmt (fun _ : Fin 5 => Bool) (Fin 6) (Option Bool)

def q3 (k : Fin 5) (q : q2) : q2 := .pop k (fun _ o => o) q
def q4 (k : Fin 5) (b : Bool) (q : q2) : q2 := .push k (fun _ => b) q
def q5 (q₁ q₂ : q2) : q2 := .branch (fun v => v.isSome) q₁ q₂
def q1 (l : Fin 6) : q2 := .goto fun _ => l

def q6 : Fin 6 → q2 :=
  ![q3 0 <| .branch (fun v => v == some true)
      ((q3 0)^[5] <| q4 1 true <| q1 0) (q4 0 false <| q4 4 true <| q1 4),
    q3 1 <| q3 1 <| q5 (q4 2 true <| q1 1) (q1 2),
    q3 2 <| q5 (q4 1 true <| q1 2) (q1 3),
    q3 3 <| q5 (q4 4 true <| q4 4 true <| q1 3) (q1 4),
    q3 4 <| q5 (q4 3 true <| q1 4) (.peek 1 (fun _ o => o) <| q5 (q1 1) (q1 5)),
    q3 3 <| q5 (q4 0 false <| (q4 0 true)^[5] <| q1 5) (.load (fun _ => none) .halt)]

def q7 : FinTM2 := ⟨(0 : Fin 5), 0, fun _ => Bool, Fin 6, 0, Option Bool, none, q6⟩

def q8 (m : List Bool) (a b c d : ℕ) : Fin 5 → List Bool :=
  ![m, .replicate a true, .replicate b true, .replicate c true, .replicate d true]

def q9 (l : Option (Fin 6)) (v : Option Bool) (m : List Bool) (a b c d : ℕ) : q7.Cfg :=
  ⟨l, v, q8 m a b c d⟩

abbrev q29 (xs : List Bool) := delimit (bitEncode xs)

-- Reachability within a step budget.

def q0 (a : q7.Cfg) (b : Option q7.Cfg) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind q7.step)^[n] (some a) = b

lemma q10 {l v} {S T : Fin 5 → List Bool} (h : ∀ k, S k = T k := by intro k; fin_cases k <;> rfl) :
    some (⟨l, v, S⟩ : q7.Cfg) = some ⟨l, v, T⟩ := by rw [funext h]

lemma q12 {a b c m n p} (h : q0 a (some b) m) (h' : q0 b c n) (hp : m + n ≤ p) : q0 a c p := by
  obtain ⟨i, hi, e⟩ := h
  obtain ⟨j, hj, e'⟩ := h'
  exact ⟨j + i, by omega, by rw [Function.iterate_add_apply, e, e']⟩

-- A loop moving `n` items, adding `k` to the accumulator `j` each time.

lemma q14 (f : Option Bool → ℕ → ℕ → q7.Cfg) (g : ℕ → q7.Cfg) (k : ℕ) (v n j)
    (h0 : ∀ v j, q7.step (f v 0 j) = some (g j) := by exact fun _ _ => q10)
    (h1 : ∀ v n j, q7.step (f v (n + 1) j) = some (f (some true) n (j + k)) := by
      exact fun _ _ _ => q10) :
    q0 (f v n j) (some (g (j + k * n))) (n + 1) := by
  induction n generalizing v j with
  | zero => exact ⟨1, le_rfl, h0 v j⟩
  | succ n ih =>
    rw [show j + k * (n + 1) = j + k + k * n by ring]
    exact q12 ⟨1, le_rfl, h1 v n j⟩ (ih _ _) (by omega)

-- The phases: reading, halving, the doubling rounds.

lemma q15 (t xs : List Bool) (a : ℕ) (v) :
    q0 (q9 (some 0) v (q29 xs ++ t) a 0 0 0)
      (some (q9 (some 4) (some false) (false :: t) (xs.length + a) 0 0 1)) (xs.length + 1) := by
  induction xs generalizing v a with
  | nil =>
    rw [List.length_nil, zero_add]
    exact ⟨1, le_rfl, q10⟩
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_right_comm _ 1 a]
    exact q12 ⟨1, le_rfl, q10⟩ (ih (a + 1) _) (by omega)

lemma q16 (m : List Bool) (c n j : ℕ) (v) :
    q0 (q9 (some 1) v m n j c 0) (some (q9 (some 2) none m 0 (j + n / 2) c 0)) (n / 2 + 1) := by
  induction n using Nat.twoStepInduction generalizing j v with
  | zero => exact ⟨1, le_rfl, q10⟩
  | one => exact ⟨1, le_rfl, q10⟩
  | more n ih _ =>
    rw [show j + (n + 2) / 2 = j + 1 + n / 2 by omega]
    exact q12 ⟨1, le_rfl, q10⟩ (ih (j + 1) _) (by omega)

lemma q17 (m : List Bool) (a d : ℕ) (v) :
    q0 (q9 (some 4) v m a 0 0 d) (some (q9 (some 5) none m 0 0 (d * 2 ^ a.size) 0))
      ((a.size + 1) * (a + 3 * (d * 2 ^ a.size) + 6)) := by
  induction a using Nat.strong_induction_on generalizing d v with
  | _ a ih =>
    rcases a with _ | a
    · have h := q14 (fun v n j => q9 (some 4) v m 0 0 j n)
        (fun j => q9 (some 5) none m 0 0 j 0) 1 v d 0
      rw [zero_add, one_mul] at h
      simp
      exact q12 h ⟨0, le_rfl, rfl⟩ (by omega)
    · have hs : (a + 1).size = ((a + 1) / 2).size + 1 := by
        have := Nat.size_bit (b := (a + 1).bodd) (n := (a + 1).div2)
        rw [Nat.bit_bodd_div2, Nat.div2_val] at this
        exact this a.succ_ne_zero
      have h1 := q14 (fun v n j => q9 (some 4) v m (a + 1) 0 j n)
        (fun j => q9 (some 1) (some true) m (a + 1) 0 j 0) 1 v d 0
      have h2 := q16 m d (a + 1) 0 (some true)
      have h3 := q14 (fun v n j => q9 (some 2) v m j n d 0)
        (fun j => q9 (some 3) none m j 0 d 0) 1 none ((a + 1) / 2) 0
      have h4 := q14 (fun v n j => q9 (some 3) v m ((a + 1) / 2) 0 n j)
        (fun j => q9 (some 4) none m ((a + 1) / 2) 0 0 j) 2 none d 0
      simp only [zero_add, one_mul] at h1 h2 h3 h4
      rw [hs, pow_succ', ← mul_assoc, mul_comm d]
      refine q12 (q12 (q12 (q12 h1 h2 le_rfl) h3 le_rfl) h4 le_rfl)
        (ih ((a + 1) / 2) (by omega) (2 * d) none) ?_
      have : d ≤ d * 2 ^ ((a + 1) / 2).size := Nat.le_mul_of_pos_right _ (by positivity)
      nlinarith [Nat.mul_le_mul_left (((a + 1) / 2).size + 1) (Nat.div_le_self (a + 1) 2),
        Nat.div_mul_le_self (a + 1) 2]

end Erdos78R1Pad

open Erdos78R1Pad Turing BitstringEncoding in
theorem OMA.solution : OMA.R_Erdos78_erdos_78_R1.H3 :=
  ⟨⟨⟨q7, .refl _, .refl _⟩, 7 * (Polynomial.X + 2) ^ 2, fun ⟨xs, r⟩ => Classical.choice (by
    erw [List.map_id, List.map_id]
    let t := bitEncode r
    have hl : xs.length ≤ (q29 xs ++ t).length := by
      induction xs with
      | nil => exact Nat.zero_le _
      | cons b xs ih =>
        show xs.length + 1 ≤ (q29 xs ++ t).length + 6
        omega
    have h2 := q17 (false :: t) xs.length 1 (some false)
    rw [one_mul] at h2
    have h3 := q14 (fun v n j => q9 (some 5) v (q29 (.replicate j true) ++ t) 0 0 n 0)
      (fun j => haltList q7 (q29 (.replicate j true) ++ t)) 1 none (2 ^ xs.length.size) 0
    rw [one_mul, zero_add] at h3
    obtain ⟨n, hn, e⟩ := q12 (q12 (q15 t xs 0 none) h2 le_rfl) h3 le_rfl
    have h0 : initList q7 (q29 xs ++ t) = q9 (some 0) none (q29 xs ++ t) 0 0 0 0 :=
      Option.some.inj q10
    refine ⟨⟨⟨n, h0 ▸ e⟩, hn.trans (le_trans (b := 7 * (xs.length + 2) ^ 2) ?_ ?_)⟩⟩
    · have hs : xs.length.size ≤ xs.length := Nat.size_le.2 Nat.lt_two_pow_self
      have hP : 2 ^ xs.length.size ≤ 2 * xs.length + 1 := by
        rcases h : xs.length.size with _ | k
        · simp
        · have := Nat.lt_size.1 (show k < xs.length.size by omega)
          rw [pow_succ]
          omega
      nlinarith [Nat.mul_le_mul (show xs.length.size + 1 ≤ xs.length + 1 by omega)
        (show xs.length + 3 * 2 ^ xs.length.size + 6 ≤ 7 * xs.length + 9 by omega)]
    · simp
      gcongr
      exact hl)⟩⟩
