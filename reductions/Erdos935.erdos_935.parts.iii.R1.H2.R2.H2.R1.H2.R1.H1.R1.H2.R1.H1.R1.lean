import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
Bennett-Walsh first-index Pell descent and cubic quotient elimination.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open scoped Classical

/-- On positive Pell coordinates the subtraction is exact. -/
private def T (X : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => X
  | n + 2 => 2 * X * T X (n + 1) - T X n

/-- The coprime case of the odd prime step. -/
def H1 : Prop :=
  ∀ b p u v : ℕ, 1 < b → Squarefree b → p.Prime → 5 ≤ p → Odd p →
    0 < u → 0 < v →
    ∀ f : ℕ → ℕ, f 0 = 1 → f 1 = b * u^2 →
      (∀ i, f (i + 2) + f i = 2 * (b * u^2) * f (i + 1)) →
      f p ≠ (b * u^2) * v^2

/-- The prime shared by the two factors of the square. -/
def H2 : Prop :=
  ∀ b p u v : ℕ, 1 < b → Squarefree b → p.Prime → 5 ≤ p → Odd p →
    0 < u → 0 < v →
    ∀ f : ℕ → ℕ, f 0 = 1 → f 1 = b * (p * u^2) →
      (∀ i, f (i + 2) + f i = 2 * (b * (p * u^2)) * f (i + 1)) →
      f p ≠ (b * (p * u^2)) * (p * v^2)

/- Multiplication, conjugation and descent in the positive cone. -/

private def zmulD (d : ℤ) (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 + d * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

private def conjD (u : ℤ × ℤ) : ℤ × ℤ := (u.1, -u.2)

lemma undo {d : ℤ} {u : ℤ × ℤ} (h : u.1^2 = 1 + d * u.2^2) (v : ℤ × ℤ) :
    zmulD d u (zmulD d (conjD u) v) = v := by
  apply Prod.ext
  · dsimp only [zmulD, conjD]
    linear_combination v.1 * h
  · dsimp only [zmulD, conjD]
    linear_combination v.2 * h

private def toZ (u : ℕ × ℕ) : ℤ × ℤ := (u.1, u.2)

private def mulD (d : ℕ) (u v : ℕ × ℕ) : ℕ × ℕ :=
  (u.1 * v.1 + d * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

private def Sol (d : ℕ) (u : ℕ × ℕ) : Prop := u.1^2 = 1 + d * u.2^2

lemma sol_mul {d : ℕ} {u : ℕ × ℕ} (hu : Sol d u) (v : ℕ × ℕ) :
    Sol d (mulD d u v) ↔ Sol d v := by
  unfold Sol at *
  have e : (mulD d u v).1^2 + d * v.2^2 = v.1^2 + d * (mulD d u v).2^2 := by
    dsimp only [mulD]
    calc
      _ = u.1^2 * v.1^2 + 2*u.1*v.1*d*u.2*v.2 + d*v.2^2*(1 + d*u.2^2) := by ring
      _ = v.1^2 + d*u.2^2*v.1^2 + 2*u.1*v.1*d*u.2*v.2 + d*v.2^2*u.1^2 := by
        rw [hu]
        ring
      _ = _ := by ring
  omega

lemma sol_pos {d : ℕ} {u : ℕ × ℕ} (hu : Sol d u) : 0 < u.1 := by
  unfold Sol at hu
  by_contra! h
  rw [show u.1 = 0 by omega] at hu
  omega

lemma sq_reflect {a b : ℕ} (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra! lt
  have s := Nat.pow_le_pow_left (show b+1 ≤ a from lt) 2
  nlinarith only [s, h, Nat.zero_le b]

lemma divide_sol {d : ℕ} {u v : ℕ × ℕ} (hd : 1 < d) (hu : Sol d u)
    (hv : Sol d v) (h : u.1 ≤ v.1) (hu1 : 1 < u.1) :
    ∃ w, Sol d w ∧ w.1 < v.1 ∧ mulD d u w = v := by
  have eu : u.1^2 = 1 + d * u.2^2 := hu
  have ev : v.1^2 = 1 + d * v.2^2 := hv
  have hy : u.2 ≤ v.2 := by
    by_contra! bad
    have lt : v.2^2 < u.2^2 := lt_of_not_ge (fun e => bad.not_ge (sq_reflect e))
    have dlt := Nat.mul_lt_mul_of_pos_left lt (show 0 < d by omega)
    have xle := Nat.pow_le_pow_left h 2
    omega
  have hx : d * u.2 * v.2 ≤ u.1 * v.1 := by
    have e : (u.1 * v.1)^2 = (d * u.2 * v.2)^2 + (1 + d * (u.2^2 + v.2^2)) := by
      rw [mul_pow, eu, ev]
      ring
    apply sq_reflect
    rw [e]
    exact Nat.le_add_right _ _
  have hw : u.2 * v.1 ≤ u.1 * v.2 := by
    have e : (u.2 * v.1)^2 ≤ (u.1 * v.2)^2 := by
      rw [mul_pow, mul_pow, ev, eu]
      nlinarith only [Nat.pow_le_pow_left hy 2]
    exact sq_reflect e
  let s := zmulD (d : ℤ) (conjD (toZ u)) (toZ v)
  have hs : 0 ≤ s.1 ∧ 0 ≤ s.2 := by
    have a : (d : ℤ) * u.2 * v.2 ≤ (u.1 : ℤ) * v.1 := by exact_mod_cast hx
    have c : (u.2 : ℤ) * v.1 ≤ (u.1 : ℤ) * v.2 := by exact_mod_cast hw
    dsimp only [s, zmulD, conjD, toZ]
    constructor <;> linarith
  let w : ℕ × ℕ := (s.1.toNat, s.2.toNat)
  have ez : toZ w = s := by
    apply Prod.ext
    · exact Int.toNat_of_nonneg hs.1
    · exact Int.toNat_of_nonneg hs.2
  have huZ : (toZ u).1^2 = 1 + (d : ℤ) * (toZ u).2^2 := by
    dsimp only [toZ]
    exact_mod_cast eu
  have recZ : zmulD d (toZ u) (toZ w) = toZ v := by
    rw [ez]
    exact undo huZ (toZ v)
  have recN : mulD d u w = v := by
    have h₁ := congrArg Prod.fst recZ
    have h₂ := congrArg Prod.snd recZ
    dsimp only [zmulD, toZ] at h₁ h₂
    apply Prod.ext
    · dsimp only [mulD]
      exact_mod_cast h₁
    · dsimp only [mulD]
      exact_mod_cast h₂
  have sw := (sol_mul hu w).mp (recN.symm ▸ hv : Sol d (mulD d u w))
  refine ⟨w, sw, ?_, recN⟩
  have lt := Nat.mul_lt_mul_of_pos_right hu1 (sol_pos sw)
  rw [one_mul] at lt
  rw [← recN]
  dsimp only [mulD]
  omega

private def pw (d : ℕ) (u : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => mulD d u (pw d u n)

private def coord (d : ℕ) (u : ℕ × ℕ) (n : ℕ) : ℕ := (pw d u n).1

lemma pw_add (d : ℕ) (u : ℕ × ℕ) (m n : ℕ) :
    pw d u (m + n) = mulD d (pw d u m) (pw d u n) := by
  induction m with
  | zero => simp [pw, mulD]
  | succ m ih =>
    rw [Nat.succ_add]
    change mulD d u (pw d u (m+n)) = mulD d (mulD d u (pw d u m)) (pw d u n)
    rw [ih]
    apply Prod.ext <;> dsimp only [mulD] <;> ring

lemma pw_sol {d : ℕ} {u : ℕ × ℕ} (hu : Sol d u) (n : ℕ) : Sol d (pw d u n) := by
  induction n with
  | zero => simp [pw, Sol]
  | succ n ih => exact (sol_mul hu (pw d u n)).mpr ih

lemma coord_strict {d : ℕ} {u : ℕ × ℕ} (hu : Sol d u) (h : 1 < u.1) :
    StrictMono (coord d u) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have a := Nat.mul_lt_mul_of_pos_right h (sol_pos (pw_sol hu n))
  rw [one_mul] at a
  change (pw d u n).1 < u.1 * (pw d u n).1 + d * u.2 * (pw d u n).2
  omega

private structure First (d : ℕ) (u : ℕ × ℕ) : Prop where
  sol : Sol d u
  large : 1 < u.1
  pos : 0 < u.2
  least : ∀ v, Sol d v → 0 < v.2 → u.1 ≤ v.1

lemma fundamental {d t y : ℕ} (hd : 1 < d) (hy : 0 < y) (ht : t^2 = 1 + d*y^2) :
    ∃ u, First d u := by
  have ex : ∃ x : ℕ, ∃ w : ℕ, 0 < w ∧ x^2 = 1 + d*w^2 := ⟨t, y, hy, ht⟩
  obtain ⟨w, hw, e⟩ := Nat.find_spec ex
  refine ⟨(Nat.find ex, w), e, ?_, hw, ?_⟩
  · change 1 < Nat.find ex
    have hp := Nat.mul_pos (show 0 < d by omega) (show 0 < w^2 by positivity)
    by_contra! le
    have upper := Nat.pow_le_pow_left le 2
    rw [e] at upper
    omega
  · intro v hv hv2
    apply Nat.find_min' ex
    exact ⟨v.2, hv2, hv⟩

lemma generated {d : ℕ} {u : ℕ × ℕ} (hd : 1 < d) (h : First d u) (n : ℕ) :
    ∀ v, Sol d v → v.1 = n → ∃ k, pw d u k = v := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v hv en
    by_cases h0 : v.2 = 0
    · have e := hv
      unfold Sol at e
      rw [h0] at e
      have e1 : v.1 = 1 := by
        have eq : v.1^2 = 1^2 := by simpa using e
        exact Nat.le_antisymm (sq_reflect eq.le) (sq_reflect eq.ge)
      exact ⟨0, Prod.ext e1.symm h0.symm⟩
    obtain ⟨w, sw, lt, eq⟩ := divide_sol hd h.sol hv
      (h.least v hv (Nat.pos_of_ne_zero h0)) h.large
    obtain ⟨k, hk⟩ := ih w.1 (lt.trans_eq en) w sw rfl
    exact ⟨k + 1, by rw [pw, hk, eq]⟩

lemma unique_index {d : ℕ} {u : ℕ × ℕ} (hd : 1 < d) (h : First d u)
    (v : ℕ × ℕ) (hv : Sol d v) (hy : 0 < v.2) :
    ∃! k, 0 < k ∧ pw d u k = v := by
  obtain ⟨k, hk⟩ := generated hd h v.1 v hv rfl
  refine ⟨k, ⟨?_, hk⟩, ?_⟩
  · by_contra! he
    rw [show k = 0 by omega, pw] at hk
    rw [← hk] at hy
    exact (Nat.lt_irrefl 0) hy
  · intro j hj
    apply (coord_strict h.sol h.large).injective
    exact congrArg Prod.fst (hj.2.trans hk.symm)

/- The trace identity controls both the index lattice and the recurrence. -/

private structure TraceSeq (x : ℕ → ℕ) : Prop where
  start : x 0 = 1
  strict : StrictMono x
  trace : ∀ i j, x (i + j + j) + x i = 2 * x j * x (i + j)

lemma coord_trace {d : ℕ} {u : ℕ × ℕ} (h : First d u) : TraceSeq (coord d u) := by
  refine ⟨rfl, coord_strict h.sol h.large, ?_⟩
  intro i j
  have e := pw_sol h.sol j
  unfold Sol at e
  unfold coord
  rw [pw_add d u (i + j) j, pw_add d u i j]
  dsimp only [mulD]
  generalize (pw d u i).1 = a
  generalize (pw d u i).2 = b
  generalize (pw d u j).1 = c at e ⊢
  generalize (pw d u j).2 = f at e ⊢
  calc
    _ = a * (c^2 + 1 + d*f^2) + 2*d*b*f*c := by ring
    _ = _ := by rw [add_assoc (c^2) 1, ← e]; ring

variable {x : ℕ → ℕ}

lemma TraceSeq.pos (s : TraceSeq x) (i : ℕ) : 0 < x i := by
  have h := s.strict.monotone (Nat.zero_le i)
  rw [s.start] at h
  omega

lemma TraceSeq.double (s : TraceSeq x) (i : ℕ) : x (2*i) + 1 = 2 * x i ^ 2 := by
  simpa only [zero_add, s.start, two_mul i, pow_two, mul_assoc] using s.trace 0 i

lemma TraceSeq.double_coprime (s : TraceSeq x) {b i : ℕ} (h : b ∣ x (2*i)) :
    Nat.gcd b (x i) = 1 := by
  have ha := (Nat.gcd_dvd_left b (x i)).trans h
  have hb : Nat.gcd b (x i) ∣ 2 * x i ^ 2 :=
    dvd_mul_of_dvd_right (dvd_pow (Nat.gcd_dvd_right b (x i)) (by decide : 2 ≠ 0)) _
  rw [← s.double] at hb
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_left ha).mp (by rwa [add_comm]))

lemma TraceSeq.compose (s : TraceSeq x) (r n : ℕ) : x (r*n) = T (x r) n := by
  suffices x (r*n) = T (x r) n ∧ x (r*(n+1)) = T (x r) (n+1) from this.1
  induction n with
  | zero => simp [s.start, T]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have e := s.trace (r*n) r
    rw [show r*n + r = r*(n+1) by ring, show r*(n+1) + r = r*(n+2) by ring,
      ih.1, ih.2] at e
    change x (r*(n+2)) = 2 * x r * T (x r) (n+1) - T (x r) n
    omega

/-- Odd multiples, recorded with an explicit nonnegative half-difference. -/
private def OM (r j : ℕ) : Prop := ∃ n : ℕ, j = r * (2*n+1)

lemma OM.dvd {r j : ℕ} (h : OM r j) : r ∣ j := by
  obtain ⟨n, e⟩ := h
  exact ⟨2*n+1, e⟩

lemma OM.quot {r j : ℕ} (hr : 0 < r) : OM r j ↔ r ∣ j ∧ Odd (j / r) := by
  constructor
  · intro h
    refine ⟨h.dvd, ?_⟩
    obtain ⟨n, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hr]
    exact ⟨n, by omega⟩
  · rintro ⟨h, n, e⟩
    obtain ⟨a, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hr] at e
    exact ⟨n, by rw [show a = 2*n+1 by omega]⟩

lemma odd_factors {a b n : ℕ} (e : a*b = 2*n+1) : ∃ k : ℕ, a = 2*k+1 := by
  refine ⟨a / 2, ?_⟩
  by_contra h
  have ha : a = 2*(a/2) := by omega
  have h' : 2*((a/2)*b) = 2*n+1 := by rw [← mul_assoc, ← ha, e]
  omega

lemma OM.middle {r m j : ℕ} (h : OM r j) (hr : 0 < r) (ha : r ∣ m) (hb : m ∣ j) :
    OM r m ∧ OM m j := by
  obtain ⟨n, e⟩ := h
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  have h' : b*a = 2*n+1 := by
    apply Nat.eq_of_mul_eq_mul_left hr
    calc
      r * (b*a) = r*a*b := by ring
      _ = _ := e
  obtain ⟨k, hk⟩ := odd_factors h'
  obtain ⟨l, hl⟩ := odd_factors ((mul_comm a b).trans h')
  exact ⟨⟨l, by rw [hl]⟩, ⟨k, by rw [hk]⟩⟩

lemma TraceSeq.odd_dvd (s : TraceSeq x) {r j : ℕ} (h : OM r j) : x r ∣ x j := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => simp
  | succ n ih =>
    have e := s.trace (r*(2*n+1)) r
    rw [show r*(2*n+1) + r + r = r*(2*(n+1)+1) by ring] at e
    apply (Nat.dvd_add_left ih).mp
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

lemma TraceSeq.first_hit (s : TraceSeq x) {b r : ℕ} (hr : 0 < r)
    (hit : b ∣ x r) (first : ∀ i, b ∣ x i → r ≤ i) (j : ℕ) (hj : b ∣ x j) :
    OM r j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have le := first j hj
    by_cases eq : j = r
    · exact ⟨0, by simpa using eq⟩
    by_cases small : j ≤ r + r
    · have e := s.trace (r + r - j) (j - r)
      rw [show r+r-j + (j-r) = r by omega, show r + (j-r) = j by omega] at e
      have a : b ∣ x (r+r-j) := by
        apply (Nat.dvd_add_left hj).mp
        rw [add_comm, e]
        exact dvd_mul_of_dvd_right hit _
      have := first _ a
      omega
    · have e := s.trace (j - (r+r)) r
      rw [show j-(r+r)+r+r = j by omega] at e
      have a : b ∣ x (j-(r+r)) := by
        apply (Nat.dvd_add_left hj).mp
        rw [add_comm, e]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hit _) _
      obtain ⟨n, hn⟩ := ih _ (by omega : j-(r+r) < j) a
      refine ⟨n+1, ?_⟩
      calc
        j = j-(r+r) + (r+r) := by omega
        _ = _ := by rw [hn]; ring

lemma TraceSeq.least_hit (s : TraceSeq x) {b : ℕ} (hb : 1 < b) (ex : ∃ i, b ∣ x i) :
    ∃ r, 0 < r ∧ b ∣ x r ∧ ∀ j, b ∣ x j → OM r j := by
  let r := Nat.find ex
  have hit : b ∣ x r := Nat.find_spec ex
  have pos : 0 < r := by
    by_contra! h
    rw [show r = 0 by omega, s.start] at hit
    have := Nat.eq_one_of_dvd_one hit
    omega
  exact ⟨r, pos, hit, s.first_hit pos hit (fun _ hi => Nat.find_min' ex hi)⟩

lemma TraceSeq.dvd_iff (s : TraceSeq x) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    x m ∣ x j ↔ m ∣ j ∧ Odd (j/m) := by
  rw [← OM.quot hm]
  refine ⟨s.first_hit hm (dvd_refl _) ?_ j, s.odd_dvd⟩
  intro i hi
  exact s.strict.le_iff_le.mp (Nat.le_of_dvd (s.pos i) hi)

/-- The gcd is exactly one in the unequal parity case, even at the prime two. -/
lemma TraceSeq.gcd (s : TraceSeq x) (m n : ℕ) :
    (OM (Nat.gcd m n) m ∧ OM (Nat.gcd m n) n ∧
      Nat.gcd (x m) (x n) = x (Nat.gcd m n)) ∨
    (¬ (OM (Nat.gcd m n) m ∧ OM (Nat.gcd m n) n) ∧ Nat.gcd (x m) (x n) = 1) := by
  let g := Nat.gcd m n
  let c := Nat.gcd (x m) (x n)
  have cm : c ∣ x m := Nat.gcd_dvd_left _ _
  have cn : c ∣ x n := Nat.gcd_dvd_right _ _
  by_cases hc : 1 < c
  · obtain ⟨r, hr, hit, allhit⟩ := s.least_hit hc ⟨m, cm⟩
    have a := allhit m cm
    have b := allhit n cn
    have rg : r ∣ g := Nat.dvd_gcd a.dvd b.dvd
    have gm := Nat.gcd_dvd_left m n
    have gn := Nat.gcd_dvd_right m n
    obtain ⟨om, am⟩ := a.middle hr rg gm
    have bn := (b.middle hr rg gn).2
    exact Or.inl ⟨am, bn, Nat.dvd_antisymm (hit.trans (s.odd_dvd om))
      (Nat.dvd_gcd (s.odd_dvd am) (s.odd_dvd bn))⟩
  · have ce : c = 1 := by
      have hp := s.pos m
      have cp : 0 < c := Nat.pos_of_dvd_of_pos cm hp
      omega
    by_cases ho : OM g m ∧ OM g n
    · have dv : x g ∣ c := Nat.dvd_gcd (s.odd_dvd ho.1) (s.odd_dvd ho.2)
      rw [ce] at dv
      exact Or.inl ⟨ho.1, ho.2, ce.trans (Nat.eq_one_of_dvd_one dv).symm⟩
    · exact Or.inr ⟨ho, ce⟩

/- If Oₙ = x(r(2n+1)) / x(r) and Eₙ = x(2rn), then
   Oₙ₊₁ + Oₙ = 2 Eₙ₊₁ and Eₙ₊₁ + Eₙ = 2 x(r)² Oₙ.
   The extra summand k Eₙ keeps the induction entirely in ℕ. -/

lemma TraceSeq.control (s : TraceSeq x) {c r : ℕ} (hc : c ∣ x r)
    (n P k : ℕ) (e : x (r*(2*n+1)) = x r * P)
    (h : c ∣ P + k * x (r*(2*n))) : c ∣ 2*n+1+k := by
  induction n generalizing P k with
  | zero =>
    have ep : P = 1 := by
      apply Nat.eq_of_mul_eq_mul_left (s.pos r)
      simpa using e.symm
    simpa [ep, s.start] using h
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := s.odd_dvd (show OM r (r*(2*n+1)) from ⟨n, rfl⟩)
    have sum : P + Q = 2 * x (r*(2*(n+1))) := by
      have a := s.trace (r*(2*n+1)) r
      rw [show r*(2*n+1)+r+r = r*(2*(n+1)+1) by ring,
        show r*(2*n+1)+r = r*(2*(n+1)) by ring, e, hQ] at a
      apply Nat.eq_of_mul_eq_mul_left (s.pos r)
      rw [mul_add, a]
      ring
    have even : c ∣ x (r*(2*(n+1))) + x (r*(2*n)) := by
      have a := s.trace (r*(2*n)) r
      rw [show r*(2*n)+r+r = r*(2*(n+1)) by ring] at a
      rw [a]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hc _) _
    have stepDvd : c ∣ Q + (k+2) * x (r*(2*n)) := by
      apply (Nat.dvd_add_left h).mp
      rw [show Q + (k+2)*x (r*(2*n)) + (P + k*x (r*(2*(n+1)))) =
        (P+Q) + k*x (r*(2*(n+1))) + (k+2)*x (r*(2*n)) by ring, sum]
      rw [show 2*x (r*(2*(n+1))) + k*x (r*(2*(n+1))) + (k+2)*x (r*(2*n)) =
        (k+2) * (x (r*(2*(n+1))) + x (r*(2*n))) by ring]
      exact dvd_mul_of_dvd_right even _
    rw [show 2*(n+1)+1+k = 2*n+1+(k+2) by omega]
    exact ih Q (k+2) hQ stepDvd

lemma TraceSeq.gcd_quotient (s : TraceSeq x) {C r p P : ℕ}
    (hC : C ∣ x r) (hp : Odd p) (e : x (r*p) = x r * P) :
    Nat.gcd C P ∣ p := by
  obtain ⟨n, hn⟩ := hp
  rw [show p = 2*n+1 by omega] at e ⊢
  have a := s.control ((Nat.gcd_dvd_left C P).trans hC) n P 0 e
    (by simpa using Nat.gcd_dvd_right C P)
  simpa using a

/- Elementary square extraction. A prime in the squarefree part of A
   would have odd exponent in A*B if it did not divide B. -/

lemma square_factor {A B z : ℕ} (ha : 0 < A) (hb : 0 < B) (hz : 0 < z)
    (cop : Nat.gcd A B = 1) (eq : A * B = z^2) : ∃ u : ℕ, 0 < u ∧ A = u^2 := by
  obtain ⟨s, u, hs, hu, e, sf⟩ := Nat.sq_mul_squarefree_of_pos ha
  refine ⟨u, hu, ?_⟩
  suffices s = 1 by simpa [this] using e.symm
  by_contra miss
  obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd miss
  have hpa : p ∣ A := by rw [← e]; exact dvd_mul_of_dvd_right hps _
  have hpb : ¬p ∣ B := by
    intro h
    have t := Nat.dvd_gcd hpa h
    rw [cop] at t
    exact hp.not_dvd_one t
  have f := congrArg (fun i : ℕ => i.factorization p) eq
  change (A * B).factorization p = (z^2).factorization p at f
  rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpb, ← e, pow_two, pow_two,
    Nat.factorization_mul (Nat.mul_pos hu hu).ne' hs.ne', Finsupp.add_apply,
    Nat.factorization_eq_one_of_squarefree sf hp hps,
    Nat.factorization_mul hu.ne' hu.ne', Nat.factorization_mul hz.ne' hz.ne',
    Finsupp.add_apply, Finsupp.add_apply] at f
  omega

lemma square_split {A B z p : ℕ} (ha : 0 < A) (hb : 0 < B) (hz : 0 < z)
    (hp : p.Prime) (hg : Nat.gcd A B ∣ p) (eq : A * B = z^2) :
    ∃ g u v : ℕ, (g = 1 ∨ g = p) ∧ 0 < u ∧ 0 < v ∧ A = g*u^2 ∧ B = g*v^2 := by
  let g := Nat.gcd A B
  have gl : g ∣ A := Nat.gcd_dvd_left _ _
  have gr : g ∣ B := Nat.gcd_dvd_right _ _
  have gp : 0 < g := Nat.pos_of_dvd_of_pos gl ha
  have casesG : g = 1 ∨ g = p := (Nat.dvd_prime hp).mp hg
  have gz : g ∣ z := by
    rcases casesG with h | h
    · rw [h]; exact one_dvd _
    · rw [h] at gl ⊢
      have dv : p ∣ z^2 := by rw [← eq]; exact dvd_mul_of_dvd_left gl _
      exact hp.dvd_of_dvd_pow dv
  obtain ⟨a, ea⟩ := gl
  obtain ⟨b, eb⟩ := gr
  obtain ⟨w, ew⟩ := gz
  have ap : 0 < a := by
    by_contra! h
    rw [ea, show a = 0 by omega, mul_zero] at ha
    omega
  have bp : 0 < b := by
    by_contra! h
    rw [eb, show b = 0 by omega, mul_zero] at hb
    omega
  have wp : 0 < w := by
    by_contra! h
    rw [ew, show w = 0 by omega, mul_zero] at hz
    omega
  have ab : a*b = w^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < g^2 by positivity)
    rw [ea, eb, ew] at eq
    calc
      g^2 * (a*b) = g*a*(g*b) := by ring
      _ = (g*w)^2 := eq
      _ = _ := by ring
  have cop : Nat.gcd a b = 1 := by
    apply Nat.eq_of_mul_eq_mul_left gp
    rw [mul_one, ← Nat.gcd_mul_left, ← ea, ← eb]
  obtain ⟨u, hu, eu⟩ := square_factor ap bp wp cop ab
  obtain ⟨v, hv, ev⟩ := square_factor bp ap wp ((Nat.gcd_comm b a).trans cop)
    ((mul_comm b a).trans ab)
  exact ⟨g, u, v, casesG, hu, hv, by rw [ea, eu], by rw [eb, ev]⟩

/-- At p = 3 the quotient is 4X² - 3. It lies strictly between
    consecutive squares and cannot be three times a square modulo four. -/
lemma cubic {X g v : ℕ} (hx : 1 < X) (hg : g = 1 ∨ g = 3)
    (e : T X 3 = X * (g*v^2)) : False := by
  have h₂ : T X 2 + 1 = 2*X^2 := by
    change 2*X*X - 1 + 1 = 2*X^2
    have hx0 : 0 < X := by omega
    have : 1 ≤ 2*X*X := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hx0) hx0
    rw [Nat.sub_add_cancel this]
    ring
  have h₃ : T X 3 + X = 2*X*T X 2 := by
    change 2*X*T X 2 - X + X = 2*X*T X 2
    apply Nat.sub_add_cancel
    have large := Nat.pow_le_pow_left (show 2 ≤ X by omega) 2
    have h : 1 ≤ T X 2 := by nlinarith only [large, h₂]
    nlinarith [Nat.mul_le_mul_left X h]
  rw [e] at h₃
  have a : g*v^2 + 1 = 2*T X 2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < X by omega)
    rw [mul_add, mul_one, h₃]
    ring
  have f : g*v^2 + 3 = 4*X^2 := by omega
  rcases hg with rfl | rfl
  · have low : v < 2*X := by
      by_contra! le
      have a' := Nat.pow_le_pow_left le 2
      nlinarith only [a', f]
    have le := Nat.pow_le_pow_left (show v+1 ≤ 2*X by omega) 2
    have hi := Nat.pow_le_pow_left (show 2 ≤ X by omega) 2
    have small : v ≤ 1 := by nlinarith only [le, f]
    nlinarith only [Nat.pow_le_pow_left small 2, hi, f]
  · have par : v = 2*(v/2) ∨ v = 2*(v/2)+1 := by omega
    rcases par with h | h
    · have ev : v^2 = 4*(v/2)^2 := by
        calc
          v^2 = (2*(v/2))^2 := congrArg (fun n : ℕ => n^2) h
          _ = _ := by ring
      omega
    · have ev : v^2 = 4*((v/2)^2 + v/2)+1 := by
        calc
          v^2 = (2*(v/2)+1)^2 := congrArg (fun n : ℕ => n^2) h
          _ = _ := by ring
      omega

lemma prime_step (h₁ : H1) (h₂ : H2) (s : TraceSeq x)
    {b r p z : ℕ} (hb : 1 < b) (sf : Squarefree b) (hz : 0 < z)
    (hp : p.Prime) (ho : Odd p) (hit : b ∣ x r) (eq : x (r*p) = b*z^2) : False := by
  have hx := s.pos r
  have big := hb.trans_le (Nat.le_of_dvd hx hit)
  obtain ⟨C, hC⟩ := hit
  obtain ⟨n, hn⟩ := ho
  have oddP : Odd p := ⟨n, hn⟩
  have om : OM r (r*p) := ⟨n, by rw [show p = 2*n+1 by omega]⟩
  obtain ⟨P, hP⟩ := s.odd_dvd om
  have cd : C ∣ x r := by rw [hC]; exact dvd_mul_left _ _
  have gd := s.gcd_quotient cd oddP hP
  have eq' : C*P = z^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b by omega)
    rw [← mul_assoc, ← hC, ← hP, eq]
  have cp : 0 < C := by
    by_contra! h
    rw [hC, show C = 0 by omega, mul_zero] at hx
    omega
  have pp : 0 < P := by
    by_contra! h
    have a := s.pos (r*p)
    rw [hP, show P = 0 by omega, mul_zero] at a
    omega
  obtain ⟨g, u, v, hg, hu, hv, eu, ev⟩ := square_split cp pp hz hp gd eq'
  have e : T (x r) p = x r * (g*v^2) := by rw [← s.compose, hP, ev]
  by_cases three : p = 3
  · rw [three] at hg e
    exact cubic big hg e
  have lower := hp.two_le
  have large : 5 ≤ p := by omega
  have stepT : ∀ i : ℕ, T (x r) (i+2) + T (x r) i = 2 * x r * T (x r) (i+1) := by
    intro i
    have step := s.trace (r*i) r
    rw [show r*i+r+r = r*(i+2) by ring, show r*i+r = r*(i+1) by ring,
      s.compose r (i+2), s.compose r i, s.compose r (i+1)] at step
    exact step
  rw [hC, eu] at e stepT
  rcases hg with hg | hg
  · rw [hg, one_mul, one_mul] at e
    rw [hg, one_mul] at stepT
    exact h₁ b p u v hb sf hp large oddP hu hv (T (b * u^2)) rfl rfl stepT e
  · rw [hg] at e stepT
    exact h₂ b p u v hb sf hp large oddP hu hv (T (b * (p * u^2))) rfl rfl stepT e

/-- Any prime divisor of the odd index quotient gives a final prime step.
    The earlier coordinate in that step is still divisible by b. -/
lemma no_later_hit (h₁ : H1) (h₂ : H2) (s : TraceSeq x)
    {b r m z : ℕ} (hb : 1 < b) (sf : Squarefree b) (hz : 0 < z)
    (hit : b ∣ x r) (om : OM r m) (lt : r < m) (eq : x m = b*z^2) : False := by
  obtain ⟨n, hn⟩ := om
  have hn0 : n ≠ 0 := by
    intro e
    rw [e] at hn
    simp at hn
    omega
  have large : 3 ≤ 2*n+1 := by omega
  have ne : 2*n+1 ≠ 1 := (lt_of_lt_of_le (by decide : 1 < 3) large).ne'
  obtain ⟨p, hp, l, hl⟩ := Nat.exists_prime_and_dvd ne
  obtain ⟨i, hi⟩ := odd_factors hl.symm
  obtain ⟨j, hj⟩ := odd_factors ((mul_comm l p).trans hl.symm)
  have oddP : Odd p := ⟨i, by omega⟩
  have earlier : b ∣ x (r*l) := hit.trans (s.odd_dvd ⟨j, by rw [hj]⟩)
  have em : m = r*l*p := by rw [hn, hl]; ring
  rw [em] at eq
  exact prime_step h₁ h₂ s hb sf hz hp oddP earlier eq

theorem first_index (h₁ : H1) (h₂ : H2) {b d t z y a w : ℕ}
    (hb : 1 < b) (sf : Squarefree b) (hd : 1 < d)
    (hz : 0 < z) (hy : 0 < y) (et : t = b*z^2) (ht : t^2 = 1 + d*y^2)
    (hw : 0 < w) (ha : a^2 = 1 + d*w^2) (ba : b ∣ a) : t ≤ a := by
  obtain ⟨u, hu⟩ := fundamental hd hy ht
  have s := coord_trace hu
  obtain ⟨m, _, hm⟩ := (unique_index hd hu (t, y) ht hy).exists
  obtain ⟨k, hk, he⟩ := (unique_index hd hu (a, w) ha hw).exists
  have xm : coord d u m = t := congrArg Prod.fst hm
  have xk : coord d u k = a := congrArg Prod.fst he
  have bm : b ∣ coord d u m := ⟨z^2, xm.trans et⟩
  have bk : b ∣ coord d u k := xk.symm ▸ ba
  by_contra! small
  have km : k < m := s.strict.lt_iff_lt.mp (by rw [xk, xm]; exact small)
  obtain ⟨r, _, br, allhit⟩ := s.least_hit hb ⟨k, bk⟩
  have rk := Nat.le_of_dvd hk (allhit k bk).dvd
  exact no_later_hit h₁ h₂ s hb sf hz br (allhit m bm) (rk.trans_lt km) (xm.trans et)

theorem main : H1 → H2 →
    OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ b d t z y _ _ _ hb sf hd _ hz hy et ht a w hw ha ba
  exact first_index h₁ h₂ hb sf hd hz hy et ht hw ha ba

end OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
