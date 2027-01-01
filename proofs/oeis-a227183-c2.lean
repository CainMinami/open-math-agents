import OMAStatements.S_oeis_a227183_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_oeis_a227183_c2

def M (L : ℕ) : ℕ := ((L+1)/2)*((L+2)/2)

lemma M_succ (L : ℕ) : M (L+1) = M L + (L+2)/2 := by
  unfold M
  have h : (L+1+2)/2 = (L+1)/2 + 1 := by omega
  have h2 : (L+1+1)/2 = (L+2)/2 := by omega
  rw [h, h2]; ring

lemma M0 (q : ℕ) : M (4*q) = 4*(q*q) + 2*q := by
  unfold M
  have h : (4*q+1)/2 = 2*q := by omega
  have h2 : (4*q+2)/2 = 2*q+1 := by omega
  rw [h, h2]; ring
lemma M1 (q : ℕ) : M (4*q+1) = 4*(q*q) + 4*q+1 := by
  rw [M_succ, M0]; omega
lemma M2 (q : ℕ) : M (4*q+2) = 4*(q*q) + 6*q+2 := by
  rw [M_succ (4*q+1), M1]; omega
lemma M3 (q : ℕ) : M (4*q+3) = 4*(q*q) + 8*q+4 := by
  rw [M_succ (4*q+2), M2]; omega

lemma four_M_le (L : ℕ) : 4 * M L ≤ (L+1)^2 := by
  unfold M
  rcases Nat.even_or_odd' L with ⟨u, rfl | rfl⟩
  · have h : (2*u+1)/2 = u := by omega
    have h2 : (2*u+2)/2 = u+1 := by omega
    rw [h, h2]; nlinarith
  · have h : (2*u+1+1)/2 = u+1 := by omega
    have h2 : (2*u+1+2)/2 = u+1 := by omega
    rw [h, h2]; nlinarith

lemma le_four_M (L : ℕ) : (L+1)^2 ≤ 4 * M L + 1 := by
  unfold M
  rcases Nat.even_or_odd' L with ⟨u, rfl | rfl⟩
  · have h : (2*u+1)/2 = u := by omega
    have h2 : (2*u+2)/2 = u+1 := by omega
    rw [h, h2]; nlinarith
  · have h : (2*u+1+1)/2 = u+1 := by omega
    have h2 : (2*u+1+2)/2 = u+1 := by omega
    rw [h, h2]; nlinarith

lemma M_mono : Monotone M := monotone_nat_of_le_succ (fun L => by rw [M_succ]; omega)

lemma score_bound (m : ℕ) : ∀ (r : ℕ) (b : Bool) (x : ℕ),
    ∃ s k, r ≤ s ∧ s + k = m + r ∧ score m r b x ≤ s*(k+1) := by
  induction m with
  | zero => intro r b x; exact ⟨r, 0, le_refl _, by omega, by simp [score]⟩
  | succ m ih =>
    intro r b x
    have ex : ∀ y, ∃ s k, r ≤ s ∧ s + k = m + 1 + r ∧ r + score m r b y ≤ s*(k+1) := by
      intro y
      obtain ⟨s, k, h1, h2, h3⟩ := ih r b y
      exact ⟨s, k+1, h1, by omega, by nlinarith⟩
    have nw : ∀ c y, ∃ s k, r ≤ s ∧ s + k = m + 1 + r ∧ score m (r+1) c y ≤ s*(k+1) := by
      intro c y
      obtain ⟨s, k, h1, h2, h3⟩ := ih (r+1) c y
      exact ⟨s, k, by omega, by omega, h3⟩
    unfold score
    cases b <;> by_cases h : x < 2^m <;> simp only [h, if_true, if_false] <;>
      first | exact ex _ | exact nw _ _

lemma prod_le_M (s k : ℕ) : s*(k+1) ≤ M (s+k) := by
  have h := le_four_M (s+k)
  by_contra hc
  push_neg at hc
  have : 4 * M (s+k) + 4 ≤ 4*(s*(k+1)) := by omega
  have h3 : (4*(s*(k+1)) : ℤ) ≤ ((s:ℤ)+k+1)^2 := by nlinarith [sq_nonneg ((s:ℤ)-k-1)]
  have h4 : 4*(s*(k+1)) ≤ (s+k+1)^2 := by exact_mod_cast h3
  omega

lemma score_le (m r : ℕ) (b : Bool) (x : ℕ) : score m r b x ≤ M (m+r) := by
  obtain ⟨s, k, _, h2, h3⟩ := score_bound m r b x
  exact h3.trans (h2 ▸ prod_le_M s k)

lemma score_gap (m : ℕ) : ∀ (r : ℕ) (b : Bool) (x : ℕ), m + 2 ≤ r →
    score m r b x = r*(m+1) ∨ score m r b x + 2 ≤ r*(m+1) := by
  induction m with
  | zero => intro r b x _; left; simp [score]
  | succ m ih =>
    intro r b x hr
    have ex : ∀ y, r + score m r b y = r*(m+1+1) ∨ r + score m r b y + 2 ≤ r*(m+1+1) := by
      intro y
      rcases ih r b y (by omega) with h | h
      · left; rw [h]; ring
      · right; nlinarith
    have nw : ∀ c y, score m (r+1) c y = r*(m+1+1) ∨ score m (r+1) c y + 2 ≤ r*(m+1+1) := by
      intro c y
      right
      have : score m (r+1) c y ≤ (r+1)*(m+1) := by
        rcases ih (r+1) c y (by omega) with h | h <;> omega
      nlinarith
    unfold score
    cases b <;> by_cases h : x < 2^m <;> simp only [h, if_true, if_false] <;>
      first | exact ex _ | exact nw _ _

def EE (m r t : ℕ) : Prop := ∀ b, ∃ x, x < 2^m ∧ score m r b x = t

lemma EE_ext {m r t : ℕ} (h : EE m r t) : EE (m+1) r (r+t) := by
  intro b
  obtain ⟨x, hx, hs⟩ := h b
  have hp : 2^(m+1) = 2^m + 2^m := by ring
  cases b
  · exact ⟨x, by omega, by simp [score, hx, hs]⟩
  · exact ⟨2^m + x, by omega, by simp [score, hs]⟩

lemma EE_new {m r t : ℕ} (h : EE m (r+1) t) : EE (m+1) r t := by
  intro b
  obtain ⟨x, hx, hs⟩ := h (!b)
  have hp : 2^(m+1) = 2^m + 2^m := by ring
  cases b
  · exact ⟨2^m + x, by omega, by simpa [score] using hs⟩
  · exact ⟨x, by omega, by simpa [score, hx] using hs⟩

lemma EE_lift (s : ℕ) : ∀ {m r t : ℕ}, EE m (r+s) t → EE (m+s) r t := by
  induction s with
  | zero => intro m r t h; exact h
  | succ s ih =>
    intro m r t h
    exact EE_new (r := r) (m := m+s) (ih (by convert h using 1; ring))

lemma EE_const (m r : ℕ) : EE m r (r*(m+1)) := by
  induction m with
  | zero => intro b; exact ⟨0, by simp, by simp [score]⟩
  | succ m ih => convert EE_ext ih using 1; ring

lemma EE_run {m r t : ℕ} (s k : ℕ) (h1 : r ≤ s) (h2 : s + k = m + r) (ht : t = s*(k+1)) :
    EE m r t := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h1
  have : m = k + c := by omega
  subst this ht
  exact EE_lift c (EE_const _ _)

lemma EX0 {m r L : ℕ} (hL : m + r = L) (h1 : 1 ≤ L) (hr : r ≤ (L+2)/2) : EE m r (M L) := by
  refine EE_run ((L+2)/2) (L - (L+2)/2) hr (by omega) ?_
  unfold M
  have : L - (L+2)/2 + 1 = (L+1)/2 := by omega
  rw [this, mul_comm]

lemma EX1o {m r u : ℕ} (hL : m + r = 2*u+1) (h1 : 1 ≤ u) (hr : r ≤ u+2) :
    EE m r (M (2*u+1) - 1) := by
  refine EE_run (u+2) (u-1) hr (by omega) ?_
  unfold M
  have h : (2*u+1+1)/2 = u+1 := by omega
  have h2 : (2*u+1+2)/2 = u+1 := by omega
  rw [h, h2]
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h1
  have : 1 + v - 1 = v := by omega
  rw [this]
  have : (1+v+1)*(1+v+1) = (1+v+2)*(v+1) + 1 := by ring
  omega

lemma EX1e {m r u : ℕ} (hL : m + r = 2*u) (h1 : 2 ≤ u) (hr : r ≤ u) :
    EE m r (M (2*u) - 1) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ u by omega)
  have h := EE_ext (EX1o (m := v) (r := v+1) (u := v) (by omega) (by omega) (by omega))
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hr
  rw [hc] at h
  have h' := EE_lift c h
  have e : 2*(v+1) = 2*v+1+1 := by ring
  have e1 := M_succ (2*v+1)
  have e2 := M_mono (show 1 ≤ 2*v+1 by omega)
  have e3 : M 1 = 1 := by decide
  convert h' using 1
  · omega
  · rw [e]; omega

/-- minimal solution for t1 is below all solutions for t2 -/
def Less (m r t1 t2 : ℕ) : Prop :=
  ∃ x1, x1 < 2^m ∧ score m r false x1 = t1 ∧
    ∀ x2, x2 < 2^m → score m r false x2 = t2 → x1 < x2

lemma Less_ext {m r t1 t2 : ℕ} (h : Less m r t1 t2) : Less (m+1) r (r+t1) (r+t2) := by
  obtain ⟨x, hx, hs, hl⟩ := h
  have hp : 2^(m+1) = 2^m + 2^m := by ring
  refine ⟨x, by omega, by simp [score, hx, hs], ?_⟩
  intro y hy hsy
  by_cases hy' : y < 2^m
  · simp [score, hy'] at hsy
    exact hl y hy' hsy
  · omega

lemma Less_mix {m r t1 t2 : ℕ} (h : EE m r t1) (hn : ∀ x, r + score m r false x ≠ t2) :
    Less (m+1) r (r+t1) t2 := by
  obtain ⟨x, hx, hs⟩ := h false
  have hp : 2^(m+1) = 2^m + 2^m := by ring
  refine ⟨x, by omega, by simp [score, hx, hs], ?_⟩
  intro y hy hsy
  by_cases hy' : y < 2^m
  · simp [score, hy'] at hsy
    exact absurd hsy (hn y)
  · omega

lemma score_f0 {m r x : ℕ} (h : x < 2^m) :
    score (m+1) r false x = r + score m r false x := by simp [score, h]
lemma score_f1 {m r x : ℕ} (h : ¬ x < 2^m) :
    score (m+1) r false x = score m (r+1) true (x - 2^m) := by
  rw [score, if_neg h]; simp
lemma score_t0 {m r x : ℕ} (h : x < 2^m) :
    score (m+1) r true x = score m (r+1) false x := by simp [score, h]

lemma Less_two {m r t1 t2 : ℕ} (h : Less m (r+2) t1 t2)
    (hn : ∀ x, r + score (m+1) r false x ≠ t2) : Less (m+2) r t1 t2 := by
  obtain ⟨x, hx, hs, hl⟩ := h
  have hp : 2^(m+1) = 2^m + 2^m := by ring
  have hp' : 2^(m+2) = 2^(m+1) + 2^(m+1) := by ring
  refine ⟨2^(m+1) + x, by omega, ?_, ?_⟩
  · rw [score_f1 (m := m+1) (by omega), Nat.add_sub_cancel_left, score_t0 hx]
    exact hs
  · intro y hy hsy
    by_cases hy' : y < 2^(m+1)
    · rw [score_f0 (m := m+1) hy'] at hsy
      exact absurd hsy (hn y)
    · rw [score_f1 (m := m+1) hy'] at hsy
      by_cases hz : y - 2^(m+1) < 2^m
      · rw [score_t0 hz] at hsy
        have := hl _ hz hsy
        omega
      · omega

lemma Less_lift (s : ℕ) : ∀ {m r t1 t2 : ℕ}, Less m (r+2*s) t1 t2 →
    r + 2*s + M (m + 2*s + r - 1) < t2 + 2 → Less (m+2*s) r t1 t2 := by
  induction s with
  | zero => intro m r t1 t2 h _; exact h
  | succ s ih =>
    intro m r t1 t2 h hb
    have e : m + 2*(s+1) + r - 1 = m + 2*s + (r+2) - 1 := by omega
    have h1 : Less (m+2*s) (r+2) t1 t2 := by
      apply ih
      · convert h using 1; ring
      · rw [← e]; omega
    have h2 : ∀ x, r + score (m+2*s+1) r false x ≠ t2 := by
      intro x hx
      have := score_le (m+2*s+1) r false x
      have e2 : m + 2*(s+1) + r - 1 = m+2*s+1+r := by omega
      rw [e2] at hb
      omega
    exact Less_two h1 h2

/-- convenient form -/
lemma Less_lift' {m r t1 t2 : ℕ} (m' R L : ℕ) (h : Less m' R t1 t2) (hr : r ≤ R)
    (hp : R % 2 = r % 2) (h1 : m' + R = L + 1) (h2 : m + r = L + 1)
    (hb : R + M L < t2 + 2) : Less m r t1 t2 := by
  obtain ⟨s, hs⟩ : ∃ s, R = r + 2*s := ⟨(R-r)/2, by omega⟩
  subst hs
  have : m = m' + 2*s := by omega
  subst this
  apply Less_lift s h
  have : m' + 2*s + r - 1 = L := by omega
  rw [this]; exact hb

lemma T3b (q : ℕ) : Less (2*q+1) (2*q+2) (M (4*q+3)) (M (4*q+3) - 1) := by
  have e : M (4*q+3) = (2*q+2) + (2*q+2)*(2*q+1) := by rw [M3]; ring
  rw [e]
  apply Less_mix (EE_const _ _)
  intro x hx
  rcases score_gap (2*q) (2*q+2) false x (by omega) with h | h <;> omega

lemma T3 {q m r : ℕ} (h : m + r = 4*q+3) (hr : r ≤ 2*q+2) (hp : r % 2 = 0) :
    Less m r (M (4*q+3)) (M (4*q+3) - 1) :=
  Less_lift' _ _ (4*q+2) (T3b q) hr (by omega) (by omega) h (by rw [M2, M3]; omega)

lemma T0 {q m r : ℕ} (h : m + r = 4*q+4) (hr : r ≤ 2*q+2) (hp : r % 2 = 0) :
    Less m r (M (4*q+4)) (M (4*q+4) - 1) := by
  have h1 := Less_ext (T3b q)
  have e := M_succ (4*q+3)
  have e3 := M3 q
  have e1 : 2*q+2 + M (4*q+3) = M (4*q+4) := by rw [e]; omega
  have e2 : 2*q+2 + (M (4*q+3) - 1) = M (4*q+4) - 1 := by rw [e]; omega
  rw [e1, e2] at h1
  exact Less_lift' _ _ (4*q+3) h1 hr (by omega) (by omega) h (by omega)

lemma T1 {q m r : ℕ} (h : m + r = 4*q+1) (hr : r ≤ 2*q) (hp : r % 2 = 0) :
    Less m r (M (4*q+1) - 1) (M (4*q+1)) := by
  have h1 : Less (2*q+1) (2*q) (2*q + 2*q*(2*q+1)) (M (4*q+1)) := by
    apply Less_mix (EE_const _ _)
    intro x hx
    have := score_le (2*q) (2*q) false x
    rw [show 2*q+2*q = 4*q by ring, M0] at this
    rw [M1] at hx
    omega
  have e : 2*q + 2*q*(2*q+1) = M (4*q+1) - 1 := by rw [M1, Nat.add_sub_cancel]; ring
  rw [e] at h1
  exact Less_lift' _ _ (4*q) h1 hr (by omega) (by omega) h (by rw [M0, M1]; omega)

lemma T2 {q m r : ℕ} (h : m + r = 4*q+2) (hr : r ≤ 2*q) (hp : r % 2 = 0) :
    Less m r (M (4*q+2) - 1) (M (4*q+2)) := by
  have h1 : Less (2*q+2) (2*q) (2*q + M (4*q+1)) (M (4*q+2)) := by
    apply Less_mix (EX0 (by omega) (by omega) (by omega))
    intro x hx
    have := score_le (2*q+1) (2*q) false x
    rw [show 2*q+1+2*q = 4*q+1 by ring, M1] at this
    rw [M2] at hx
    omega
  have e : 2*q + M (4*q+1) = M (4*q+2) - 1 := by rw [M1, M2]; omega
  rw [e] at h1
  exact Less_lift' _ _ (4*q+1) h1 hr (by omega) (by omega) h (by rw [M1, M2]; omega)

/-- mixed comparison, L + 1 is the length -/
lemma typeI {L i t1 t2 t : ℕ} (hi : 2 ≤ i) (hp : i % 2 = 0) (hL : i ≤ L)
    (h : EE (L - i) i t) (ht : t1 = i + t) (h2 : i + M L < t2) : Less (L-1) 2 t1 t2 := by
  have h1 : Less (L-i+1) i (i+t) t2 := by
    apply Less_mix h
    intro x hx
    have := score_le (L-i) i false x
    rw [show L - i + i = L by omega] at this
    omega
  rw [ht]
  exact Less_lift' _ _ L h1 hi (by omega) (by omega) (by omega) (by omega)

lemma typeII {L i t1 t2 s1 s2 : ℕ} (hi : 2 ≤ i) (hp : i % 2 = 0) (hL : i ≤ L)
    (h : Less (L - i) i s1 s2) (ht : t1 = i + s1) (ht2 : t2 = i + s2) (h2 : M L < s2 + 2) :
    Less (L-1) 2 t1 t2 := by
  rw [ht, ht2]
  exact Less_lift' _ _ L (Less_ext h) hi (by omega) (by omega) (by omega) (by omega)

lemma a_pow {m y : ℕ} (hy : y < 2^m) : a (2^m + y) = score m 1 true y := by
  have h : (2^m+y).log2 = m := by
    rw [Nat.log2_eq_iff (by positivity)]
    constructor
    · omega
    · rw [pow_succ]; omega
  unfold a
  rw [h]
  simp

lemma a_le {L x : ℕ} (hx : x < 2^L) : a x ≤ M L := by
  by_cases h0 : x = 0
  · simp [a, h0]
  · have : x.log2 < L := (Nat.log2_lt h0).2 hx
    unfold a
    rw [if_neg h0]
    exact (score_le _ _ _ _).trans (M_mono (by omega))

lemma a_exists {L n : ℕ} (h1 : M L < n) (h2 : n ≤ M (L+1)) : ∃ x, x < 2^(L+1) ∧ a x = n := by
  have e := M_succ L
  have key : EE L 1 n := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · have e1 : M 0 = 0 := by decide
      have : n = 1 := by omega
      subst this
      exact EE_const 0 1
    · have hh := EE_ext (EX0 (m := L - (n - M L)) (r := n - M L) (L := L) (by omega) hL (by omega))
      have hc : n - M L = 1 + (n - M L - 1) := by omega
      have e3 : n - M L + M L = n := by omega
      rw [e3] at hh
      rw [hc] at hh
      have := EE_lift _ hh
      convert this using 1
      omega
  obtain ⟨y, hy, hs⟩ := key true
  exact ⟨2^L + y, by rw [pow_succ]; omega, by rw [a_pow hy, hs]⟩

lemma exists_L (n : ℕ) (hn : 0 < n) : ∃ L, M L < n ∧ n ≤ M (L+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact ⟨0, by decide, by decide⟩
    · obtain ⟨L, h1, h2⟩ := ih h
      by_cases h3 : n + 1 ≤ M (L+1)
      · exact ⟨L, by omega, h3⟩
      · refine ⟨L+1, by omega, ?_⟩
        have := M_succ (L+1)
        omega

lemma a_surj (n : ℕ) : ∃ x, a x = n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact ⟨0, by simp [a]⟩
  · obtain ⟨L, h1, h2⟩ := exists_L n h
    obtain ⟨x, _, hx⟩ := a_exists h1 h2
    exact ⟨x, hx⟩

noncomputable def f (n : ℕ) : ℕ := sInf {x | a x = n}

lemma f_least (n : ℕ) : IsLeast {x | a x = n} (f n) :=
  ⟨Nat.sInf_mem (a_surj n), fun _ hx => Nat.sInf_le hx⟩

lemma a_f (n : ℕ) : a (f n) = n := (f_least n).1

lemma f_ge {L n : ℕ} (h : M L < n) : 2^L ≤ f n := by
  by_contra hc
  push_neg at hc
  have := a_le hc
  rw [a_f] at this
  omega

lemma f_lt {L n : ℕ} (h1 : M L < n) (h2 : n ≤ M (L+1)) : f n < 2^(L+1) := by
  obtain ⟨x, hx, ha⟩ := a_exists h1 h2
  exact lt_of_le_of_lt ((f_least n).2 ha) hx

lemma f_len (n : ℕ) : (f (n+1)).log2 + 1 = Nat.sqrt (4*n+1) := by
  obtain ⟨L, h1, h2⟩ := exists_L (n+1) (by omega)
  have h3 := f_ge h1
  have h4 := f_lt h1 h2
  have h5 : (f (n+1)).log2 = L := by
    rw [Nat.log2_eq_iff (by have : 0 < 2^L := by positivity
                            omega)]
    exact ⟨h3, h4⟩
  rw [h5]
  have h6 := le_four_M L
  have h7 := four_M_le (L+1)
  rw [Nat.eq_sqrt']
  constructor
  · omega
  · omega

lemma f_diff (L : ℕ) {t1 t2 : ℕ} (h0 : M L < t1) (h1 : t1 ≤ M (L+1)) (h2 : M (L+1) < t2) :
    f t1 < f t2 := lt_of_lt_of_le (f_lt h0 h1) (f_ge h2)

lemma f_same {L t1 t2 : ℕ} (hL : 1 ≤ L) (h : Less (L-1) 2 t1 t2) (h2 : M L < t2) :
    f t1 < f t2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [Nat.add_sub_cancel] at h
  obtain ⟨x, hx, hs, hl⟩ := h
  have hp : 2^(m+1) = 2^m + 2^m := by ring
  have h3 : a (2^(m+1) + x) = t1 := by
    rw [a_pow (by omega), score_t0 hx]
    exact hs
  have h4 := (f_least t1).2 h3
  have h5 := f_ge h2
  refine lt_of_le_of_lt h4 ?_
  by_cases h6 : f t2 < 2^(m+1) + 2^m
  · obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le h5
    have hy' : y < 2^m := by omega
    have h7 := a_f t2
    rw [hy, a_pow (by omega), score_t0 hy'] at h7
    have := hl y hy' h7
    omega
  · omega

lemma swapEnd_iff {q t : ℕ} (ht : t < 8*q+4) :
    swapEnd (4*(q*q)+t) ↔ (t % 2 = 0 ∧ t ≤ 4*q ∧ 0 < 4*(q*q)+t) := by
  constructor
  · rintro ⟨k, j, h0, h1, h2, h3⟩
    have hj : j = q := by
      apply le_antisymm
      · by_contra hc
        push_neg at hc
        have : (q+1)*(q+1) ≤ j*j := Nat.mul_le_mul hc hc
        nlinarith
      · by_contra hc
        push_neg at hc
        have : (j+1)*(j+1) ≤ q*q := Nat.mul_le_mul hc hc
        nlinarith
    subst hj
    rw [pow_two] at h2 h3
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(4*(q*q)+t)/2, q, ?_, ?_, ?_, ?_⟩ <;> (try rw [pow_two]) <;> omega

lemma block (n : ℕ) : ∃ q t, n = 4*(q*q)+t ∧ t < 8*q+4 := by
  refine ⟨Nat.sqrt (n/4), n - 4*(Nat.sqrt (n/4) * Nat.sqrt (n/4)), ?_, ?_⟩
  · have := Nat.sqrt_le (n/4); omega
  · have h1 := Nat.lt_succ_sqrt (n/4)
    have h2 := Nat.sqrt_le (n/4)
    have h3 : (Nat.sqrt (n/4)).succ * (Nat.sqrt (n/4)).succ
      = Nat.sqrt (n/4) * Nat.sqrt (n/4) + 2 * Nat.sqrt (n/4) + 1 := by
      simp only [Nat.succ_eq_add_one]; ring
    omega

open Classical in
noncomputable def p (n : ℕ) : ℕ :=
  if swapEnd n then n-1 else if swapEnd (n+1) then n+1 else n

lemma swapEnd_even {n : ℕ} (h : swapEnd n) : n % 2 = 0 ∧ 0 < n := by
  obtain ⟨k, j, h0, h1, _⟩ := h
  omega

lemma p_inv : Function.Involutive p := by
  intro n
  by_cases h : swapEnd n
  · have h1 := swapEnd_even h
    have e : p n = n - 1 := by simp [p, h]
    have h2 : ¬ swapEnd (n-1) := fun h2 => by have := swapEnd_even h2; omega
    have h3 : n - 1 + 1 = n := by omega
    rw [e]; simp [p, h2, h3, h]
  · by_cases h' : swapEnd (n+1)
    · have e : p n = n + 1 := by simp [p, h, h']
      rw [e]; simp [p, h']
    · have e : p n = n := by simp [p, h, h']
      rw [e, e]

/-- swapped pairs -/
lemma cmp_a {q t : ℕ} (ht : t % 2 = 1) (h : t + 1 ≤ 4*q) :
    f (4*(q*q)+t+1) < f (4*(q*q)+t) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ q by omega)
  have e3 := M3 v
  have e4 := M0 (v+1)
  have e : (v+1)*(v+1) = v*v+2*v+1 := by ring
  rw [show 4*(v+1) = 4*v+4 by ring] at e4
  by_cases h1 : t + 1 ≤ 2*(v+1)
  · apply f_same (L := 4*v+3) (by omega) _ (by omega)
    exact typeII (i := t+1) (by omega) (by omega) (by omega)
      (T3 (q := v) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
  · apply f_same (L := 4*v+4) (by omega) _ (by omega)
    exact typeII (i := t+1-2*(v+1)) (by omega) (by omega) (by omega)
      (T0 (q := v) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)

lemma cmp_b {q t : ℕ} (ht : t % 2 = 0) (h : t ≤ 4*q) (hq : 1 ≤ q) {v : ℕ}
    (hv : v = 4*(q*q)+t+2 ∧ t + 2 ≤ 4*q ∨ v = 4*(q*q)+t+1 ∧ t = 4*q) :
    f (4*(q*q)+t-1) < f v := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have e2 := M2 w
  have e3 := M3 w
  have e4 := M0 (w+1)
  have e : (w+1)*(w+1) = w*w+2*w+1 := by ring
  rw [show 4*(w+1) = 4*w+4 by ring] at e4
  by_cases h0 : t = 0
  · exact f_diff (4*w+2) (by omega) (by rw [e3]; omega) (by rw [e3]; omega)
  by_cases h1 : t + 2 ≤ 2*(w+1)
  · apply f_same (L := 4*w+3) (by omega) _ (by omega)
    have := EX1o (m := 4*w+3-t) (r := t) (u := 2*w+1) (by omega) (by omega) (by omega)
    rw [show 2*(2*w+1)+1 = 4*w+3 by ring] at this
    exact typeI (i := t) (by omega) (by omega) (by omega) this (by omega) (by omega)
  by_cases h2 : t = 2*(w+1)
  · exact f_diff (4*w+3) (by omega) (by rw [e4]; omega) (by rw [e4]; omega)
  · apply f_same (L := 4*w+4) (by omega) _ (by omega)
    have := EX1e (m := 4*w+4-(t-2*(w+1))) (r := t-2*(w+1)) (u := 2*w+2)
      (by omega) (by omega) (by omega)
    rw [show 2*(2*w+2) = 4*w+4 by ring] at this
    exact typeI (i := t-2*(w+1)) (by omega) (by omega) (by omega) this (by omega) (by omega)

lemma cmp_c {q t v : ℕ} (h : 4*q+1 ≤ t) (h' : t ≤ 8*q+2)
    (hv : v = 4*(q*q)+t+1 ∧ t ≤ 8*q+1 ∨ v = 4*(q*q)+t+2 ∧ t = 8*q+2) :
    f (4*(q*q)+t) < f v := by
  have e0 := M0 q
  have e1 := M1 q
  have e2 := M2 q
  have e3 := M3 q
  by_cases h1 : t = 4*q+1
  · exact f_diff (4*q) (by omega) (by rw [e1]; omega) (by rw [e1]; omega)
  by_cases h2 : t ≤ 6*q+1
  · apply f_same (L := 4*q+1) (by omega) _ (by omega)
    by_cases h3 : t % 2 = 0
    · exact typeII (i := t-4*q) (by omega) (by omega) (by omega)
        (T1 (q := q) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
    · exact typeI (i := t-4*q-1) (by omega) (by omega) (by omega)
        (EX0 (L := 4*q+1) (by omega) (by omega) (by omega)) (by omega) (by omega)
  by_cases h4 : t = 6*q+2
  · exact f_diff (4*q+1) (by omega) (by rw [e2]; omega) (by rw [e2]; omega)
  · apply f_same (L := 4*q+2) (by omega) _ (by omega)
    by_cases h3 : t % 2 = 1
    · exact typeII (i := t-6*q-1) (by omega) (by omega) (by omega)
        (T2 (q := q) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
    · exact typeI (i := t-6*q-2) (by omega) (by omega) (by omega)
        (EX0 (L := 4*q+2) (by omega) (by omega) (by omega)) (by omega) (by omega)

lemma cmp_e (q : ℕ) : f (4*(q*q)+(8*q+3)+1) < f (4*(q*q)+(8*q+3)) := by
  have e2 := M2 q
  have e3 := M3 q
  apply f_same (L := 4*q+2) (by omega) _ (by omega)
  have := T3 (q := q) (m := 4*q+1) (r := 2) (by omega) (by omega) (by omega)
  convert this using 1 <;> omega

lemma f_zero : f 0 = 0 := Nat.le_zero.1 ((f_least 0).2 (by simp [a]))

lemma swapEnd_sq (q : ℕ) : swapEnd (4*(q*q)+(8*q+4)) := by
  have := (swapEnd_iff (q := q+1) (t := 0) (by omega)).2 ⟨rfl, by omega, by positivity⟩
  convert this using 1; ring

lemma mono : StrictMono (f ∘ p) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [Function.comp]
  obtain ⟨q, t, rfl, ht⟩ := block n
  have s0 := swapEnd_iff ht
  by_cases h1 : t = 8*q+3
  · subst h1
    have s1 : swapEnd (4*(q*q)+(8*q+3)+1) := swapEnd_sq q
    have s2 : ¬ swapEnd (4*(q*q)+(8*q+3)) := by rw [s0]; omega
    have a1 : p (4*(q*q)+(8*q+3)) = 4*(q*q)+(8*q+3)+1 := by simp only [p, s1, s2, if_true, if_false]
    have a2 : p (4*(q*q)+(8*q+3)+1) = 4*(q*q)+(8*q+3) := by
      simp only [p, s1, if_true, Nat.add_sub_cancel]
    rw [a1, a2]; exact cmp_e q
  have s1 := swapEnd_iff (q := q) (t := t+1) (by omega)
  rw [← add_assoc] at s1
  by_cases h2 : t = 8*q+2
  · subst h2
    have s2 : swapEnd (4*(q*q)+(8*q+2)+1+1) := swapEnd_sq q
    have s0' : ¬ swapEnd (4*(q*q)+(8*q+2)) := by rw [s0]; omega
    have s1' : ¬ swapEnd (4*(q*q)+(8*q+2)+1) := by rw [s1]; omega
    have a1 : p (4*(q*q)+(8*q+2)) = 4*(q*q)+(8*q+2) := by simp only [p, s0', s1', if_false]
    have a2 : p (4*(q*q)+(8*q+2)+1) = 4*(q*q)+(8*q+2)+2 := by
      simp only [p, s1', s2, if_true, if_false]
    rw [a1, a2]; exact cmp_c (by omega) (by omega) (by omega)
  have s2 := swapEnd_iff (q := q) (t := t+2) (by omega)
  rw [show 4*(q*q)+(t+2) = 4*(q*q)+t+1+1 by ring] at s2
  by_cases h3 : 4*q+1 ≤ t
  · have s0' : ¬ swapEnd (4*(q*q)+t) := by rw [s0]; omega
    have s1' : ¬ swapEnd (4*(q*q)+t+1) := by rw [s1]; omega
    have s2' : ¬ swapEnd (4*(q*q)+t+1+1) := by rw [s2]; omega
    have a1 : p (4*(q*q)+t) = 4*(q*q)+t := by simp only [p, s0', s1', if_false]
    have a2 : p (4*(q*q)+t+1) = 4*(q*q)+t+1 := by simp only [p, s1', s2', if_false]
    rw [a1, a2]; exact cmp_c (by omega) (by omega) (by omega)
  by_cases h4 : t % 2 = 1
  · have s0' : ¬ swapEnd (4*(q*q)+t) := by rw [s0]; omega
    have s1' : swapEnd (4*(q*q)+t+1) := by rw [s1]; omega
    have a1 : p (4*(q*q)+t) = 4*(q*q)+t+1 := by simp only [p, s0', s1', if_true, if_false]
    have a2 : p (4*(q*q)+t+1) = 4*(q*q)+t := by
      simp only [p, s1', if_true, Nat.add_sub_cancel]
    rw [a1, a2]; exact cmp_a h4 (by omega)
  have s1' : ¬ swapEnd (4*(q*q)+t+1) := by rw [s1]; omega
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have : t = 0 := by omega
    subst this
    have s0' : ¬ swapEnd (4*(0*0)+0) := by rw [s0]; omega
    have s2' : ¬ swapEnd (4*(0*0)+0+1+1) := by rw [s2]; omega
    have a1 : p (4*(0*0)+0) = 0 := by simp only [p, s0', s1', if_false]
    have a2 : p (4*(0*0)+0+1) = 1 := by simp only [p, s1', s2', if_false]
    rw [a1, a2, f_zero]
    exact f_ge (L := 0) (by decide)
  · have hqq : 0 < q*q := Nat.mul_pos hq hq
    have s0' : swapEnd (4*(q*q)+t) := by rw [s0]; omega
    have a1 : p (4*(q*q)+t) = 4*(q*q)+t-1 := by simp only [p, s0', if_true]
    rw [a1]
    by_cases h5 : t = 4*q
    · have s2' : ¬ swapEnd (4*(q*q)+t+1+1) := by rw [s2]; omega
      have a2 : p (4*(q*q)+t+1) = 4*(q*q)+t+1 := by simp only [p, s1', s2', if_false]
      rw [a2]; exact cmp_b (by omega) (by omega) hq (by omega)
    · have s2' : swapEnd (4*(q*q)+t+1+1) := by rw [s2]; omega
      have a2 : p (4*(q*q)+t+1) = 4*(q*q)+t+2 := by simp only [p, s1', s2', if_true, if_false]
      rw [a2]; exact cmp_b (by omega) (by omega) hq (by omega)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a227183_c2.main := by
  refine ⟨OMA_Helpers.f, OMA_Helpers.p, f_least, f_len, mono, p_inv, ?_⟩
  intro n
  refine ⟨fun h => by simp [p, h], fun h => ?_, fun h h' => by simp [p, h, h']⟩
  have h2 : ¬ OMA.S_oeis_a227183_c2.swapEnd n := fun h2 => by
    have := swapEnd_even h2
    have := swapEnd_even h
    omega
  simp [p, h, h2]
