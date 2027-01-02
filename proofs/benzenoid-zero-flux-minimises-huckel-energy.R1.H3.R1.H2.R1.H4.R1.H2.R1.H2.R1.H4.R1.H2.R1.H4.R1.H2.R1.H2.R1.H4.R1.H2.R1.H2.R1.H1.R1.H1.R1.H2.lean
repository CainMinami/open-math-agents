import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib
-- Credit: @SimonkingCat with Codex, original problem by @nlhoahiep.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/430697
-- Credit: @damred for the closed-six reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/431107
-- Credit: @GusEllerm for the H1 block identification. The elimination below
-- instead uses multiplication by a block matrix with scalar determinant pivot.
/-
The 12 by 12 expansion has six first-row contributions after index reversal.
Group terms by monomial and phase up to sign. Each block passes a sparse
signed residual to the final nonnegativity check. Together the monomial
and angle inequalities absorb every negative coefficient of the gap.
All bounds are applied without dividing by any input weight.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H1.lean
-- Credit: @djinyus (packed determinant, trigonometric and monomial certificate lemmas).
namespace BZ
open Finset

abbrev P := List (ℕ × ℤ)

/-- merge of two sorted sparse polynomials -/
noncomputable def mg (a : P) : P → P :=
  List.rec (motive := fun _ => P → P) (fun b => b)
    (fun x a ih b => List.rec (motive := fun _ => P) (x :: a)
      (fun y b ihb => bif Nat.ble x.1 y.1 then
        (bif Nat.beq x.1 y.1 then (x.1, x.2 + y.2) :: ih b else x :: ih (y :: b))
        else y :: ihb) b) a

theorem mg_nil (b : P) : mg [] b = b := rfl
theorem mg_cons_nil (x : ℕ × ℤ) (a : P) : mg (x :: a) [] = x :: a := rfl
theorem mg_cons (x y : ℕ × ℤ) (a b : P) : mg (x :: a) (y :: b) =
    bif Nat.ble x.1 y.1 then
      (bif Nat.beq x.1 y.1 then (x.1, x.2 + y.2) :: mg a b else x :: mg a (y :: b))
      else y :: mg (x :: a) b := rfl

section ring
variable {R : Type*} [CommRing R]

def ev (g : ℕ → R) (p : P) : R := (p.map fun t => (t.2 : R) * g t.1).sum

@[simp] theorem ev_nil (g : ℕ → R) : ev g [] = 0 := rfl
@[simp] theorem ev_cons (g : ℕ → R) (t : ℕ × ℤ) (p : P) :
    ev g (t :: p) = (t.2 : R) * g t.1 + ev g p := by simp [ev]
theorem ev_append (g : ℕ → R) (p q : P) : ev g (p ++ q) = ev g p + ev g q := by simp [ev]

theorem ev_mg (g : ℕ → R) (a : P) : ∀ b, ev g (mg a b) = ev g a + ev g b := by
  induction a with
  | nil => intro b; simp [mg_nil]
  | cons x a ih =>
    intro b
    induction b with
    | nil => simp [mg_cons_nil]
    | cons y b ihb =>
      rw [mg_cons]
      cases h1 : Nat.ble x.1 y.1
      · simp only [cond_false, ev_cons, ihb]; ring
      · cases h2 : Nat.beq x.1 y.1
        · simp only [cond_true, cond_false, ev_cons, ih]; ring
        · have h3 : x.1 = y.1 := Nat.eq_of_beq_eq_true h2
          simp only [cond_true, ev_cons, ih, h3]; push_cast; ring

theorem al_mg (Q : ℕ → Prop) (a : P) : ∀ b, (∀ t ∈ a, Q t.1) → (∀ t ∈ b, Q t.1) →
    ∀ t ∈ mg a b, Q t.1 := by
  induction a with
  | nil => intro b _ hb; simpa [mg_nil] using hb
  | cons x a ih =>
    intro b ha
    have hx := ha x (by simp)
    have ha' : ∀ t ∈ a, Q t.1 := fun t ht => ha t (by simp [ht])
    induction b with
    | nil => intro _; simpa [mg_cons_nil] using ha
    | cons y b ihb =>
      intro hb
      have hy := hb y (by simp)
      have hb' : ∀ t ∈ b, Q t.1 := fun t ht => hb t (by simp [ht])
      rw [mg_cons]
      cases h1 : Nat.ble x.1 y.1
      · intro t ht
        rcases List.mem_cons.mp ht with h | h
        · exact h ▸ hy
        · exact ihb hb' t h
      · cases h2 : Nat.beq x.1 y.1
        · intro t ht
          rcases List.mem_cons.mp ht with h | h
          · exact h ▸ hx
          · exact ih _ ha' hb t h
        · intro t ht
          rcases List.mem_cons.mp ht with h | h
          · rw [h]; exact hx
          · exact ih _ ha' hb' t h

/-- value of a packed monomial, 6 bits per exponent -/
def evK : List R → ℕ → R
  | [], _ => 1
  | a :: l, k => a ^ (k % 64) * evK l (k / 64)

def bd (c : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, k => Nat.ble (k % 64) c && bd c n (k / 64)

theorem evK_add {c c' : ℕ} (hc : c + c' ≤ 63) (l : List R) : ∀ a b, bd c l.length a = true →
    bd c' l.length b = true → evK l (a + b) = evK l a * evK l b := by
  induction l with
  | nil => intros; simp [evK]
  | cons x l ih =>
    intro a b ha hb
    simp only [List.length_cons, bd, Bool.and_eq_true, Nat.ble_eq] at ha hb
    have h1 : (a + b) % 64 = a % 64 + b % 64 := by omega
    have h2 : (a + b) / 64 = a / 64 + b / 64 := by omega
    simp only [evK, h1, h2, ih _ _ ha.2 hb.2, pow_add]; ring

theorem bd_add {c c' : ℕ} (hc : c + c' ≤ 63) (n : ℕ) : ∀ a b, bd c n a = true →
    bd c' n b = true → bd (c + c') n (a + b) = true := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a b ha hb
    simp only [bd, Bool.and_eq_true, Nat.ble_eq] at ha hb ⊢
    have h2 : (a + b) / 64 = a / 64 + b / 64 := by omega
    exact ⟨by omega, h2 ▸ ih _ _ ha.2 hb.2⟩

theorem bd_zero (c n : ℕ) : bd c n 0 = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bd, ih]
theorem evK_zero (l : List R) : evK l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [evK, ih]

def sh (k : ℕ) (c : ℤ) (p : P) : P := p.map fun t => (k + t.1, c * t.2)
noncomputable def ml (e : P) (s : ℤ) (p : P) : P :=
  e.foldr (fun t acc => mg (sh t.1 (s * t.2) p) acc) []

noncomputable def st (rec : List (List P) → P) : List (List P) → List (List P) → ℤ → P
  | _, [], _ => []
  | pre, c :: r, s => match c.headD [] with
    | [] => st rec (pre ++ [c]) r (-s)
    | e :: es => mg (ml (e :: es) s (rec ((pre ++ r).map List.tail))) (st rec (pre ++ [c]) r (-s))

noncomputable def pd : ℕ → List (List P) → P
  | 0, _ => [(0, 1)]
  | n + 1, cols => st (pd n) [] cols 1

theorem ev_sh {c c' : ℕ} (hc : c + c' ≤ 63) (l : List R) (k : ℕ) (hk : bd c l.length k = true)
    (s : ℤ) (p : P) (hp : ∀ t ∈ p, bd c' l.length t.1 = true) :
    ev (evK l) (sh k s p) = s * evK l k * ev (evK l) p := by
  induction p with
  | nil => simp [sh]
  | cons t p ih =>
    have h := ih fun t ht => hp t (by simp [ht])
    simp only [sh, List.map_cons, ev_cons] at h ⊢
    rw [h, evK_add hc l _ _ hk (hp t (by simp))]; push_cast; ring

theorem al_sh {c c' n : ℕ} (hc : c + c' ≤ 63) (k : ℕ) (hk : bd c n k = true)
    (s : ℤ) (p : P) (hp : ∀ t ∈ p, bd c' n t.1 = true) :
    ∀ t ∈ sh k s p, bd (c + c') n t.1 = true := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact bd_add hc n _ _ hk (hp u hu)

theorem ev_ml {c c' : ℕ} (hc : c + c' ≤ 63) (l : List R) (e : P)
    (he : ∀ t ∈ e, bd c l.length t.1 = true)
    (s : ℤ) (p : P) (hp : ∀ t ∈ p, bd c' l.length t.1 = true) :
    ev (evK l) (ml e s p) = s * ev (evK l) e * ev (evK l) p := by
  induction e with
  | nil => simp [ml]
  | cons t e ih =>
    have h := ih fun t ht => he t (by simp [ht])
    simp only [ml, List.foldr_cons] at h ⊢
    rw [ev_mg, h, ev_sh hc l _ (he t (by simp)) _ _ hp, ev_cons]; push_cast; ring

theorem al_ml {c c' n : ℕ} (hc : c + c' ≤ 63) (e : P)
    (he : ∀ t ∈ e, bd c n t.1 = true)
    (s : ℤ) (p : P) (hp : ∀ t ∈ p, bd c' n t.1 = true) :
    ∀ t ∈ ml e s p, bd (c + c') n t.1 = true := by
  induction e with
  | nil => simp [ml]
  | cons t e ih =>
    have h := ih fun t ht => he t (by simp [ht])
    exact al_mg (fun k => bd (c + c') n k = true) _ _
      (al_sh hc _ (he t (by simp)) _ _ hp) h

def Gd (n : ℕ) (X : List (List P)) : Prop := ∀ c ∈ X, ∀ e ∈ c, ∀ t ∈ e, bd 2 n t.1 = true

theorem Gd.tail {n : ℕ} {X : List (List P)} (h : Gd n X) : Gd n (X.map List.tail) := by
  intro c hc e he t ht
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  exact h d hd e (List.mem_of_mem_tail he) t ht

theorem headD_mem {n : ℕ} {c : List P} (h : ∀ e ∈ c, ∀ t ∈ e, bd 2 n t.1 = true) :
    ∀ t ∈ c.headD [], bd 2 n t.1 = true := by
  cases c with
  | nil => simp
  | cons e c => exact h e (by simp)

theorem st_spec (l : List R) (rec : List (List P) → P) (m : ℕ) (hm : 2 + m ≤ 63)
    (Hr : ∀ X, Gd l.length X → ∀ t ∈ rec X, bd m l.length t.1 = true) :
    ∀ (r pre : List (List P)) (s : ℤ), Gd l.length pre → Gd l.length r →
    (∀ t ∈ st rec pre r s, bd (2 + m) l.length t.1 = true) ∧
    ev (evK l) (st rec pre r s) = ∑ j ∈ range r.length, (s : R) * (-1) ^ j *
      ev (evK l) ((r.getD j []).headD []) *
      ev (evK l) (rec ((pre ++ r.eraseIdx j).map List.tail)) := by
  intro r
  induction r with
  | nil => intro pre s _ _; simp [st]
  | cons c r ih =>
    intro pre s hp hr
    have hc := hr c (by simp)
    have hr' : Gd l.length r := fun d hd => hr d (by simp [hd])
    have hp' : Gd l.length (pre ++ [c]) := by
      intro d hd
      rcases List.mem_append.mp hd with h | h
      · exact hp d h
      · rw [List.mem_singleton.mp h]; exact hc
    have hpr : Gd l.length (pre ++ r) := by
      intro d hd
      rcases List.mem_append.mp hd with h | h
      · exact hp d h
      · exact hr' d h
    obtain ⟨i1, i2⟩ := ih (pre ++ [c]) (-s) hp' hr'
    have key : (∑ j ∈ range (c :: r).length, (s : R) * (-1) ^ j *
        ev (evK l) (((c :: r).getD j []).headD []) *
        ev (evK l) (rec ((pre ++ (c :: r).eraseIdx j).map List.tail))) =
        s * ev (evK l) (c.headD []) * ev (evK l) (rec ((pre ++ r).map List.tail)) +
        ev (evK l) (st rec (pre ++ [c]) r (-s)) := by
      rw [i2, List.length_cons, sum_range_succ', add_comm]
      congr 1
      · simp
      · refine sum_congr rfl fun j _ => ?_
        simp only [List.getD_cons_succ, List.eraseIdx_cons_succ, List.append_assoc,
          List.singleton_append]
        push_cast; ring
    rw [key]
    have hh := headD_mem hc
    cases h : c.headD [] with
    | nil =>
      have e1 : st rec pre (c :: r) s = st rec (pre ++ [c]) r (-s) := by
        rw [st]; rw [h]
      rw [e1]
      exact ⟨i1, by simp⟩
    | cons e es =>
      have e1 : st rec pre (c :: r) s =
          mg (ml (e :: es) s (rec ((pre ++ r).map List.tail))) (st rec (pre ++ [c]) r (-s)) := by
        rw [st]; rw [h]
      rw [h] at hh
      rw [e1]
      have hrec := Hr _ hpr.tail
      exact ⟨al_mg (fun k => bd (2 + m) l.length k = true) _ _ (al_ml hm _ hh _ _ hrec) i1,
        by rw [ev_mg, ev_ml hm l _ hh _ _ hrec]⟩

theorem getD_erase (cols : List (List P)) (j k : ℕ) :
    (cols.eraseIdx j).getD k [] = cols.getD (if k < j then k else k + 1) [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
  split <;> rfl

theorem pd_det (l : List R) : ∀ n, 2 * n ≤ 60 → ∀ cols : List (List P), cols.length = n →
    Gd l.length cols → (∀ X, Gd l.length X → ∀ t ∈ pd n X, bd (2 * n) l.length t.1 = true) ∧
    ev (evK l) (pd n cols) =
      Matrix.det (Matrix.of fun i j : Fin n => ev (evK l) ((cols.getD j []).getD i [])) := by
  intro n
  induction n with
  | zero =>
    intro _ cols _ _
    refine ⟨fun X _ t ht => ?_, by simp [pd, evK_zero]⟩
    simp only [pd, List.mem_singleton] at ht
    subst ht; exact bd_zero _ _
  | succ n ih =>
    intro hn cols hl hg
    have Hr : ∀ X, Gd l.length X → ∀ t ∈ pd n X, bd (2 * n) l.length t.1 = true :=
      (ih (by omega) (List.replicate n []) (by simp) (by
        intro c hc e he; rw [List.eq_of_mem_replicate hc] at he; simp at he)).1
    refine ⟨fun X hX => ?_, ?_⟩
    · have := (st_spec l (pd n) (2 * n) (by omega) Hr X [] 1 (by intro c hc; simp at hc) hX).1
      rw [show 2 * (n + 1) = 2 + 2 * n by ring]; exact this
    · rw [pd, (st_spec l (pd n) (2 * n) (by omega) Hr cols [] 1 (by intro c hc; simp at hc) hg).2,
        Matrix.det_succ_row_zero, hl, Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hge : Gd l.length (cols.eraseIdx j) := fun c hc => hg c (List.mem_of_mem_eraseIdx hc)
      rw [List.nil_append, (ih (by omega) ((cols.eraseIdx j).map List.tail)
        (by rw [List.length_map, List.length_eraseIdx, hl, if_pos j.isLt]; rfl) hge.tail).2]
      have h0 : ∀ c : List P, c.headD [] = c.getD 0 [] := by intro c; cases c <;> rfl
      have ht : ∀ (c : List P) (i : ℕ), c.tail.getD i [] = c.getD (i + 1) [] := by
        intro c i; cases c <;> simp
      rw [h0]
      simp only [Int.cast_one, one_mul, Matrix.of_apply, Fin.val_zero]
      congr 2
      ext i k
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ]
      have hm : ((cols.eraseIdx j).map List.tail).getD k [] = ((cols.eraseIdx j).getD k []).tail := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (cols.eraseIdx j)[(k : ℕ)]? <;> rfl
      rw [hm, ht, getD_erase]
      congr 3
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split <;> simp
end ring

/-! single digit moves -/
section
variable {R : Type*} [CommRing R]
theorem evK_addA (l : List R) : ∀ (a k : ℕ), k / 64 ^ a % 64 ≤ 62 →
    evK l (k + 64 ^ a) = l.getD a 1 * evK l k := by
  induction l with
  | nil => intros; simp [evK]
  | cons x l ih =>
    intro a k h
    cases a with
    | zero =>
      simp only [pow_zero, Nat.div_one] at h ⊢
      have h1 : (k + 1) % 64 = k % 64 + 1 := by omega
      have h2 : (k + 1) / 64 = k / 64 := by omega
      simp only [evK, h1, h2, List.getD_cons_zero, pow_succ]; ring
    | succ a =>
      have e : (64 : ℕ) ^ (a + 1) = 64 * 64 ^ a := by ring
      have h1 : (k + 64 ^ (a + 1)) % 64 = k % 64 := by rw [e]; omega
      have h2 : (k + 64 ^ (a + 1)) / 64 = k / 64 + 64 ^ a := by rw [e]; omega
      have h3 : k / 64 / 64 ^ a % 64 ≤ 62 := by rwa [Nat.div_div_eq_div_mul, ← e]
      simp only [evK, h1, h2, ih a _ h3, List.getD_cons_succ]; ring

theorem evK_subA (l : List R) (a k : ℕ) (h : 1 ≤ k / 64 ^ a % 64) :
    evK l k = l.getD a 1 * evK l (k - 64 ^ a) := by
  have hp : 0 < 64 ^ a := by positivity
  have h1 : 64 ^ a ≤ k := by
    by_contra hh
    rw [Nat.div_eq_of_lt (by omega)] at h; simp at h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rw [Nat.add_sub_cancel]
  apply evK_addA
  rw [Nat.add_div_right _ hp] at h
  omega

theorem evK_append (l l' : List R) : ∀ k, evK (l ++ l') k = evK l k * evK l' (k / 64 ^ l.length) := by
  induction l with
  | nil => intro k; simp [evK]
  | cons x l ih =>
    intro k
    simp only [List.cons_append, evK, ih, List.length_cons, Nat.div_div_eq_div_mul]
    rw [show 64 * 64 ^ l.length = 64 ^ (l.length + 1) by ring]; ring

theorem evK_mod (l : List R) : ∀ k, evK l (k % 64 ^ l.length) = evK l k := by
  induction l with
  | nil => intro k; simp [evK]
  | cons x l ih =>
    intro k
    simp only [evK, List.length_cons]
    have e : (64 : ℕ) ^ (l.length + 1) = 64 * 64 ^ l.length := by ring
    have h1 : k % 64 ^ (l.length + 1) % 64 = k % 64 := by
      rw [e]; exact Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)
    have h2 : k % 64 ^ (l.length + 1) / 64 = k / 64 % 64 ^ l.length := by
      rw [e, Nat.mod_mul_right_div_self]
    rw [h1, h2, ih]
end

/-! phases -/
noncomputable def el : List ℝ → List ℂ
  | [] => [Complex.I]
  | φ :: l => Complex.exp (φ * Complex.I) :: Complex.exp (-(φ * Complex.I)) :: el l
noncomputable def ak : List ℝ → ℕ → ℝ
  | [], _ => 0
  | φ :: l, k => (((k % 64 : ℕ) : ℝ) - ((k / 64 % 64 : ℕ) : ℝ)) * φ + ak l (k / 4096)
def lI : ℕ → ℕ → ℕ
  | 0, k => k % 64
  | n + 1, k => lI n (k / 4096)
def okp : ℕ → ℕ → Bool
  | 0, k => Nat.beq (k % 64 % 2) 0
  | n + 1, k => Nat.ble (k % 64) 1 && (Nat.ble (k / 64 % 64) 1 && okp n (k / 4096))
def sg (n k : ℕ) : ℤ := bif Nat.beq (lI n k % 4) 0 then 1 else -1

theorem evK_el (l : List ℝ) : ∀ k, evK (el l) k =
    Complex.exp (ak l k * Complex.I) * Complex.I ^ lI l.length k := by
  induction l with
  | nil => intro k; simp [el, evK, ak, lI]
  | cons φ l ih =>
    intro k
    simp only [el, evK, ih, ak, lI, List.length_cons, Nat.div_div_eq_div_mul]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2
    push_cast; ring

theorem okp_even : ∀ n k, okp n k = true → lI n k % 2 = 0 := by
  intro n
  induction n with
  | zero => intro k h; exact Nat.eq_of_beq_eq_true h
  | succ n ih =>
    intro k h
    simp only [okp, Bool.and_eq_true] at h
    exact ih _ h.2.2

theorem re_el (l : List ℝ) (k : ℕ) (h : okp l.length k = true) :
    (evK (el l) k).re = (sg l.length k : ℝ) * Real.cos (ak l k) := by
  have he := okp_even _ _ h
  have hI : (Complex.I : ℂ) ^ lI l.length k = ((sg l.length k : ℝ) : ℂ) := by
    have hp : ∀ n : ℕ, (Complex.I : ℂ) ^ n = Complex.I ^ (n % 4) := by
      intro n
      conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
    rw [hp, sg]
    rcases (by omega : lI l.length k % 4 = 0 ∨ lI l.length k % 4 = 2) with h4 | h4
    · rw [h4]; simp
    · rw [h4, show Nat.beq 2 0 = false from rfl]; simp
  rw [evK_el, hI, mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

def cod : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k => (1 + k % 64 - k / 64 % 64) + 4 * cod n (k / 4096)
def cod' : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k => (1 + k / 64 % 64 - k % 64) + 4 * cod' n (k / 4096)
noncomputable def ac : List ℝ → ℕ → ℝ
  | [], _ => 0
  | φ :: l, c => (((c % 4 : ℕ) : ℝ) - 1) * φ + ac l (c / 4)

theorem cod_lt : ∀ n k, okp n k = true → cod n k < 4 ^ n ∧ cod' n k < 4 ^ n := by
  intro n
  induction n with
  | zero => intro k _; simp [cod, cod']
  | succ n ih =>
    intro k h
    simp only [okp, Bool.and_eq_true, Nat.ble_eq] at h
    have := ih _ h.2.2
    simp only [cod, cod', pow_succ]; omega

theorem ac_cod (l : List ℝ) : ∀ k, okp l.length k = true →
    ac l (cod l.length k) = ak l k ∧ ac l (cod' l.length k) = -ak l k := by
  induction l with
  | nil => intro k _; simp [ac, ak]
  | cons φ l ih =>
    intro k h
    simp only [List.length_cons, okp, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have := ih _ h3
    simp only [List.length_cons, ac, ak, cod, cod']
    have a1 : (1 + k % 64 - k / 64 % 64 + 4 * cod l.length (k / 4096)) % 4 = 1 + k % 64 - k / 64 % 64 := by omega
    have a2 : (1 + k % 64 - k / 64 % 64 + 4 * cod l.length (k / 4096)) / 4 = cod l.length (k / 4096) := by omega
    have b1 : (1 + k / 64 % 64 - k % 64 + 4 * cod' l.length (k / 4096)) % 4 = 1 + k / 64 % 64 - k % 64 := by omega
    have b2 : (1 + k / 64 % 64 - k % 64 + 4 * cod' l.length (k / 4096)) / 4 = cod' l.length (k / 4096) := by omega
    rw [a1, a2, b1, b2, this.1, this.2, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    constructor <;> ring

theorem ac_low (l : List ℝ) : ∀ c m, ac l (c + 4 ^ l.length * m) = ac l c := by
  induction l with
  | nil => intros; rfl
  | cons φ l ih =>
    intro c m
    have e : 4 ^ (l.length + 1) * m = 4 * (4 ^ l.length * m) := by ring
    simp only [ac, List.length_cons]
    have a1 : (c + 4 ^ (l.length + 1) * m) % 4 = c % 4 := by rw [e]; omega
    have a2 : (c + 4 ^ (l.length + 1) * m) / 4 = c / 4 + 4 ^ l.length * m := by rw [e]; omega
    rw [a1, a2, ih]

/-- value of a term of the final real polynomial: monomial times `1 - cos` -/
noncomputable def gv (vr φ : List ℝ) (k : ℕ) : ℝ := evK vr (k / 16384) * (1 - Real.cos (ac φ k))

theorem gv_mk (vr φ : List ℝ) (hφ : φ.length = 7) (c w : ℕ) (hc : c < 16384) :
    gv vr φ (c + 16384 * w) = evK vr w * (1 - Real.cos (ac φ c)) := by
  unfold gv
  have h := ac_low φ c w
  rw [hφ, show (4 : ℕ) ^ 7 = 16384 by norm_num] at h
  rw [h, show (c + 16384 * w) / 16384 = w by omega]

/-! substitution x_a x_b = x_w + x_s^2 -/
theorem ac_mid (φ : List ℝ) (h : φ.length = 7) : ac φ 5461 = 0 := by
  match φ, h with
  | [a, b, c, d, e, f, g], _ => norm_num [ac]

/-! merge sort -/
noncomputable def prs : List P → List P
  | a :: b :: l => mg a b :: prs l
  | [a] => [a]
  | [] => []
noncomputable def rep : ℕ → List P → List P
  | 0, l => l
  | n + 1, l => rep n (prs l)
noncomputable def srt (p : P) : P := (rep 17 (p.map fun t => [t])).foldr mg []

theorem prs_sum (g : ℕ → ℝ) : ∀ l : List P, ((prs l).map (ev g)).sum = (l.map (ev g)).sum
  | a :: b :: l => by simp [prs, ev_mg, prs_sum g l, add_assoc]
  | [a] => by simp [prs]
  | [] => by simp [prs]
theorem rep_sum (g : ℕ → ℝ) : ∀ n (l : List P), ((rep n l).map (ev g)).sum = (l.map (ev g)).sum
  | 0, l => rfl
  | n + 1, l => by rw [rep, rep_sum g n, prs_sum]
theorem srt_ev (g : ℕ → ℝ) (p : P) : ev g (srt p) = ev g p := by
  have h1 : ∀ l : List P, ev g (l.foldr mg []) = (l.map (ev g)).sum := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp [ev_mg, ih]
  rw [srt, h1, rep_sum]
  induction p with
  | nil => rfl
  | cons t p ih => simp only [List.map_cons, List.sum_cons, ih, ev_cons, ev_nil, add_zero]

/-! monomial bounds -/
/-- a rule `(l, r, h)` stands for `l ≤ (1/2)^h r` -/
abbrev Rl := ℕ × ℕ × ℕ
def Rok (vr : List ℝ) (r : Rl) : Prop :=
  bd 2 vr.length r.1 = true ∧ bd 2 vr.length r.2.1 = true ∧
    evK vr r.1 ≤ (1 / 2 : ℝ) ^ r.2.2 * evK vr r.2.1

theorem evK_nonneg (l : List ℝ) (h : ∀ x ∈ l, 0 ≤ x) : ∀ k, 0 ≤ evK l k := by
  induction l with
  | nil => intro k; simp [evK]
  | cons x l ih =>
    intro k
    exact mul_nonneg (pow_nonneg (h x (by simp)) _) (ih (fun y hy => h y (by simp [hy])) _)

theorem bd_mono {c c' : ℕ} (h : c ≤ c') : ∀ n k, bd c n k = true → bd c' n k = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro k hk
    simp only [bd, Bool.and_eq_true, Nat.ble_eq] at hk ⊢
    exact ⟨hk.1.trans h, ih _ hk.2⟩

def suL : List Rl → ℕ
  | [] => 0
  | r :: l => r.1 + suL l
def suR : List Rl → ℕ
  | [] => 0
  | r :: l => r.2.1 + suR l
def suH : List Rl → ℕ
  | [] => 0
  | r :: l => r.2.2 + suH l

theorem su_spec (vr : List ℝ) (hv : ∀ x ∈ vr, 0 ≤ x) : ∀ l : List Rl, (∀ r ∈ l, Rok vr r) →
    l.length ≤ 11 → bd (2 * l.length) vr.length (suL l) = true ∧
    bd (2 * l.length) vr.length (suR l) = true ∧
    evK vr (suL l) ≤ (1 / 2 : ℝ) ^ suH l * evK vr (suR l) := by
  intro l
  induction l with
  | nil => intro _ _; exact ⟨bd_zero _ _, bd_zero _ _, by simp [suL, suR, suH]⟩
  | cons r l ih =>
    intro h hl
    obtain ⟨a1, a2, a3⟩ := h r (by simp)
    simp only [List.length_cons] at hl ⊢
    obtain ⟨b1, b2, b3⟩ := ih (fun s hs => h s (by simp [hs])) (by omega)
    rw [show 2 * (l.length + 1) = 2 + 2 * l.length by ring]
    refine ⟨bd_add (by omega) _ _ _ a1 b1, bd_add (by omega) _ _ _ a2 b2, ?_⟩
    simp only [suL, suR, suH]
    rw [evK_add (by omega) vr _ _ a1 b1, evK_add (by omega) vr _ _ a2 b2, pow_add]
    calc _ ≤ ((1 / 2 : ℝ) ^ r.2.2 * evK vr r.2.1) * ((1 / 2 : ℝ) ^ suH l * evK vr (suR l)) :=
          mul_le_mul a3 b3 (evK_nonneg vr hv _)
            (mul_nonneg (by positivity) (evK_nonneg vr hv _))
      _ = _ := by ring

structure Mv where
  c : ℕ
  e : ℕ
  f1 : ℕ
  f2 : ℕ
  A : ℕ
  B : ℕ
  M : ℕ
  C : ℕ
  us : List ℕ

def usR (RL : List Rl) (us : List ℕ) : List Rl := us.map fun i => RL.getD i (0, 0, 0)

def mok (RL : List Rl) (m : Mv) : Bool :=
  Nat.ble (usR RL m.us).length 11 && (Nat.ble (m.c + 1) 16384 && (bd 31 19 m.e && (bd 31 19 m.f1 && (bd 31 19 m.f2 && (bd 40 19 m.C &&
    (Nat.beq (m.e + m.e) (m.C + suL (usR RL m.us)) && (Nat.beq (m.f1 + m.f2) (m.C + suR (usR RL m.us)) &&
      Nat.ble (m.M * m.M) (4 * m.A * m.B * 2 ^ suH (usR RL m.us)))))))))

def mct (m : Mv) : P := [(m.c + 16384 * m.f1, -(m.A : ℤ)), (m.c + 16384 * m.f2, -(m.B : ℤ)),
  (m.c + 16384 * m.e, (m.M : ℤ))]

theorem usR_ok (vr : List ℝ) (RL : List Rl) (hR : ∀ r ∈ RL, Rok vr r) (us : List ℕ) :
    ∀ r ∈ usR RL us, Rok vr r := by
  intro r hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  rw [List.getD_eq_getElem?_getD]
  cases h : RL[i]? with
  | none => simp only [Option.getD_none]; exact ⟨bd_zero _ _, bd_zero _ _, by simp [evK_zero]⟩
  | some s => exact hR s (List.mem_of_getElem? h)

theorem mv_real {x y z a b m h : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : x * x * h ≤ y * z) (h2 : m * m ≤ 4 * a * b * h) :
    m * x ≤ a * y + b * z := by
  apply le_of_sq_le_sq _ (by positivity)
  have e1 : (m * x) ^ 2 ≤ 4 * a * b * h * (x * x) := by nlinarith [mul_self_nonneg x]
  have e2 : 4 * a * b * (x * x * h) ≤ 4 * a * b * (y * z) := mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith [sq_nonneg (a * y - b * z)]

theorem one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]

theorem mv_spec (vr φ : List ℝ) (hl : vr.length = 19) (hφ : φ.length = 7) (hv : ∀ x ∈ vr, 0 ≤ x)
    (RL : List Rl) (hR : ∀ r ∈ RL, Rok vr r) (m : Mv) (h : mok RL m = true) :
    ev (gv vr φ) (mct m) ≤ 0 := by
  simp only [mok, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have h6 := Nat.eq_of_beq_eq_true h6
  have h7 := Nat.eq_of_beq_eq_true h7
  obtain ⟨s1, s2, s3⟩ := su_spec vr hv _ (usR_ok vr RL hR m.us) h0
  rw [← hl] at h2 h3 h4 h5
  have e1 := evK_add (by norm_num : 31 + 31 ≤ 63) vr _ _ h2 h2
  have e2 := evK_add (by norm_num : 31 + 31 ≤ 63) vr _ _ h3 h4
  rw [h6, evK_add (by omega) vr _ _ h5 s1] at e1
  rw [h7, evK_add (by omega) vr _ _ h5 s2] at e2
  have key : (m.M : ℝ) * evK vr m.e ≤ m.A * evK vr m.f1 + m.B * evK vr m.f2 := by
    refine mv_real (h := 2 ^ suH (usR RL m.us)) (evK_nonneg vr hv _) (evK_nonneg vr hv _)
      (by positivity) (by positivity) ?_ (by exact_mod_cast h8)
    rw [← e1, ← e2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (evK_nonneg vr hv _)
    calc _ ≤ ((1 / 2 : ℝ) ^ suH (usR RL m.us) * evK vr (suR (usR RL m.us))) * 2 ^ suH (usR RL m.us) :=
          mul_le_mul_of_nonneg_right s3 (by positivity)
      _ = ((1 / 2 : ℝ) * 2) ^ suH (usR RL m.us) * evK vr (suR (usR RL m.us)) := by rw [mul_pow]; ring
      _ = _ := by norm_num
  simp only [mct, ev_cons, ev_nil, gv_mk vr φ hφ _ _ (by omega : m.c < 16384)]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr key) (one_sub_cos_nonneg (ac φ m.c))]

/-! angle splits -/
structure Sp where
  c : ℕ
  e : ℕ
  X : ℕ
  b : List (ℕ × Bool)

def sd (b : Bool) (n : ℕ) : ℤ := bif b then (n : ℤ) - 1 else 1 - (n : ℤ)
def dsum : List (ℕ × Bool) → ℤ
  | [] => 0
  | x :: l => sd x.2 (x.1 % 4) + dsum l
def aok : ℕ → ℕ → List (ℕ × Bool) → Bool
  | 0, _, _ => true
  | n + 1, c, l => decide (((c % 4 : ℕ) : ℤ) - 1 = dsum l) && aok n (c / 4) (l.map fun x => (x.1 / 4, x.2))

noncomputable def asum (φ : List ℝ) : List (ℕ × Bool) → ℝ
  | [] => 0
  | x :: l => (bif x.2 then ac φ x.1 else -ac φ x.1) + asum φ l

theorem asum_cons (a : ℝ) (φ : List ℝ) (l : List (ℕ × Bool)) : asum (a :: φ) l =
    (dsum l : ℝ) * a + asum φ (l.map fun x => (x.1 / 4, x.2)) := by
  induction l with
  | nil => simp [asum, dsum]
  | cons x l ih =>
    simp only [asum, ih, dsum, List.map_cons, sd, ac]
    cases x.2 <;> simp only [cond_true, cond_false, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one] <;> ring

theorem aok_spec (φ : List ℝ) : ∀ c l, aok φ.length c l = true → ac φ c = asum φ l := by
  induction φ with
  | nil =>
    intro c l _
    induction l with
    | nil => rfl
    | cons x l ih =>
      have ih' : (0 : ℝ) = asum [] l := ih rfl
      simp only [asum, ac, ← ih']; cases x.2 <;> simp
  | cons a φ ih =>
    intro c l h
    simp only [List.length_cons, aok, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [asum_cons, ac, ih _ _ h.2, ← h.1, Int.cast_sub, Int.cast_natCast, Int.cast_one]

theorem abs_sin_add (a b : ℝ) : |Real.sin (a + b)| ≤ |Real.sin a| + |Real.sin b| := by
  rw [Real.sin_add]
  calc _ ≤ |Real.sin a * Real.cos b| + |Real.cos a * Real.sin b| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg (Real.sin a), abs_nonneg (Real.sin b), Real.abs_cos_le_one a,
        Real.abs_cos_le_one b]
theorem cos_half (x : ℝ) : 1 - Real.cos x = 2 * |Real.sin (x / 2)| ^ 2 := by
  rw [sq_abs]
  have h := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
theorem cos2 (a b : ℝ) : 1 - Real.cos (a + b) ≤ 2 * ((1 - Real.cos a) + (1 - Real.cos b)) := by
  rw [cos_half, cos_half, cos_half, add_div]
  have := abs_sin_add (a / 2) (b / 2)
  nlinarith [abs_nonneg (Real.sin (a / 2 + b / 2)), sq_nonneg (|Real.sin (a / 2)| - |Real.sin (b / 2)|)]
theorem cos3 (a b c : ℝ) : 1 - Real.cos (a + (b + c)) ≤
    3 * ((1 - Real.cos a) + ((1 - Real.cos b) + (1 - Real.cos c))) := by
  rw [cos_half, cos_half a, cos_half b, cos_half c, add_div, add_div]
  have h1 := abs_sin_add (a / 2) (b / 2 + c / 2)
  have h2 := abs_sin_add (b / 2) (c / 2)
  set x := |Real.sin (a / 2)|
  set y := |Real.sin (b / 2)|
  set z := |Real.sin (c / 2)|
  have h3 : |Real.sin (a / 2 + (b / 2 + c / 2))| ≤ x + y + z := by linarith
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

def sok (s : Sp) : Bool := aok 7 s.c s.b && (Nat.ble (s.c + 1) 16384 && match s.b with
  | [x, y] => Nat.ble (x.1 + 1) 16384 && Nat.ble (y.1 + 1) 16384
  | [x, y, z] => Nat.ble (x.1 + 1) 16384 && (Nat.ble (y.1 + 1) 16384 && Nat.ble (z.1 + 1) 16384)
  | _ => false)
def sct (s : Sp) : P := (s.c + 16384 * s.e, (s.X : ℤ)) ::
  s.b.map fun x => (x.1 + 16384 * s.e, -((s.b.length * s.X : ℕ) : ℤ))

theorem cos_sd (φ : List ℝ) (x : ℕ × Bool) :
    Real.cos (bif x.2 then ac φ x.1 else -ac φ x.1) = Real.cos (ac φ x.1) := by
  cases x.2 <;> simp

theorem sp_spec (vr φ : List ℝ) (hφ : φ.length = 7) (hv : ∀ x ∈ vr, 0 ≤ x) (s : Sp)
    (h : sok s = true) : ev (gv vr φ) (sct s) ≤ 0 := by
  obtain ⟨c, e, X, b⟩ := s
  simp only [sok, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have ha := aok_spec φ c b (by rw [hφ]; exact h1)
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) X) (evK_nonneg vr hv e)
  match b, h3, ha with
  | [x, y], h3, ha =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at h3
    simp only [asum, add_zero] at ha
    have k := cos2 (bif x.2 then ac φ x.1 else -ac φ x.1) (bif y.2 then ac φ y.1 else -ac φ y.1)
    rw [← ha, cos_sd, cos_sd] at k
    simp only [sct, List.map_cons, List.map_nil, ev_cons, ev_nil, gv_mk vr φ hφ _ _ (by omega : c < 16384),
      gv_mk vr φ hφ _ _ (by omega : x.1 < 16384), gv_mk vr φ hφ _ _ (by omega : y.1 < 16384),
      List.length_cons, List.length_nil]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left k hp]
  | [x, y, z], h3, ha =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at h3
    simp only [asum, add_zero] at ha
    have k := cos3 (bif x.2 then ac φ x.1 else -ac φ x.1) (bif y.2 then ac φ y.1 else -ac φ y.1)
      (bif z.2 then ac φ z.1 else -ac φ z.1)
    rw [← ha, cos_sd, cos_sd, cos_sd] at k
    simp only [sct, List.map_cons, List.map_nil, ev_cons, ev_nil, gv_mk vr φ hφ _ _ (by omega : c < 16384),
      gv_mk vr φ hφ _ _ (by omega : x.1 < 16384), gv_mk vr φ hφ _ _ (by omega : y.1 < 16384),
      gv_mk vr φ hφ _ _ (by omega : z.1 < 16384), List.length_cons, List.length_nil]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left k hp]

/-! the whole check -/
def nn : ℤ → Bool
  | .ofNat _ => true
  | .negSucc _ => false

theorem flat_le (g : ℕ → ℝ) {α : Type} (f : α → P) (L : List α) (h : ∀ x ∈ L, ev g (f x) ≤ 0) :
    ev g (L.flatMap f) ≤ 0 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons, ev_append]
    linarith [h x (by simp), ih fun y hy => h y (by simp [hy])]

def COLS : List (List P) :=
  [[[(0, 1), (79228162514264337593543950338, 1), (19342813113834066795298818, 1)], [(401734535009990394915003934934464187794171027868771892068354, -1)], [], [], [], [(408011612800134249649326312833016870705079830673318263914498, -1)], [(401734511064747568885490523085290650630550748445698208825345, 1)], [], [], [], [], []],
  [[(401736043560288434774348881432319038879773652565095291551746, -1)], [(0, 1), (302231454903657293676546, 1), (73786976294838206466, 1)], [(401734511070593575434814134758105389966138247007191584210946, -1)], [], [], [], [], [(401734511064747568885490523085290650630550748445698208825345, 1)], [], [], [], []],
  [[], [(401734511438891988042201670145433967810641567960486585040898, -1)], [(0, 1), (1152921504606846978, 1), (281474976710658, 1)], [(401734511064748996133183229045171708916520215955233101053954, -1)], [], [], [], [], [(401734511064747568885490523085290650630550748445698208825345, 1)], [], [], []],
  [[], [], [(401734511064838912737823704517678380932595534148825214091266, -1)], [(0, 1), (4398046511106, 1), (1073741826, 1)], [(401734511064747569233939666812331637217046346455897576833026, -1)], [], [], [], [], [(401734511064747568885490523085290650630550748445698208825345, 1)], [], []],
  [[], [], [], [(401734511064747591186235721615913792166269021094128434282498, -1)], [(0, 1), (16777218, 1), (4098, 1)], [(401734511064747568885575593677020885246416592097556151140354, -1)], [], [], [], [], [(401734511064747568885490523085290650630550748445698208825345, 1)], []],
  [[(401832590779362985772425457619546824076729074532673979940866, -1)], [], [], [], [(401734511064747568890935040956025666045964742164606500470786, -1)], [(0, 1), (66, 1), (5070602400912917605986812821506, 1)], [], [], [], [], [], [(401734511064747568885490523085290650630550748445698208825345, 1)]],
  [[(401734511064747568885490523085290650630550748445698208825345, 1)], [], [], [], [], [], [(0, 1)], [(401734511064747568885490523085290650630550748445698208825345, 1)], [], [], [], [(401734511064747568885491852313286435546423652252758489169921, 1)]],
  [[], [(401734511064747568885490523085290650630550748445698208825345, 1)], [], [], [], [], [(401734511064747568885490523085290650630550748445698208825345, 1)], [(0, 1)], [(401734511064747568885490523085290650630550748445698208825345, 1)], [], [], []],
  [[], [], [(401734511064747568885490523085290650630550748445698208825345, 1)], [], [], [], [], [(401734511064747568885490523085290650630550748445698208825345, 1)], [(0, 1)], [(401734511064747568885490523085290650630550748445698208825345, 1)], [], []],
  [[], [], [], [(401734511064747568885490523085290650630550748445698208825345, 1)], [], [], [], [], [(401734511064747568885490523085290650630550748445698208825345, 1)], [(0, 1)], [(401734511064747568885490523085290650630550748445698208825345, 1)], []],
  [[], [], [], [], [(401734511064747568885490523085290650630550748445698208825345, 1)], [], [], [], [], [(401734511064747568885490523085290650630550748445698208825345, 1)], [(0, 1)], [(401734511064747568885490523085290650630550748445698208825345, 1)]],
  [[], [], [], [], [], [(401734511064747568885490523085290650630550748445698208825345, 1)], [(401734511064747568885490543854478084769861262567683525705729, 1)], [], [], [], [(401734511064747568885490523085290650630550748445698208825345, 1)], [(0, 1)]]]
def RL : List Rl := [(524288, 64, 0), (524288, 4096, 0), (137438953472, 16777216, 0), (137438953472, 1073741824, 0), (36028797018963968, 4398046511104, 0), (36028797018963968, 281474976710656, 0), (9444732965739290427392, 1152921504606846976, 0), (9444732965739290427392, 73786976294838206464, 0), (2475880078570760549798248448, 302231454903657293676544, 0), (2475880078570760549798248448, 19342813113834066795298816, 0), (649037107316853453566312041152512, 79228162514264337593543950336, 0), (649037107316853453566312041152512, 5070602400912917605986812821504, 0), (64, 0, 0), (4096, 0, 0), (262144, 0, 0), (16777216, 0, 0), (1073741824, 0, 0), (68719476736, 0, 0), (4398046511104, 0, 0), (281474976710656, 0, 0), (18014398509481984, 0, 0), (1152921504606846976, 0, 0), (73786976294838206464, 0, 0), (4722366482869645213696, 0, 0), (302231454903657293676544, 0, 0), (19342813113834066795298816, 0, 0), (1237940039285380274899124224, 0, 0), (79228162514264337593543950336, 0, 0), (5070602400912917605986812821504, 0, 0), (324518553658426726783156020576256, 0, 0)]
theorem hgood : (COLS.all fun c => c.all fun e => e.all fun t => bd 2 34 t.1) = true := by decide +kernel

noncomputable def MM (v : Fin 19 → ℝ) (θ : Fin 7 → ℝ) : Matrix (Fin 12) (Fin 12) ℂ := (let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1),x,0,0,0,0,0;x,C,x,0,0,0,0,x,0,0,0,0;0,x,C,x,0,0,0,0,x,0,0,0;0,0,x,C,x,0,0,0,0,x,0,0;0,0,0,x,C,x,0,0,0,0,x,0;y 0 1,0,0,0,x,C,0,0,0,0,0,x;x,0,0,0,0,0,C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);0,x,0,0,0,0,p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,0,x,0,0,0,0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,0,x,0,0,0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,0,x,0,0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;0,0,0,0,0,x,p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16])
def Lv (v : Fin 19 → ℝ) : List ℝ := [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14, v 15, v 16, v 17, v 18]
def Lz (_ : Fin 19 → ℝ) : List ℝ := []
def Lp (θ : Fin 7 → ℝ) : List ℝ := [θ 0, θ 1, θ 2, θ 3, θ 4, θ 5, θ 6]
noncomputable def LL (v : Fin 19 → ℝ) (θ : Fin 7 → ℝ) : List ℂ := (Lv v).map Complex.ofReal ++ el (Lp θ)

theorem hG : Gd 34 COLS := by
  have h := hgood
  simp only [List.all_eq_true] at h
  exact h

theorem evK_map (l : List ℝ) : ∀ k, evK (l.map Complex.ofReal) k = ((evK l k : ℝ) : ℂ) := by
  induction l with
  | nil => intro k; simp [evK]
  | cons x l ih => intro k; simp only [List.map_cons, evK, ih]; push_cast; ring

theorem re_term (v : Fin 19 → ℝ) (θ : Fin 7 → ℝ) (D : P) (h : ∀ t ∈ D, okp 7 (t.1 / 64 ^ 19) = true) :
    (ev (evK (LL v θ)) D).re = (D.map fun t => ((sg 7 (t.1 / 64 ^ 19) : ℝ) * t.2) * (evK (Lv v) t.1 *
      Real.cos (ak (Lp θ) (t.1 / 64 ^ 19)))).sum := by
  induction D with
  | nil => simp
  | cons t D ih =>
    have e : ((t.2 : ℂ) * evK (LL v θ) t.1).re = ((sg 7 (t.1 / 64 ^ 19) : ℝ) * t.2) * (evK (Lv v) t.1 *
      Real.cos (ak (Lp θ) (t.1 / 64 ^ 19))) := by
      have h1 := re_el (Lp θ) (t.1 / 64 ^ 19) (h t (by simp))
      rw [LL, evK_append, evK_map, List.length_map, show (Lv v).length = 19 from rfl,
        ← mul_assoc, show (t.2 : ℂ) * ((evK (Lv v) t.1 : ℝ) : ℂ) = (((t.2 : ℝ) * evK (Lv v) t.1 : ℝ) : ℂ) by
          push_cast; rfl, Complex.re_ofReal_mul, h1, show (Lp θ).length = 7 from rfl]
      ring
    rw [ev_cons, Complex.add_re, e, ih fun s hs => h s (by simp [hs]), List.map_cons, List.sum_cons]

theorem ak0 (k : ℕ) : ak (Lp 0) k = 0 := by simp [Lp, ak]

theorem sub_sum (D : P) (a : ℕ × ℤ → ℝ) (b c : ℕ → ℝ) :
    (D.map fun t => a t * (b t.1 * 1)).sum - (D.map fun t => a t * (b t.1 * c t.1)).sum =
    (D.map fun t => a t * (b t.1 * (1 - c t.1))).sum := by
  induction D with
  | nil => simp
  | cons t D ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring


end BZ
namespace BZ
set_option maxHeartbeats 11500000 in
theorem entries (v : Fin 19 → ℝ) (θ : Fin 7 → ℝ) (i j : Fin 12) :
    ev (evK (LL v θ)) ((COLS.getD j []).getD i []) = MM v θ (Fin.rev i) (Fin.rev j) := by
  fin_cases i <;> fin_cases j <;>
    first | rfl | simp [COLS, LL, Lv, Lp, el, evK, MM, Fin.rev] <;> ring

theorem det_eq (v : Fin 19 → ℝ) (θ : Fin 7 → ℝ) :
    (MM v θ).det = ev (evK (LL v θ)) (pd 12 COLS) := by
  rw [(pd_det (LL v θ) 12 (by norm_num) COLS rfl hG).2, ← Matrix.det_submatrix_equiv_self Fin.revPerm (MM v θ)]
  congr 1
  ext i j
  exact (entries v θ i j).symm

end BZ
namespace BZ
def cutCols0 : List (List P) := ((COLS.eraseIdx 0).map List.tail)
theorem subBd0 : ∀ t ∈ pd 11 cutCols0, bd 22 34 t.1 = true := by
  have good : (cutCols0.all fun c => c.all fun e => e.all fun t => bd 2 34 t.1) = true := by decide +kernel
  simp only [List.all_eq_true] at good
  exact (pd_det (LL 0 0) 11 (by norm_num) cutCols0 rfl good).1 _ good

def cutCols1 : List (List P) := ((COLS.eraseIdx 1).map List.tail)
theorem subBd1 : ∀ t ∈ pd 11 cutCols1, bd 22 34 t.1 = true := by
  have good : (cutCols1.all fun c => c.all fun e => e.all fun t => bd 2 34 t.1) = true := by decide +kernel
  simp only [List.all_eq_true] at good
  exact (pd_det (LL 0 0) 11 (by norm_num) cutCols1 rfl good).1 _ good

def cutCols5 : List (List P) := ((COLS.eraseIdx 5).map List.tail)
theorem subBd5 : ∀ t ∈ pd 11 cutCols5, bd 22 34 t.1 = true := by
  have good : (cutCols5.all fun c => c.all fun e => e.all fun t => bd 2 34 t.1) = true := by decide +kernel
  simp only [List.all_eq_true] at good
  exact (pd_det (LL 0 0) 11 (by norm_num) cutCols5 rfl good).1 _ good

def cutCols6 : List (List P) := ((COLS.eraseIdx 6).map List.tail)
theorem subBd6 : ∀ t ∈ pd 11 cutCols6, bd 22 34 t.1 = true := by
  have good : (cutCols6.all fun c => c.all fun e => e.all fun t => bd 2 34 t.1) = true := by decide +kernel
  simp only [List.all_eq_true] at good
  exact (pd_det (LL 0 0) 11 (by norm_num) cutCols6 rfl good).1 _ good

noncomputable def part0 : P := sh 0 (1) (pd 11 cutCols0)
theorem bound0 : ∀ t ∈ part0, bd 24 34 t.1 = true :=
  al_sh (c:=2) (by decide : 2+22≤63) _ (by decide +kernel) _ _ subBd0

noncomputable def part1 : P := sh 79228162514264337593543950338 (1) (pd 11 cutCols0)
theorem bound1 : ∀ t ∈ part1, bd 24 34 t.1 = true :=
  al_sh (c:=2) (by decide : 2+22≤63) _ (by decide +kernel) _ _ subBd0

noncomputable def part2 : P := sh 19342813113834066795298818 (1) (pd 11 cutCols0)
theorem bound2 : ∀ t ∈ part2, bd 24 34 t.1 = true :=
  al_sh (c:=2) (by decide : 2+22≤63) _ (by decide +kernel) _ _ subBd0

noncomputable def part3 : P := sh 401736043560288434774348881432319038879773652565095291551746 (1) (pd 11 cutCols1)
theorem bound3 : ∀ t ∈ part3, bd 24 34 t.1 = true :=
  al_sh (c:=2) (by decide : 2+22≤63) _ (by decide +kernel) _ _ subBd1

noncomputable def part4 : P := sh 401832590779362985772425457619546824076729074532673979940866 (1) (pd 11 cutCols5)
theorem bound4 : ∀ t ∈ part4, bd 24 34 t.1 = true :=
  al_sh (c:=2) (by decide : 2+22≤63) _ (by decide +kernel) _ _ subBd5

noncomputable def part5 : P := sh 401734511064747568885490523085290650630550748445698208825345 (1) (pd 11 cutCols6)
theorem bound5 : ∀ t ∈ part5, bd 24 34 t.1 = true :=
  al_sh (c:=2) (by decide : 2+22≤63) _ (by decide +kernel) _ _ subBd6

noncomputable def expanded : P := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5
theorem expBd : ∀ t ∈ expanded, bd 24 34 t.1 = true := by
  intro t ht
  simp only [expanded,List.mem_append] at ht
  rcases ht with ((((h|h)|h)|h)|h)|h
  · exact bound0 _ h
  · exact bound1 _ h
  · exact bound2 _ h
  · exact bound3 _ h
  · exact bound4 _ h
  · exact bound5 _ h

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem unpack_top (rec:List (List P) → P) :
    st rec [] COLS 1 = (mg (mg (sh 0 (1) (rec cutCols0)) (mg (sh 79228162514264337593543950338 (1) (rec cutCols0)) (mg (sh 19342813113834066795298818 (1) (rec cutCols0)) []))) (mg (mg (sh 401736043560288434774348881432319038879773652565095291551746 (1) (rec cutCols1)) []) (mg (mg (sh 401832590779362985772425457619546824076729074532673979940866 (1) (rec cutCols5)) []) (mg (mg (sh 401734511064747568885490523085290650630550748445698208825345 (1) (rec cutCols6)) []) [])))) := by rfl

theorem expEval (g:ℕ→ℂ) : ev g (pd 12 COLS) = ev g expanded := by
  rw [show pd 12 COLS = _ from unpack_top (pd 11)]
  simp only [expanded,part0,part1,part2,part3,part4,part5,ev_mg,ev_nil,ev_append,add_zero,add_assoc]


end BZ
namespace BZ
open MvPolynomial
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H1.lean
-- Credit: @djinyus (packed determinant, trigonometric and monomial certificate lemmas).
def cv (_diff:Bool) (t : ℕ × ℤ) : P :=
  bif Nat.beq (cod 7 (t.1 / 64 ^ 19)) 5461 then [] else
    [t.1 % 64 ^ 19].map fun w =>
      (Nat.min (cod 7 (t.1 / 64 ^ 19)) (cod' 7 (t.1 / 64 ^ 19)) + 16384 * w,
        16384 * (sg 7 (t.1 / 64 ^ 19) * t.2))


def validTerm (t:ℕ×ℤ) : Bool :=
  okp 7 (t.1 / 64^19)


/-- A bound coupling a selection of determinant terms with a selection
of compensating terms. Both lists may be partitioned independently. -/
def Paid (diff:Bool) (D E:P) : Prop :=
  ∀ g : ℕ → ℝ, (∀ k, 0 ≤ g k) → 0 ≤ ev g (D.flatMap (cv diff)) + ev g E

theorem paid_direct (diff:Bool) (D E:P)
    (h : ((mg (srt (D.flatMap (cv diff))) (srt E)).all fun t => nn t.2) = true) :
    Paid diff D E := by
  intro g gn
  have b2 : ∀ p : P, (∀ t ∈ p, nn t.2 = true) → 0 ≤ ev (g) p := by
    intro p
    induction p with
    | nil => simp
    | cons t p ih =>
      intro hp
      rw [ev_cons]
      have h0 : (0 : ℤ) ≤ t.2 := by
        have := hp t (by simp)
        revert this
        cases t.2 with
        | ofNat n => intro _; exact Int.natCast_nonneg n
        | negSucc n => intro h; simp [nn] at h
      have h0' : (0 : ℝ) ≤ t.2 := by exact_mod_cast h0
      exact add_nonneg (mul_nonneg h0' (gn _)) (ih fun s hs => hp s (by simp [hs]))

  have hge := b2 _ (List.all_eq_true.mp h)
  rwa [ev_mg,srt_ev,srt_ev] at hge

theorem split_sum (g : ℕ→ℝ) (f : ℕ×ℤ→Bool) (D:P) :
    ev g (D.filter f) + ev g (D.filter fun t => !(f t)) = ev g D := by
  induction D with
  | nil => simp
  | cons t D ih =>
    cases h : f t <;> simp [h] <;> linarith

theorem split_flat_sum (g : ℕ→ℝ) (f : ℕ×ℤ→Bool) (D:P) (diff:Bool) :
    ev g ((D.filter f).flatMap (cv diff)) + ev g ((D.filter fun t => !(f t)).flatMap (cv diff)) =
      ev g (D.flatMap (cv diff)) := by
  induction D with
  | nil => simp
  | cons t D ih =>
    cases h : f t <;> simp [h,ev_append] <;> linarith

theorem paid_split (diff:Bool) (D E:P) (f q : ℕ×ℤ→Bool)
    (h : Paid diff (D.filter f) (E.filter q))
    (h' : Paid diff (D.filter fun t => !(f t)) (E.filter fun t => !(q t))) :
    Paid diff D E := by
  intro g gn
  have h0 := h g gn
  have h1 := h' g gn
  rw [← split_sum g q E, ← split_flat_sum g f D diff]
  linarith

def chk (RL : List Rl) (ms : List Mv) (ss : List Sp) (diff : Bool) (D : P) : Prop :=
  D.all validTerm = true ∧ ms.all (mok RL) = true ∧ ss.all sok = true ∧
    Paid diff D (ms.flatMap mct ++ ss.flatMap sct)

theorem cv_spec (v:Fin 19→ℝ) (φ:List ℝ) (hφ : φ.length = 7) (diff:Bool) (t:ℕ×ℤ) (ht : validTerm t = true) (_hd : bd 24 34 t.1 = true) :
    ev (gv (Lv v ++ Lz v) φ) (cv diff t) = 16384 * ((sg 7 (t.1 / 64 ^ 19) : ℝ) * t.2) * (evK (Lv v) t.1 *
      (1 - Real.cos (ak φ (t.1 / 64 ^ 19)))) := by
  unfold validTerm at ht
  obtain ⟨c1, c2⟩ := ac_cod φ (t.1 / 64 ^ 19) (by rw [hφ]; exact ht)
  obtain ⟨l1, l2⟩ := cod_lt 7 _ ht
  rw [hφ] at c1 c2
  unfold cv
  cases hb : Nat.beq (cod 7 (t.1 / 64 ^ 19)) 5461
  · set c := Nat.min (cod 7 (t.1 / 64 ^ 19)) (cod' 7 (t.1 / 64 ^ 19)) with hc
    have hcl : c < 16384 := lt_of_le_of_lt (Nat.min_le_left _ _) (by norm_num at l1; exact l1)
    have hcos : Real.cos (ac φ c) = Real.cos (ak φ (t.1 / 64 ^ 19)) := by
      rcases min_choice (cod 7 (t.1 / 64 ^ 19)) (cod' 7 (t.1 / 64 ^ 19)) with h | h
      · rw [hc, show Nat.min _ _ = _ from h, c1]
      · rw [hc, show Nat.min _ _ = _ from h, c2, Real.cos_neg]
    have hgen : ∀ (L : List ℕ) (x : ℤ), ev (gv (Lv v ++ Lz v) φ) (L.map fun w => (c + 16384 * w, x)) =
        x * ((L.map (evK (Lv v ++ Lz v))).sum * (1 - Real.cos (ak φ (t.1 / 64 ^ 19)))) := by
      intro L x
      induction L with
      | nil => simp
      | cons w L ih =>
        simp only [List.map_cons, ev_cons, ih, List.sum_cons, gv_mk (Lv v ++ Lz v) φ hφ c w hcl, hcos]; ring
    simp only [cond_false]

    rw [hgen]
    have he : evK (Lv v) (t.1 % 64 ^ 19) = evK (Lv v) t.1 := evK_mod (Lv v) _
    simp only [Lz,List.append_nil,List.map_singleton,List.sum_singleton,he]
    push_cast
    ring
  · have := Nat.eq_of_beq_eq_true hb
    rw [this, ac_mid φ hφ] at c1
    rw [← c1]; simp

theorem chk_spec (v:Fin 19→ℝ) (φ:List ℝ) (hφ : φ.length = 7)
    (hpos : ∀ x ∈ Lv v ++ Lz v, 0 ≤ x) (RL : List Rl) (hR : ∀ r ∈ RL, Rok (Lv v ++ Lz v) r)
    (ms : List Mv) (ss : List Sp) (diff : Bool) (D : P)
    (h : chk RL ms ss diff D) (hd : ∀ t ∈ D, bd 24 34 t.1 = true) :
    0 ≤ (D.map fun t => ((sg 7 (t.1 / 64 ^ 19) : ℝ) * t.2) * (evK (Lv v) t.1 *
      (1 - Real.cos (ak φ (t.1 / 64 ^ 19))))).sum := by
  simp only [chk, List.all_eq_true] at h
  obtain ⟨a1, a2, a3, a4⟩ := h
  have b1 : ev (gv (Lv v ++ Lz v) φ) (ms.flatMap mct ++ ss.flatMap sct) ≤ 0 := by
    rw [ev_append]
    have := flat_le (gv (Lv v ++ Lz v) φ) mct ms fun m hm =>
      mv_spec _ φ (by rfl) hφ hpos RL hR m (a2 m hm)
    have := flat_le (gv (Lv v ++ Lz v) φ) sct ss fun s hs => sp_spec _ φ hφ hpos s (a3 s hs)
    linarith
  have gn : ∀ k, 0 ≤ gv (Lv v ++ Lz v) φ k := fun k =>
    mul_nonneg (evK_nonneg _ hpos _) (one_sub_cos_nonneg _)
  have b3 := a4 (gv (Lv v ++ Lz v) φ) gn
  have b4 : ev (gv (Lv v ++ Lz v) φ) (D.flatMap (cv diff)) = 16384 * (D.map fun t =>
      ((sg 7 (t.1 / 64 ^ 19) : ℝ) * t.2) * (evK (Lv v) t.1 * (1 - Real.cos (ak φ (t.1 / 64 ^ 19))))).sum := by
    clear a2 a3 a4 b1 b3
    induction D with
    | nil => simp
    | cons t D ih =>
      rw [List.flatMap_cons, ev_append, ih (fun s hs => hd s (by simp [hs])) (fun s hs => a1 s (by simp [hs])),
        cv_spec v φ hφ diff t (a1 t (by simp)) (hd t (by simp)),
        List.map_cons, List.sum_cons]
      ring
  linarith

end BZ
namespace BZ
set_option maxHeartbeats 1500000 in
theorem fin (v : Fin 19 → ℝ) (φ : Fin 7 → ℝ) (h0 : ∀ i, 0 ≤ v i)
    (h1 : ∀ p ∈ ([(1, 3), (2, 3), (4, 6), (5, 6), (7, 9), (8, 9), (10, 12), (11, 12), (13, 15), (14, 15), (16, 18), (17, 18)] : List (Fin 19 × Fin 19)), (v p.2) ^ 2 ≤ v p.1)
    (h2 : ∀ i, i ≠ 0 → v i ≤ 1)

    (diff:Bool) (ms:List Mv) (ss:List Sp) (hc : chk RL ms ss diff expanded) :
    (MM v φ).det.re ≤ (MM v 0).det.re := by
  have hD : ∀ t ∈ expanded, okp 7 (t.1 / 64 ^ 19) = true := by
    simp only [chk, validTerm, List.all_eq_true] at hc
    exact hc.1
  have hpos : ∀ x ∈ Lv v ++ Lz v, 0 ≤ x := by
    intro x hx
    simp only [Lv, Lz, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> exact h0 _
  have hR : ∀ r ∈ RL, Rok (Lv v ++ Lz v) r := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h1
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := h1
    have c := h2
    simp only [RL, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      refine ⟨(by decide +kernel : bd 2 19 _ = true), (by decide +kernel : bd 2 19 _ = true), ?_⟩ <;>
      simp [Lv, Lz, evK] <;>
      first | assumption | (exact c _ (by decide))

  have hd : ∀ t ∈ expanded, bd 24 34 t.1 = true :=
    expBd
  have h := chk_spec v (Lp φ) rfl hpos RL hR ms ss diff expanded hc hd
  rw [← sub_nonneg, det_eq, det_eq, expEval, expEval,
    re_term v 0 expanded hD, re_term v φ expanded hD]
  simp only [ak0, Real.cos_zero]
  rw [sub_sum expanded (fun t => (sg 7 (t.1 / 64 ^ 19) : ℝ) * t.2)
    (evK (Lv v)) (fun k => Real.cos (ak (Lp φ) (k / 64 ^ 19)))]
  exact h
end BZ
namespace BZ

theorem paid_add {D E D' E' : P} (a : Paid false D E) (b : Paid false D' E') :
    Paid false (D ++ D') (E ++ E') := by
  intro g hg
  rw [List.flatMap_append,ev_append,ev_append,add_add_add_comm]
  exact add_nonneg (a g hg) (b g hg)

def flipSign (E:P) : P := E.map fun t => (t.1,-t.2)

theorem flip_ev (E:P) (g:ℕ→ℝ) : ev g (flipSign E) = -ev g E := by
  induction E with
  | nil => simp [flipSign]
  | cons a D ih =>
    change ev g ((a.1,-a.2) :: flipSign D) = _
    rw [ev_cons,ev_cons,ih]
    push_cast
    ring

theorem paid_finish {D E C:P} (a : Paid false D C) (b : Paid false [] (flipSign C ++ E)) :
    Paid false D E := by
  intro g hg
  have x := b g hg
  rw [List.flatMap_nil, ev_nil, zero_add, ev_append, flip_ev] at x
  have y := add_nonneg (a g hg) x
  rwa [← add_assoc,add_neg_cancel_right] at y

theorem join_checked {D E:P}
    (x : D.all validTerm = true ∧ Paid false D E) {D' E':P}
    (y : D'.all validTerm = true ∧ Paid false D' E') :
    (D ++ D').all validTerm = true ∧ Paid false (D ++ D') (E ++ E') :=
  ⟨by rw [List.all_append, x.1, y.1]; rfl,paid_add x.2 y.2⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6000 in
def carry0 : P := [
  (77371547604367350736032768, 32768),
  (77371547604367350736065536, 65536),
  (77371547604367350736065537, -13212),
  (77371547604367346441049092, -31347),
  (77371547604367346441081860, -31344),
  (77371547604367346442130436, -28496),
  (77371547604367346442163204, -31344),
  (83076749813928789660855287708603396, -4276),
  (83076749813928789660855287708636164, -10146),
  (77371547604367346441081861, -10146),
  (77371547604367346442163205, -20637),
  (77371547603241450829206544, 32768),
  (77371547603241446534190100, 32768),
  (77371547603241446535271444, 32768),
  (77371547603241446601331732, 32768),
  (77371547603241446602413076, 32768),
  (77371547603241455124190228, 32768),
  (77371547603241721412129812, 32768),
  (77371547603241721413211156, 32768),
  (83076749813928789659729387801744404, 32768),
  (83076749813928789659729387868886036, 32768),
  (83076749813928789659729662679684116, 32768),
  (77371547603241446534190101, -17314),
  (77371547603241446601331733, -62688),
  (77371547603241446602413077, -62688),
  (77371547603241455124157461, -5181),
  (77371547603241455124190229, -26336),
  (77371547603241721412129813, -62688),
  (77371547603241721413211157, -62688),
  (83076749813928789659729387868886037, -62688),
  (77371252456462171383223360, 32768),
  (77371252456462167088239684, -31344),
  (77371252456462167089321028, -31344),
  (83076749813928494512950108355793988, -25646),
  (83076749813928494512950108355793989, -15672),
  (77371252455336271476364368, -31346),
  (77371252455353863662441552, -31344),
  (77371252527393865514325072, -31344),
  (77371252455336267181347924, -31345),
  (77371252455336267182429268, -31345),
  (77371252455336267248489556, -1425),
  (77371252455336267249570900, -31345),
  (77371252455336275771348052, -31346),
  (77371252455336542059287636, -31345),
  (77371252455336542060368980, -31345),
  (77371252455353859434566740, -1425),
  (77371252455353867957425236, -31344),
  (77371252455354134245364820, -31345),
  (77371252455354134246446164, -1425),
  (77371252457588066995098708, -31344),
  (77371252457588066996180052, -2138),
  (77371252527393861219308628, -31345),
  (77371252527393861220389972, -31345),
  (77371252527393861286450260, -1425),
  (77371252527393861287531604, -1425),
  (77371252527393869809308756, -31346),
  (77371252527394136097248340, -31345),
  (83076749813928494511824208448902228, -31344),
  (83076749813928494511824208516043860, -1425),
  (83076749813928494511824483326841940, -31345),
  (83076749813928494511841800702121044, -1425),
  (83076749813928494511842075512919124, -1425),
  (83076749813928494514076008262653012, -10600),
  (83076749813928494583881802486862932, -31344),
  (83076749813928494583881802554004564, -1425),
  (83076749813928494583882077364802644, -31345),
  (77371252455336267181347925, -1425),
  (77371252455336267181380693, -3325),
  (77371252455336267182462037, -2850),
  (77371252455336267248489557, -31345),
  (77371252455336267249570901, -2850),
  (77371252455336275771348053, -75898),
  (77371252455336542059287637, -2850),
  (77371252455336542060368981, -2850),
  (77371252455353859367425109, -1425),
  (77371252455353859368506453, -1425),
  (77371252455353859435648085, -1425),
  (77371252457588066995065941, -5699),
  (77371252457588066995098709, -28106),
  (77371252457588066996180053, -17810),
  (77371252527393861219308629, -2850),
  (77371252527393861220357205, -1425),
  (77371252527393861220389973, -1425),
  (77371252527393861286417493, -1425),
  (77371252527393861286450261, -31345),
  (77371252527393861287531605, -1425),
  (77371252527393869809275989, -5699),
  (77371252527393869809308757, -32768),
  (77371252527394136097248341, -2850),
  (77371252527394136098329685, -2850),
  (83076749813928494511824208448934997, -2851),
  (83076749813928494511824208516043861, -32770),
  (83076749813928494511824483326841941, -2850),
  (83076749813928494511841800634979413, -1425),
  (83076749813928494514076008262653013, -16947),
  (83076749813928494583881802486830165, -2851),
  (83076749813928494583881802554004565, -1425),
  (83076749813928494583882077364802645, -2850),
  (83076749813928494512950108355794021, -9974),
  (295149031083554821376, -31344),
  (295149031083554854144, -31344),
  (1209220968645712729560320, -7124),
  (1209220968645712729593088, -31344),
  (4951760452290552183151351040, -25645),
  (4951760452290552183151383808, -9845),
  (295149031083554854145, -12306),
  (1209220968645712729593089, -17615),
  (295149031079259837700, 32768),
  (295149031079260919044, 32768),
  (1209220968645708434576644, 32768),
  (1209220968645708435657988, 32768),
  (4951760452290552178856367364, 32768),
  (4951760452290552178857448708, 32768),
  (83076749736557537205519020527392004, 32768),
  (83076749737766463025133649702130948, 32768),
  (83076754688317694347040120123921668, 32768),
  (295149031079259837701, -70116),
  (295149031079260919045, -62688),
  (295149031079260951813, -32768),
  (1209220968645708434576645, -62688),
  (1209220968645708434609413, -32768),
  (1209220968645708435657989, -62688),
  (4951760452290552178856367365, -62688),
  (4951760452290552178856400133, -15758),
  (4951760452290552178857448709, -62688),
  (83076749736557537205519020527392005, -62688),
  (83076749736557537205519020527424773, -7210),
  (83076749737766463025133649702130949, -62688),
  (83076754688317694347040120123921669, -62688),
  (295147905183647995152, -31344),
  (1209220967519812822734096, -31344),
  (4951760452289426283244524816, -22322),
  (4951760452289426283244524817, -15672),
  (295147905179352978708, -1425),
  (295147905179354060052, -1425),
  (295147905179420120340, -1425),
  (295147905179421201684, -1425),
  (295147905187942978836, -31344),
  (295147905454230918420, -1425),
  (295147905454231999764, -1425),
  (1209220967519808527717652, -2850),
  (1209220967519808528798996, -1425),
  (1209220967519808594859284, -1425),
  (1209220967519808595940628, -1425),
  (1209220967519817117717780, -31345),
  (1209220967520083405657364, -2850),
  (1209220967520083406738708, -1425),
  (4951760452289426278949508372, -1425),
  (4951760452289426278950589716, -1425),
  (4951760452289426287539508500, -31344),
  (4951760452289426553827448084, -1425),
  (4951760452289426553828529428, -1425),
  (83076749736557537204393120620533012, -4276),
  (83076749736557537204393120687674644, -1425),
  (83076749736557537204393395498472724, -2850),
  (83076749737766463024007749795271956, -4276),
  (83076749737766463024007749862413588, -1425),
  (83076749737766463024008024673211668, -2850),
  (83076754688317694345914220217062676, -1425),
  (83076754688317694345914495095002388, -1425),
  (295147905179352945941, -32770),
  (295147905179353011477, -19947),
  (295147905179354060053, -31345),
  (295147905179354092821, -1425),
  (295147905187942946069, -7125),
  (295147905187942978837, -25689),
  (295147905454231966997, -1425),
  (1209220967519808527750421, -32768),
  (1209220967519808528798997, -32770),
  (1209220967519817117685013, -31345),
  (1209220967519817117717781, -12998),
  (1209220967520083406738709, -1425),
  (4951760452289426278949541141, -16924),
  (4951760452289426287539475733, -7125),
  (4951760452289426287539508501, -14420),
  (83076749736557537204393120620533013, -29919),
  (83076749736557537204393120620565781, -7901),
  (83076749736557537204393395498472725, -31345),
  (83076749737766463024007749795271957, -29919),
  (83076749737766463024008024673211669, -31345),
  (1125904201979200, 32768),
  (4612811922629399872, 32768),
  (18889467057382782866752, 32768),
  (1208925820740533376718144, 32768),
  (1208930432426551804138816, 32768),
  (1227815286672011957605696, 32768),
  (154742504911798438564435264, 32768),
  (4951760157142647003798508864, 32768),
  (4951760161754333022225929536, 32768),
  (4951779046608578482379396416, 32768),
  (1125904201979201, -20509),
  (4612811922629399873, -62688),
  (18889467057382782866753, -62688),
  (1208930432426551804138817, -62688),
  (1227815286672011957605697, -59838),
  (154742504911798438564435265, -2332),
  (4951779046608578482379396417, -56988),
  (1125899906995524, -2850),
  (1125899908076868, -2850),
  (4612811918334416196, -2850),
  (4612811918335497540, -2850),
  (18889467057378487883076, -1425),
  (18889467057378488964420, -1425),
  (1208925820740529081734468, -2851),
  (1208925820740529082815812, -4276),
  (1208930432426547509155140, -1425),
  (1208930432426547510236484, -2850),
  (154742504911798434269451588, -31345),
  (154742504911798434270532932, -31345),
  (4951760157142646999503525188, -1425),
  (4951760157142646999504606532, -1425),
  (4951760161754333017930945860, -2851),
  (4951760161754333017932027204, -2851),
  (83076749891299746968286375537005892, -31344),
  (1125899906995525, -31345),
  (1125899907028293, -10448),
  (1125899908076869, -31345),
  (1125899908109637, -5787),
  (1208925820740529081734469, -29919),
  (1208925820740529081767237, -1425),
  (1208925820740529082815813, -29919),
  (1208930432426547509122373, -1425),
  (1227815286672007662622021, -2851),
  (1227815286672007663703365, -2851),
  (154742504911798434269418821, -28494),
  (154742504911798434269451589, -29791),
  (154742504911798434270500165, -33288),
  (154742504911798434270532933, -17618),
  (4951760157142646999503525189, -32770),
  (4951760157142646999504606533, -32770),
  (4951760161754333017930945861, -31344),
  (4951760161754333017932027205, -31344),
  (4951779046608578478084412741, -4276),
  (4951779046608578478085494085, -4276),
  (83076749736557242057613841174549829, -1425),
  (83076749736557242057613841174582597, -17658),
  (83076749736557246669299859601970501, -1425),
  (83076749737766167877228470349288773, -1425),
  (83076749737766172488914488776709445, -1425),
  (83076749891299746968286375536973125, -28494),
  (83076749891299746968286375537005893, -13686),
  (83076754688317399199134940771079493, -1425),
  (83076754688317403810820959198500165, -1425),
  (4295120208, -31345),
  (17596481197392, -31345),
  (72057598333080912, -1425),
  (4611686022722540880, -1425),
  (4611703614908618064, -1425),
  (4683743616760501584, -1425),
  (590295810363000837456, -31344),
  (18889465931482876007760, -31345),
  (18889465949075062084944, -2851),
  (18889537989076913968464, -1425),
  (1208925819614633469859152, -31344),
  (1208925819632225655936336, -29919),
  (1208925891672227507819856, -1425),
  (1208930431300651897279824, -31345),
  (1208930431318244083357008, -1425),
  (1209516115424992175576400, -2138),
  (1227815285546112050746704, -2851),
  (1227815285563704236823888, -2851),
  (1227815357603706088707408, -1425),
  (154742504910672538657576272, -31349),
  (154742504910690130843653456, -31347),
  (154742504982730132695536976, -31344),
  (4951760157141521103891649872, -31345),
  (4951760157141538696077727056, -31345),
  (4951760157213578697929610576, -1425),
  (4951760161753207122319070544, -31344),
  (4951760161753224714505147728, -31344),
  (4951760161825264716357031248, -1425),
  (4951760747437331462597367120, -13622),
  (4951779046607452582472537424, -4276),
  (4951779046607470174658614608, -4276),
  (4951779046679510176510498128, -1425),
  (4295087441, -1425),
  (4295120209, -1425),
  (4295152977, -14420),
  (4611686022722540881, -31345),
  (4611703614908585297, -1425),
  (4611703614908618065, -31345),
  (590295810363000804689, -27071),
  (590295810363000837457, -16924),
  (18889465931482876007761, -1425),
  (18889465949075062084945, -2850),
  (1208925819614633469859153, -2851),
  (1208925819614633469891921, -2979),
  (1208925819632225655936337, -4276),
  (1208930431300651897279825, -2850),
  (1208930431318244083357009, -1425),
  (1208930503358245935240529, -1425),
  (1209516115424992175576401, -17810),
  (1227815285546112050746705, -31345),
  (1227815285563704236823889, -1425),
  (154742504910672538657576273, -42397),
  (154742504910690130843620689, -27071),
  (154742504910690130843653457, -32768),
  (4951760157141521103891649873, -1425),
  (4951760157141521103891682641, -1425),
  (4951760157141538696077727057, -2850),
  (4951760161753207122319070545, -2851),
  (4951760161753224714505147729, -2851),
  (4951760747437331462597367121, -13925),
  (4951779046607452582472537425, -29919),
  (4951779046607470174658614609, -1425),
  (8590103892, -31345),
  (17600776181076, -31345),
  (2251799813854548, -31345),
  (2251799814935892, -31345),
  (72057602628064596, -31345),
  (4611686027017524564, -31345),
  (4613937818241275220, -31345),
  (4683743621055485268, -31345),
  (590295810358705821012, -31345),
  (590295810358706902356, -31345),
  (590295810358772962644, -31345),
  (590295810358774043988, -31345),
  (590295810367295821140, -31347),
  (590295810633583760724, -31345),
  (590295810633584842068, -31345),
  (18889465931487170991444, -31345),
  (18889465949079357068628, -28494),
  (18889468183278394742100, -31345),
  (18889537989081208952148, -31345),
  (1208925819614637764842836, -31345),
  (1208925819632229950920020, -31345),
  (1208925821866428988593492, -31345),
  (1208925821866428989674836, -31345),
  (1208925891672231802803540, -31345),
  (1208930431300656192263508, -31345),
  (1208930431318248378340692, -31345),
  (1208930433552447416014164, -31345),
  (1208930503358250230224212, -31345),
  (1209516115424987880559956, -31345),
  (1209516115424987881641300, -31345),
  (1209516115424996470560084, -31344),
  (1227815285546116345730388, -31344),
  (1227815285563708531807572, -31345),
  (1227815287797907569481044, -29919),
  (1227815357603710383691092, -31345),
  (154742504910672534362559828, -31345),
  (154742504910672534363641172, -31345),
  (154742504910672534429701460, -31345),
  (154742504910672534430782804, -31345),
  (154742504910672542952559956, -31346),
  (154742504910672809240499540, -31345),
  (154742504910672809241580884, -31345),
  (154742504910690126548637012, -31345),
  (154742504910690126549718356, -31345),
  (154742504910690126615778644, -31345),
  (154742504910690126616859988, -31345),
  (154742504910690135138637140, -31344),
  (154742504910690401426576724, -1425),
  (154742504910690401427658068, -31345),
  (154742504912924334176310612, -31347),
  (154742504912924334177391956, -31344),
  (154742504982730128400520532, -31345),
  (154742504982730128401601876, -31345),
  (154742504982730128468743508, -31345),
  (154742504982730136990520660, -31344),
  (154742504982730403279541588, -31345),
  (4951760157141521108186633556, -31345),
  (4951760157141538700372710740, -31345),
  (4951760157143772899410384212, -31345),
  (4951760157143772899411465556, -31345),
  (4951760157213578702224594260, -31345),
  (4951760161753207126614054228, -31345),
  (4951760161753224718800131412, -31345),
  (4951760161825264720652014932, -31345),
  (4951760747437331458302350676, -31345),
  (4951760747437331458303432020, -31345),
  (4951760747437331466892350804, -31344),
  (4951779046607452586767521108, -31345),
  (4951779046607470178953598292, -31345),
  (4951779046609704377991271764, -28494),
  (4951779046679510180805481812, -31345),
  (83076749736557242058739741081408852, -31345),
  (83076749736557832352298299973375316, -31345),
  (83076749736557832352298300040516948, -31345),
  (83076749737766167878354370256147796, -31345),
  (83076749737766758171912929148114260, -31345),
  (83076749891299746967160475630114132, -31345),
  (83076749891299746967160475697255764, -31345),
  (83076749891299746967160750508053844, -31345),
  (83076749891299746967178067816191316, -31345),
  (83076749891299746967178067883332948, -31345),
  (83076749891299746967178342694131028, -31345),
  (83076749891299746969412275443864916, -31344),
  (83076749891299747039218069668074836, -31345),
  (83076749891299747039218069735216468, -31345),
  (83076749891299747039218344546014548, -31345),
  (83076754688317399200260840677938516, -31345),
  (83076754688317989493819399569904980, -31345)]

set_option maxHeartbeats 4200000 in
theorem bit0 : part0.all validTerm = true ∧ Paid false part0 carry0 := by
  have h : part0.all validTerm = true := by decide +kernel
  have r : ((mg (srt (part0.flatMap (cv false))) (srt carry0)).all fun t => nn t.2) = true := by decide +kernel
  exact ⟨h,paid_direct false _ _ r⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6000 in
def carry1 : P := [
  (1298074292005254511499974818370560, 32768),
  (1298074292005254511499974818403328, 65536),
  (1298074292005254511499974818403329, -31344),
  (1298074292005254511499970523386884, -31345),
  (1298074292005254511499970523419652, -6780),
  (1298074292005254511499970524468228, -31345),
  (1298074292005254511499970524500996, -6780),
  (1298074292005254510374074911544336, 32768),
  (1298074292005254510374070616527892, 32768),
  (1298074292005254510374070617609236, 32768),
  (1298074292005254510374070683669524, 32768),
  (1298074292005254510374070684750868, 32768),
  (1298074292005254510374079206528020, 32768),
  (1298074292005254510374345494467604, 32768),
  (1298074292005254510374345495548948, 32768),
  (84374824028562496566862011884082196, 32768),
  (84374824028562496566862011951223828, 32768),
  (84374824028562496566862286762021908, 32768),
  (1298074292005254510374070616527893, -62688),
  (1298074292005254510374070616560661, -10146),
  (1298074292005254510374070617609237, -62688),
  (1298074292005254510374070683669525, -62688),
  (1298074292005254510374070684750869, -62688),
  (1298074292005254510374079206528021, -45765),
  (1298074292005254510374345494467605, -62688),
  (1298074292005254510374345495548949, -62688),
  (84374824028562496566862011951223829, -62688),
  (84374824028562496566862286762021909, -62688),
  (1298074292004959363594795465561152, 32768),
  (1298074292004959363594795465561153, -19947),
  (1298074292004959363594791170577476, -25646),
  (1298074292004959363594791171658820, -25646),
  (1298074292004959363594791170577477, -9974),
  (1298074292004959363594791171658821, -9974),
  (1298074292004959362468895558702160, -31347),
  (1298074292004959362486487744779344, -9930),
  (1298074292004959434526489596662864, -31344),
  (1298074292004959362468891263685716, -8550),
  (1298074292004959362468891264767060, -1425),
  (1298074292004959362468891330827348, -1425),
  (1298074292004959362468899853685844, -31344),
  (1298074292004959362469166141625428, -1425),
  (1298074292004959362469166142706772, -1425),
  (1298074292004959364720691077436500, -31344),
  (1298074292004959434526485302727764, -1425),
  (1298074292004959434526485368788052, -1425),
  (1298074292004959434526493891646548, -31344),
  (1298074292004959434526760179586132, -1425),
  (1298074292004959434526760180667476, -1425),
  (84374824028562201418956832531240020, -2851),
  (84374824028562201418956832598381652, -1425),
  (84374824028562201418957107409179732, -1425),
  (84374824028562201491014426569200724, -2851),
  (84374824028562201491014426636342356, -1425),
  (84374824028562201491014701447140436, -1425),
  (1298074292004959362468891263685717, -1425),
  (1298074292004959362468891263718485, -13427),
  (1298074292004959362468891331908693, -1425),
  (1298074292004959364720691077403733, -1425),
  (1298074292004959364720691077436501, -17917),
  (1298074292004959434526485301646421, -1425),
  (1298074292004959434526485369869397, -1425),
  (1298074292004959434526493891613781, -1425),
  (1298074292004959434526493891646549, -31344),
  (84374824028562201418956832531240021, -29919),
  (84374824028562201491014426569200725, -29919),
  (1298074292004959363594791170577509, -15672),
  (1298074292004959363594791171658853, -15672),
  (1298074292004959363594795465561193, -31344),
  (1298074214634002056163707637159168, -27070),
  (1298074214634002056163707637191936, -31344),
  (1298074215842927875778336811898112, -2850),
  (1298074215842927875778336811930880, -31344),
  (1298079166394159197684807233688832, -25645),
  (1298079166394159197684807233721600, -9845),
  (1298074214634002056163707637191937, -26035),
  (1298074215842927875778336811930881, -31344),
  (1298074214634002056163703342175492, 32768),
  (1298074214634002056163703343256836, 32768),
  (1298074215842927875778332516914436, 32768),
  (1298074215842927875778332517995780, 32768),
  (1298079166394159197684802938705156, 32768),
  (1298079166394159197684802939786500, 32768),
  (84374823951191244112651644609729796, 32768),
  (84374823952400169932266273784468740, 32768),
  (84374828902951401254172744206259460, 32768),
  (1298074214634002056163703343289605, -9498),
  (1298074215842927875778332516914437, -5700),
  (1298074215842927875778332516947205, -9498),
  (1298074215842927875778332517995781, -62688),
  (1298079166394159197684802938705157, -62688),
  (1298079166394159197684802939786501, -62688),
  (84374823951191244112651644609729797, -62688),
  (84374823952400169932266273784468741, -62688),
  (84374828902951401254172744206259461, -62688),
  (1298074214634002055037807730332944, -31344),
  (1298074215842927874652436905071888, -31344),
  (1298079166394159196558907326862608, -22322),
  (1298079166394159196558907326862609, -15672),
  (1298074214634002055037803435316500, -2850),
  (1298074214634002055037803436397844, -31345),
  (1298074214634002055037803503539476, -1425),
  (1298074214634002055037812025316628, -2138),
  (1298074214634002055038078313256212, -1425),
  (1298074214634002055038078314337556, -31345),
  (1298074215842927874652432610055444, -31344),
  (1298074215842927874652432611136788, -1425),
  (1298074215842927874652432678278420, -1425),
  (1298074215842927874652441200055572, -2138),
  (1298074215842927874652707487995156, -29919),
  (1298074215842927874652707489076500, -1425),
  (1298079166394159196558903031846164, -1425),
  (1298079166394159196558903032927508, -1425),
  (1298079166394159196559177909785876, -1425),
  (1298079166394159196559177910867220, -1425),
  (84374823951191244111525744702870804, -31344),
  (84374823951191244111526019580810516, -1425),
  (84374823952400169931140373877609748, -31344),
  (84374823952400169931140648755549460, -1425),
  (84374828902951401253046844299400468, -1425),
  (84374828902951401253047119177340180, -1425),
  (1298074214634002055037803435316501, -31345),
  (1298074214634002055037803436397845, -2850),
  (1298074214634002055037803502458133, -1425),
  (1298074214634002055037812025316629, -27006),
  (1298074214634002055038078313256213, -32770),
  (1298074214634002055038078314337557, -2850),
  (1298074215842927874652432610088213, -9196),
  (1298074215842927874652432611136789, -1425),
  (1298074215842927874652432677197077, -1425),
  (1298074215842927874652441200055573, -17810),
  (1298074215842927874652707487995157, -1425),
  (1298074215842927874652707489076501, -1425),
  (84374823951191244111525744702870805, -2851),
  (84374823951191244111525744770012437, -1425),
  (84374823951191244111526019580810517, -1425),
  (84374823952400169931140373877609749, -2851),
  (84374823952400169931140373944751381, -1425),
  (84374823952400169931140648755549461, -1425),
  (1298074214633706908258528284316992, 32768),
  (1298074214633711519944546711737664, 32768),
  (1298074214652596374190006865204544, 32768),
  (1298074215842632727873157459055936, 32768),
  (1298074215842637339559175886476608, 32768),
  (1298074215861522193804636039943488, 32768),
  (1298074369376211818931062646773056, 32768),
  (1298079166393864049779627880846656, 32768),
  (1298079166393868661465646308267328, 32768),
  (1298079166412753515711106461734208, 32768),
  (1298074214633706908258528284316993, -62688),
  (1298074214633706908258528284349761, -31777),
  (1298074214633711519944546711737665, -62688),
  (1298074214652596374190006865204545, -62688),
  (1298074215842632727873157459055937, -56988),
  (1298074215842632727873157459088705, -10923),
  (1298074215842637339559175886476609, -62688),
  (1298074215861522193804636039943489, -62688),
  (1298074369376211818931062646773057, -50514),
  (1298079166393864049779627880879425, -9930),
  (1298079166393868661465646308267329, -62688),
  (1298079166412753515711106461734209, -62688),
  (1298074214633706908258523989333316, -31345),
  (1298074214633706908258523990414660, -1425),
  (1298074214633711519944542416753988, -31345),
  (1298074214633711519944542417835332, -1425),
  (1298074214652596374190002570220868, -1425),
  (1298074214652596374190002571302212, -1425),
  (1298074215842637339559171591492932, -1425),
  (1298074215842637339559171592574276, -1425),
  (1298074215861522193804631744959812, -1425),
  (1298074215861522193804631746041156, -1425),
  (1298074369376211818931058351789380, -1750),
  (1298074369376211818931058352870724, -1750),
  (1298079166393864049779623585862980, -31345),
  (1298079166393864049779623586944324, -31345),
  (1298079166412753515711102166750532, -1425),
  (1298079166412753515711102167831876, -1425),
  (1298074214633706908258523989333317, -2850),
  (1298074214633706908258523990414661, -32770),
  (1298074214633711519944542416753989, -2850),
  (1298074214633711519944542417835333, -32770),
  (1298074215842632727873153164072261, -34195),
  (1298074215842632727873153165153605, -5701),
  (1298074215842637339559171591492933, -29919),
  (1298074215842637339559171592574277, -1425),
  (1298074369376211818931058351789381, -17681),
  (1298074369376211818931058352870725, -17681),
  (1298079166393864049779623585862981, -2850),
  (1298079166393864049779623586944325, -2850),
  (1298079166393868661465642013283653, -2850),
  (1298079166393868661465642014364997, -2850),
  (84374823951190948964746465256887621, -1425),
  (84374823951190953576432483684308293, -1425),
  (84374823952399874784361094431626565, -1425),
  (84374823952399879396047112859047237, -1425),
  (84374828902951106106267564853417285, -1425),
  (84374828902951110717953583280837957, -1425),
  (1298074214633706907132628377458000, -1425),
  (1298074214633706907150220563535184, -1425),
  (1298074214633706979190222415418704, -1425),
  (1298074214633711518818646804878672, -2850),
  (1298074214633711518836238990955856, -2850),
  (1298074214633711590876240842839376, -1425),
  (1298074214634297202942987083175248, -31344),
  (1298074214652596373064106958345552, -31345),
  (1298074214652596373081699144422736, -2851),
  (1298074214652596445121700996306256, -1425),
  (1298074215842632726747257552196944, -5701),
  (1298074215842632726764849738274128, -4276),
  (1298074215842632798804851590157648, -1425),
  (1298074215842637338433275979617616, -31345),
  (1298074215842637338450868165694800, -1425),
  (1298074215843223022557616257914192, -2138),
  (1298074215861522264736330171045200, -1425),
  (1298074369376211817805162739914064, -31346),
  (1298074369376211817822754925991248, -21414),
  (1298074369376211889862756777874768, -31344),
  (1298079166393864048653727973987664, -1425),
  (1298079166393864048671320160064848, -1425),
  (1298079166393864120711322011948368, -1425),
  (1298079166393868660339746401408336, -2850),
  (1298079166393868660357338587485520, -2850),
  (1298079166393868732397340439369040, -1425),
  (1298079166394454344464086679704912, -13622),
  (1298079166412753586642800592835920, -1425),
  (1298074214633706907132628377458001, -1425),
  (1298074214633706907132628377490769, -13730),
  (1298074214633706907150220563502417, -1425),
  (1298074214633711518818646804878673, -31345),
  (1298074214633711518836238990955857, -31345),
  (1298074214634297202942987083142481, -45549),
  (1298074214634297202942987083175249, -6780),
  (1298074214652596373064106958312785, -1425),
  (1298074214652596373064106958345553, -1425),
  (1298074214652596373081699144422737, -2850),
  (1298074215842632726764849738274129, -1425),
  (1298074215842637338433275979617617, -2850),
  (1298074215842637338450868165694801, -1425),
  (1298074215842637410490870017578321, -1425),
  (1298074215843223022557616257914193, -20789),
  (1298074215861522192678736133084497, -32770),
  (1298074215861522192696328319161681, -2850),
  (1298074369376211817805162739881297, -5484),
  (1298074369376211817805162739914065, -26726),
  (1298074369376211817822754925958481, -62690),
  (1298074369376211817822754925991249, -31346),
  (1298074369376211889862756777842001, -1425),
  (1298074369376211889862756777874769, -31347),
  (1298079166393864048653727973954897, -1425),
  (1298079166393864048653727973987665, -31345),
  (1298079166393864048671320160064849, -32770),
  (1298079166394454344464086679704913, -13925),
  (1298079166412753514585206554875217, -31344),
  (1298079166412753514602798740952401, -2850),
  (1298074214633706907132632672441684, -31345),
  (1298074214633706909384423896192340, -31345),
  (1298074214633711518818651099862356, -31345),
  (1298074214633711521070442323613012, -31345),
  (1298074214634297202942982788158804, -31345),
  (1298074214634297202942982789240148, -31345),
  (1298074214634297202942982855300436, -31345),
  (1298074214634297202942982856381780, -31345),
  (1298074214634297202942991378158932, -31344),
  (1298074214634297202943257666098516, -31345),
  (1298074214634297202943257667179860, -31345),
  (1298074214652596373064111253329236, -31345),
  (1298074214652596375315902477079892, -31345),
  (1298074215842632726747261847180628, -28494),
  (1298074215842632728999053070931284, -31345),
  (1298074215842632728999053072012628, -31345),
  (1298074215842637338433280274601300, -31345),
  (1298074215842637340685071498351956, -31345),
  (1298074215843223022557611962897748, -2851),
  (1298074215843223022557611963979092, -31345),
  (1298074215861522192678740428068180, -31345),
  (1298074215861522194930531651818836, -31345),
  (1298074369376211817805158444897620, -31345),
  (1298074369376211817805158445978964, -31345),
  (1298074369376211817805158512039252, -31345),
  (1298074369376211817805158513120596, -31345),
  (1298074369376211817805167034897748, -31344),
  (1298074369376211817805433322837332, -31345),
  (1298074369376211817805433323918676, -31345),
  (1298074369376211820056958258648404, -31344),
  (1298079166393864050905523492722004, -31345),
  (1298079166393864050905523493803348, -31345),
  (1298079166393868660339750696392020, -31345),
  (1298079166393868662591541920142676, -31345),
  (1298079166394454344464082384688468, -31345),
  (1298079166394454344464082385769812, -31345),
  (1298079166412753514585210849858900, -31345),
  (1298079166412753516837002073609556, -31345),
  (84374823951190948965872365163746644, -31345),
  (84374823951191539259430924055713108, -31345),
  (84374823951191539259430924122854740, -31345),
  (84374823951191539259431198933652820, -31345),
  (84374823952399874785486994338485588, -31345),
  (84374823952400465079045553230452052, -31345),
  (84374824105933453874293099779593556, -31345),
  (84374824105933453874293374590391636, -31345),
  (84374828902951106107393464760276308, -31345),
  (84374828902951696400952023652242772, -31345)]

set_option maxHeartbeats 4200000 in
theorem bit1 : part1.all validTerm = true ∧ Paid false part1 carry1 := by
  have h : part1.all validTerm = true := by decide +kernel
  have r : ((mg (srt (part1.flatMap (cv false))) (srt carry1)).all fun t => nn t.2) = true := by decide +kernel
  exact ⟨h,paid_direct false _ _ r⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6000 in
def carry2 : P := [
  (316990021604661717724911866880, 32768),
  (316990021604661717724911899648, 65536),
  (316990021604661717724911899649, -31344),
  (316990021604661717720616883204, -31347),
  (316990021604661717720616915972, -29919),
  (316990021604661717720617964548, -28496),
  (316990021604661717720617997316, -29919),
  (83077066726578846718205661884437508, -4276),
  (83077066726578846718205661884470276, -10146),
  (316990021604661717720616915973, -20853),
  (316990021604661717720617997317, -31344),
  (316990021604660591825005040656, 32768),
  (316990021604660591825005040657, -15414),
  (316990021604660591820710024212, 32768),
  (316990021604660591820711105556, 32768),
  (316990021604660591820777165844, 32768),
  (316990021604660591820778247188, 32768),
  (316990021604660591829300024340, 32768),
  (316990021604660592095587963924, 32768),
  (316990021604660592095589045268, 32768),
  (83077066726578846717079761977578516, 32768),
  (83077066726578846717079762044720148, 32768),
  (83077066726578846717080036855518228, 32768),
  (316990021604660591820710024213, -62688),
  (316990021604660591820710056981, -15672),
  (316990021604660591820711105557, -56988),
  (316990021604660591820711138325, -18264),
  (316990021604660591820777165845, -62688),
  (316990021604660591820778247189, -62688),
  (316990021604660591829300024341, -62688),
  (316990021604660592095587963925, -80952),
  (316990021604660592095589045269, -62688),
  (83077066726578846717079761977578517, -62688),
  (83077066726578846717079761977611285, -10363),
  (83077066726578846717079762044720149, -62688),
  (83077066726578846717080036855518229, -62688),
  (316990021309513812545559057472, 32768),
  (316990021309513812541264073796, -31344),
  (316990021309513812541265155140, -31344),
  (83077066726578551570300482531628100, -25646),
  (83077066726578551570300482531628101, -15672),
  (316990021309512686645652198480, -31345),
  (316990021309512704237838275664, -31344),
  (316990021309584744239690159184, -31344),
  (316990021309512686641358263380, -8550),
  (316990021309512686641424323668, -1425),
  (316990021309512686641425405012, -31345),
  (316990021309512686649947182164, -31350),
  (316990021309512686916235121748, -31345),
  (316990021309512686916236203092, -31345),
  (316990021309512704233610400852, -1425),
  (316990021309512704242133259348, -31344),
  (316990021309512704508421198932, -31345),
  (316990021309512704508422280276, -1425),
  (316990021309514938441170932820, -31345),
  (316990021309514938441172014164, -2138),
  (316990021309584744235462284372, -1425),
  (316990021309584744235463365716, -1425),
  (316990021309584744243985142868, -21417),
  (316990021309584744510273082452, -31345),
  (83077066726578551569174582624736340, -1425),
  (83077066726578551569174582691877972, -1425),
  (83077066726578551569174857502676052, -1425),
  (83077066726578551569192174877955156, -1425),
  (83077066726578551569192449688753236, -1425),
  (83077066726578551571426382438487124, -10600),
  (83077066726578551641232176662697044, -1425),
  (83077066726578551641232176729838676, -1425),
  (83077066726578551641232451540636756, -1425),
  (316990021309512686641357149269, -1425),
  (316990021309512686641357182037, -1425),
  (316990021309512686641357214805, -27717),
  (316990021309512686641358230613, -1425),
  (316990021309512686641358263381, -4276),
  (316990021309512686641424323669, -32770),
  (316990021309512686641425405013, -2850),
  (316990021309512686649947149397, -22797),
  (316990021309512686649947182165, -47578),
  (316990021309512686916235121749, -2850),
  (316990021309512686916236203093, -2850),
  (316990021309512704233543259221, -1425),
  (316990021309512704233544340565, -1425),
  (316990021309512704233611482197, -1425),
  (316990021309512704242133226581, -1425),
  (316990021309512704242133259349, -31345),
  (316990021309514938441170900053, -5699),
  (316990021309514938441170932821, -10189),
  (316990021309514938441172014165, -17810),
  (316990021309584744235395142741, -2850),
  (316990021309584744235396224085, -5701),
  (316990021309584744235462284373, -32770),
  (316990021309584744235463365717, -1425),
  (316990021309584744243985077333, -31345),
  (316990021309584744243985110101, -5699),
  (316990021309584744243985142869, -31344),
  (316990021309584744510273082453, -2850),
  (316990021309584744510274163797, -2850),
  (83077066726578551569174582624736341, -1425),
  (83077066726578551569174582691877973, -32770),
  (83077066726578551569174857502676053, -1425),
  (83077066726578551569192174810813525, -1425),
  (83077066726578551571426382438487125, -16947),
  (83077066726578551641232176662697045, -1425),
  (83077066726578551641232176729838677, -1425),
  (83077066726578551641232451540636757, -1425),
  (83077066726578551570300482531628133, -9974),
  (316912650352206381457730655488, -5699),
  (316913859278025996086905394432, -5699),
  (316912650352206381453435671812, 32768),
  (316912650352206381453436753156, 32768),
  (316913859278025996082610410756, 32768),
  (316913859278025996082611492100, 32768),
  (321864410509347902553032201476, 32768),
  (321864410509347902553033282820, 32768),
  (83077066649207594262869394703226116, 32768),
  (83077066650416520082484023877965060, 32768),
  (83077071600967751404390494299755780, 32768),
  (316912650352206381453436753157, -5700),
  (316912650352206381453436785925, -18694),
  (316913859278025996082610443525, -18694),
  (316913859278025996082611492101, -62688),
  (321864410509347902553032201477, -59838),
  (321864410509347902553033282821, -62688),
  (83077066650416520082484023877965061, -62688),
  (83077071600967751404390494299755781, -62688),
  (316912650352205255557823829264, -19667),
  (316913859278024870186998568208, -19667),
  (316912650352205255557823829265, -7708),
  (316913859278024870186998568209, -7708),
  (316912650352205255553528812820, -31344),
  (316912650352205255553529894164, -4276),
  (316912650352205255553595954452, -1425),
  (316912650352205255553597035796, -1425),
  (316912650352205255562118812948, -12585),
  (316912650352205255828406752532, -31344),
  (316912650352205255828407833876, -1425),
  (316913859278024870182703551764, -31344),
  (316913859278024870182704633108, -5701),
  (316913859278024870182770693396, -1425),
  (316913859278024870182771774740, -1425),
  (316913859278024870191293551892, -12585),
  (316913859278024870457581491476, -31344),
  (316913859278024870457582572820, -2850),
  (321864410509346776653126423828, -1425),
  (321864410509346776928004363540, -1425),
  (83077066649207594261743494796367124, -2850),
  (83077066649207594261743494863508756, -1425),
  (83077066649207594261743769674306836, -1425),
  (83077066650416520081358123971106068, -1425),
  (83077066650416520081358124038247700, -1425),
  (316912650352205255553528845589, -2851),
  (316912650352205255553529894165, -29919),
  (316912650352205255562118812949, -14961),
  (316912650352205255828406719765, -2851),
  (316912650352205255828407833877, -29919),
  (316913859278024870182703551765, -2851),
  (316913859278024870191293551893, -14961),
  (316913859278024870457581491477, -2851),
  (321864410509346776653125342485, -2851),
  (321864410509346776928003282197, -2851),
  (83077066649207594261743494796367125, -31345),
  (83077066649207594261743769674306837, -32770),
  (83077066650416520081358123971106069, -1425),
  (83077066650416520081358398849045781, -2850),
  (83077071600967751403264594392896789, -1425),
  (83077071600967751403264869270836501, -1425),
  (316912650057058476278377813312, 32768),
  (316912650061670162296805233984, 32768),
  (316912668946524407756958700864, 32768),
  (316913858982878090907552552256, 32768),
  (316913858987489776925979972928, 32768),
  (316913877872344022386133439808, 32768),
  (317067392561969148812740269376, 32768),
  (321864410214199997377974342976, 32768),
  (321864410218811683396401763648, 32768),
  (321864429103665928856555230528, 32768),
  (316912650057058476278377813313, -62688),
  (316912650057058476278377846081, -18350),
  (316912650061670162296805233985, -62688),
  (316912668946524407756958700865, -62688),
  (316913858982878090907552552257, -62688),
  (316913858987489776925979972929, -62688),
  (316913877872344022386133439809, -62688),
  (317067392561969148812740269377, -49694),
  (321864410214199997377974342977, -2850),
  (321864410218811683396401763649, -62688),
  (321864429103665928856555230529, -62688),
  (316912650057058476274082829636, -4276),
  (316912650057058476274083910980, -31344),
  (316912650061670162292510250308, -4276),
  (316912650061670162292511331652, -31344),
  (316912668946524407752663717188, -1425),
  (316912668946524407752664798532, -1425),
  (316913858982878090903257568580, -4276),
  (316913858982878090903258649924, -1425),
  (316913858987489776921684989252, -2851),
  (316913877872344022381838456132, -1425),
  (316913877872344022381839537476, -1425),
  (317067392561969148808445285700, -1425),
  (317067392561969148808446367044, -1425),
  (321864410214199997373679359300, -2851),
  (321864410218811683392106779972, -2851),
  (321864429103665928852260246852, -1425),
  (321864429103665928852261328196, -1425),
  (83077066649207299114964215350383940, -31345),
  (83077066649207303726650233777804612, -31345),
  (83077066650416224934578844525122884, -1425),
  (83077066650416229546264862952543556, -1425),
  (83077071600967456256485314946913604, -1425),
  (83077071600967460868171333374334276, -1425),
  (316912650057058476274082862405, -29919),
  (316912650061670162292510217541, -29919),
  (316913858982878090903257568581, -29919),
  (316913858982878090903258649925, -1425),
  (316913858987489776921684989253, -31344),
  (316913858987489776921686070597, -2850),
  (317067392561969148808445285701, -15672),
  (317067392561969148808446367045, -15672),
  (321864410214199997373679359301, -31345),
  (321864410214199997373680440645, -32770),
  (321864410218811683392106779973, -1425),
  (321864410218811683392107861317, -2850),
  (83077066649207299114964215350383941, -1425),
  (83077066649207303726650233777804613, -1425),
  (316912650647353160737176671568, -31344),
  (316913858987488651026073113936, -1425),
  (316913858987488668618259191120, -1425),
  (317067392561968022912833410384, -31344),
  (317067392561968040505019487568, -31344),
  (321864410214198871478067483984, -31345),
  (321864410214198889070253561168, -31345),
  (321864410218810557496494904656, -1425),
  (321864410218810575088680981840, -1425),
  (316912650057057350378470987089, -15845),
  (316912650057057367970656998737, -1425),
  (316912650061669036396898374993, -1425),
  (316912650061669053989084452177, -1425),
  (316912650647353160737176638801, -27071),
  (316912650647353160737176671569, -15499),
  (316912668946523281857051841873, -1425),
  (316912668946523299449237919057, -1425),
  (316913858982876965007645693265, -1425),
  (316913858982876982599831770449, -1425),
  (316913877872342896486226580817, -1425),
  (316913877872342914078412658001, -1425),
  (317067392561968022912833410385, -1425),
  (317067392561968040505019454801, -27071),
  (317067392561968040505019487569, -31344),
  (321864429103664802956648371537, -1425),
  (321864429103664820548834448721, -1425),
  (316912650057057350382765938004, -31345),
  (316912650057059602173989688660, -31345),
  (316912650057059602173990770004, -2851),
  (316912650061669036401193358676, -31345),
  (316912650061671288192417109332, -31345),
  (316912650647353160732881655124, -31345),
  (316912650647353160732882736468, -31345),
  (316912650647353160732948796756, -31345),
  (316912650647353160732949878100, -31345),
  (316912650647353160741471655252, -31344),
  (316912650647353161007759594836, -31345),
  (316912650647353161007760676180, -31345),
  (316912668946523281861346825556, -31345),
  (316912668946525533652570576212, -31345),
  (316913858982876965011940676948, -31345),
  (316913858982879216803164427604, -31345),
  (316913858982879216803165508948, -31345),
  (316913858987488651030368097620, -31345),
  (316913858987490902821591848276, -31345),
  (316913859573172775362057475412, -31345),
  (316913877872342896490521564500, -31345),
  (316913877872345148281745315156, -31345),
  (317067392561968022908538393940, -31345),
  (317067392561968022908539475284, -28494),
  (317067392561968022908605535572, -31345),
  (317067392561968022908606616916, -31345),
  (317067392561968022917128394068, -31344),
  (317067392561968023183416333652, -31345),
  (317067392561968023183417414996, -31345),
  (317067392561970274708352144724, -31344),
  (321864410214198871482362467668, -1425),
  (321864410214201123273586218324, -31344),
  (321864410214201123273587299668, -31345),
  (321864410218810557500789888340, -31345),
  (321864410218812809292013638996, -31345),
  (321864410804494681832478184788, -29919),
  (321864410804494681832479266132, -31345),
  (321864429103664802960943355220, -31345),
  (321864429103667054752167105876, -31345),
  (83077066649207889409648674149209428, -31345),
  (83077066649207889409648674216351060, -31345),
  (83077066649207889409648949027149140, -31345),
  (83077066650416224935704744431981908, -31345),
  (83077066650416815229263303323948372, -31345),
  (83077066803949804024510849805948244, -31345),
  (83077066803949804024510849873089876, -31345),
  (83077066803949804024511124683887956, -31345),
  (83077071600967456257611214853772628, -31345),
  (83077071600968046551169773745739092, -31345)]

set_option maxHeartbeats 4200000 in
theorem bit2 : part2.all validTerm = true ∧ Paid false part2 carry2 := by
  have h : part2.all validTerm = true := by decide +kernel
  have r : ((mg (srt (part2.flatMap (cv false))) (srt carry2)).all fun t => nn t.2) = true := by decide +kernel
  exact ⟨h,paid_direct false _ _ r⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6000 in
def carry3 : P := [
  (5316932265626638690888893634906882069, 16384),
  (5316932265626638690888893634906914837, 32768),
  (5316932265626638690888893634974023701, 16384),
  (5316932265626638690888893634974056469, 32768),
  (5316932265626638690888893909784821781, 16384),
  (5316932265626638690888893909784854549, 32768),
  (5316932265626638690888893634906914838, -5528),
  (5316932265626638690888893634974056470, -16384),
  (5316932265626638690888893909784854550, -16384),
  (5316932265626638395740988459849023569, 16384),
  (5316932265626638395740988459849056337, 32768),
  (5316932265626638395741006052035100753, 16384),
  (5316932265626638395741006052035133521, 32768),
  (5316932265626638395813046053886984273, 16384),
  (5316932265626638395813046053887017041, 32768),
  (5316932265626638395740988459849056338, -16384),
  (5316932265626638395741006052035133522, -16384),
  (5316932265626638395813046053887017042, -16384),
  (5316932265626638395740988455554039893, -16384),
  (5316932265626638395740988455554072661, -16384),
  (5316932265626638395740988455621181525, -16384),
  (5316932265626638395740988455621214293, -16384),
  (5316932265626638395740988730431979605, -16384),
  (5316932265626638395741006047740117077, -16384),
  (5316932265626638395741006047740149845, -16384),
  (5316932265626638395741006047807258709, -16384),
  (5316932265626638395741006047807291477, -16384),
  (5316932265626638395813046049592000597, -16384),
  (5316932265626638395813046049592033365, -16384),
  (5316932265626638395813046049659142229, -16384),
  (5316932265626638395813046049659174997, -16384),
  (5316932265626638395813046324469940309, -16384),
  (5316932265626638395740988455621214294, -15672),
  (5316932265626638395813046049592033366, -15672),
  (5316932265626638395813046049659174998, -16384),
  (5316932265549267438433557367725703445, 16384),
  (5316932265549267438433557367792845077, 16384),
  (5316932265549267438433557642603643157, 16384),
  (5316932265549267438433557367792845078, -16384),
  (5316932265549267143286778092574671169, 16384),
  (5316932265549267143286778092574703937, 32768),
  (5316932265549267147898464111002091841, 16384),
  (5316932265549267147898464111002124609, 32768),
  (5316932265549286032752709571155558721, 16384),
  (5316932265549286032752709571155591489, 32768),
  (5316932265549267143286778092574703938, -16384),
  (5316932265549267147898464111002124610, -16384),
  (5316932265549286032752709571155591490, -16384),
  (5316932265549267143286778088279720261, 16384),
  (5316932265549267147898464106707140933, 16384),
  (5316932265549286032752709566860607813, 16384),
  (5316932265549286032752709566860607814, -16384),
  (5316932265549267143285652192667812177, -16384),
  (5316932265549267143285652192667844945, -16384),
  (5316932265549267143285669784853889361, -9975),
  (5316932265549267143285669784853922129, -16384),
  (5316932265549267143357709786705772881, -16384),
  (5316932265549267143357709786705805649, -7987),
  (5316932265549267147897338211095232849, -8550),
  (5316932265549267147897338211095265617, -4188),
  (5316932265549267147897355803281310033, -8550),
  (5316932265549267147897355803281342801, -4188),
  (5316932265549286032751583671248699729, -16384),
  (5316932265549286032751583671248732497, -16384),
  (5316932265549286032751601263434776913, -2850),
  (5316932265549286032751601263434809681, -16384),
  (5316932265549286032823641265286660433, -16384),
  (5316932265549286032823641265286693201, -7987),
  (5316932265549267143285652192667812178, -8550),
  (5316932265549267143285652192667844946, -8205),
  (5316932265549267143285669784853922130, -20853),
  (5316932265549286032751583671248699730, -8550),
  (5316932265549286032751583671248732498, -18696),
  (5316932265549286032751601263434809682, -16384),
  (5316932265549267143285652188372828501, 16384),
  (5316932265549267143285652188439970133, 16384),
  (5316932265549267143285652463250768213, 16384),
  (5316932265549267143285669780558905685, 16384),
  (5316932265549267143285669780626047317, 16384),
  (5316932265549267143285670055436845397, 16384),
  (5316932265549267143287903988186579285, 16384),
  (5316932265549267143357709782410789205, 16384),
  (5316932265549267143357709782477930837, 16384),
  (5316932265549267143357710057288728917, 16384),
  (5316932265549267147897338206800249173, 16384),
  (5316932265549267147897338206867390805, 16384),
  (5316932265549267147897338481678188885, 16384),
  (5316932265549267147897355798986326357, 16384),
  (5316932265549267147897355799053467989, 16384),
  (5316932265549267147897356073864266069, 16384),
  (5316932265549267147899590006613999957, 16384),
  (5316932265549267147969395800838209877, 16384),
  (5316932265549267147969395800905351509, 16384),
  (5316932265549267147969396075716149589, 16384),
  (5316932265549267733581462547078545749, 16384),
  (5316932265549267733581462547145687381, 16384),
  (5316932265549267733581462821956485461, 16384),
  (5316932265549286032751583666953716053, 16384),
  (5316932265549286032751583667020857685, 16384),
  (5316932265549286032751583941831655765, 16384),
  (5316932265549286032751601259139793237, 16384),
  (5316932265549286032751601259206934869, 16384),
  (5316932265549286032751601534017732949, 16384),
  (5316932265549286032753835466767466837, 16384),
  (5316932265549286032823641260991676757, 16384),
  (5316932265549286032823641261058818389, 16384),
  (5316932265549286032823641535869616469, 16384),
  (5316932265549267143285652188372828502, -27460),
  (5316932265549267143285652188439970134, -62688),
  (5316932265549267143285652188440002902, -32768),
  (5316932265549267143285652463250768214, -62688),
  (5316932265549267143285652463250800982, -14292),
  (5316932265549267143285669780626080086, -432),
  (5316932265549267143285670055436845398, -49152),
  (5316932265549267143287903988186579286, -4318),
  (5316932265549267143287903988186612054, -13168),
  (5316932265549267143357709782477930838, -49152),
  (5316932265549267143357709782477963606, -12650),
  (5316932265549267143357710057288728918, -49152),
  (5316932265549267147897338206800249174, -62688),
  (5316932265549267147897338206800281942, -18350),
  (5316932265549267147897338206867390806, -49152),
  (5316932265549267147897338481678188886, -49152),
  (5316932265549267147897355798986326358, -49152),
  (5316932265549267147897355799053467990, -32768),
  (5316932265549267147897356073864266070, -32768),
  (5316932265549267147899590006613999958, -32768),
  (5316932265549267147969395800905351510, -32768),
  (5316932265549267147969396075716149590, -32768),
  (5316932265549267733581462547078578518, -14292),
  (5316932265549267733581462547145687382, -32768),
  (5316932265549267733581462821956485462, -32768),
  (5316932265549286032751583666953716054, -62688),
  (5316932265549286032751583666953748822, -32768),
  (5316932265549286032751583667020857686, -49152),
  (5316932265549286032751583941831655766, -49152),
  (5316932265549286032751601259139793238, -5700),
  (5316932265549286032751601259139826006, -432),
  (5316932265549286032751601259206934870, -32768),
  (5316932265549286032751601534017732950, -32768),
  (5316932265549286032753835466767466838, -32768),
  (5316932265549286032823641260991709526, -12650),
  (5316932265549286032823641261058818390, -32768),
  (5316932265549286032823641535869616470, -32768),
  (5316932265549286032752709566860607846, -16384),
  (5316932265549267438433557367792845206, -16384),
  (20282486975199274791293692350468, 16384),
  (20282486975199274791293692383236, 32768),
  (20282486975199274791293693431812, 16384),
  (20282486975199274791293693464580, 32768),
  (83097032223532441331279234959904772, 16384),
  (83097032223532441331279234959937540, 32768),
  (20282486975199274791293692383237, -16384),
  (20282486975199274791293693464581, -16384),
  (83097032223532441331279234959937541, -16384),
  (20282486975199273665393785491476, -16384),
  (20282486975199273665393785524244, -16384),
  (20282486975199273665393786572820, -16384),
  (20282486975199273665393786605588, -1513),
  (20282486975199273665393852633108, -2851),
  (20282486975199273665668663431188, -16384),
  (20282486975199273665668663463956, -16384),
  (20282486975199273665668664512532, -16384),
  (20282486975199273665668664545300, -1513),
  (83097032223532441330153335053045780, -16384),
  (83097032223532441330153335053078548, -16384),
  (83097032223532441330153335120187412, -2851),
  (83097032223532441330153609930985492, -16384),
  (83097032223532441330153609931018260, -16384),
  (20282486975199273665393785524245, -865),
  (20282486975199273665668663463957, -15672),
  (83097032223532441330153335053078549, -16537),
  (83097032223532441330153609931018261, -16384),
  (20282486974904126886114339541060, 16384),
  (20282486974904126886114340622404, 16384),
  (83097032223532146183374055607095364, 16384),
  (83097032223532146183374055607095365, -16384),
  (20282486974904125760218727665744, 16384),
  (20282486974904125777810913742928, 16384),
  (20282486974904197817812765626448, 16384),
  (20282486974904197817812765626449, -16384),
  (20282486974904125760214432649300, 16384),
  (20282486974904125760214433730644, 16384),
  (20282486974904125760214499790932, 16384),
  (20282486974904125760214500872276, 16384),
  (20282486974904125760223022649428, 16384),
  (20282486974904125760489310589012, 16384),
  (20282486974904125760489311670356, 16384),
  (20282486974904125777806618726484, 16384),
  (20282486974904125777806619807828, 16384),
  (20282486974904125777806685868116, 16384),
  (20282486974904125777806686949460, 16384),
  (20282486974904125777815208726612, 16384),
  (20282486974904125778081496666196, 16384),
  (20282486974904125778081497747540, 16384),
  (20282486974904128012014246400084, 16384),
  (20282486974904128012014247481428, 16384),
  (20282486974904197817808470610004, 16384),
  (20282486974904197817808471691348, 16384),
  (20282486974904197817808537751636, 16384),
  (20282486974904197817808538832980, 16384),
  (20282486974904197817817060610132, 16384),
  (20282486974904197818083348549716, 16384),
  (20282486974904197818083349631060, 16384),
  (83097032223532146182248155700203604, 16384),
  (83097032223532146182248155767345236, 16384),
  (83097032223532146182248430578143316, 16384),
  (83097032223532146182265747886280788, 16384),
  (83097032223532146182265747953422420, 16384),
  (83097032223532146182266022764220500, 16384),
  (83097032223532146184499955513954388, 16384),
  (83097032223532146254305749738164308, 16384),
  (83097032223532146254305749805305940, 16384),
  (83097032223532146254306024616104020, 16384),
  (20282486974904125760214432649301, -81920),
  (20282486974904125760214432714837, -16384),
  (20282486974904125760214433730645, -62688),
  (20282486974904125760214433763413, -15846),
  (20282486974904125760223022649429, -5354),
  (20282486974904125760223022682197, -4794),
  (20282486974904125777806618726485, -62688),
  (20282486974904125777806618759253, -4794),
  (20282486974904125777806619807829, -49152),
  (20282486974904125777806685868117, -49152),
  (20282486974904125777806686949461, -32768),
  (20282486974904125777815208726613, -32768),
  (20282486974904125778081496666197, -2850),
  (20282486974904125778081497747541, -32768),
  (20282486974904128012014246400085, -19170),
  (20282486974904128012014246432853, -15846),
  (20282486974904128012014247481429, -32768),
  (20282486974904197817808470610005, -62688),
  (20282486974904197817808470642773, -15672),
  (20282486974904197817808471691349, -49152),
  (20282486974904197817808537784405, -16384),
  (20282486974904197817808538832981, -32768),
  (20282486974904197817817060610133, -32768),
  (20282486974904197818083348582485, -16384),
  (20282486974904197818083349631061, -32768),
  (83097032223532146182248155700203605, -62688),
  (83097032223532146182248155700236373, -15672),
  (83097032223532146182248155767378005, -16384),
  (83097032223532146182248430578143317, -49152),
  (83097032223532146182248430578176085, -16384),
  (83097032223532146182265747886280789, -49152),
  (83097032223532146182265747953422421, -32768),
  (83097032223532146182266022764220501, -32768),
  (83097032223532146184499955513954389, -32768),
  (83097032223532146254305749738164309, -49152),
  (83097032223532146254305749805305941, -32768),
  (83097032223532146254306024616104021, -32768),
  (83097032223532146183374055607095397, -16384),
  (20282409603946819455026511171844, 16384),
  (20282409603946819455026512253188, 16384),
  (83097032146161188875942967778726148, 16384),
  (20282409603946819455026512253189, -2592),
  (20282409603946818329126604312852, -16384),
  (20282409603946818329126605394196, -16384),
  (20282409603946818329126671454484, -16384),
  (20282409603946818329401482252564, -16384),
  (20282409603946818329401483333908, -16384),
  (83097032146161188874817067871867156, -16384),
  (83097032146161188874817067939008788, -16384),
  (83097032146161188874817342749806868, -16384),
  (20282409603946818329126605394197, -1297),
  (20282409603946818329126671454485, -15672),
  (20282409603946818329401483333909, -1297),
  (83097032146161188874817067939008789, -15672),
  (20282409603651671549851453313344, 16384),
  (20282409603656283235869880734016, 16384),
  (20282409622541137481330034200896, 16384),
  (20282409603651671549847158329668, -16384),
  (20282409603651671549847159411012, -16384),
  (20282409603656283235865585750340, -16384),
  (20282409603656283235865586831684, -16384),
  (20282409622541137481325739217220, -16384),
  (20282409622541137481325740298564, -16384),
  (83097032146160893728037788425883972, -16384),
  (83097032146160898339723806853304644, -16384),
  (83097032146179783193969267006771524, -10363),
  (20282409603651670423951546454352, -16384),
  (20282409603651670441543732531536, -16384),
  (20282409603651742481545584415056, -16384),
  (20282409603656282109969973875024, -16384),
  (20282409603656282127562159952208, -16384),
  (20282409622541136355430127341904, -16384),
  (20282409622541136373022313419088, -16384),
  (20282409622541208413024165302608, -16384),
  (20282409603651742481545584415057, -15672),
  (20282409622541208413024165302609, -15672),
  (20282409603651670423947251437908, -4276),
  (20282409603651670423947252519252, -1425),
  (20282409603651670423947318579540, -16384),
  (20282409603651670423947319660884, -1425),
  (20282409603651670423955841438036, -16384),
  (20282409603651670424222129377620, -2850),
  (20282409603651670424222130458964, -1425),
  (20282409603651670441539437515092, -16384),
  (20282409603651670441539438596436, -1425),
  (20282409603651670441539504656724, -16384),
  (20282409603651670441539505738068, -1425),
  (20282409603651670441548027515220, -2138),
  (20282409603651670441814315454804, -2851),
  (20282409603651672675747065188692, -16384),
  (20282409603651672675747066270036, -16384),
  (20282409603651742481541289398612, -16384),
  (20282409603651742481541290479956, -1425),
  (20282409603651742481541356540244, -16384),
  (20282409603651742481549879398740, -4212),
  (20282409603651742481816167338324, -2850),
  (20282409603651742481816168419668, -1425),
  (20282409603656282109965678858580, -1425),
  (20282409603656282109965746000212, -1425),
  (20282409603656282109974268858708, -16384),
  (20282409603656282110240556798292, -1425),
  (20282409603656282127557864935764, -1425),
  (20282409603656282127557932077396, -1425),
  (20282409603656284361765492609364, -16384),
  (20282409603656354167559716819284, -1425),
  (20282409603656354167834594758996, -1425),
  (20282409604241966234305957155156, -16384),
  (20282409604241966234305958236500, -16384),
  (20282409604241966234306024296788, -16384),
  (20282409604241966234580835094868, -2138),
  (20282409622541136355425832325460, -1425),
  (20282409622541136355425833406804, -1425),
  (20282409622541136355425899467092, -16384),
  (20282409622541136355425900548436, -1425),
  (20282409622541136355434422325588, -16384),
  (20282409622541136355700710265172, -2850),
  (20282409622541136355700711346516, -1425),
  (20282409622541136373018018402644, -1425),
  (20282409622541136373018019483988, -1425),
  (20282409622541136373018085544276, -1425),
  (20282409622541136373018086625620, -1425),
  (20282409622541136373026608402772, -2138),
  (20282409622541136373292896342356, -1425),
  (20282409622541138607225646076244, -16384),
  (20282409622541138607225647157588, -16384),
  (20282409622541208413019870286164, -2850),
  (20282409622541208413019871367508, -1425),
  (20282409622541208413019937427796, -16384),
  (20282409622541208413028460286292, -4212),
  (20282409622541208413294748225876, -1425),
  (20282409622541208413294749307220, -1425),
  (83097032146160893726911888518992212, -2851),
  (83097032146160893726911888586133844, -16384),
  (83097032146160893726912163396931924, -2850),
  (83097032146160893726929480705069396, -16384),
  (83097032146160893726929480772211028, -16384),
  (83097032146160893726929755583009108, -2851),
  (83097032146160893729163688332742996, -16384),
  (83097032146160893798969482556952916, -16384),
  (83097032146160893798969757434892628, -2850),
  (83097032146160898338597906946412884, -1425),
  (83097032146160898338597907013554516, -1425),
  (83097032146160898338598181824352596, -1425),
  (83097032146160898338615499132490068, -1425),
  (83097032146160898338615499199631700, -1425),
  (83097032146160898340849706760163668, -16384),
  (83097032146160898410655500984373588, -1425),
  (83097032146160898410655775862313300, -1425),
  (83097032146161484022722247224709460, -16384),
  (83097032146161484022722247291851092, -16384),
  (83097032146161484022722522102649172, -2138),
  (83097032146179783192843367167021396, -16384),
  (83097032146179783192843641977819476, -2850),
  (83097032146179783192860959285956948, -1425),
  (83097032146179783192860959353098580, -1425),
  (83097032146179783192861234163896660, -1425),
  (83097032146179783195095166913630548, -16384),
  (83097032146179783264900961137840468, -1425),
  (83097032146179783264901236015780180, -1425),
  (20282409603651670423947251437909, -29919),
  (20282409603651670423947251470677, -17012),
  (20282409603651670423947251503445, -16384),
  (20282409603651670423947252552021, -16924),
  (20282409603651670423947318579541, -1425),
  (20282409603651670423947318612309, -1425),
  (20282409603651670423947319660885, -31345),
  (20282409603651670423955841405269, -24220),
  (20282409603651670423955841438037, -19775),
  (20282409603651670424222129377621, -31345),
  (20282409603651670424222129410389, -4794),
  (20282409603651670424222130458965, -31345),
  (20282409603651670441539437515093, -2851),
  (20282409603651670441539437547861, -12218),
  (20282409603651670441539504656725, -2850),
  (20282409603651670441548027515221, -17810),
  (20282409603651670441814315454805, -31345),
  (20282409603651670441814316536149, -1425),
  (20282409603651672675747065188693, -28582),
  (20282409603651742481541289431381, -2851),
  (20282409603651742481541356540245, -2850),
  (20282409603651742481541357621589, -1425),
  (20282409603651742481549879398741, -18503),
  (20282409603651742481816167338325, -31345),
  (20282409603656282109965678891349, -14420),
  (20282409603656282109974268825941, -24220),
  (20282409603656282109974268858709, -16924),
  (20282409603656282127832742875477, -1425),
  (20282409603656354167559716819285, -31345),
  (20282409603656354167559783960917, -1425),
  (20282409604241966234305957122389, -4276),
  (20282409604241966234305957155157, -23055),
  (20282409604241966234305958203733, -1425),
  (20282409604241966234305958236501, -14420),
  (20282409604241966234306024296789, -10644),
  (20282409604241966234580835094869, -17810),
  (20282409622541136355425832325461, -1425),
  (20282409622541136355425899434325, -1425),
  (20282409622541136355425899467093, -1425),
  (20282409622541136355425900548437, -31345),
  (20282409622541136355434422292821, -31345),
  (20282409622541136355434422325589, -32768),
  (20282409622541136355700710265173, -31345),
  (20282409622541136355700711346517, -31345),
  (20282409622541136373018018402645, -29919),
  (20282409622541136373018085544277, -1425),
  (20282409622541136373026608402773, -16384),
  (20282409622541136373292896342357, -31345),
  (20282409622541136373292897423701, -1425),
  (20282409622541138607225646043477, -21200),
  (20282409622541138607225646076245, -27415),
  (20282409622541138607225647124821, -1425),
  (20282409622541138607225647157589, -16384),
  (20282409622541208413019870286165, -31345),
  (20282409622541208413019937427797, -2850),
  (20282409622541208413019938509141, -1425),
  (20282409622541208413028460286293, -16384),
  (20282409622541208413294748225877, -32770),
  (83097032146160893726911888518992213, -29919),
  (83097032146160893726911888519024981, -1425),
  (83097032146160893726911888586133845, -2850),
  (83097032146160893726929480705069397, -2851),
  (83097032146160893726929480772211029, -2850),
  (83097032146160893726929755583009109, -1425),
  (83097032146160893729163688332710229, -38640),
  (83097032146160893729163688332742997, -35276),
  (83097032146160893798969482556920149, -2851),
  (83097032146160893798969482556952917, -1425),
  (83097032146160893798969482624094549, -2850),
  (83097032146160898338615774010429781, -1425),
  (83097032146160898340849706760130901, -24220),
  (83097032146160898340849706760163669, -16384),
  (83097032146160898410655500984373589, -31345),
  (83097032146160898410655501051515221, -1425),
  (83097032146161484022722247224676693, -4276),
  (83097032146161484022722247224709461, -23575),
  (83097032146161484022722247291851093, -10644),
  (83097032146161484022722522102649173, -16384),
  (83097032146179783192843367099846997, -1425),
  (83097032146179783192843367099879765, -1425),
  (83097032146179783192843367167021397, -2850),
  (83097032146179783192860959285956949, -29919),
  (83097032146179783192860959353098581, -1425),
  (83097032146179783192861234163896661, -1425),
  (83097032146179783195095166913597781, -35621),
  (83097032146179783195095166913630549, -16384),
  (83097032146179783264900961137840469, -32768),
  (83097032146179783264900961204982101, -2850),
  (83097032146179783264901236015780181, -1425),
  (20282409603946818329126605394325, -15672),
  (20282409603946818329126671454613, -9974),
  (20282409603946818329401483334037, -15672),
  (83097032146161188874817067939008917, -9974),
  (20282409603946819455026512253349, -16384),
  (40564819207598489878973762475268, 32768),
  (40564819207598489878973763556612, 32768),
  (83117314555764840546366915030029572, 32768),
  (40564819207598489878973762475269, -29186),
  (40564819207598489878973762508037, -2031),
  (40564819207598489878973763556613, -62688),
  (83117314555764840546366915030029573, -42829),
  (40564819207598488753073855616276, -31347),
  (40564819207598488753073856697620, -10600),
  (40564819207598488753073922757908, -31344),
  (40564819207598488753348733555988, -31347),
  (40564819207598488753348734637332, -10600),
  (83117314555764840545241015123170580, -2138),
  (83117314555764840545241290001110292, -2138),
  (40564819207598488753073855583509, -29919),
  (40564819207598488753073855616277, -18913),
  (40564819207598488753073856697621, -16947),
  (40564819207598488753073922725141, -29919),
  (40564819207598488753073922757909, -17789),
  (40564819207598488753348733523221, -44428),
  (40564819207598488753348733555989, -1124),
  (40564819207598488753348734637333, -16947),
  (83117314555764840545241015123170581, -17810),
  (83117314555764840545241290001110293, -25711),
  (40564819207303341973798704616768, 32768),
  (40564819207307953659817132037440, 32768),
  (40564819226192807905277285504320, 32768),
  (40564819207303341973798704616769, -10018),
  (40564819207303341973798704649537, -4103),
  (40564819207307953659817132037441, -62688),
  (40564819226192807905277285504321, -39722),
  (40564819207303341973794409633092, -31347),
  (40564819207303341973794410714436, -31347),
  (40564819207307953659812837053764, -31348),
  (40564819207307953659812838135108, -20985),
  (40564819226192807905272990520644, -31344),
  (40564819226192807905272991601988, -31344),
  (83117314555764545398461735677187396, -31344),
  (83117314555764550010147754104608068, -31344),
  (40564819207303341973794409633093, -47451),
  (40564819207303341973794410681669, -39895),
  (40564819207303341973794410714437, -29318),
  (40564819207307953659812837020997, -42310),
  (40564819207307953659812837053765, -30741),
  (40564819207307953659812838102341, -39895),
  (40564819207307953659812838135109, -31351),
  (40564819226192807905272991569221, -1425),
  (40564819226192807905272991601989, -31345),
  (83117314555764550010147754104575301, -28494),
  (83117314555764550010147754104608069, -31344),
  (40564819207303340847898797757776, -31347),
  (40564819207303340865490983834960, -31347),
  (40564819207303412905492835718480, -31344),
  (40564819207307952533917225178448, -7836),
  (40564819207307952551509411255632, -7836),
  (40564819226192806779377378645328, -2138),
  (40564819226192806796969564722512, -2138),
  (40564819207303340847898797725009, -1425),
  (40564819207303340847898797757777, -14767),
  (40564819207303340865490983802193, -44428),
  (40564819207303340865490983834961, -19385),
  (40564819207303412905492835685713, -1425),
  (40564819207303412905492835718481, -13558),
  (40564819207307952533917225178449, -19710),
  (40564819207307952551509411255633, -19710),
  (40564819226192806779377378645329, -17810),
  (40564819226192806796969564722513, -30893),
  (40564819207303340847894502741332, -31345),
  (40564819207303340847894503822676, -31345),
  (40564819207303340847894569882964, -31345),
  (40564819207303340847903092741460, -31346),
  (40564819207303340848169380681044, -31345),
  (40564819207303340865486688818516, -31345),
  (40564819207303340865486689899860, -31345),
  (40564819207303340865486755960148, -31345),
  (40564819207303340865486757041492, -31345),
  (40564819207303340865495278818644, -31344),
  (40564819207303340865761566758228, -31344),
  (40564819207303340865761567839572, -31345),
  (40564819207303343099694316492116, -31349),
  (40564819207303343099694317573460, -31344),
  (40564819207303412905488540702036, -31345),
  (40564819207303412905488541783380, -31345),
  (40564819207303412905488607843668, -31345),
  (40564819207303412905488608925012, -31345),
  (40564819207303412905497130702164, -31344),
  (40564819207303412905763418641748, -31345),
  (40564819207303412905763419723092, -31345),
  (40564819207307952533912930162004, -31345),
  (40564819207307952533912997303636, -31345),
  (40564819207307952533921520162132, -31344),
  (40564819207307952534187808101716, -31345),
  (40564819207307952551505116239188, -31345),
  (40564819207307952551505183380820, -31345),
  (40564819207307952551779994178900, -31345),
  (40564819207307954785712743912788, -31344),
  (40564819207308024591507035264340, -31345),
  (40564819207308024591781846062420, -31345),
  (40564819207893636658253208458580, -31347),
  (40564819207893636658253209539924, -31344),
  (40564819207893636658253275600212, -31344),
  (40564819207893636658528086398292, -31344),
  (40564819226192806779373083628884, -31345),
  (40564819226192806779373150770516, -31345),
  (40564819226192806779381673629012, -31344),
  (40564819226192806779647961568596, -31345),
  (40564819226192806796965269706068, -2851),
  (40564819226192806796965336847700, -31345),
  (40564819226192806797240147645780, -31345),
  (40564819226192809031172897379668, -31344),
  (40564819226192878836967188731220, -31345),
  (40564819226192878837241999529300, -31345),
  (83117314555764545397335835770295636, -31345),
  (83117314555764545397336110648235348, -31345),
  (83117314555764545397353427956372820, -31345),
  (83117314555764545397353428023514452, -31345),
  (83117314555764545397353702834312532, -31345),
  (83117314555764545399587635584046420, -31344),
  (83117314555764545469393429808256340, -31345),
  (83117314555764545469393429875397972, -31345),
  (83117314555764545469393704686196052, -31345),
  (83117314555765135693146194476012884, -31344)]

set_option maxHeartbeats 4200000 in
theorem bit3 : part3.all validTerm = true ∧ Paid false part3 carry3 := by
  have h : part3.all validTerm = true := by decide +kernel
  have r : ((mg (srt (part3.flatMap (cv false))) (srt carry3)).all fun t => nn t.2) = true := by decide +kernel
  exact ⟨h,paid_direct false _ _ r⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6000 in
def carry4 : P := [
  (5316932265626638690888893634906882069, 16384),
  (5316932265626638690888893634906914837, 32768),
  (5316932265626638690888893634974023701, 16384),
  (5316932265626638690888893634974056469, 32768),
  (5316932265626638690888893909784821781, 16384),
  (5316932265626638690888893909784854549, 32768),
  (5316932265626638690888893634974056470, -14960),
  (5316932265626638690888893909784854550, -14960),
  (5316932265626638395740988459849023569, 16384),
  (5316932265626638395740988459849056337, 32768),
  (5316932265626638395741006052035100753, 16384),
  (5316932265626638395741006052035133521, 32768),
  (5316932265626638395813046053886984273, 16384),
  (5316932265626638395813046053887017041, 32768),
  (5316932265626638395740988459849056338, -12110),
  (5316932265626638395741006052035133522, -14960),
  (5316932265626638395813046053887017042, -14960),
  (5316932265626638395740988455554039893, -14960),
  (5316932265626638395740988455554072661, -14963),
  (5316932265626638395740988455621181525, -14960),
  (5316932265626638395740988455621214293, -14963),
  (5316932265626638395740988730431979605, -14961),
  (5316932265626638395741006047740117077, -14961),
  (5316932265626638395741006047740149845, -1792),
  (5316932265626638395741006047807258709, -14961),
  (5316932265626638395741006047807291477, -1792),
  (5316932265626638395813046049592000597, -14960),
  (5316932265626638395813046049592033365, -14963),
  (5316932265626638395813046049659142229, -14960),
  (5316932265626638395813046049659174997, -14963),
  (5316932265626638395813046324469940309, -14961),
  (5316932265626638395813046049659174998, -14960),
  (5316932265549267438433557367725703445, 16384),
  (5316932265549267438433557367792845077, 16384),
  (5316932265549267438433557642603643157, 16384),
  (5316932265549267438433557367792845078, -14960),
  (5316932265549267143286778092574671169, 16384),
  (5316932265549267143286778092574703937, 32768),
  (5316932265549267147898464111002091841, 16384),
  (5316932265549267147898464111002124609, 32768),
  (5316932265549286032752709571155558721, 16384),
  (5316932265549286032752709571155591489, 32768),
  (5316932265549267143286778092574703938, -2440),
  (5316932265549267147898464111002124610, -14960),
  (5316932265549286032752709571155591490, -14960),
  (5316932265549267143286778088279720261, 16384),
  (5316932265549267147898464106707140933, 16384),
  (5316932265549286032752709566860607813, 16384),
  (5316932265549286032752709566860607814, -14960),
  (5316932265549267143285652192667812177, -14963),
  (5316932265549267143285652192667844945, -14961),
  (5316932265549267143285669784853922129, -14961),
  (5316932265549267143357709786705772881, -14961),
  (5316932265549286032751583671248699729, -7838),
  (5316932265549286032751583671248732497, -14961),
  (5316932265549286032751601263434809681, -14961),
  (5316932265549286032823641265286660433, -14961),
  (5316932265549286032751601263434809682, -14960),
  (5316932265549267143285652188372828501, 16384),
  (5316932265549267143285652188439970133, 16384),
  (5316932265549267143285652463250768213, 16384),
  (5316932265549267143285669780558905685, 16384),
  (5316932265549267143285669780626047317, 16384),
  (5316932265549267143285670055436845397, 16384),
  (5316932265549267143287903988186579285, 16384),
  (5316932265549267143357709782410789205, 16384),
  (5316932265549267143357709782477930837, 16384),
  (5316932265549267143357710057288728917, 16384),
  (5316932265549267147897338206800249173, 16384),
  (5316932265549267147897338206867390805, 16384),
  (5316932265549267147897338481678188885, 16384),
  (5316932265549267147897355798986326357, 16384),
  (5316932265549267147897355799053467989, 16384),
  (5316932265549267147897356073864266069, 16384),
  (5316932265549267147899590006613999957, 16384),
  (5316932265549267147969395800838209877, 16384),
  (5316932265549267147969395800905351509, 16384),
  (5316932265549267147969396075716149589, 16384),
  (5316932265549267733581462547078545749, 16384),
  (5316932265549267733581462547145687381, 16384),
  (5316932265549267733581462821956485461, 16384),
  (5316932265549286032751583666953716053, 16384),
  (5316932265549286032751583667020857685, 16384),
  (5316932265549286032751583941831655765, 16384),
  (5316932265549286032751601259139793237, 16384),
  (5316932265549286032751601259206934869, 16384),
  (5316932265549286032751601534017732949, 16384),
  (5316932265549286032753835466767466837, 16384),
  (5316932265549286032823641260991676757, 16384),
  (5316932265549286032823641261058818389, 16384),
  (5316932265549286032823641535869616469, 16384),
  (5316932265549267143285652188440002902, -2031),
  (5316932265549267143285670055436845398, -10686),
  (5316932265549267143357709782477930838, -13536),
  (5316932265549267143357710057288728918, -13536),
  (5316932265549267147897338206867390806, -13536),
  (5316932265549267147897338481678188886, -13536),
  (5316932265549267147897355798986326358, -13536),
  (5316932265549267147897355799053467990, -29920),
  (5316932265549267147897356073864266070, -29920),
  (5316932265549267147899590006613999958, -21201),
  (5316932265549267147969395800905351510, -29920),
  (5316932265549267147969396075716149590, -29920),
  (5316932265549267733581462547145687382, -29920),
  (5316932265549267733581462821956485462, -17143),
  (5316932265549286032751583666953748822, -2031),
  (5316932265549286032751583667020857686, -13536),
  (5316932265549286032751583941831655766, -13536),
  (5316932265549286032751601259206934870, -29920),
  (5316932265549286032751601534017732950, -29920),
  (5316932265549286032753835466767466838, -29920),
  (5316932265549286032823641261058818390, -29920),
  (5316932265549286032823641535869616470, -29920),
  (5316932265549286032752709566860607846, -3563),
  (5316932265549267438433557367792845206, -3563),
  (5316911983217035039218469687655613461, 16384),
  (5316911983217035039218469687722755093, 16384),
  (5316911983217035039218469962533553173, 16384),
  (5316911983217035039218469962533553174, -16384),
  (5316911983217034744070564512597754961, 16384),
  (5316911983217034744070582104783832145, 16384),
  (5316911983217034744142622106635715665, 16384),
  (5316911983217034744070582104783832146, -16384),
  (5316911983217034744070564508302771285, -16384),
  (5316911983217034744070564508369912917, -16384),
  (5316911983217034744070564783180710997, -16384),
  (5316911983217034744070582100488848469, -16384),
  (5316911983217034744070582100555990101, -16384),
  (5316911983217034744142622102340731989, -16384),
  (5316911983217034744142622102407873621, -16384),
  (5316911983217034744142622377218671701, -16384),
  (5316911983217034744070564783180710998, -9974),
  (5316911983217034744070582100488848470, -9974),
  (5316911983217034744070582100555990102, -9974),
  (5316911983217034744142622377218671702, -9974),
  (5316911983139663786764259324676211969, 16384),
  (5316911983139663786764259324676244737, 32768),
  (5316911983140872712583873953850950913, 16384),
  (5316911983140872712583873953850983681, 32768),
  (5316911988091423943905780424272741633, 16384),
  (5316911988091423943905780424272774401, 32768),
  (5316911983140872712583873953850983682, -16384),
  (5316911988091423943905780424272774402, -16384),
  (5316911983139663786764259320381261061, 16384),
  (5316911983140872712583873949556000005, 16384),
  (5316911988091423943905780419977790725, 16384),
  (5316911983139663786763133424769385745, 16384),
  (5316911983140872712582748053944124689, 16384),
  (5316911988091423943904654524365915409, 16384),
  (5316911988091423943904654524365915410, -16384),
  (5316911983139663786763133420474402069, -16384),
  (5316911983139663786763133420541543701, -16384),
  (5316911983139663786763133695352341781, -16384),
  (5316911983140872712582748049649141013, -16384),
  (5316911983140872712582748049716282645, -16384),
  (5316911983140872712582748324527080725, -16384),
  (5316911988091423943904654520070931733, -16384),
  (5316911988091423943904654520138073365, -16384),
  (5316911988091423943904654794948871445, -16384),
  (5316911983139663491616354145323369793, -16384),
  (5316911983139663491616354145323402561, -16384),
  (5316911983139663496228040163750790465, -16384),
  (5316911983139663496228040163750823233, -16384),
  (5316911983139682381082285623904257345, -16384),
  (5316911983139682381082285623904290113, -16384),
  (5316911983140872417435968774498108737, -16384),
  (5316911983140872417435968774498141505, -9845),
  (5316911983140872422047654792925529409, -16384),
  (5316911983140872422047654792925562177, -9845),
  (5316911988091423648757875244919899457, -16384),
  (5316911988091423648757875244919932225, -16384),
  (5316911988091423653369561263347320129, -16384),
  (5316911988091423653369561263347352897, -16384),
  (5316911988091442538223806723500787009, -16384),
  (5316911988091442538223806723500819777, -16384),
  (5316911983139663491616354145323402562, -11225),
  (5316911983139663496228040163750823234, -26897),
  (5316911988091423648757875244919932226, -15672),
  (5316911988091423653369561263347352898, -16384),
  (5316911983139663491616354141028418885, -16384),
  (5316911983139663496228040159455839557, -16384),
  (5316911983139682381082285619609306437, -16384),
  (5316911983140872417435968770203157829, -16384),
  (5316911983140872422047654788630578501, -16384),
  (5316911988091423648757875240624948549, -16384),
  (5316911988091423653369561259052369221, -16384),
  (5316911988091442538223806719205836101, -16384),
  (5316911983139682381082285619609306438, -15672),
  (5316911988091442538223806719205836102, -15672),
  (5316911983139663491615228245416510801, 16384),
  (5316911983139663491615245837602587985, 16384),
  (5316911983139663491687285839454471505, 16384),
  (5316911983139663496226914263843931473, 16384),
  (5316911983139663496226931856030008657, 16384),
  (5316911983139663496298971857881892177, 16384),
  (5316911983139664081911038604122228049, 16384),
  (5316911983139682381081159723997398353, 16384),
  (5316911983139682381081177316183475537, 16384),
  (5316911983139682381153217318035359057, 16384),
  (5316911983140872417434842874591249745, 16384),
  (5316911983140872417434860466777326929, 16384),
  (5316911983140872417506900468629210449, 16384),
  (5316911983140872422046528893018670417, 16384),
  (5316911983140872422046546485204747601, 16384),
  (5316911983140872422118586487056631121, 16384),
  (5316911983140873007730653233296966993, 16384),
  (5316911983140891306900774353172137297, 16384),
  (5316911983140891306900791945358214481, 16384),
  (5316911983140891306972831947210098001, 16384),
  (5316911983294405996525900779778966865, 16384),
  (5316911983294405996525918371965044049, 16384),
  (5316911983294405996597958373816927569, 16384),
  (5316911988091423648756749345013040465, 16384),
  (5316911988091423648756766937199117649, 16384),
  (5316911988091423648828806939051001169, 16384),
  (5316911988091423653368435363440461137, 16384),
  (5316911988091423653368452955626538321, 16384),
  (5316911988091423653440492957478421841, 16384),
  (5316911988091424239052559703718757713, 16384),
  (5316911988091442538222680823593928017, 16384),
  (5316911988091442538222698415780005201, 16384),
  (5316911988091442538294738417631888721, 16384),
  (5316911983139663491615228245416510802, -63336),
  (5316911983139663491615228245416543570, -11959),
  (5316911983139663491615228245416576338, -16384),
  (5316911983139663491615245837602587986, -62688),
  (5316911983139663491615245837602620754, -15672),
  (5316911983139663491687285839454471506, -62688),
  (5316911983139663491687285839454504274, -14981),
  (5316911983139663496226931856030041426, -13083),
  (5316911983139663496298971857881892178, -49152),
  (5316911983139664081911038604122228050, -23142),
  (5316911983139664081911038604122260818, -648),
  (5316911983139682381081177316183475538, -49152),
  (5316911983139682381153217318035359058, -49152),
  (5316911983140872417434842874591249746, -62688),
  (5316911983140872417434842874591282514, -11874),
  (5316911983140872417434860466777326930, -49152),
  (5316911983140872417506900468629210450, -49152),
  (5316911983140872422046546485204747602, -32768),
  (5316911983140872422118586487056631122, -32768),
  (5316911983140873007730653233296966994, -32768),
  (5316911983140891306900774353172137298, -2850),
  (5316911983140891306900791945358214482, -32768),
  (5316911983140891306972831947210098002, -32768),
  (5316911983294405996525900779778966866, -40627),
  (5316911983294405996525918371965044050, -32768),
  (5316911983294405996597958373816927570, -32768),
  (5316911988091423648756749345013040466, -62688),
  (5316911988091423648756749345013073234, -15672),
  (5316911988091423648756766937199117650, -49152),
  (5316911988091423648828806939051001170, -49152),
  (5316911988091423653368435363440461138, -49152),
  (5316911988091423653368435363440493906, -13083),
  (5316911988091423653368452955626538322, -32768),
  (5316911988091423653440492957478421842, -32768),
  (5316911988091424239052559703718757714, -32768),
  (5316911988091442538222680823593928018, -5700),
  (5316911988091442538222698415780005202, -32768),
  (5316911988091442538294738417631888722, -32768),
  (5316911983139663491615228241121527125, -16384),
  (5316911983139663491615228241188668757, -2850),
  (5316911983139663491615245833307604309, -4276),
  (5316911983139663491615245833374745941, -2850),
  (5316911983139663491617480040935277909, -16384),
  (5316911983139663491687285835159487829, -2851),
  (5316911983139663491687285835226629461, -1425),
  (5316911983139663496226914259548947797, -16384),
  (5316911983139663496226914259616089429, -16384),
  (5316911983139663496226931851735024981, -16384),
  (5316911983139663496226931851802166613, -16384),
  (5316911983139663496226932126612964693, -1425),
  (5316911983139663496229166059362698581, -2138),
  (5316911983139663496298971853586908501, -16384),
  (5316911983139663496298971853654050133, -1425),
  (5316911983139664081911038599827244373, -16384),
  (5316911983139664081911038599894386005, -16384),
  (5316911983139664081911038874705184085, -16384),
  (5316911983139682381081159719702414677, -2850),
  (5316911983139682381081159719769556309, -2850),
  (5316911983139682381081177311888491861, -16384),
  (5316911983139682381081177311955633493, -1425),
  (5316911983139682381083411519516165461, -7836),
  (5316911983139682381153217313740375381, -16384),
  (5316911983139682381153217313807517013, -1425),
  (5316911983139682381153217588618315093, -1425),
  (5316911983140872417434860462482343253, -1425),
  (5316911983140872417434860462549484885, -1425),
  (5316911983140872417437094670110016853, -16384),
  (5316911983140872422046528888723686741, -1425),
  (5316911983140872422046528888790828373, -1425),
  (5316911983140872422118586482761647445, -1425),
  (5316911983140872422118586482828789077, -1425),
  (5316911983140873007730653229001983317, -16384),
  (5316911983140873007730653229069124949, -16384),
  (5316911983140891306900774348877153621, -16384),
  (5316911983140891306900774348944295253, -16384),
  (5316911983140891306900791941063230805, -1425),
  (5316911983140891306900791941130372437, -1425),
  (5316911983294405996525900775483983189, -16384),
  (5316911983294405996525900775551124821, -16384),
  (5316911983294405996525901050361922901, -16384),
  (5316911983294405996525918367670060373, -14227),
  (5316911983294405996525918367737202005, -14227),
  (5316911983294405996597958369521943893, -2138),
  (5316911983294405996597958369589085525, -2138),
  (5316911988091423648756749340718056789, -16384),
  (5316911988091423648756749340785198421, -2850),
  (5316911988091423648756766932904133973, -4276),
  (5316911988091423648756766932971275605, -2850),
  (5316911988091423648759001140531807573, -16384),
  (5316911988091423648828806934756017493, -2851),
  (5316911988091423648828806934823159125, -1425),
  (5316911988091423653368453226209494357, -1425),
  (5316911988091423653370687158959228245, -2138),
  (5316911988091423653440492953183438165, -16384),
  (5316911988091423653440492953250579797, -1425),
  (5316911988091424239052559699423774037, -16384),
  (5316911988091424239052559699490915669, -8897),
  (5316911988091424239052559974301713749, -16384),
  (5316911988091442538222680819298944341, -16384),
  (5316911988091442538222680819366085973, -16384),
  (5316911988091442538222698411485021525, -16384),
  (5316911988091442538222698411552163157, -1425),
  (5316911988091442538224932619112695125, -7836),
  (5316911988091442538294738413336905045, -16384),
  (5316911988091442538294738413404046677, -1425),
  (5316911988091442538294738688214844757, -1425),
  (5316911983139663491615228241121559894, -16537),
  (5316911983139663491615228241188701526, -20941),
  (5316911983139663491615228515999466838, -1425),
  (5316911983139663491615228515999499606, -13686),
  (5316911983139663491615245833307637078, -29919),
  (5316911983139663491615245833374745942, -31345),
  (5316911983139663491615246108185544022, -2851),
  (5316911983139663491617480040935245142, -25645),
  (5316911983139663491617480040935277910, -33634),
  (5316911983139663491687285835159487830, -29919),
  (5316911983139663491687285835159520598, -1425),
  (5316911983139663491687285835226596694, -1425),
  (5316911983139663491687286110037427542, -1425),
  (5316911983139663496226914259548947798, -1425),
  (5316911983139663496226914259548980566, -1425),
  (5316911983139663496226914259616056662, -1425),
  (5316911983139663496226914259616089430, -1425),
  (5316911983139663496226914534426887510, -1425),
  (5316911983139663496226931851735024982, -2850),
  (5316911983139663496226931851802166614, -2850),
  (5316911983139663496229166059362698582, -17810),
  (5316911983139663496298971853586908502, -2850),
  (5316911983139663496298971853654050134, -1425),
  (5316911983139663496298972128464848214, -1425),
  (5316911983139664081911038599827244374, -63250),
  (5316911983139664081911038599894353238, -25645),
  (5316911983139664081911038599894386006, -43693),
  (5316911983139682381081159719702414678, -31345),
  (5316911983139682381081159719769556310, -31345),
  (5316911983139682381081159994580354390, -1425),
  (5316911983139682381081177311888491862, -2851),
  (5316911983139682381081177311955633494, -4276),
  (5316911983139682381081177586766431574, -1425),
  (5316911983139682381083411519516165462, -19710),
  (5316911983139682381153217313740375382, -2850),
  (5316911983139682381153217313807517014, -1425),
  (5316911983140872417434842870296266070, -1425),
  (5316911983140872417434842870296298838, -17917),
  (5316911983140872417434842870363407702, -1425),
  (5316911983140872417437094670109984086, -1425),
  (5316911983140872417437094670110016854, -13427),
  (5316911983140872417506900464334226774, -1425),
  (5316911983140872417506900464401368406, -1425),
  (5316911983140872422046528888723686742, -31345),
  (5316911983140872422046528888790828374, -31345),
  (5316911983140872422046546480909763926, -1425),
  (5316911983140872422046546480976905558, -1425),
  (5316911983140873007730653229069092182, -1425),
  (5316911983140873007730653229069124950, -16384),
  (5316911983140891306972831942915114326, -1425),
  (5316911983140891306972831942982255958, -1425),
  (5316911983294405996525900775483950422, -2851),
  (5316911983294405996525900775483983190, -25951),
  (5316911983294405996525900775551092054, -2851),
  (5316911983294405996525900775551124822, -5269),
  (5316911983294405996525901050361890134, -1425),
  (5316911983294405996525901050361922902, -17658),
  (5316911983294405996525918367670060374, -13319),
  (5316911983294405996525918367737202006, -13319),
  (5316911983294405996597958369521943894, -17810),
  (5316911983294405996597958369589085526, -16384),
  (5316911988091423648756749340718024022, -2851),
  (5316911988091423648756749340718089558, -11830),
  (5316911988091423648756749615595996502, -1425),
  (5316911988091423648756766932904101206, -29919),
  (5316911988091423648756766932971275606, -31345),
  (5316911988091423648756767207782073686, -2851),
  (5316911988091423648759001140531774806, -25645),
  (5316911988091423648759001140531807574, -24871),
  (5316911988091423648828806934756017494, -31344),
  (5316911988091423648828806934823159126, -1425),
  (5316911988091423648828807209633957206, -1425),
  (5316911988091423653368435359145477462, -2850),
  (5316911988091423653368435359212619094, -2850),
  (5316911988091423653368435634023417174, -1425),
  (5316911988091423653368452951331554646, -2850),
  (5316911988091423653368452951398696278, -2850),
  (5316911988091423653370687158959228246, -16384),
  (5316911988091423653440492953183438166, -2850),
  (5316911988091423653440492953250579798, -1425),
  (5316911988091423653440493228061377878, -1425),
  (5316911988091424239052559699423741270, -2851),
  (5316911988091424239052559699423774038, -49152),
  (5316911988091424239052559699490882902, -28496),
  (5316911988091424239052559699490915670, -16384),
  (5316911988091424239052559974301680982, -1425),
  (5316911988091424239052559974301713750, -16384),
  (5316911988091442538222681094176884054, -1425),
  (5316911988091442538222698411552163158, -1425),
  (5316911988091442538222698686362961238, -1425),
  (5316911988091442538224932619112695126, -16384),
  (5316911988091442538294738413336905046, -2850),
  (5316911988091442538294738413404046678, -1425),
  (5316911983139682381082285619609306470, -9974),
  (5316911983140872417435968770203157862, -15672),
  (5316911983140872422047654788630578534, -15672),
  (5316911988091442538223806719205836134, -9974),
  (5316911983140872712583873949556000166, -16384),
  (5316911983217034744070582104783832658, -16384),
  (5316911983217034744070564783180711510, -15672),
  (5316911983217034744070582100488848982, -15672),
  (5316911983217034744070582100555990614, -15672),
  (5316911983217034744142622377218672214, -15672),
  (5316911983217035039218469962533553814, -16384),
  (10633823966356698530833697928777012244, 32768),
  (10633823966356698530833697928844153876, 32768),
  (10633823966356698530833698203654951956, 32768),
  (10633823966356698530833697928777045013, -17314),
  (10633823966356698530833697928844153877, -53795),
  (10633823966356698530833698203654951957, -62688),
  (10633823966356698235685792749424170068, -31347),
  (10633823966356698235685792749491311700, -2138),
  (10633823966356698235685793024302109780, -13881),
  (10633823966356698235685810341610247252, -31344),
  (10633823966356698235757850343462130772, -31345),
  (10633823966356698235757850343529272404, -2138),
  (10633823966356698235757850618340070484, -13881),
  (10633823966356698235685792749424137301, -22797),
  (10633823966356698235685792749424170069, -31993),
  (10633823966356698235685792749491311701, -17810),
  (10633823966356698235685793024302109781, -13666),
  (10633823966356698235685810341610214485, -1425),
  (10633823966356698235685810341610247253, -15587),
  (10633823966356698235757850343462130773, -57638),
  (10633823966356698235757850343529272405, -18848),
  (10633823966356698235757850618340070485, -13666),
  (10633823966279327278379487561502659844, 32768),
  (10633823966280536204199102190677398788, 32768),
  (10633823971231087435521008661099189508, 32768),
  (10633823966279327278379487561502659845, -39548),
  (10633823966279327278379487561502692613, -5397),
  (10633823966280536204199102190677398789, -62688),
  (10633823971231087435521008661099189509, -51377),
  (10633823966279327278378361661595800852, -31346),
  (10633823966279327278378361661662942484, -31344),
  (10633823966279327278378361936473740564, -31347),
  (10633823966280536204197976290770539796, -31347),
  (10633823966280536204197976290837681428, -31344),
  (10633823966280536204197976565648479508, -8897),
  (10633823971231087435519882761192330516, -31344),
  (10633823971231087435519883036070270228, -31344),
  (10633823966279327278378361661595800853, -42917),
  (10633823966279327278378361936473707797, -7125),
  (10633823966279327278378361936473740565, -50385),
  (10633823966280536204197976290770507029, -29919),
  (10633823966280536204197976290770539797, -42962),
  (10633823966280536204197976290837648661, -29919),
  (10633823966280536204197976290837681429, -31347),
  (10633823966280536204197976565648446741, -62690),
  (10633823966280536204197976565648479509, -31349),
  (10633823971231087435519883036070237461, -7125),
  (10633823971231087435519883036070270229, -31344),
  (10633823966279326983231582382149817668, -31344),
  (10633823966279326987843268400577238340, -31345),
  (10633823966279345872697513860730705220, -31344),
  (10633823966280535909051197011324556612, -16645),
  (10633823966280535913662883029751977284, -16645),
  (10633823971231087140373103481746347332, -2138),
  (10633823971231087144984789500173768004, -2138),
  (10633823966279326983231582382149784901, -8550),
  (10633823966279326983231582382149850437, -15758),
  (10633823966279326987843268400577205573, -8550),
  (10633823966279326987843268400577238341, -14636),
  (10633823966279345872697513860730672453, -1425),
  (10633823966279345872697513860730705221, -15758),
  (10633823966280535909051197011324556613, -10903),
  (10633823966280535913662883029751977285, -10903),
  (10633823971231087140373103481746347333, -17898),
  (10633823971231087144984789500173768005, -17810),
  (10633823966279326983230456482242925908, -31345),
  (10633823966279326983230456482310067540, -31345),
  (10633823966279326983230456757120865620, -31345),
  (10633823966279326983230474074429003092, -31345),
  (10633823966279326983230474349306942804, -29919),
  (10633823966279326983232708282056676692, -31346),
  (10633823966279326983302514076280886612, -31345),
  (10633823966279326983302514076348028244, -31345),
  (10633823966279326983302514351158826324, -31345),
  (10633823966279326987842142500670346580, -31345),
  (10633823966279326987842142500737488212, -31345),
  (10633823966279326987842142775548286292, -31345),
  (10633823966279326987842160092856423764, -31345),
  (10633823966279326987842160092923565396, -31345),
  (10633823966279326987842160367734363476, -31345),
  (10633823966279326987844394300484097364, -31344),
  (10633823966279326987914200094708307284, -31345),
  (10633823966279326987914200094775448916, -31345),
  (10633823966279326987914200369586246996, -31345),
  (10633823966279327573526266840948643156, -31347),
  (10633823966279327573526266841015784788, -31344),
  (10633823966279327573526267115826582868, -31344),
  (10633823966279345872696387960823813460, -31345),
  (10633823966279345872696387960890955092, -31345),
  (10633823966279345872696388235701753172, -31345),
  (10633823966279345872696405553009890644, -31345),
  (10633823966279345872696405553077032276, -31345),
  (10633823966279345872696405827887830356, -31345),
  (10633823966279345872698639760637564244, -31344),
  (10633823966279345872768445554861774164, -31345),
  (10633823966279345872768445554928915796, -31345),
  (10633823966279345872768445829739713876, -31345),
  (10633823966280535909050071111417664852, -31345),
  (10633823966280535909050088703603742036, -31345),
  (10633823966280535909052322911231415636, -31344),
  (10633823966280535909122128705455625556, -31345),
  (10633823966280535913661774722031162708, -31345),
  (10633823966280535913733814723883046228, -31345),
  (10633823966280536499345881470123382100, -31344),
  (10633823966280554798516002589998552404, -1425),
  (10633823966280554798516020182184629588, -31345),
  (10633823966280554798588060184036513108, -31345),
  (10633823966434069488141129016605381972, -31347),
  (10633823966434069488141129016672523604, -31344),
  (10633823966434069488141129291483321684, -31344),
  (10633823966434069488141146608791459156, -31344),
  (10633823966434069488213186610643342676, -31344),
  (10633823971231087140371977581839455572, -31345),
  (10633823971231087140371995174025532756, -31345),
  (10633823971231087140374229381653206356, -31344),
  (10633823971231087140444035175877416276, -31345),
  (10633823971231087144983663600266876244, -31345),
  (10633823971231087144983681192452953428, -31345),
  (10633823971231087145055721194304836948, -31345),
  (10633823971231087730667787940545172820, -31344),
  (10633823971231106029837909060420343124, -2851),
  (10633823971231106029837926652606420308, -31345),
  (10633823971231106029909966654458303828, -31345)]

set_option maxHeartbeats 4200000 in
theorem bit4 : part4.all validTerm = true ∧ Paid false part4 carry4 := by
  have h : part4.all validTerm = true := by decide +kernel
  have r : ((mg (srt (part4.flatMap (cv false))) (srt carry4)).all fun t => nn t.2) = true := by decide +kernel
  exact ⟨h,paid_direct false _ _ r⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6000 in
def carry5 : P := [
  (5316911983217035039218469687655613461, 16384),
  (5316911983217035039218469687722755093, 16384),
  (5316911983217035039218469962533553173, 16384),
  (5316911983217035039218469962533553174, -3563),
  (5316911983217034744070564512597754961, 16384),
  (5316911983217034744070582104783832145, 16384),
  (5316911983217034744142622106635715665, 16384),
  (5316911983217034744070582104783832146, -3563),
  (5316911983217034744070564508302771285, -14963),
  (5316911983217034744070564508369912917, -14963),
  (5316911983217034744070564783180710997, -9262),
  (5316911983217034744070582100488848469, -9262),
  (5316911983217034744070582100555990101, -9262),
  (5316911983217034744142622102340731989, -14963),
  (5316911983217034744142622102407873621, -14963),
  (5316911983217034744142622377218671701, -9262),
  (5316911983139663786764259324676211969, 16384),
  (5316911983139663786764259324676244737, 32768),
  (5316911983140872712583873953850950913, 16384),
  (5316911983140872712583873953850983681, 32768),
  (5316911988091423943905780424272741633, 16384),
  (5316911988091423943905780424272774401, 32768),
  (5316911983140872712583873953850983682, -14960),
  (5316911988091423943905780424272774402, -14960),
  (5316911983139663786764259320381261061, 16384),
  (5316911983140872712583873949556000005, 16384),
  (5316911988091423943905780419977790725, 16384),
  (5316911983139663786763133424769385745, 16384),
  (5316911983140872712582748053944124689, 16384),
  (5316911988091423943904654524365915409, 16384),
  (5316911988091423943904654524365915410, -14960),
  (5316911983139663786763133420474402069, -14962),
  (5316911983139663786763133420541543701, -14963),
  (5316911983139663786763133695352341781, -14963),
  (5316911983140872712582748049649141013, -14960),
  (5316911983140872712582748049716282645, -14962),
  (5316911983140872712582748324527080725, -11076),
  (5316911988091423943904654520070931733, -14963),
  (5316911988091423943904654520138073365, -9952),
  (5316911988091423943904654794948871445, -14965),
  (5316911983139663491616354145323369793, -14961),
  (5316911983139663491616354145323402561, -14960),
  (5316911983139663496228040163750790465, -14961),
  (5316911983139663496228040163750823233, -14960),
  (5316911983139682381082285623904257345, -14961),
  (5316911983139682381082285623904290113, -2051),
  (5316911983140872417435968774498108737, -14961),
  (5316911983140872422047654792925529409, -14961),
  (5316911988091423648757875244919899457, -14961),
  (5316911988091423648757875244919932225, -14960),
  (5316911988091423653369561263347320129, -14961),
  (5316911988091423653369561263347352897, -14960),
  (5316911988091442538223806723500787009, -14961),
  (5316911988091442538223806723500819777, -2051),
  (5316911988091423653369561263347352898, -14960),
  (5316911983139663491616354141028418885, -14960),
  (5316911983139663496228040159455839557, -14960),
  (5316911983139682381082285619609306437, -9262),
  (5316911983140872417435968770203157829, -5938),
  (5316911983140872422047654788630578501, -5938),
  (5316911988091423648757875240624948549, -14960),
  (5316911988091423653369561259052369221, -14960),
  (5316911988091442538223806719205836101, -9262),
  (5316911983139663491615228245416510801, 16384),
  (5316911983139663491615245837602587985, 16384),
  (5316911983139663491687285839454471505, 16384),
  (5316911983139663496226914263843931473, 16384),
  (5316911983139663496226931856030008657, 16384),
  (5316911983139663496298971857881892177, 16384),
  (5316911983139664081911038604122228049, 16384),
  (5316911983139682381081159723997398353, 16384),
  (5316911983139682381081177316183475537, 16384),
  (5316911983139682381153217318035359057, 16384),
  (5316911983140872417434842874591249745, 16384),
  (5316911983140872417434860466777326929, 16384),
  (5316911983140872417506900468629210449, 16384),
  (5316911983140872422046528893018670417, 16384),
  (5316911983140872422046546485204747601, 16384),
  (5316911983140872422118586487056631121, 16384),
  (5316911983140873007730653233296966993, 16384),
  (5316911983140891306900774353172137297, 16384),
  (5316911983140891306900791945358214481, 16384),
  (5316911983140891306972831947210098001, 16384),
  (5316911983294405996525900779778966865, 16384),
  (5316911983294405996525918371965044049, 16384),
  (5316911983294405996597958373816927569, 16384),
  (5316911988091423648756749345013040465, 16384),
  (5316911988091423648756766937199117649, 16384),
  (5316911988091423648828806939051001169, 16384),
  (5316911988091423653368435363440461137, 16384),
  (5316911988091423653368452955626538321, 16384),
  (5316911988091423653440492957478421841, 16384),
  (5316911988091424239052559703718757713, 16384),
  (5316911988091442538222680823593928017, 16384),
  (5316911988091442538222698415780005201, 16384),
  (5316911988091442538294738417631888721, 16384),
  (5316911983139663491615228245416576338, -1880),
  (5316911983139663496298971857881892178, -13536),
  (5316911983139682381081177316183475538, -7836),
  (5316911983139682381153217318035359058, -13536),
  (5316911983140872417434860466777326930, -13536),
  (5316911983140872417506900468629210450, -13536),
  (5316911983140872422046546485204747602, -29920),
  (5316911983140872422118586487056631122, -29920),
  (5316911983140873007730653233296966994, -14725),
  (5316911983140891306900791945358214482, -29920),
  (5316911983140891306972831947210098002, -29920),
  (5316911983294405996525918371965044050, -29920),
  (5316911983294405996597958373816927570, -17832),
  (5316911988091423648756766937199117650, -31800),
  (5316911988091423648828806939051001170, -13536),
  (5316911988091423653368435363440461138, -13536),
  (5316911988091423653368452955626538322, -29920),
  (5316911988091423653440492957478421842, -29920),
  (5316911988091424239052559703718757714, -29920),
  (5316911988091442538222698415780005202, -29920),
  (5316911988091442538294738417631888722, -29920),
  (5316911983139663491615228241121527125, -14960),
  (5316911983139663491617480040935277909, -14963),
  (5316911983139663496226914259548947797, -14961),
  (5316911983139663496226914259616089429, -14961),
  (5316911983139663496226931851735024981, -14961),
  (5316911983139663496226931851802166613, -14961),
  (5316911983139663496298971853586908501, -14961),
  (5316911983139664081911038599827244373, -14962),
  (5316911983139664081911038599894386005, -14963),
  (5316911983139664081911038874705184085, -14960),
  (5316911983139682381081177311888491861, -14960),
  (5316911983139682381153217313740375381, -14961),
  (5316911983140872417437094670110016853, -14960),
  (5316911983140873007730653229001983317, -14960),
  (5316911983140873007730653229069124949, -14960),
  (5316911983140891306900774348877153621, -14961),
  (5316911983140891306900774348944295253, -14961),
  (5316911983294405996525900775483983189, -14963),
  (5316911983294405996525900775551124821, -14960),
  (5316911983294405996525901050361922901, -14960),
  (5316911988091423648756749340718056789, -14960),
  (5316911988091423648759001140531807573, -14961),
  (5316911988091423653440492953183438165, -14961),
  (5316911988091424239052559699423774037, -14963),
  (5316911988091424239052559974301713749, -14960),
  (5316911988091442538222680819298944341, -14960),
  (5316911988091442538222680819366085973, -14960),
  (5316911988091442538222698411485021525, -14960),
  (5316911988091442538294738413336905045, -14961),
  (5316911983140873007730653229069124950, -14960),
  (5316911983294405996597958369589085526, -1426),
  (5316911988091423653370687158959228246, -1426),
  (5316911988091424239052559699423774038, -12114),
  (5316911988091424239052559699490915670, -14965),
  (5316911988091424239052559974301713750, -14960),
  (5316911988091442538224932619112695126, -3326),
  (5316911983140872712583873949556000166, -14960),
  (5316911983217034744070582104783832658, -14960),
  (5316911983217035039218469962533553814, -14960),
  (20282486975199274791293692350468, 16384),
  (20282486975199274791293692383236, 32768),
  (20282486975199274791293693431812, 16384),
  (20282486975199274791293693464580, 32768),
  (83097032223532441331279234959904772, 16384),
  (83097032223532441331279234959937540, 32768),
  (20282486975199274791293692383237, -11592),
  (20282486975199274791293693464581, -14960),
  (83097032223532441331279234959937541, -14960),
  (20282486975199273665393785491476, -14961),
  (20282486975199273665393785524244, -14960),
  (20282486975199273665393786572820, -14961),
  (20282486975199273665668663431188, -13535),
  (20282486975199273665668663463956, -14960),
  (20282486975199273665668664512532, -14961),
  (83097032223532441330153335053045780, -14961),
  (83097032223532441330153335053078548, -14960),
  (83097032223532441330153609930985492, -13535),
  (83097032223532441330153609931018260, -14960),
  (83097032223532441330153609931018261, -14960),
  (20282486974904126886114339541060, 16384),
  (20282486974904126886114340622404, 16384),
  (83097032223532146183374055607095364, 16384),
  (83097032223532146183374055607095365, -14960),
  (20282486974904125760218727665744, 16384),
  (20282486974904125777810913742928, 16384),
  (20282486974904197817812765626448, 16384),
  (20282486974904197817812765626449, -14960),
  (20282486974904125760214432649300, 16384),
  (20282486974904125760214433730644, 16384),
  (20282486974904125760214499790932, 16384),
  (20282486974904125760214500872276, 16384),
  (20282486974904125760223022649428, 16384),
  (20282486974904125760489310589012, 16384),
  (20282486974904125760489311670356, 16384),
  (20282486974904125777806618726484, 16384),
  (20282486974904125777806619807828, 16384),
  (20282486974904125777806685868116, 16384),
  (20282486974904125777806686949460, 16384),
  (20282486974904125777815208726612, 16384),
  (20282486974904125778081496666196, 16384),
  (20282486974904125778081497747540, 16384),
  (20282486974904128012014246400084, 16384),
  (20282486974904128012014247481428, 16384),
  (20282486974904197817808470610004, 16384),
  (20282486974904197817808471691348, 16384),
  (20282486974904197817808537751636, 16384),
  (20282486974904197817808538832980, 16384),
  (20282486974904197817817060610132, 16384),
  (20282486974904197818083348549716, 16384),
  (20282486974904197818083349631060, 16384),
  (83097032223532146182248155700203604, 16384),
  (83097032223532146182248155767345236, 16384),
  (83097032223532146182248430578143316, 16384),
  (83097032223532146182265747886280788, 16384),
  (83097032223532146182265747953422420, 16384),
  (83097032223532146182266022764220500, 16384),
  (83097032223532146184499955513954388, 16384),
  (83097032223532146254305749738164308, 16384),
  (83097032223532146254305749805305940, 16384),
  (83097032223532146254306024616104020, 16384),
  (20282486974904125760214432649301, -1408),
  (20282486974904125760214432714837, -10081),
  (20282486974904125777806619807829, -13536),
  (20282486974904125777806685868117, -13536),
  (20282486974904125777806686949461, -29920),
  (20282486974904125777815208726613, -7645),
  (20282486974904125778081497747541, -29920),
  (20282486974904128012014247481429, -18697),
  (20282486974904197817808471691349, -13536),
  (20282486974904197817808537784405, -22),
  (20282486974904197817808538832981, -29920),
  (20282486974904197817817060610133, -22669),
  (20282486974904197818083348582485, -153),
  (20282486974904197818083349631061, -29920),
  (83097032223532146182248155767378005, -22),
  (83097032223532146182248430578143317, -13536),
  (83097032223532146182248430578176085, -153),
  (83097032223532146182265747886280789, -13536),
  (83097032223532146182265747953422421, -29920),
  (83097032223532146182266022764220501, -29920),
  (83097032223532146184499955513954389, -29920),
  (83097032223532146254305749738164309, -40001),
  (83097032223532146254305749805305941, -29920),
  (83097032223532146254306024616104021, -29920),
  (83097032223532146183374055607095397, -3563),
  (20282409603946819455026511171844, 16384),
  (20282409603946819455026512253188, 16384),
  (83097032146161188875942967778726148, 16384),
  (20282409603946818329126604312852, -14960),
  (20282409603946818329126605394196, -6370),
  (20282409603946818329126671454484, -9262),
  (20282409603946818329401482252564, -14960),
  (20282409603946818329401483333908, -6370),
  (83097032146161188874817067871867156, -14960),
  (83097032146161188874817067939008788, -9262),
  (83097032146161188874817342749806868, -14960),
  (20282409603651671549851453313344, 16384),
  (20282409603656283235869880734016, 16384),
  (20282409622541137481330034200896, 16384),
  (20282409603651671549847158329668, -14963),
  (20282409603651671549847159411012, -14963),
  (20282409603656283235865585750340, -14963),
  (20282409603656283235865586831684, -14963),
  (20282409622541137481325739217220, -14963),
  (20282409622541137481325740298564, -14963),
  (83097032146160893728037788425883972, -14962),
  (83097032146160898339723806853304644, -14963),
  (20282409603651670423951546454352, -14961),
  (20282409603651670441543732531536, -14961),
  (20282409603651742481545584415056, -5938),
  (20282409603656282109969973875024, -714),
  (20282409603656282127562159952208, -714),
  (20282409622541136355430127341904, -14961),
  (20282409622541136373022313419088, -14961),
  (20282409622541208413024165302608, -5938),
  (20282409603651670423947318579540, -14961),
  (20282409603651670423955841438036, -14961),
  (20282409603651670441539437515092, -14960),
  (20282409603651670441539504656724, -14961),
  (20282409603651672675747065188692, -14965),
  (20282409603651672675747066270036, -14960),
  (20282409603651742481541289398612, -14960),
  (20282409603651742481541356540244, -14961),
  (20282409603656282109974268858708, -14960),
  (20282409603656284361765492609364, -14960),
  (20282409604241966234305957155156, -14963),
  (20282409604241966234305958236500, -14960),
  (20282409604241966234306024296788, -520),
  (20282409622541136355425899467092, -14961),
  (20282409622541136355434422325588, -14961),
  (20282409622541138607225646076244, -14963),
  (20282409622541138607225647157588, -14960),
  (20282409622541208413019937427796, -14961),
  (83097032146160893726911888586133844, -14961),
  (83097032146160893726929480705069396, -14960),
  (83097032146160893726929480772211028, -14961),
  (83097032146160893729163688332742996, -14963),
  (83097032146160893798969482556952916, -13535),
  (83097032146160898340849706760163668, -14960),
  (83097032146161484022722247224709460, -14961),
  (83097032146161484022722247291851092, -520),
  (83097032146179783192843367167021396, -14961),
  (83097032146179783195095166913630548, -4601),
  (20282409603651670423947251503445, -14960),
  (20282409622541136355434422325589, -736),
  (20282409622541136373026608402773, -13644),
  (20282409622541138607225647157589, -14960),
  (20282409622541208413028460286293, -2119),
  (83097032146160898340849706760163669, -14960),
  (83097032146161484022722522102649173, -6220),
  (83097032146179783195095166913630549, -14962),
  (83097032146179783264900961137840469, -2),
  (20282409603946819455026512253349, -14960),
  (77371547603241446534255637, -23445),
  (77371547603241446601364501, -18176),
  (77371547603241721412162581, -15672),
  (77371547603241721413243925, -18264),
  (83076749813928789659729662679716885, -10363),
  (77371252455336267248522325, -2463),
  (77371252455353859367457877, -15758),
  (77371252527393861219341397, -20076),
  (77371252527393869809308757, -4620),
  (295149031079260951813, -87),
  (1209220968645708434609413, -87),
  (295147905179353044245, -13083),
  (295147905179420153109, -13558),
  (295147905454230951189, -1425),
  (1209220967519808527750421, -29923),
  (4612811922629432641, -31777),
  (18889467057382782899521, -4103),
  (1208930432426551804171585, -10923),
  (154742504911798438564468033, -16406),
  (4951760161754333022225962305, -9930),
  (1125899907061061, -31346),
  (4612811918334448965, -20941),
  (18889467057378487915845, -15587),
  (4951760161754333017930978629, -88),
  (4295185745, -31346),
  (17596481230161, -2850),
  (72057598333113681, -17789),
  (4611686022722573649, -1425),
  (18889465931482876040529, -14508),
  (154742504910690130843653457, -20465)]

set_option maxHeartbeats 4200000 in
theorem bit5 : part5.all validTerm = true ∧ Paid false part5 carry5 := by
  have h : part5.all validTerm = true := by decide +kernel
  have r : ((mg (srt (part5.flatMap (cv false))) (srt carry5)).all fun t => nn t.2) = true := by decide +kernel
  exact ⟨h,paid_direct false _ _ r⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 12000 in
def MS : List Mv := [
⟨85, 324519791603188378646300565176332, 324519791603188378646300564914187, 324519791603188378646300564918285, 1425, 1425, 2850, 649039583206376757292601129828376, [1]⟩,
⟨85, 324519791603188378646300565176334, 324519791603188378646300564914189, 324519791603188378646300564918287, 13558, 13558, 27114, 649039583206376757292601129828380, [1]⟩,
⟨85, 324519791603188378646301638918158, 324519791603188378646301638656013, 324519791603188378646301638660111, 31345, 31345, 62688, 649039583206376757292603277312028, [1]⟩,
⟨85, 324519791603188378646301638918160, 324519791603188378646301638656015, 324519791603188378646301638660113, 18176, 18176, 36352, 649039583206376757292603277312032, [1]⟩,
⟨85, 324519791603188378650698611687438, 324519791603188378650698611425293, 324519791603188378650698611429391, 1425, 1425, 2850, 649039583206376757301397222850588, [1]⟩,
⟨85, 324519791603188378650698611687440, 324519791603188378650698611425295, 324519791603188378650698611429393, 13558, 13558, 27114, 649039583206376757301397222850592, [1]⟩,
⟨85, 324519791603188396660699074396172, 324519791603188378646300564914187, 324519791603188378650698611425293, 29919, 29919, 59838, 649039583206376757292601129828376, [4]⟩,
⟨85, 324519791603188396660699074396174, 324519791603188378646300564914189, 324519791603188378650698611425295, 17789, 17789, 35576, 649039583206376757292601129828380, [4]⟩,
⟨85, 324519791603188396660699074400270, 324519791603188378646300564918285, 324519791603188378650698611429391, 29919, 29919, 59838, 649039583206376757292601129836572, [4]⟩,
⟨85, 324519791603188396660699074400272, 324519791603188378646300564918287, 324519791603188378650698611429393, 17789, 17789, 35576, 649039583206376757292601129836576, [4]⟩,
⟨85, 324519791603188396660699091173390, 324519791603188378646300581691405, 324519791603188378650698628202511, 31345, 31345, 62688, 649039583206376757292601163382812, [4]⟩,
⟨86, 324519791603188378650698611687440, 324519791603188378650698611425295, 324519791603188378650698611429393, 15672, 15672, 31344, 649039583206376757301397222850592, [1]⟩,
⟨86, 324519791603188396660699074400272, 324519791603188378646300564918287, 324519791603188378650698611429393, 15672, 15672, 31344, 649039583206376757292601129836576, [4]⟩,
⟨337, 324519791598466012163499639439372, 324519791598466012163430919962635, 324519791598466012163431993704461, 8550, 8550, 17098, 649039583196932024326861839925272, [3]⟩,
⟨337, 324519791598466012163499639439374, 324519791598466012163430919962637, 324519791598466012163431993704463, 15758, 15758, 31516, 649039583196932024326861839925276, [3]⟩,
⟨337, 324519791598466012444974616150030, 324519791598466012444905896673293, 324519791598466012444906970415119, 8550, 8550, 17098, 649039583196932024889811793346588, [3]⟩,
⟨337, 324519791598466012444974616150032, 324519791598466012444905896673295, 324519791598466012444906970415121, 4188, 4188, 8376, 649039583196932024889811793346592, [3]⟩,
⟨337, 324519791598467165085004246286350, 324519791598467165084935526809613, 324519791598467165084936600551439, 1425, 1425, 2850, 649039583196934330169871053619228, [3]⟩,
⟨337, 324519791598467165085004246286352, 324519791598467165084935526809615, 324519791598467165084936600551441, 15758, 15758, 31516, 649039583196934330169871053619232, [3]⟩,
⟨337, 324519791603188378646300565176332, 324519791598466012163430919962635, 324519791598467165084935526809613, 22797, 22797, 45592, 649039583196932024326861839925272, [6]⟩,
⟨337, 324519791603188378646300565176334, 324519791598466012163430919962637, 324519791598467165084935526809615, 15587, 15587, 31172, 649039583196932024326861839925276, [6]⟩,
⟨337, 324519791603188378646301638918158, 324519791598466012163431993704461, 324519791598467165084936600551439, 1425, 1425, 2850, 649039583196932024326863987408924, [6]⟩,
⟨337, 324519791603188378646301638918160, 324519791598466012163431993704463, 324519791598467165084936600551441, 15587, 15587, 31172, 649039583196932024326863987408928, [6]⟩,
⟨337, 324519791603188378650698611687438, 324519791598466012167828966473741, 324519791598467165089333573320719, 31345, 31345, 62688, 649039583196932024335657932947484, [6]⟩,
⟨337, 324519791603188378650698611687440, 324519791598466012167828966473743, 324519791598467165089333573320721, 7987, 7987, 15974, 649039583196932024335657932947488, [6]⟩,
⟨338, 324519791598466012163499639439374, 324519791598466012163430919962637, 324519791598466012163431993704463, 5181, 5181, 10362, 649039583196932024326861839925276, [3]⟩,
⟨338, 324519791598467165085004246286352, 324519791598467165084935526809615, 324519791598467165084936600551441, 15672, 15672, 31344, 649039583196934330169871053619232, [3]⟩,
⟨338, 324519791603188378646300565176332, 324519791598466012163430919962635, 324519791598467165084935526809613, 8550, 8550, 17098, 649039583196932024326861839925272, [6]⟩,
⟨338, 324519791603188378646300565176334, 324519791598466012163430919962637, 324519791598467165084935526809615, 3024, 3024, 6046, 649039583196932024326861839925276, [6]⟩,
⟨338, 324519791603188378646301638918160, 324519791598466012163431993704463, 324519791598467165084936600551441, 15672, 15672, 31344, 649039583196932024326863987408928, [6]⟩,
⟨342, 324519791598466012163499639177229, 324519791598466012163430919700490, 324519791598466012163568358653968, 13168, 13168, 26336, 649039583196932024326999278354458, []⟩,
⟨342, 324519791598466012444974615887887, 324519791598466012444905896411150, 324519791598466012445043335364624, 18350, 18350, 36698, 649039583196932024889949231775774, []⟩,
⟨342, 324519791598466030177829429182477, 324519791598466012163430919700490, 324519791598466048192227938664464, 14292, 14292, 28582, 649039583196932060355658858364954, []⟩,
⟨342, 324519791598466030177829429186575, 324519791598466012163430919704590, 324519791598466048192227938668560, 15672, 15672, 31344, 649039583196932060355658858373150, []⟩,
⟨342, 324519791598466030177829445959695, 324519791598466012163430936477710, 324519791598466048192227955441680, 14292, 14292, 28582, 649039583196932060355658891919390, []⟩,
⟨342, 324519791598467165085004246024207, 324519791598467165084935526547470, 324519791598467165085072965500944, 15672, 15672, 31344, 649039583196934330170008492048414, []⟩,
⟨342, 324519791603188378646300565176334, 324519791598466012163430919704590, 324519791598467165084935526547470, 19127, 19127, 38252, 649039583196932024326861839400988, [1, 6]⟩,
⟨342, 324519791603188378646301638918160, 324519791598466012163431993446416, 324519791598467165084936600289296, 432, 432, 864, 649039583196932024326863986884640, [1, 6]⟩,
⟨342, 324519791603188378650698611687440, 324519791598466012167828966215696, 324519791598467165089333573058576, 12650, 12650, 25300, 649039583196932024335657932423200, [1, 6]⟩,
⟨1109, 324518553663149093266025666052109, 324518553663149093266025665789964, 324518553663149093266025665794062, 17789, 17789, 35576, 649037107326298186532051331579930, [1]⟩,
⟨1109, 324518553663149093266026739793935, 324518553663149093266026739531790, 324518553663149093266026739535888, 25646, 25646, 51291, 649037107326298186532053479063582, [1]⟩,
⟨1109, 324518553663149093270423712563215, 324518553663149093270423712301070, 324518553663149093270423712305168, 17789, 17789, 35576, 649037107326298186540847424602142, [1]⟩,
⟨1109, 324518553663149111280424175271949, 324518553663149093266025665789964, 324518553663149093270423712301070, 13558, 13558, 27114, 649037107326298186532051331579930, [4]⟩,
⟨1109, 324518553663149111280424175276047, 324518553663149093266025665794062, 324518553663149093270423712305168, 13558, 13558, 27114, 649037107326298186532051331588126, [4]⟩,
⟨1109, 324518553663149111280424192049167, 324518553663149093266025682567182, 324518553663149093270423729078288, 25646, 25646, 51291, 649037107326298186532051365134366, [4]⟩,
⟨1110, 324518553663149093266026739793935, 324518553663149093266026739531790, 324518553663149093266026739535888, 9974, 9974, 19947, 649037107326298186532053479063582, [1]⟩,
⟨1110, 324518553663149111280424192049167, 324518553663149093266025682567182, 324518553663149093270423729078288, 9974, 9974, 19947, 649037107326298186532051365134366, [4]⟩,
⟨1301, 324518553658426744797554530320397, 324518553658426744797554530058252, 324518553658426744797554530062350, 14204, 14204, 28408, 649037107316853489595109060116506, [1]⟩,
⟨1301, 324518553658426744797623249534989, 324518553658426744797554530058252, 324518553658426744797554546835470, 10448, 10448, 20896, 649037107316853489595109060116506, [2]⟩,
⟨1301, 324518553658426744797623249797134, 324518553658426744797554530062350, 324518553658426744797554546835470, 16105, 16105, 32208, 649037107316853489595109060116508, [1, 2]⟩,
⟨1301, 324518553658500531773849368526863, 324518553658500531773849368264718, 324518553658500531773849368268816, 2979, 2979, 5958, 649037107317001063547698736529438, [1]⟩,
⟨1301, 324518553658500531773918088003600, 324518553658500531773849368268816, 324518553658500531773849385041936, 10923, 10923, 21846, 649037107317001063547698736529440, [1, 2]⟩,
⟨1301, 324518553663149111280424175271949, 324518553658426744797554530058252, 324518553658500531773849368264718, 1900, 1900, 3800, 649037107316853489595109060116506, [7]⟩,
⟨1301, 324518553663149111280424175276047, 324518553658426744797554530062350, 324518553658500531773849368268816, 1038, 1038, 2074, 649037107316853489595109060124702, [7]⟩,
⟨1301, 324518553960658199701280543211535, 324518553960658199701211823734798, 324518553960658199701211840512016, 88, 88, 174, 649037107921316399402423647469598, [2]⟩,
⟨1301, 324518553960658199701280543473680, 324518553960658199701211823738896, 324518553960658199701211840512016, 9930, 9930, 19860, 649037107921316399402423647469600, [1, 2]⟩,
⟨1301, 324519791598466030177829429182477, 324518553658426744797554530058252, 324518553960658199701211823734798, 4794, 4794, 9586, 649037107316853489595109060116506, [8]⟩,
⟨1301, 324519791598466030177829445959695, 324518553658426744797554546835470, 324518553960658199701211840512016, 4794, 4794, 9586, 649037107316853489595109093670942, [8]⟩,
⟨1301, 324519791603188396660699074396174, 324518553658500531773849368264718, 324518553960658199701211823734798, 26465, 26465, 52930, 649037107316853489595109060116508, [7, 8]⟩,
⟨1301, 324519791603188396660699074400272, 324518553658500531773849368268816, 324518553960658199701211823738896, 16406, 16406, 32812, 649037107316853489595109060124704, [7, 8]⟩,
⟨1301, 324519791603188396660699091173392, 324518553658500531773849385041936, 324518553960658199701211840512016, 16537, 16537, 33072, 649037107316853489595109093670944, [7, 8]⟩,
⟨1345, 324518553658426744797623249797132, 324518553658426726783224740315147, 324518553658426727064699717025805, 7125, 7125, 14248, 649037107316853453566449480630296, [5]⟩,
⟨1345, 324518553658426744797623249797134, 324518553658426726783224740315149, 324518553658426727064699717025807, 14420, 14420, 28840, 649037107316853453566449480630300, [5]⟩,
⟨1345, 324518553658500531773918088003598, 324518553658500513759519578521613, 324518553658500514040994555232271, 31345, 31345, 62688, 649037107317001027519039157043228, [5]⟩,
⟨1345, 324518553658500531773918088003600, 324518553658500513759519578521615, 324518553658500514040994555232273, 9845, 9845, 19688, 649037107317001027519039157043232, [5]⟩,
⟨1345, 324518553960658199701280543473678, 324518553960658181686882033991693, 324518553960658181968357010702351, 7125, 7125, 14248, 649037107921316363373764067983388, [5]⟩,
⟨1345, 324518553960658199701280543473680, 324518553960658181686882033991695, 324518553960658181968357010702353, 14420, 14420, 28840, 649037107921316363373764067983392, [5]⟩,
⟨1345, 324519791598466012163499639439372, 324518553658426726783224740315147, 324518553960658181686882033991693, 24220, 24220, 48440, 649037107316853453566449480630296, [8]⟩,
⟨1345, 324519791598466012163499639439374, 324518553658426726783224740315149, 324518553960658181686882033991695, 16924, 16924, 33848, 649037107316853453566449480630300, [8]⟩,
⟨1345, 324519791598466012444974616150030, 324518553658426727064699717025805, 324518553960658181968357010702351, 24220, 24220, 48440, 649037107316853454129399434051612, [8]⟩,
⟨1345, 324519791598466012444974616150032, 324518553658426727064699717025807, 324518553960658181968357010702353, 16924, 16924, 33848, 649037107316853454129399434051616, [8]⟩,
⟨1345, 324519791598467165085004246286350, 324518553658427879704729347162125, 324518553960659334608386640838671, 31345, 31345, 62688, 649037107316855759409458694324252, [8]⟩,
⟨1345, 324519791598467165085004246286352, 324518553658427879704729347162127, 324518553960659334608386640838673, 18435, 18435, 36870, 649037107316855759409458694324256, [8]⟩,
⟨1346, 324518553658426744797623249797134, 324518553658426726783224740315149, 324518553658426727064699717025807, 11225, 11225, 22450, 649037107316853453566449480630300, [5]⟩,
⟨1346, 324518553960658199701280543473680, 324518553960658181686882033991695, 324518553960658181968357010702353, 15672, 15672, 31344, 649037107921316363373764067983392, [5]⟩,
⟨1346, 324519791598466012444974616150032, 324518553658426727064699717025807, 324518553960658181968357010702353, 15672, 15672, 31344, 649037107316853454129399434051616, [8]⟩,
⟨1349, 324518553658426744797623249534989, 324518553658426726783224740053004, 324518553658426727064699716763662, 16924, 16924, 33848, 649037107316853453566449480106010, [5]⟩,
⟨1349, 324518553658500531773918087741455, 324518553658500513759519578259470, 324518553658500514040994554970128, 22322, 22322, 44642, 649037107317001027519039156518942, [5]⟩,
⟨1349, 324518553960658199701280543211535, 324518553960658181686882033729550, 324518553960658181968357010440208, 16924, 16924, 33848, 649037107921316363373764067459102, [5]⟩,
⟨1349, 324519791598466012163499639177229, 324518553658426726783224740053004, 324518553960658181686882033729550, 14420, 14420, 28840, 649037107316853453566449480106010, [8]⟩,
⟨1349, 324519791598466012444974615887887, 324518553658426727064699716763662, 324518553960658181968357010440208, 14420, 14420, 28840, 649037107316853454129399433527326, [8]⟩,
⟨1349, 324519791598467165085004246024207, 324518553658427879704729346899982, 324518553960659334608386640576528, 25646, 25646, 51291, 649037107316855759409458693799966, [8]⟩,
⟨1350, 324519791598467165085004246024207, 324518553658427879704729346899982, 324518553960659334608386640576528, 15672, 15672, 31344, 649037107316855759409458693799966, [8]⟩,
⟨1362, 324518553658426744797554530320397, 324518553658426726783156020838410, 324518553658426762811953039802384, 648, 648, 1296, 649037107316853489595109060640794, []⟩,
⟨1362, 324518553658500531773849368526863, 324518553658500513759450859044878, 324518553658500549788247878008848, 11874, 11874, 23746, 649037107317001063547698737053726, []⟩,
⟨1362, 324518553663149093266025666052109, 324518553658426726783156020838412, 324518553667871459748895311265806, 11959, 11959, 23918, 649037107326298186532051332104218, []⟩,
⟨1362, 324518553663149093266026739793935, 324518553658426726783157094580238, 324518553667871459748896385007632, 15672, 15672, 31344, 649037107326298186532053479587870, []⟩,
⟨1362, 324518553663149093270423712563215, 324518553658426726787554067349518, 324518553667871459753293357776912, 14981, 14981, 29962, 649037107326298186540847425126430, []⟩,
⟨1362, 324518553960658199701211823996943, 324518553960658181686813314514958, 324518553960658217715610333478928, 15672, 15672, 31344, 649037107921316399402423647993886, []⟩,
⟨1362, 324519791598466012163499639439374, 324518553658426726783156020838414, 324518553960658181686814388256782, 18264, 18264, 36526, 649037107316853453566312041676828, [3, 8]⟩,
⟨1362, 324519791598466012444974616150032, 324518553658426727064632071290896, 324518553960658181968288291225616, 13083, 13083, 26164, 649037107316853454129261995098144, [3, 8]⟩,
⟨1365, 324518553658426726783156020838410, 324518553658426726783156020576265, 324518553658426726783156020580363, 1425, 1425, 2850, 649037107316853453566312041152532, [1]⟩,
⟨1365, 324518553658426726783157094580236, 324518553658426726783157094318091, 324518553658426726783157094322189, 1425, 1425, 2850, 649037107316853453566314188636184, [1]⟩,
⟨1365, 324518553658426727064630997549068, 324518553658426727064630997286923, 324518553658426727064630997291021, 31345, 31345, 62688, 649037107316853454129261994573848, [1]⟩,
⟨1365, 324518553658426727064632071290894, 324518553658426727064632071028749, 324518553658426727064632071032847, 31345, 31345, 62688, 649037107316853454129264142057500, [1]⟩,
⟨1365, 324518553658426744797623249534989, 324518553658426726783293459529741, 324518553658426762811953039540237, 5397, 5397, 10794, 649037107316853489595246499069978, []⟩,
⟨1365, 324518553658426744797623249797134, 324518553658426726783293459529741, 324518553658426762811953039544335, 10363, 10363, 20724, 649037107316853489595246499069980, [1]⟩,
⟨1365, 324518553658427879704660627685388, 324518553658427879704660627423243, 324518553658427879704660627427341, 1425, 1425, 2850, 649037107316855759409321254846488, [1]⟩,
⟨1365, 324518553658427879704661701427214, 324518553658427879704661701165069, 324518553658427879704661701169167, 1425, 1425, 2850, 649037107316855759409323402330140, [1]⟩,
⟨1365, 324518553658500513759451932786702, 324518553658500513759451932524557, 324518553658500513759451932528655, 1425, 1425, 2850, 649037107317001027518903865049116, [1]⟩,
⟨1365, 324518553658500514040925835755534, 324518553658500514040925835493389, 324518553658500514040925835497487, 1425, 1425, 2850, 649037107317001028081851670986780, [1]⟩,
⟨1365, 324518553658500514045323882266640, 324518553658500514045323882004495, 324518553658500514045323882008593, 1425, 1425, 2850, 649037107317001028090647764008992, [1]⟩,
⟨1365, 324518553658500531773918087741455, 324518553658500513759588297736207, 324518553658500549788247877746703, 15672, 15672, 31344, 649037107317001063547836175482910, []⟩,
⟨1365, 324518553658500531773918088003600, 324518553658500513759588297736207, 324518553658500549788247877750801, 15672, 15672, 31344, 649037107317001063547836175482912, [1]⟩,
⟨1365, 324518553658500549788247878008848, 324518553658500549788247877746703, 324518553658500549788247877750801, 15672, 15672, 31344, 649037107317001099576495755493408, [1]⟩,
⟨1365, 324518553658501666680955465891854, 324518553658501666680955465629709, 324518553658501666680955465633807, 31345, 31345, 62688, 649037107317003333361910931259420, [1]⟩,
⟨1365, 324518553658501666680956539633680, 324518553658501666680956539371535, 324518553658501666680956539375633, 1425, 1425, 2850, 649037107317003333361913078743072, [1]⟩,
⟨1365, 324518553663149111280424175271949, 324518553658426762811953039540237, 324518553667871459748895311003661, 17314, 17314, 34626, 649037107326298222560848350543898, []⟩,
⟨1365, 324518553663149111280424175276047, 324518553658426762811953039544335, 324518553667871459748895311007759, 18176, 18176, 36352, 649037107326298222560848350552094, []⟩,
⟨1365, 324518553663149111280424192049167, 324518553658426762811953056317455, 324518553667871459748895327780879, 15672, 15672, 31344, 649037107326298222560848384098334, []⟩,
⟨1365, 324518553667871459748895311265806, 324518553667871459748895311003661, 324518553667871459748895311007759, 13168, 13168, 26336, 649037107335742919497790622007324, [1]⟩,
⟨1365, 324518553667871459748896385007632, 324518553667871459748896384745487, 324518553667871459748896384749585, 14227, 14227, 28452, 649037107335742919497792769490976, [1]⟩,
⟨1365, 324518553667871459753293357776912, 324518553667871459753293357514767, 324518553667871459753293357518865, 2138, 2138, 4275, 649037107335742919506586715029536, [1]⟩,
⟨1365, 324518553960658181686813314514956, 324518553960658181686813314252811, 324518553960658181686813314256909, 1425, 1425, 2850, 649037107921316363373626628505624, [1]⟩,
⟨1365, 324518553960658181686814388256782, 324518553960658181686814387994637, 324518553960658181686814387998735, 1425, 1425, 2850, 649037107921316363373628775989276, [1]⟩,
⟨1365, 324518553960658199701280543211535, 324518553960658181686950753206287, 324518553960658217715610333216783, 15758, 15758, 31516, 649037107921316399402561086423070, []⟩,
⟨1365, 324518553960658217715610333478928, 324518553960658217715610333216783, 324518553960658217715610333220881, 6089, 6089, 12176, 649037107921316435431220666433568, [1]⟩,
⟨1365, 324518553960659334608317921361934, 324518553960659334608317921099789, 324518553960659334608317921103887, 29919, 29919, 59838, 649037107921318669216635842199580, [1]⟩,
⟨1365, 324518553960659334608318995103760, 324518553960659334608318994841615, 324518553960659334608318994845713, 1425, 1425, 2850, 649037107921318669216637989683232, [1]⟩,
⟨1365, 324519791598466012163430919700490, 324518553658426726783156020576265, 324518553960658181686813314252811, 29919, 29919, 59838, 649037107316853453566312041152532, [8]⟩,
⟨1365, 324519791598466012163430919704588, 324518553658426726783156020580363, 324518553960658181686813314256909, 1425, 1425, 2850, 649037107316853453566312041160728, [8]⟩,
⟨1365, 324519791598466012163431993442316, 324518553658426726783157094318091, 324518553960658181686814387994637, 2851, 2851, 5700, 649037107316853453566314188636184, [8]⟩,
⟨1365, 324519791598466012163431993446414, 324518553658426726783157094322189, 324518553960658181686814387998735, 1425, 1425, 2850, 649037107316853453566314188644380, [8]⟩,
⟨1365, 324519791598466012163568358653966, 324518553658426726783293459529741, 324518553960658181686950753206287, 15587, 15587, 31172, 649037107316853453566586919059484, [8]⟩,
⟨1365, 324519791598466012167828966211596, 324518553658426726787554067087371, 324518553960658181691211360763917, 2851, 2851, 5700, 649037107316853453575108134174744, [8]⟩,
⟨1365, 324519791598466012167828966215694, 324518553658426726787554067091469, 324518553960658181691211360768015, 1425, 1425, 2850, 649037107316853453575108134182940, [8]⟩,
⟨1365, 324519791598466012444906986930192, 324518553658426727064632087805967, 324518553960658181968289381482513, 1425, 1425, 2850, 649037107316853454129264175611936, [8]⟩,
⟨1365, 324519791598466012445043335364624, 324518553658426727064768436240399, 324518553960658181968425729916945, 2138, 2138, 4275, 649037107316853454129536872480800, [8]⟩,
⟨1365, 324519791598466012449303942922254, 324518553658426727069029043798029, 324518553960658181972686337474575, 31345, 31345, 62688, 649037107316853454138058087596060, [8]⟩,
⟨1365, 324519791598466012449303942926352, 324518553658426727069029043802127, 324518553960658181972686337478673, 1425, 1425, 2850, 649037107316853454138058087604256, [8]⟩,
⟨1365, 324519791598466048192227938664462, 324518553658426762811953039540237, 324518553960658217715610333216783, 8635, 8635, 17270, 649037107316853525623906079080476, [8]⟩,
⟨1365, 324519791598466048192227938668560, 324518553658426762811953039544335, 324518553960658217715610333220881, 2808, 2808, 5614, 649037107316853525623906079088672, [8]⟩,
⟨1365, 324519791598466048192227955441680, 324518553658426762811953056317455, 324518553960658217715610349994001, 15672, 15672, 31344, 649037107316853525623906112634912, [8]⟩,
⟨1365, 324519791598467165084935526547468, 324518553658427879704660627423243, 324518553960659334608317921099789, 1425, 1425, 2850, 649037107316855759409321254846488, [8]⟩,
⟨1365, 324519791598467165084935526551566, 324518553658427879704660627427341, 324518553960659334608317921103887, 1425, 1425, 2850, 649037107316855759409321254854684, [8]⟩,
⟨1365, 324519791598467165084936600289294, 324518553658427879704661701165069, 324518553960659334608318994841615, 29919, 29919, 59838, 649037107316855759409323402330140, [8]⟩,
⟨1365, 324519791598467165085072965500944, 324518553658427879704798066376719, 324518553960659334608455360053265, 7836, 7836, 15672, 649037107316855759409596132753440, [8]⟩,
⟨1365, 324519791598467165089333573058574, 324518553658427879709058673934349, 324518553960659334612715967610895, 31345, 31345, 62688, 649037107316855759418117347868700, [8]⟩,
⟨1365, 324519791598467165089333573062672, 324518553658427879709058673938447, 324518553960659334612715967614993, 1425, 1425, 2850, 649037107316855759418117347876896, [8]⟩,
⟨1365, 324519791598467165089333589835792, 324518553658427879709058690711567, 324518553960659334612715984388113, 1425, 1425, 2850, 649037107316855759418117381423136, [8]⟩,
⟨1365, 324519791603188396660699074396174, 324518553667871459748895311003661, 324518553960658217715610333216783, 865, 865, 1728, 649037107326298222560848350543900, [8]⟩,
⟨1365, 324519791603188396660699091173392, 324518553667871459748895327780879, 324518553960658217715610349994001, 15672, 15672, 31344, 649037107326298222560848384098336, [8]⟩,
⟨1366, 324518553658426726787554067349516, 324518553658426726787554067087373, 324518553658426726787554067091467, 1425, 1425, 2850, 649037107316853453575108134174744, [1]⟩,
⟨1366, 324518553658426727064630997549068, 324518553658426727064630997286925, 324518553658426727064630997291019, 1425, 1425, 2850, 649037107316853454129261994573848, [1]⟩,
⟨1366, 324518553658426727064632071290894, 324518553658426727064632071028749, 324518553658426727064632071032847, 1425, 1425, 2850, 649037107316853454129264142057500, [1]⟩,
⟨1366, 324518553658426727069029044060174, 324518553658426727069029043798029, 324518553658426727069029043802127, 1425, 1425, 2850, 649037107316853454138058087596060, [1]⟩,
⟨1366, 324518553658426744797554530320397, 324518553658426726783156020580365, 324518553658426762811953039540237, 17917, 17917, 35834, 649037107316853489595109060116506, [1]⟩,
⟨1366, 324518553658426744797623249797132, 324518553658426726783293459529739, 324518553658426762811953039544333, 25645, 25645, 51290, 649037107316853489595246499069976, [1]⟩,
⟨1366, 324518553658426744797623249797134, 324518553658426726783293459529741, 324518553658426762811953039544335, 13427, 13427, 26854, 649037107316853489595246499069980, [1]⟩,
⟨1366, 324518553658426762811953039802382, 324518553658426762811953039540237, 324518553658426762811953039544335, 21198, 21198, 42396, 649037107316853525623906079080476, [1]⟩,
⟨1366, 324518553658427879704660627685388, 324518553658427879704660627423243, 324518553658427879704660627427341, 31345, 31345, 62688, 649037107316855759409321254846488, [1]⟩,
⟨1366, 324518553658427879704661701427214, 324518553658427879704661701165069, 324518553658427879704661701169167, 2851, 2851, 5700, 649037107316855759409323402330140, [1]⟩,
⟨1366, 324518553658427879709058674196494, 324518553658427879709058673934349, 324518553658427879709058673938447, 1425, 1425, 2850, 649037107316855759418117347868700, [1]⟩,
⟨1366, 324518553658500513759450859044876, 324518553658500513759450858782731, 324518553658500513759450858786829, 1425, 1425, 2850, 649037107317001027518901717565464, [1]⟩,
⟨1366, 324518553658500513763848905555982, 324518553658500513763848905293837, 324518553658500513763848905297935, 1425, 1425, 2850, 649037107317001027527697810587676, [1]⟩,
⟨1366, 324518553658500514040925835755534, 324518553658500514040925835493389, 324518553658500514040925835497487, 31345, 31345, 62688, 649037107317001028081851670986780, [1]⟩,
⟨1366, 324518553658500514040926909497360, 324518553658500514040926909235215, 324518553658500514040926909239313, 1425, 1425, 2850, 649037107317001028081853818470432, [1]⟩,
⟨1366, 324518553658500531773849368526863, 324518553658500513759450858782733, 324518553658500549788247877750801, 17917, 17917, 35834, 649037107317001063547698736529438, [1]⟩,
⟨1366, 324518553658500531773918088003598, 324518553658500513759588297736205, 324518553658500549788247877750799, 1425, 1425, 2850, 649037107317001063547836175482908, [1]⟩,
⟨1366, 324518553658500531773918088003600, 324518553658500513759588297736207, 324518553658500549788247877750801, 13427, 13427, 26854, 649037107317001063547836175482912, [1]⟩,
⟨1366, 324518553658501666685353512402960, 324518553658501666685353512140815, 324518553658501666685353512144913, 1425, 1425, 2850, 649037107317003333370707024281632, [1]⟩,
⟨1366, 324518553663149093266025666052109, 324518553658426726783156020580365, 324518553667871459748895311003661, 3024, 3024, 6046, 649037107326298186532051331579930, [1]⟩,
⟨1366, 324518553667871459748895311265806, 324518553667871459748895311003661, 324518553667871459748895311007759, 5269, 5269, 10536, 649037107335742919497790622007324, [1]⟩,
⟨1366, 324518553667871459748896385007632, 324518553667871459748896384745487, 324518553667871459748896384749585, 13319, 13319, 26638, 649037107335742919497792769490976, [1]⟩,
⟨1366, 324518553667871459753293357776912, 324518553667871459753293357514767, 324518553667871459753293357518865, 17810, 17810, 35619, 649037107335742919506586715029536, [1]⟩,
⟨1366, 324518553960658181691211361026062, 324518553960658181691211360763917, 324518553960658181691211360768015, 1425, 1425, 2850, 649037107921316363382422721527836, [1]⟩,
⟨1366, 324518553960658181968288291225614, 324518553960658181968288290963469, 324518553960658181968288290967567, 1425, 1425, 2850, 649037107921316363936576581926940, [1]⟩,
⟨1366, 324518553960658181968289364967440, 324518553960658181968289364705295, 324518553960658181968289364709393, 1425, 1425, 2850, 649037107921316363936578729410592, [1]⟩,
⟨1366, 324518553960658181972686337736720, 324518553960658181972686337474575, 324518553960658181972686337478673, 1425, 1425, 2850, 649037107921316363945372674949152, [1]⟩,
⟨1366, 324518553960658199701211823996943, 324518553960658181686813314252813, 324518553960658217715610333220881, 6649, 6649, 13298, 649037107921316399402423647469598, [1]⟩,
⟨1366, 324518553960658199701280543473678, 324518553960658181686950753206285, 324518553960658217715610333220879, 25645, 25645, 51290, 649037107921316399402561086423068, [1]⟩,
⟨1366, 324518553960658199701280543473680, 324518553960658181686950753206287, 324518553960658217715610333220881, 9845, 9845, 19688, 649037107921316399402561086423072, [1]⟩,
⟨1366, 324518553960658217715610333478928, 324518553960658217715610333216783, 324518553960658217715610333220881, 5787, 5787, 11572, 649037107921316435431220666433568, [1]⟩,
⟨1366, 324518553960659334612715967873040, 324518553960659334612715967610895, 324518553960659334612715967614993, 1425, 1425, 2850, 649037107921318669225431935221792, [1]⟩,
⟨1366, 324519791598466012163430919700490, 324518553658426726783156020576267, 324518553960658181686813314252809, 2851, 2851, 5700, 649037107316853453566312041152532, [8]⟩,
⟨1366, 324519791598466012163430936477708, 324518553658426726783156037353483, 324518553960658181686813331030029, 1425, 1425, 2850, 649037107316853453566312074706968, [8]⟩,
⟨1366, 324519791598466012163431993442316, 324518553658426726783157094318093, 324518553960658181686814387994635, 29919, 29919, 59838, 649037107316853453566314188636184, [8]⟩,
⟨1366, 324519791598466012163431993446414, 324518553658426726783157094322189, 324518553960658181686814387998735, 31345, 31345, 62688, 649037107316853453566314188644380, [8]⟩,
⟨1366, 324519791598466012163432010219534, 324518553658426726783157111095309, 324518553960658181686814404771855, 2851, 2851, 5700, 649037107316853453566314222190620, [8]⟩,
⟨1366, 324519791598466012163499639177229, 324518553658426726783293459529741, 324518553960658181686813314252813, 5181, 5181, 10362, 649037107316853453566449480106010, [8]⟩,
⟨1366, 324519791598466012163568358653966, 324518553658426726783293459529741, 324518553960658181686950753206287, 15026, 15026, 30050, 649037107316853453566586919059484, [8]⟩,
⟨1366, 324519791598466012167828966211596, 324518553658426726787554067087371, 324518553960658181691211360763917, 29919, 29919, 59838, 649037107316853453575108134174744, [8]⟩,
⟨1366, 324519791598466012167828982988814, 324518553658426726787554083864589, 324518553960658181691211377541135, 1425, 1425, 2850, 649037107316853453575108167729180, [8]⟩,
⟨1366, 324519791598466012444905896411148, 324518553658426727064630997286923, 324518553960658181968288290963469, 1425, 1425, 2850, 649037107316853454129261994573848, [8]⟩,
⟨1366, 324519791598466012444905896415246, 324518553658426727064630997291021, 324518553960658181968288290967567, 1425, 1425, 2850, 649037107316853454129261994582044, [8]⟩,
⟨1366, 324519791598466012444905913188366, 324518553658426727064631014064141, 324518553960658181968288307740687, 1425, 1425, 2850, 649037107316853454129262028128284, [8]⟩,
⟨1366, 324519791598466012444906970152974, 324518553658426727064632071028749, 324518553960658181968289364705295, 1425, 1425, 2850, 649037107316853454129264142057500, [8]⟩,
⟨1366, 324519791598466012444906970157072, 324518553658426727064632071032847, 324518553960658181968289364709393, 1425, 1425, 2850, 649037107316853454129264142065696, [8]⟩,
⟨1366, 324519791598466012445043335364624, 324518553658426727064768436240399, 324518553960658181968425729916945, 17810, 17810, 35619, 649037107316853454129536872480800, [8]⟩,
⟨1366, 324519791598466012449303942922254, 324518553658426727069029043798029, 324518553960658181972686337474575, 1425, 1425, 2850, 649037107316853454138058087596060, [8]⟩,
⟨1366, 324519791598466012449303959699472, 324518553658426727069029060575247, 324518553960658181972686354251793, 1425, 1425, 2850, 649037107316853454138058121150496, [8]⟩,
⟨1366, 324519791598466030177829429182477, 324518553658426726783156020576267, 324518553960658217715610333216783, 13686, 13686, 27372, 649037107316853489595109060116506, [8]⟩,
⟨1366, 324519791598466030177829445959695, 324518553658426726783156037353485, 324518553960658217715610349994001, 13686, 13686, 27372, 649037107316853489595109093670942, [8]⟩,
⟨1366, 324519791598466048192227938664462, 324518553658426762811953039540237, 324518553960658217715610333216783, 24135, 24135, 48268, 649037107316853525623906079080476, [8]⟩,
⟨1366, 324519791598466048192227938668560, 324518553658426762811953039544335, 324518553960658217715610333220881, 9068, 9068, 18134, 649037107316853525623906079088672, [8]⟩,
⟨1366, 324519791598467165084935543324686, 324518553658427879704660644200461, 324518553960659334608317937877007, 1425, 1425, 2850, 649037107316855759409321288400924, [8]⟩,
⟨1366, 324519791598467165084936600293392, 324518553658427879704661701169167, 324518553960659334608318994845713, 1425, 1425, 2850, 649037107316855759409323402338336, [8]⟩,
⟨1366, 324519791598467165084936617066512, 324518553658427879704661717942287, 324518553960659334608319011618833, 1425, 1425, 2850, 649037107316855759409323435884576, [8]⟩,
⟨1366, 324519791598467165085072965500944, 324518553658427879704798066376719, 324518553960659334608455360053265, 19710, 19710, 39418, 649037107316855759409596132753440, [8]⟩,
⟨1366, 324519791598467165089333573058574, 324518553658427879709058673934349, 324518553960659334612715967610895, 1425, 1425, 2850, 649037107316855759418117347868700, [8]⟩,
⟨1366, 324519791603188396660699074396172, 324518553667871459748895311003659, 324518553960658217715610333216781, 2851, 2851, 5700, 649037107326298222560848350543896, [8]⟩,
⟨1366, 324519791603188396660699074396174, 324518553667871459748895311003661, 324518553960658217715610333216783, 17658, 17658, 35316, 649037107326298222560848350543900, [8]⟩,
⟨1366, 324519791603188396660699074400270, 324518553667871459748895311007757, 324518553960658217715610333220879, 2851, 2851, 5700, 649037107326298222560848350552092, [8]⟩,
⟨1366, 324519791603188396660699091173390, 324518553667871459748895327780877, 324518553960658217715610349993999, 1425, 1425, 2850, 649037107326298222560848384098332, [8]⟩,
⟨1366, 324519791603188396660699091173392, 324518553667871459748895327780879, 324518553960658217715610349994001, 17658, 17658, 35316, 649037107326298222560848384098336, [8]⟩,
⟨1382, 324518553658500531773918087741455, 324518553658500513759519578259470, 324518553658500514040994554970128, 15672, 15672, 31344, 649037107317001027519039156518942, [5]⟩,
⟨1382, 324519791598467165085004246024207, 324518553658427879704729346899982, 324518553960659334608386640576528, 9974, 9974, 19947, 649037107316855759409458693799966, [8]⟩,
⟨1622, 324518553663149093266026739793935, 324518553663149093266026739531790, 324518553663149093266026739535888, 15672, 15672, 31344, 649037107326298186532053479063582, [1]⟩,
⟨1622, 324518553663149111280424192049167, 324518553663149093266025682567182, 324518553663149093270423729078288, 15672, 15672, 31344, 649037107326298186532051365134366, [4]⟩,
⟨4116, 1237944761669877611773296652, 1237944761669877543053819915, 1237944761669877543070597133, 28494, 28494, 56988, 2475889523339755086107639832, [2]⟩,
⟨4116, 1237944761669877611773296654, 1237944761669877543053819917, 1237944761669877543070597135, 13686, 13686, 27372, 2475889523339755086107639836, [2]⟩,
⟨4116, 1237944761669877611773296718, 1237944761669877543053819981, 1237944761669877543070597199, 31345, 31345, 62688, 2475889523339755086107639964, [2]⟩,
⟨4116, 1237944761669877611773296720, 1237944761669877543053819983, 1237944761669877543070597201, 1513, 1513, 3024, 2475889523339755086107639968, [2]⟩,
⟨4116, 5071840345674587483598586118158, 5071840345674587483529866641421, 5071840345674587483529883418639, 28494, 28494, 56988, 10143680691349174967059733282844, [2]⟩,
⟨4116, 5071840345674587483598586118160, 5071840345674587483529866641423, 5071840345674587483529883418641, 13686, 13686, 27372, 10143680691349174967059733282848, [2]⟩,
⟨4116, 324519791603188396660699074396172, 1237944761669877543053819915, 5071840345674587483529866641421, 2851, 2851, 5700, 2475889523339755086107639832, [11]⟩,
⟨4116, 324519791603188396660699074396174, 1237944761669877543053819917, 5071840345674587483529866641423, 17658, 17658, 35316, 2475889523339755086107639836, [11]⟩,
⟨4116, 324519791603188396660699074400270, 1237944761669877543053824013, 5071840345674587483529866645519, 2851, 2851, 5700, 2475889523339755086107648028, [11]⟩,
⟨4116, 324519791603188396660699091173390, 1237944761669877543070597133, 5071840345674587483529883418639, 1425, 1425, 2850, 2475889523339755086141194268, [11]⟩,
⟨4116, 324519791603188396660699091173392, 1237944761669877543070597135, 5071840345674587483529883418641, 17658, 17658, 35316, 2475889523339755086141194272, [11]⟩,
⟨4117, 5071840345674587483598586118160, 5071840345674587483529866641423, 5071840345674587483529883418641, 15672, 15672, 31344, 10143680691349174967059733282848, [2]⟩,
⟨4117, 324519791603188396660699074396174, 1237944761669877543053819917, 5071840345674587483529866641423, 865, 865, 1728, 2475889523339755086107639836, [11]⟩,
⟨4117, 324519791603188396660699091173392, 1237944761669877543070597135, 5071840345674587483529883418641, 15672, 15672, 31344, 2475889523339755086141194272, [11]⟩,
⟨4181, 1237944761651863144544600077, 1237944761651863144544337930, 1237944761651863144544862224, 4794, 4794, 9586, 2475889523303726289089200154, []⟩,
⟨4181, 1237944761651863145618341903, 1237944761651863145618079758, 1237944761651863145618604048, 4794, 4794, 9586, 2475889523303726291236683806, []⟩,
⟨4181, 1237944761651863213263814669, 1237944761651863144544337930, 1237944761651863281983291408, 15846, 15846, 31690, 2475889523303726426527629338, []⟩,
⟨4181, 1237944761651863213263814735, 1237944761651863144544337998, 1237944761651863281983291472, 15846, 15846, 31690, 2475889523303726426527629470, []⟩,
⟨4181, 1237944761651867542591111183, 1237944761651867542590849038, 1237944761651867542591373328, 15672, 15672, 31344, 2475889523303735085182222366, []⟩,
⟨4181, 5071840345674569469200076636175, 5071840345674569469131357159438, 5071840345674569469268796112912, 15672, 15672, 31344, 10143680691349138938400153272350, []⟩,
⟨4181, 324519791603188396660699074396174, 1237944761651863144544337934, 5071840345674569473529403670542, 26465, 26465, 52930, 2475889523303726289088675868, [4, 11]⟩,
⟨4181, 324519791603188396660699074400272, 1237944761651867542590853136, 5071840345674569469131357163536, 16406, 16406, 32812, 2475889523303726289088684064, [4, 11]⟩,
⟨4181, 324519791603188396660699091173392, 1237944761651867542607626256, 5071840345674569469131373936656, 16537, 16537, 33072, 2475889523303726289122230304, [4, 11]⟩,
⟨4372, 1237940039303394742128082957, 1237940039303394673408606220, 1237940039303394673425383438, 17658, 17658, 35316, 2475880078606789346817212442, [2]⟩,
⟨4372, 1237940039303394742128083023, 1237940039303394673408606286, 1237940039303394673425383504, 22754, 22754, 45508, 2475880078606789346817212574, [2]⟩,
⟨4372, 5071840340952221000728940904463, 5071840340952221000660221427726, 5071840340952221000660238204944, 17658, 17658, 35316, 10143680681904442001320442855454, [2]⟩,
⟨4372, 324519791598466030177829429182477, 1237940039303394673408606220, 5071840340952221000660221427726, 13686, 13686, 27372, 2475880078606789346817212442, [11]⟩,
⟨4372, 324519791598466030177829429186575, 1237940039303394673408610318, 5071840340952221000660221431824, 25646, 25646, 51291, 2475880078606789346817220638, [11]⟩,
⟨4372, 324519791598466030177829445959695, 1237940039303394673425383438, 5071840340952221000660238204944, 13686, 13686, 27372, 2475880078606789346850766878, [11]⟩,
⟨4373, 1237940039303394742128083023, 1237940039303394673408606286, 1237940039303394673425383504, 1297, 1297, 2592, 2475880078606789346817212574, [2]⟩,
⟨4373, 324519791598466030177829429186575, 1237940039303394673408610318, 5071840340952221000660221431824, 15672, 15672, 31344, 2475880078606789346817220638, [11]⟩,
⟨4420, 1237940039285380343618863117, 1237940039285380343618600972, 1237940039285380343618601038, 13083, 13083, 26164, 2475880078570760687237201946, [0]⟩,
⟨4420, 1237940039303394742128082957, 1237940039285380343618600972, 1237940039285661818595311630, 13083, 13083, 26164, 2475880078570760687237201946, [5]⟩,
⟨4420, 1237940040438301848225710095, 1237940040438301848225447950, 1237940040438301848225448016, 13083, 13083, 26164, 2475880080876603696450895902, [0]⟩,
⟨4420, 1237944761669877611773296654, 1237940039285661818595311630, 1237940040438301848225447950, 18264, 18264, 36526, 2475880078570760687237201948, [5, 6]⟩,
⟨4420, 1237944761669877611773296720, 1237940039285661818595311696, 1237940040438301848225448016, 18264, 18264, 36526, 2475880078570760687237202080, [5, 6]⟩,
⟨4420, 5071840340952221000728940904463, 5071840340952202986330431422478, 5071840340952203267805408133136, 7901, 7901, 15802, 10143680681904405972660862844958, [5]⟩,
⟨4420, 5071840345674587483598586118160, 5071840340952203267805408133136, 5071840340953355907835038269456, 10363, 10363, 20724, 10143680681904405972660862844960, [5, 6]⟩,
⟨4420, 324519791598466012163499639177229, 1237940039285380343618600972, 5071840340952202986330431422478, 5181, 5181, 10362, 2475880078570760687237201946, [11]⟩,
⟨4420, 324519791598466012163499639439374, 1237940039285380343618601038, 5071840340952202986330431422478, 18264, 18264, 36526, 2475880078570760687237201948, [0, 11]⟩,
⟨4420, 324519791598466012444974616150032, 1237940039285661818595311696, 5071840340952203267805408133136, 13083, 13083, 26164, 2475880078571323637190623264, [0, 11]⟩,
⟨4432, 1237940039285380343618863117, 1237940039285380274899386380, 1237940039285380275973128206, 15587, 15587, 31172, 2475880078570760549798772762, [3]⟩,
⟨4432, 1237940039285661818595573775, 1237940039285661749876097038, 1237940039285661750949838864, 17098, 17098, 34194, 2475880078571323499752194078, [3]⟩,
⟨4432, 1237940040438301848225710095, 1237940040438301779506233358, 1237940040438301780579975184, 15587, 15587, 31172, 2475880080876603559012466718, [3]⟩,
⟨4432, 1237944761651863144544600077, 1237940039285380274899386380, 1237940040438301779506233358, 15758, 15758, 31516, 2475880078570760549798772762, [6]⟩,
⟨4432, 1237944761651863145618341903, 1237940039285380275973128206, 1237940040438301780579975184, 15758, 15758, 31516, 2475880078570760551946256414, [6]⟩,
⟨4432, 1237944761651867542591111183, 1237940039285384672945897486, 1237940040438306177552744464, 22322, 22322, 44642, 2475880078570769345891794974, [6]⟩,
⟨4433, 1237944761651867542591111183, 1237940039285384672945897486, 1237940040438306177552744464, 15672, 15672, 31344, 2475880078570769345891794974, [6]⟩,
⟨4436, 1237940039285380343618863117, 1237940039285380274899648525, 1237940039285380412338077709, 4103, 4103, 8204, 2475880078570760687237726234, []⟩,
⟨4436, 1237940039285661818595573775, 1237940039285661749876359183, 1237940039285661887314788367, 15672, 15672, 31344, 2475880078571323637191147550, []⟩,
⟨4436, 1237940039303394742128082957, 1237940039285380412338077709, 1237940039321409071918088205, 2031, 2031, 4060, 2475880078606789484256165914, []⟩,
⟨4436, 1237940039303394742128083023, 1237940039285380412338077775, 1237940039321409071918088271, 15672, 15672, 31344, 2475880078606789484256166046, []⟩,
⟨4436, 1237940040438301848225710095, 1237940040438301779506495503, 1237940040438301916944924687, 4103, 4103, 8204, 2475880080876603696451420190, []⟩,
⟨4436, 1237944761651863144544337930, 1237940039285380274899124233, 1237940040438301779505971211, 1425, 1425, 2850, 2475880078570760549798248468, [6]⟩,
⟨4436, 1237944761651863144544337996, 1237940039285380274899124299, 1237940040438301779505971277, 1425, 1425, 2850, 2475880078570760549798248600, [6]⟩,
⟨4436, 1237944761651863144544342028, 1237940039285380274899128331, 1237940040438301779505975309, 31345, 31345, 62688, 2475880078570760549798256664, [6]⟩,
⟨4436, 1237944761651863144544342094, 1237940039285380274899128397, 1237940040438301779505975375, 1425, 1425, 2850, 2475880078570760549798256796, [6]⟩,
⟨4436, 1237944761651863144544862222, 1237940039285380274899648525, 1237940040438301779506495503, 27242, 27242, 54484, 2475880078570760549799297052, [6]⟩,
⟨4436, 1237944761651863144561115148, 1237940039285380274915901451, 1237940040438301779522748429, 1425, 1425, 2850, 2475880078570760549831802904, [6]⟩,
⟨4436, 1237944761651863144561115214, 1237940039285380274915901517, 1237940040438301779522748495, 1425, 1425, 2850, 2475880078570760549831803036, [6]⟩,
⟨4436, 1237944761651863145618079756, 1237940039285380275972866059, 1237940040438301780579713037, 1425, 1425, 2850, 2475880078570760551945732120, [6]⟩,
⟨4436, 1237944761651863145618079822, 1237940039285380275972866125, 1237940040438301780579713103, 1425, 1425, 2850, 2475880078570760551945732252, [6]⟩,
⟨4436, 1237944761651863145618083920, 1237940039285380275972870223, 1237940040438301780579717201, 1425, 1425, 2850, 2475880078570760551945740448, [6]⟩,
⟨4436, 1237944761651863145618604048, 1237940039285380275973390351, 1237940040438301780580237329, 2138, 2138, 4275, 2475880078570760551946780704, [6]⟩,
⟨4436, 1237944761651863281983291406, 1237940039285380412338077709, 1237940040438301916944924687, 10189, 10189, 20378, 2475880078570760824676155420, [6]⟩,
⟨4436, 1237944761651863281983291472, 1237940039285380412338077775, 1237940040438301916944924753, 15672, 15672, 31344, 2475880078570760824676155552, [6]⟩,
⟨4436, 1237944761651867542590849036, 1237940039285384672945635339, 1237940040438306177552482317, 1425, 1425, 2850, 2475880078570769345891270680, [6]⟩,
⟨4436, 1237944761651867542590849102, 1237940039285384672945635405, 1237940040438306177552482383, 1425, 1425, 2850, 2475880078570769345891270812, [6]⟩,
⟨4436, 1237944761651867542590853134, 1237940039285384672945639437, 1237940040438306177552486415, 31345, 31345, 62688, 2475880078570769345891278876, [6]⟩,
⟨4436, 1237944761651867542591373328, 1237940039285384672946159631, 1237940040438306177553006609, 4212, 4212, 8421, 2475880078570769345892319264, [6]⟩,
⟨4436, 1237944761651867542607626254, 1237940039285384672962412557, 1237940040438306177569259535, 1425, 1425, 2850, 2475880078570769345924825116, [6]⟩,
⟨4436, 1237944761651867542607626320, 1237940039285384672962412623, 1237940040438306177569259601, 1425, 1425, 2850, 2475880078570769345924825248, [6]⟩,
⟨4436, 1237944761669877611773296654, 1237940039321409071918088205, 1237940040438301916944924687, 5181, 5181, 10362, 2475880078606789484256165916, [6]⟩,
⟨4436, 1237944761669877611773296720, 1237940039321409071918088271, 1237940040438301916944924753, 15672, 15672, 31344, 2475880078606789484256166048, [6]⟩,
⟨4436, 5071840340952221000728940904463, 5071840340952202986399150899215, 5071840340952239015058730909711, 7210, 7210, 14420, 10143680681904442001457881808926, []⟩,
⟨4436, 5071840345674569469131357163534, 5071840340952202986261711949837, 5071840340953355907766318796815, 31345, 31345, 62688, 10143680681904405972523423899676, [6]⟩,
⟨4436, 5071840345674569469131373936654, 5071840340952202986261728722957, 5071840340953355907766335569935, 1425, 1425, 2850, 10143680681904405972523457445916, [6]⟩,
⟨4436, 5071840345674569469132430901262, 5071840340952202986262785687565, 5071840340953355907767392534543, 1425, 1425, 2850, 10143680681904405972525571375132, [6]⟩,
⟨4436, 5071840345674569469268796112912, 5071840340952202986399150899215, 5071840340953355907903757746193, 9111, 9111, 18220, 10143680681904405972798301798432, [6]⟩,
⟨4436, 5071840345674569473529420447760, 5071840340952202990659775234063, 5071840340953355912164382081041, 1425, 1425, 2850, 10143680681904405981319550468128, [6]⟩,
⟨4436, 324519791598466012163430919700490, 1237940039285380274899124233, 5071840340952202986261711945739, 2851, 2851, 5700, 2475880078570760549798248468, [11]⟩,
⟨4436, 324519791598466012163430936477708, 1237940039285380274915901451, 5071840340952202986261728722957, 1425, 1425, 2850, 2475880078570760549831802904, [11]⟩,
⟨4436, 324519791598466012163431993442316, 1237940039285380275972866059, 5071840340952202986262785687565, 29919, 29919, 59838, 2475880078570760551945732120, [11]⟩,
⟨4436, 324519791598466012163431993446414, 1237940039285380275972870157, 5071840340952202986262785691663, 31345, 31345, 62688, 2475880078570760551945740316, [11]⟩,
⟨4436, 324519791598466012163432010219534, 1237940039285380275989643277, 5071840340952202986262802464783, 2851, 2851, 5700, 2475880078570760551979286556, [11]⟩,
⟨4436, 324519791598466012163568358653966, 1237940039285380412338077709, 5071840340952202986399150899215, 15026, 15026, 30050, 2475880078570760824676155420, [11]⟩,
⟨4436, 324519791598466012167828966211596, 1237940039285384672945635339, 5071840340952202990659758456845, 29919, 29919, 59838, 2475880078570769345891270680, [11]⟩,
⟨4436, 324519791598466012167828982988814, 1237940039285384672962412557, 5071840340952202990659775234063, 1425, 1425, 2850, 2475880078570769345924825116, [11]⟩,
⟨4436, 324519791598466012444905896411148, 1237940039285661749875834891, 5071840340952203267736688656397, 1425, 1425, 2850, 2475880078571323499751669784, [11]⟩,
⟨4436, 324519791598466012444905896415246, 1237940039285661749875838989, 5071840340952203267736688660495, 1425, 1425, 2850, 2475880078571323499751677980, [11]⟩,
⟨4436, 324519791598466012444905913188366, 1237940039285661749892612109, 5071840340952203267736705433615, 1425, 1425, 2850, 2475880078571323499785224220, [11]⟩,
⟨4436, 324519791598466012444906970152974, 1237940039285661750949576717, 5071840340952203267737762398223, 1425, 1425, 2850, 2475880078571323501899153436, [11]⟩,
⟨4436, 324519791598466012444906970157072, 1237940039285661750949580815, 5071840340952203267737762402321, 1425, 1425, 2850, 2475880078571323501899161632, [11]⟩,
⟨4436, 324519791598466012444974616150032, 1237940039285661749876359183, 5071840340952203267874127609873, 15672, 15672, 31344, 2475880078571323637191147552, [11]⟩,
⟨4436, 324519791598466012445043335364624, 1237940039285661887314788367, 5071840340952203267874127609873, 15672, 15672, 31344, 2475880078571323774629576736, [11]⟩,
⟨4436, 324519791598466012449303942922254, 1237940039285666147922345997, 5071840340952203272134735167503, 1425, 1425, 2850, 2475880078571332295844691996, [11]⟩,
⟨4436, 324519791598466012449303959699472, 1237940039285666147939123215, 5071840340952203272134751944721, 1425, 1425, 2850, 2475880078571332295878246432, [11]⟩,
⟨4436, 324519791598466048192227938664462, 1237940039321409071918088205, 5071840340952239015058730909711, 24135, 24135, 48268, 2475880078642818143836176412, [11]⟩,
⟨4436, 324519791598466048192227938668560, 1237940039321409071918092303, 5071840340952239015058730913809, 16904, 16904, 33806, 2475880078642818143836184608, [11]⟩,
⟨4436, 324519791598466048192227955441680, 1237940039321409071934865423, 5071840340952239015058747686929, 2138, 2138, 4275, 2475880078642818143869730848, [11]⟩,
⟨4436, 324519791598467165084935543324686, 1237940040438301779522748429, 5071840340953355907766335569935, 1425, 1425, 2850, 2475880080876603559045496860, [11]⟩,
⟨4436, 324519791598467165084936600293392, 1237940040438301780579717135, 5071840340953355907767392538641, 1425, 1425, 2850, 2475880080876603561159434272, [11]⟩,
⟨4436, 324519791598467165084936617066512, 1237940040438301780596490255, 5071840340953355907767409311761, 1425, 1425, 2850, 2475880080876603561192980512, [11]⟩,
⟨4436, 324519791598467165085072965500944, 1237940040438301916944924687, 5071840340953355907903757746193, 11874, 11874, 23746, 2475880080876603833889849376, [11]⟩,
⟨4436, 324519791598467165089333573058574, 1237940040438306177552482317, 5071840340953355912164365303823, 1425, 1425, 2850, 2475880080876612355104964636, [11]⟩,
⟨4437, 1237944761651863144544342028, 1237940039285380274899128333, 1237940040438301779505975307, 1425, 1425, 2850, 2475880078570760549798256664, [6]⟩,
⟨4437, 1237944761651863144544342094, 1237940039285380274899128397, 1237940040438301779505975375, 31345, 31345, 62688, 2475880078570760549798256796, [6]⟩,
⟨4437, 1237944761651863144544600077, 1237940039285380274899124235, 1237940040438301779506495503, 12218, 12218, 24436, 2475880078570760549798772762, [6]⟩,
⟨4437, 1237944761651863144544862222, 1237940039285380274899648525, 1237940040438301779506495503, 2851, 2851, 5700, 2475880078570760549799297052, [6]⟩,
⟨4437, 1237944761651863144561115148, 1237940039285380274915901451, 1237940040438301779522748429, 31345, 31345, 62688, 2475880078570760549831802904, [6]⟩,
⟨4437, 1237944761651863144561115214, 1237940039285380274915901517, 1237940040438301779522748495, 31345, 31345, 62688, 2475880078570760549831803036, [6]⟩,
⟨4437, 1237944761651863145618083854, 1237940039285380275972870157, 1237940040438301780579717135, 1425, 1425, 2850, 2475880078570760551945740316, [6]⟩,
⟨4437, 1237944761651863145618341903, 1237940039285380275972866061, 1237940040438301780580237329, 12218, 12218, 24436, 2475880078570760551946256414, [6]⟩,
⟨4437, 1237944761651863145618604048, 1237940039285380275973390351, 1237940040438301780580237329, 17810, 17810, 35619, 2475880078570760551946780704, [6]⟩,
⟨4437, 1237944761651863145634856974, 1237940039285380275989643277, 1237940040438301780596490255, 31345, 31345, 62688, 2475880078570760551979286556, [6]⟩,
⟨4437, 1237944761651863145634857040, 1237940039285380275989643343, 1237940040438301780596490321, 1425, 1425, 2850, 2475880078570760551979286688, [6]⟩,
⟨4437, 1237944761651863213263814669, 1237940039285380274899124237, 1237940040438301916944924685, 16924, 16924, 33848, 2475880078570760687237201946, [6]⟩,
⟨4437, 1237944761651863213263814735, 1237940039285380274899124301, 1237940040438301916944924753, 16924, 16924, 33848, 2475880078570760687237202078, [6]⟩,
⟨4437, 1237944761651863281983291406, 1237940039285380412338077709, 1237940040438301916944924687, 12995, 12995, 25990, 2475880078570760824676155420, [6]⟩,
⟨4437, 1237944761651867542590853134, 1237940039285384672945639437, 1237940040438306177552486415, 1425, 1425, 2850, 2475880078570769345891278876, [6]⟩,
⟨4437, 1237944761651867542590853200, 1237940039285384672945639503, 1237940040438306177552486481, 1425, 1425, 2850, 2475880078570769345891279008, [6]⟩,
⟨4437, 1237944761651867542591373328, 1237940039285384672946159631, 1237940040438306177553006609, 18503, 18503, 37003, 2475880078570769345892319264, [6]⟩,
⟨4437, 1237944761651867542607626254, 1237940039285384672962412557, 1237940040438306177569259535, 31345, 31345, 62688, 2475880078570769345924825116, [6]⟩,
⟨4437, 1237944761669877611773296652, 1237940039321409071918088203, 1237940040438301916944924685, 4276, 4276, 8550, 2475880078606789484256165912, [6]⟩,
⟨4437, 1237944761669877611773296654, 1237940039321409071918088205, 1237940040438301916944924687, 14420, 14420, 28840, 2475880078606789484256165916, [6]⟩,
⟨4437, 1237944761669877611773296718, 1237940039321409071918088269, 1237940040438301916944924751, 1425, 1425, 2850, 2475880078606789484256166044, [6]⟩,
⟨4437, 1237944761669877611773296720, 1237940039321409071918088271, 1237940040438301916944924753, 14420, 14420, 28840, 2475880078606789484256166048, [6]⟩,
⟨4437, 5071840345674569469131357159436, 5071840340952202986261711945741, 5071840340953355907766318792715, 1425, 1425, 2850, 10143680681904405972523423891480, [6]⟩,
⟨4437, 5071840345674569469131357163534, 5071840340952202986261711949837, 5071840340953355907766318796815, 1425, 1425, 2850, 10143680681904405972523423899676, [6]⟩,
⟨4437, 5071840345674569469132430905360, 5071840340952202986262785691663, 5071840340953355907767392538641, 1425, 1425, 2850, 10143680681904405972525571383328, [6]⟩,
⟨4437, 5071840345674569469132447678480, 5071840340952202986262802464783, 5071840340953355907767409311761, 1425, 1425, 2850, 10143680681904405972525604929568, [6]⟩,
⟨4437, 5071840345674569469268796112912, 5071840340952202986399150899215, 5071840340953355907903757746193, 2765, 2765, 5528, 10143680681904405972798301798432, [6]⟩,
⟨4437, 5071840345674569473529403670542, 5071840340952202990659758456845, 5071840340953355912164365303823, 1425, 1425, 2850, 10143680681904405981319516913692, [6]⟩,
⟨4437, 5071840345674569473529403674640, 5071840340952202990659758460943, 5071840340953355912164365307921, 1425, 1425, 2850, 10143680681904405981319516921888, [6]⟩,
⟨4437, 5071840345674587483598586118158, 5071840340952239015058730909709, 5071840340953355907903757746191, 4276, 4276, 8550, 10143680681904442001457881808924, [6]⟩,
⟨4437, 5071840345674587483598586118160, 5071840340952239015058730909711, 5071840340953355907903757746193, 10146, 10146, 20292, 10143680681904442001457881808928, [6]⟩,
⟨4437, 324519791598466012163430919700490, 1237940039285380274899124233, 5071840340952202986261711945739, 29919, 29919, 59838, 2475880078570760549798248468, [11]⟩,
⟨4437, 324519791598466012163430919704588, 1237940039285380274899128331, 5071840340952202986261711949837, 1425, 1425, 2850, 2475880078570760549798256664, [11]⟩,
⟨4437, 324519791598466012163431993442316, 1237940039285380275972866059, 5071840340952202986262785687565, 2851, 2851, 5700, 2475880078570760551945732120, [11]⟩,
⟨4437, 324519791598466012163431993446414, 1237940039285380275972870157, 5071840340952202986262785691663, 1425, 1425, 2850, 2475880078570760551945740316, [11]⟩,
⟨4437, 324519791598466012163499639177229, 1237940039285380274899124237, 5071840340952202986399150899213, 14420, 14420, 28840, 2475880078570760687237201946, [11]⟩,
⟨4437, 324519791598466012163499639439372, 1237940039285380274899648523, 5071840340952202986399150899213, 24220, 24220, 48440, 2475880078570760687237726232, [11]⟩,
⟨4437, 324519791598466012163499639439374, 1237940039285380274899648525, 5071840340952202986399150899215, 16924, 16924, 33848, 2475880078570760687237726236, [11]⟩,
⟨4437, 324519791598466012163568358653966, 1237940039285380412338077709, 5071840340952202986399150899215, 15587, 15587, 31172, 2475880078570760824676155420, [11]⟩,
⟨4437, 324519791598466012167828966211596, 1237940039285384672945635341, 5071840340952202990659758456843, 2851, 2851, 5700, 2475880078570769345891270680, [11]⟩,
⟨4437, 324519791598466012167828966215694, 1237940039285384672945639437, 5071840340952202990659758460943, 1425, 1425, 2850, 2475880078570769345891278876, [11]⟩,
⟨4437, 324519791598466012444906986930192, 1237940039285661750966353935, 5071840340952203267737779175441, 1425, 1425, 2850, 2475880078571323501932707872, [11]⟩,
⟨4437, 324519791598466012444974615887887, 1237940039285661749875834893, 5071840340952203267874127609873, 14420, 14420, 28840, 2475880078571323637190623262, [11]⟩,
⟨4437, 324519791598466012444974616150030, 1237940039285661749876359181, 5071840340952203267874127609871, 24220, 24220, 48440, 2475880078571323637191147548, [11]⟩,
⟨4437, 324519791598466012444974616150032, 1237940039285661749876359183, 5071840340952203267874127609873, 16924, 16924, 33848, 2475880078571323637191147552, [11]⟩,
⟨4437, 324519791598466012449303942922254, 1237940039285666147922345997, 5071840340952203272134735167503, 31345, 31345, 62688, 2475880078571332295844691996, [11]⟩,
⟨4437, 324519791598466012449303942926352, 1237940039285666147922350095, 5071840340952203272134735171601, 1425, 1425, 2850, 2475880078571332295844700192, [11]⟩,
⟨4437, 324519791598466030177829429182477, 1237940039285380274899124235, 5071840340952239015058730909711, 4794, 4794, 9586, 2475880078606789346817212442, [11]⟩,
⟨4437, 324519791598466030177829445959695, 1237940039285380274915901453, 5071840340952239015058747686929, 4794, 4794, 9586, 2475880078606789346850766878, [11]⟩,
⟨4437, 324519791598466048192227938664462, 1237940039321409071918088205, 5071840340952239015058730909711, 8635, 8635, 17270, 2475880078642818143836176412, [11]⟩,
⟨4437, 324519791598466048192227938668560, 1237940039321409071918092303, 5071840340952239015058730913809, 10644, 10644, 21286, 2475880078642818143836184608, [11]⟩,
⟨4437, 324519791598466048192227955441680, 1237940039321409071934865423, 5071840340952239015058747686929, 17810, 17810, 35619, 2475880078642818143869730848, [11]⟩,
⟨4437, 324519791598467165084935526547468, 1237940040438301779505971211, 5071840340953355907766318792717, 1425, 1425, 2850, 2475880080876603559011942424, [11]⟩,
⟨4437, 324519791598467165084935526551566, 1237940040438301779505975309, 5071840340953355907766318796815, 1425, 1425, 2850, 2475880080876603559011950620, [11]⟩,
⟨4437, 324519791598467165084936600289294, 1237940040438301780579713037, 5071840340953355907767392534543, 29919, 29919, 59838, 2475880080876603561159426076, [11]⟩,
⟨4437, 324519791598467165085004246286350, 1237940040438301779506495501, 5071840340953355907903757746191, 31345, 31345, 62688, 2475880080876603696451420188, [11]⟩,
⟨4437, 324519791598467165085004246286352, 1237940040438301779506495503, 5071840340953355907903757746193, 18435, 18435, 36870, 2475880080876603696451420192, [11]⟩,
⟨4437, 324519791598467165089333573058574, 1237940040438306177552482317, 5071840340953355912164365303823, 31345, 31345, 62688, 2475880080876612355104964636, [11]⟩,
⟨4437, 324519791598467165089333573062672, 1237940040438306177552486415, 5071840340953355912164365307921, 1425, 1425, 2850, 2475880080876612355104972832, [11]⟩,
⟨4437, 324519791598467165089333589835792, 1237940040438306177569259535, 5071840340953355912164382081041, 1425, 1425, 2850, 2475880080876612355138519072, [11]⟩,
⟨4501, 1237940039303394742128083023, 1237940039303394673408606286, 1237940039303394673425383504, 15672, 15672, 31344, 2475880078606789346817212574, [2]⟩,
⟨4501, 324519791598466030177829429186575, 1237940039303394673408610318, 5071840340952221000660221431824, 9974, 9974, 19947, 2475880078606789346817220638, [11]⟩,
⟨5124, 4722384497336874434572, 4722384497336874172427, 4722384497336874172493, 27071, 27071, 54140, 9444768994673748344856, [0]⟩,
⟨5124, 4722384497336874434574, 4722384497336874172429, 4722384497336874172495, 16924, 16924, 33848, 9444768994673748344860, [0]⟩,
⟨5124, 19347535498331403669733390, 19347535498331403669471245, 19347535498331403669471311, 27071, 27071, 54140, 38695070996662807338942492, [0]⟩,
⟨5124, 19347535498331403669733392, 19347535498331403669471247, 19347535498331403669471313, 15499, 15499, 30998, 38695070996662807338942496, [0]⟩,
⟨5124, 1237944761669877611773296652, 4722384497336874172427, 19347535498331403669471245, 4276, 4276, 8550, 9444768994673748344856, [9]⟩,
⟨5124, 1237944761669877611773296654, 4722384497336874172429, 19347535498331403669471247, 14420, 14420, 28840, 9444768994673748344860, [9]⟩,
⟨5124, 1237944761669877611773296718, 4722384497336874172493, 19347535498331403669471311, 1425, 1425, 2850, 9444768994673748344988, [9]⟩,
⟨5124, 1237944761669877611773296720, 4722384497336874172495, 19347535498331403669471313, 14420, 14420, 28840, 9444768994673748344992, [9]⟩,
⟨5124, 79228167236648834930418384910, 79228167236648834930418122765, 79228167236648834930418122831, 31345, 31345, 62688, 158456334473297669860836245532, [0]⟩,
⟨5124, 79228167236648834930418384912, 79228167236648834930418122767, 79228167236648834930418122833, 6780, 6780, 13558, 158456334473297669860836245536, [0]⟩,
⟨5124, 5071840345674587483598586118158, 5070602405635302103323686993933, 5070621748448415937390482292751, 4276, 4276, 8550, 10141204811270604206647373987868, [9]⟩,
⟨5124, 5071840345674587483598586118160, 5070602405635302103323686993935, 5070621748448415937390482292753, 10146, 10146, 20292, 10141204811270604206647373987872, [9]⟩,
⟨5125, 4722384497336874434574, 4722384497336874172429, 4722384497336874172495, 4965, 4965, 9930, 9444768994673748344860, [0]⟩,
⟨5125, 19347535498331403669733392, 19347535498331403669471247, 19347535498331403669471313, 15672, 15672, 31344, 38695070996662807338942496, [0]⟩,
⟨5125, 1237944761669877611773296654, 4722384497336874172429, 19347535498331403669471247, 5181, 5181, 10362, 9444768994673748344860, [9]⟩,
⟨5125, 1237944761669877611773296720, 4722384497336874172495, 19347535498331403669471313, 15672, 15672, 31344, 9444768994673748344992, [9]⟩,
⟨5141, 4722384497268154957837, 4722384497268154695694, 4722384497268155219980, 5181, 5181, 10362, 9444768994536309915674, []⟩,
⟨5141, 19347535498331334950256655, 19347535498331334949994510, 19347535498331334950518800, 15672, 15672, 31344, 38695070996662669900513310, []⟩,
⟨5141, 1237944761669877611773296654, 4722384497268154695694, 19347535498331334966771726, 18264, 18264, 36526, 9444768994536309391388, [2, 9]⟩,
⟨5141, 1237944761669877611773296720, 4722384497268171472976, 19347535498331334949994576, 18264, 18264, 36526, 9444768994536309391520, [2, 9]⟩,
⟨5141, 79228167236648834861698908175, 79228167236648834861698646030, 79228167236648834861699170320, 10146, 10146, 20292, 158456334473297669723397816350, []⟩,
⟨5141, 5071840345674587483598586118160, 5070602405635302103254984294416, 5070621748448415937321762816016, 10363, 10363, 20724, 10141204811270604206509935034400, [2, 9]⟩,
⟨5141, 324518553663149111280424175271949, 4722384497268154695690, 649037107321575838063580195848208, 17314, 17314, 34626, 649037107326298222560848350543898, []⟩,
⟨5141, 324518553663149111280424175276047, 4722384497268154699790, 649037107321575838063580195852304, 18176, 18176, 36352, 649037107326298222560848350552094, []⟩,
⟨5141, 324518553663149111280424192049167, 4722384497268171472910, 649037107321575838063580212625424, 15672, 15672, 31344, 649037107326298222560848384098334, []⟩,
⟨5188, 4722366482938364952589, 4722366482938364690444, 4722366482938364690510, 14420, 14420, 28840, 9444732965876729380890, [0]⟩,
⟨5188, 19347535480317005160251407, 19347535480317005159989262, 19347535480317005159989328, 14420, 14420, 28840, 38695070960634010319978526, [0]⟩,
⟨5188, 1237944761651863213263814669, 4722366482938364690444, 19347535480317005159989262, 16924, 16924, 33848, 9444732965876729380890, [9]⟩,
⟨5188, 1237944761651863213263814735, 4722366482938364690510, 19347535480317005159989328, 16924, 16924, 33848, 9444732965876729381022, [9]⟩,
⟨5188, 79228167236630820531908902927, 79228167236630820531908640782, 79228167236630820531908640848, 25646, 25646, 51291, 158456334473261641063817281566, [0]⟩,
⟨5188, 5071840345674569469200076636175, 5070602405635284088925177511950, 5070621748448397922991972810768, 25646, 25646, 51291, 10141204811270568177850355023902, [9]⟩,
⟨5189, 79228167236630820531908902927, 79228167236630820531908640782, 79228167236630820531908640848, 9974, 9974, 19947, 158456334473261641063817281566, [0]⟩,
⟨5189, 5071840345674569469200076636175, 5070602405635284088925177511950, 5070621748448397922991972810768, 15672, 15672, 31344, 10141204811270568177850355023902, [9]⟩,
⟨5200, 4722366482938364952589, 4722366482869645475852, 4722366482870719217678, 1943, 1943, 3886, 9444732965739290951706, [3]⟩,
⟨5200, 4722384497268154957837, 4722366482869645475852, 4722366487267691986958, 14161, 14161, 28322, 9444732965739290951706, [4]⟩,
⟨5200, 4722384497336874434574, 4722366482870719217678, 4722366487267691986958, 17183, 17183, 34366, 9444732965739290951708, [3, 4]⟩,
⟨5200, 19347535498331403669733392, 19347535480316937514516496, 19347535480321334487285776, 18694, 18694, 37388, 38695070960633872881549344, [3, 4]⟩,
⟨5200, 1237944761651863144544600077, 4722366482869645475852, 19347535480316936440774670, 12218, 12218, 24436, 9444732965739290951706, [9]⟩,
⟨5200, 1237944761651863145618341903, 4722366482870719217678, 19347535480316937514516496, 12218, 12218, 24436, 9444732965741438435358, [9]⟩,
⟨5200, 79228167236648834861698908175, 79228167236630820463189426190, 79228167236630824861235937296, 9196, 9196, 18392, 158456334473261640926378852382, [4]⟩,
⟨5200, 79228167236648834930418384912, 79228167236630820464263168016, 79228167236630824861235937296, 9498, 9498, 18996, 158456334473261640926378852384, [3, 4]⟩,
⟨5200, 324518553663149093266025666052109, 4722366482869645475852, 79228167236630820463189426190, 3024, 3024, 6046, 9444732965739290951706, [10]⟩,
⟨5200, 324519791603188378646300565176334, 19347535480316936440774670, 79228167236630820463189426190, 19127, 19127, 38252, 9444732965739290951708, [9, 10]⟩,
⟨5200, 324519791603188378646301638918160, 19347535480316937514516496, 79228167236630820464263168016, 432, 432, 864, 9444732965741438435360, [9, 10]⟩,
⟨5200, 324519791603188378650698611687440, 19347535480321334487285776, 79228167236630824861235937296, 12650, 12650, 25300, 9444732974535383973920, [9, 10]⟩,
⟨5204, 4722366482938364952589, 4722366482869645737997, 4722366483007084167181, 16406, 16406, 32812, 9444732965876729905178, []⟩,
⟨5204, 4722384497268154695690, 4722366482869645213705, 4722366487267691724811, 31345, 31345, 62688, 9444732965739290427412, [4]⟩,
⟨5204, 4722384497268154695756, 4722366482869645213771, 4722366487267691724877, 31345, 31345, 62688, 9444732965739290427544, [4]⟩,
⟨5204, 4722384497268155219982, 4722366482869645737997, 4722366487267692249103, 130, 130, 260, 9444732965739291475996, [4]⟩,
⟨5204, 4722384497336874434574, 4722366483007084167181, 4722366487267692249103, 1943, 1943, 3886, 9444732965876729905180, [4]⟩,
⟨5204, 19347535480317005160251407, 19347535480316936441036815, 19347535480317073879465999, 18350, 18350, 36698, 38695070960634010320502814, []⟩,
⟨5204, 19347535498331334950518800, 19347535480316936441036815, 19347535480321334487547921, 7125, 7125, 14248, 38695070960633872882073632, [4]⟩,
⟨5204, 1237944761651863144544342028, 4722366482869645217803, 19347535480316936440516621, 1425, 1425, 2850, 9444732965739290435608, [9]⟩,
⟨5204, 1237944761651863144544342094, 4722366482869645217869, 19347535480316936440516687, 31345, 31345, 62688, 9444732965739290435740, [9]⟩,
⟨5204, 1237944761651863144544862222, 4722366482869645737997, 19347535480316936441036815, 2851, 2851, 5700, 9444732965739291475996, [9]⟩,
⟨5204, 1237944761651863144561115148, 4722366482869661990923, 19347535480316936457289741, 31345, 31345, 62688, 9444732965739323981848, [9]⟩,
⟨5204, 1237944761651863144561115214, 4722366482869661990989, 19347535480316936457289807, 31345, 31345, 62688, 9444732965739323981980, [9]⟩,
⟨5204, 1237944761651863145618083854, 4722366482870718959629, 19347535480316937514258447, 1425, 1425, 2850, 9444732965741437919260, [9]⟩,
⟨5204, 1237944761651863145618604048, 4722366482870719479823, 19347535480316937514778641, 15672, 15672, 31344, 9444732965741438959648, [9]⟩,
⟨5204, 1237944761651863145634856974, 4722366482870735732749, 19347535480316937531031567, 31345, 31345, 62688, 9444732965741471465500, [9]⟩,
⟨5204, 1237944761651863145634857040, 4722366482870735732815, 19347535480316937531031633, 1425, 1425, 2850, 9444732965741471465632, [9]⟩,
⟨5204, 1237944761651863281983291406, 4722366483007084167181, 19347535480317073879465999, 12995, 12995, 25990, 9444732966014168334364, [9]⟩,
⟨5204, 1237944761651863281983291472, 4722366483007084167247, 19347535480317073879466065, 2138, 2138, 4275, 9444732966014168334496, [9]⟩,
⟨5204, 1237944761651867542590853134, 4722366487267691728909, 19347535480321334487027727, 1425, 1425, 2850, 9444732974535383457820, [9]⟩,
⟨5204, 1237944761651867542590853200, 4722366487267691728975, 19347535480321334487027793, 1425, 1425, 2850, 9444732974535383457952, [9]⟩,
⟨5204, 1237944761651867542591373328, 4722366487267692249103, 19347535480321334487547921, 14292, 14292, 28582, 9444732974535384498208, [9]⟩,
⟨5204, 1237944761651867542607626254, 4722366487267708502029, 19347535480321334503800847, 31345, 31345, 62688, 9444732974535417004060, [9]⟩,
⟨5204, 79228167236630820531908902927, 79228167236630820463189688335, 79228167236630820600628117519, 15672, 15672, 31344, 158456334473261641063817805854, []⟩,
⟨5204, 79228167236648834861698646094, 79228167236630820463189164109, 79228167236630824861235675215, 1425, 1425, 2850, 158456334473261640926378328220, [4]⟩,
⟨5204, 79228167236648834861698650126, 79228167236630820463189168141, 79228167236630824861235679247, 1425, 1425, 2850, 158456334473261640926378336284, [4]⟩,
⟨5204, 79228167236648834861699170320, 79228167236630820463189688335, 79228167236630824861236199441, 15672, 15672, 31344, 158456334473261640926379376672, [4]⟩,
⟨5204, 79228167236648834861715423246, 79228167236630820463205941261, 79228167236630824861252452367, 1425, 1425, 2850, 158456334473261640926411882524, [4]⟩,
⟨5204, 79228167236648834861715423312, 79228167236630820463205941327, 79228167236630824861252452433, 1425, 1425, 2850, 158456334473261640926411882656, [4]⟩,
⟨5204, 79228167236648834930418384912, 79228167236630820600628117519, 79228167236630824861236199441, 15672, 15672, 31344, 158456334473261641063817805856, [4]⟩,
⟨5204, 5070602405635302103254967517196, 5070602405635284088856458035211, 5070602405635284093254504546317, 29919, 29919, 59838, 10141204811270568177712916070424, [4]⟩,
⟨5204, 5070602405635302103254984294414, 5070602405635284088856474812429, 5070602405635284093254521323535, 31345, 31345, 62688, 10141204811270568177712949624860, [4]⟩,
⟨5204, 5070621748448415937321779593232, 5070621748448397922923270111247, 5070621748448397927321316622353, 1425, 1425, 2850, 10141243496896795845846540222496, [4]⟩,
⟨5204, 5071840345674569469131357159436, 5070602405635284088856458035211, 5070621748448397922923253334029, 1425, 1425, 2850, 10141204811270568177712916070424, [9]⟩,
⟨5204, 5071840345674569469131357163534, 5070602405635284088856458039309, 5070621748448397922923253338127, 1425, 1425, 2850, 10141204811270568177712916078620, [9]⟩,
⟨5204, 5071840345674569469132430905360, 5070602405635284088857531781135, 5070621748448397922924327079953, 1425, 1425, 2850, 10141204811270568177715063562272, [9]⟩,
⟨5204, 5071840345674569469132447678480, 5070602405635284088857548554255, 5070621748448397922924343853073, 1425, 1425, 2850, 10141204811270568177715097108512, [9]⟩,
⟨5204, 5071840345674569469268796112912, 5070602405635284088993896988687, 5070621748448397923060692287505, 10600, 10600, 21200, 10141204811270568177987793977376, [9]⟩,
⟨5204, 5071840345674569473529403670542, 5070602405635284093254504546317, 5070621748448397927321299845135, 1425, 1425, 2850, 10141204811270568186509009092636, [9]⟩,
⟨5204, 5071840345674569473529403674640, 5070602405635284093254504550415, 5070621748448397927321299849233, 1425, 1425, 2850, 10141204811270568186509009100832, [9]⟩,
⟨5204, 5149830568149566440848511467534, 5149830568149548426450001985549, 5149830568149548430848048496655, 2851, 2851, 5700, 10299661136299096852900003971100, [4]⟩,
⟨5204, 5149830568149566440848511471632, 5149830568149548426450001989647, 5149830568149548430848048500753, 1425, 1425, 2850, 10299661136299096852900003979296, [4]⟩,
⟨5204, 5149830568149566440848528244752, 5149830568149548426450018762767, 5149830568149548430848065273873, 1425, 1425, 2850, 10299661136299096852900037525536, [4]⟩,
⟨5204, 324518553663149093266025666052109, 4722366482869645737997, 649037107321575820049181686366221, 11959, 11959, 23918, 649037107326298186532051332104218, []⟩,
⟨5204, 324518553663149093266026739793935, 4722366482870719479823, 649037107321575820049182760108047, 15672, 15672, 31344, 649037107326298186532053479587870, []⟩,
⟨5204, 324518553663149093270423712563215, 4722366487267692249103, 649037107321575820053579732877327, 14981, 14981, 29962, 649037107326298186540847425126430, []⟩,
⟨5204, 324519791603188378646300565176332, 19347535480316936440512589, 79228167236630820463189164043, 8550, 8550, 17098, 9444732965739290427416, [0, 9, 10]⟩,
⟨5204, 324519791603188378646300565176334, 19347535480316936441036815, 649037107321575820049181686366221, 3024, 3024, 6046, 649037107326298186532051332104220, [9]⟩,
⟨5204, 324519791603188378646301638918160, 19347535480316937514778641, 649037107321575820049182760108047, 15672, 15672, 31344, 649037107326298186532053479587872, [9]⟩,
⟨5204, 649037107321575838063580195848206, 649037107321575820049181686366221, 649037107321575820053579732877327, 16364, 16364, 32726, 1298074214643151640098363372732444, [4]⟩,
⟨5204, 649037107321575838063580195852304, 649037107321575820049181686370319, 649037107321575820053579732881425, 2138, 2138, 4275, 1298074214643151640098363372740640, [4]⟩,
⟨5204, 649037107321575838063580212625424, 649037107321575820049181703143439, 649037107321575820053579749654545, 13881, 13881, 27762, 1298074214643151640098363406286880, [4]⟩,
⟨5205, 4722384497268154695690, 4722366482869645213705, 4722366487267691724811, 1425, 1425, 2850, 9444732965739290427412, [4]⟩,
⟨5205, 4722384497268154695756, 4722366482869645213773, 4722366487267691724875, 1425, 1425, 2850, 9444732965739290427544, [4]⟩,
⟨5205, 4722384497268154699788, 4722366482869645217805, 4722366487267691728907, 1425, 1425, 2850, 9444732965739290435608, [4]⟩,
⟨5205, 4722384497268154699854, 4722366482869645217869, 4722366487267691728975, 1425, 1425, 2850, 9444732965739290435740, [4]⟩,
⟨5205, 4722384497268154957837, 4722366482869645737997, 4722366487267691724813, 13427, 13427, 26854, 9444732965739290951706, [4]⟩,
⟨5205, 4722384497268155219982, 4722366482869645737997, 4722366487267692249103, 19471, 19471, 38942, 9444732965739291475996, [4]⟩,
⟨5205, 4722384497268171472908, 4722366482869661990923, 4722366487267708502029, 1425, 1425, 2850, 9444732965739323981848, [4]⟩,
⟨5205, 4722384497268171472974, 4722366482869661990989, 4722366487267708502095, 1425, 1425, 2850, 9444732965739323981980, [4]⟩,
⟨5205, 4722384497336874434572, 4722366483007084167179, 4722366487267692249101, 5699, 5699, 11398, 9444732965876729905176, [4]⟩,
⟨5205, 4722384497336874434574, 4722366483007084167181, 4722366487267692249103, 17917, 17917, 35834, 9444732965876729905180, [4]⟩,
⟨5205, 19347535498331334949994508, 19347535480316936440512523, 19347535480321334487023629, 1425, 1425, 2850, 38695070960633872881025048, [4]⟩,
⟨5205, 19347535498331334949994574, 19347535480316936440512589, 19347535480321334487023695, 4276, 4276, 8550, 38695070960633872881025180, [4]⟩,
⟨5205, 19347535498331334949998606, 19347535480316936440516621, 19347535480321334487027727, 1425, 1425, 2850, 38695070960633872881033244, [4]⟩,
⟨5205, 19347535498331334949998672, 19347535480316936440516687, 19347535480321334487027793, 1425, 1425, 2850, 38695070960633872881033376, [4]⟩,
⟨5205, 19347535498331334950256655, 19347535480316936440512525, 19347535480321334487547921, 11959, 11959, 23918, 38695070960633872881549342, [4]⟩,
⟨5205, 19347535498331334950518800, 19347535480316936441036815, 19347535480321334487547921, 4749, 4749, 9498, 38695070960633872882073632, [4]⟩,
⟨5205, 19347535498331334966771726, 19347535480316936457289741, 19347535480321334503800847, 1425, 1425, 2850, 38695070960633872914579484, [4]⟩,
⟨5205, 19347535498331334966771792, 19347535480316936457289807, 19347535480321334503800913, 1425, 1425, 2850, 38695070960633872914579616, [4]⟩,
⟨5205, 19347535498331403669733390, 19347535480317073879465997, 19347535480321334487547919, 5699, 5699, 11398, 38695070960634010320502812, [4]⟩,
⟨5205, 1237944761651863144544337930, 4722366482869645213707, 19347535480316936440512521, 1425, 1425, 2850, 9444732965739290427412, [9]⟩,
⟨5205, 1237944761651863144544337996, 4722366482869645213773, 19347535480316936440512587, 1425, 1425, 2850, 9444732965739290427544, [9]⟩,
⟨5205, 1237944761651863144544342028, 4722366482869645217803, 19347535480316936440516621, 31345, 31345, 62688, 9444732965739290435608, [9]⟩,
⟨5205, 1237944761651863144544342094, 4722366482869645217869, 19347535480316936440516687, 1425, 1425, 2850, 9444732965739290435740, [9]⟩,
⟨5205, 1237944761651863144544600077, 4722366482869645737997, 19347535480316936440512525, 15758, 15758, 31516, 9444732965739290951706, [9]⟩,
⟨5205, 1237944761651863144544862222, 4722366482869645737997, 19347535480316936441036815, 27242, 27242, 54484, 9444732965739291475996, [9]⟩,
⟨5205, 1237944761651863144561115148, 4722366482869661990923, 19347535480316936457289741, 1425, 1425, 2850, 9444732965739323981848, [9]⟩,
⟨5205, 1237944761651863144561115214, 4722366482869661990989, 19347535480316936457289807, 1425, 1425, 2850, 9444732965739323981980, [9]⟩,
⟨5205, 1237944761651863145618079756, 4722366482870718955531, 19347535480316937514254349, 1425, 1425, 2850, 9444732965741437911064, [9]⟩,
⟨5205, 1237944761651863145618079822, 4722366482870718955597, 19347535480316937514254415, 1425, 1425, 2850, 9444732965741437911196, [9]⟩,
⟨5205, 1237944761651863145618083920, 4722366482870718959695, 19347535480316937514258513, 1425, 1425, 2850, 9444732965741437919392, [9]⟩,
⟨5205, 1237944761651863145618341903, 4722366482870718955533, 19347535480316937514778641, 15758, 15758, 31516, 9444732965741438435358, [9]⟩,
⟨5205, 1237944761651863281983291406, 4722366483007084167181, 19347535480317073879465999, 10189, 10189, 20378, 9444732966014168334364, [9]⟩,
⟨5205, 1237944761651863281983291472, 4722366483007084167247, 19347535480317073879466065, 17810, 17810, 35619, 9444732966014168334496, [9]⟩,
⟨5205, 1237944761651867542590849036, 4722366487267691724811, 19347535480321334487023629, 1425, 1425, 2850, 9444732974535383449624, [9]⟩,
⟨5205, 1237944761651867542590849102, 4722366487267691724877, 19347535480321334487023695, 1425, 1425, 2850, 9444732974535383449756, [9]⟩,
⟨5205, 1237944761651867542590853134, 4722366487267691728909, 19347535480321334487027727, 31345, 31345, 62688, 9444732974535383457820, [9]⟩,
⟨5205, 1237944761651867542591111183, 4722366487267691724813, 19347535480321334487547921, 6649, 6649, 13298, 9444732974535383973918, [9]⟩,
⟨5205, 1237944761651867542607626254, 4722366487267708502029, 19347535480321334503800847, 1425, 1425, 2850, 9444732974535417004060, [9]⟩,
⟨5205, 1237944761651867542607626320, 4722366487267708502095, 19347535480321334503800913, 1425, 1425, 2850, 9444732974535417004192, [9]⟩,
⟨5205, 79228167236648834861698646028, 79228167236630820463189164043, 79228167236630824861235675149, 1425, 1425, 2850, 158456334473261640926378328088, [4]⟩,
⟨5205, 79228167236648834861698650192, 79228167236630820463189168207, 79228167236630824861235679313, 1425, 1425, 2850, 158456334473261640926378336416, [4]⟩,
⟨5205, 79228167236648834861698908175, 79228167236630820463189164045, 79228167236630824861236199441, 13427, 13427, 26854, 158456334473261640926378852382, [4]⟩,
⟨5205, 79228167236648834930418384910, 79228167236630820600628117517, 79228167236630824861236199439, 1425, 1425, 2850, 158456334473261641063817805852, [4]⟩,
⟨5205, 79228167236648834930418384912, 79228167236630820600628117519, 79228167236630824861236199441, 17917, 17917, 35834, 158456334473261641063817805856, [4]⟩,
⟨5205, 5070602405635302103254967517196, 5070602405635284088856458035213, 5070602405635284093254504546315, 2851, 2851, 5700, 10141204811270568177712916070424, [4]⟩,
⟨5205, 5070602405635302103254967521294, 5070602405635284088856458039309, 5070602405635284093254504550415, 1425, 1425, 2850, 10141204811270568177712916078620, [4]⟩,
⟨5205, 5070602405635302103254984294414, 5070602405635284088856474812429, 5070602405635284093254521323535, 1425, 1425, 2850, 10141204811270568177712949624860, [4]⟩,
⟨5205, 5070621748448415937321762816014, 5070621748448397922923253334029, 5070621748448397927321299845135, 1425, 1425, 2850, 10141243496896795845846506668060, [4]⟩,
⟨5205, 5070621748448415937321762820112, 5070621748448397922923253338127, 5070621748448397927321299849233, 1425, 1425, 2850, 10141243496896795845846506676256, [4]⟩,
⟨5205, 5071840345674569469131357163534, 5070602405635284088856458039309, 5070621748448397922923253338127, 31345, 31345, 62688, 10141204811270568177712916078620, [9]⟩,
⟨5205, 5071840345674569469131373936654, 5070602405635284088856474812429, 5070621748448397922923270111247, 1425, 1425, 2850, 10141204811270568177712949624860, [9]⟩,
⟨5205, 5071840345674569469132430901262, 5070602405635284088857531777037, 5070621748448397922924327075855, 1425, 1425, 2850, 10141204811270568177715063554076, [9]⟩,
⟨5205, 5071840345674569469268796112912, 5070602405635284088993896988687, 5070621748448397923060692287505, 16947, 16947, 33892, 10141204811270568177987793977376, [9]⟩,
⟨5205, 5071840345674569473529420447760, 5070602405635284093254521323535, 5070621748448397927321316622353, 1425, 1425, 2850, 10141204811270568186509042647072, [9]⟩,
⟨5205, 5149830568149566440848511467534, 5149830568149548426450001985549, 5149830568149548430848048496655, 29919, 29919, 59838, 10299661136299096852900003971100, [4]⟩,
⟨5205, 324518553663149111280424175271949, 4722366482869645213707, 649037107321575820053579732877327, 1900, 1900, 3800, 649037107326298186532051331579930, [4]⟩,
⟨5205, 324518553663149111280424175276047, 4722366482869645217805, 649037107321575820053579732881425, 1038, 1038, 2074, 649037107326298186532051331588126, [4]⟩,
⟨5205, 324519791603188378646300565176332, 19347535480316936441036813, 649037107321575820049181686366219, 22797, 22797, 45592, 649037107326298186532051332104216, [9]⟩,
⟨5205, 324519791603188378646300565176334, 19347535480316936441036815, 649037107321575820049181686366221, 15587, 15587, 31172, 649037107326298186532051332104220, [9]⟩,
⟨5205, 324519791603188378646301638918158, 19347535480316937514778639, 649037107321575820049182760108045, 1425, 1425, 2850, 649037107326298186532053479587868, [9]⟩,
⟨5205, 324519791603188378646301638918160, 19347535480316937514778641, 649037107321575820049182760108047, 15587, 15587, 31172, 649037107326298186532053479587872, [9]⟩,
⟨5205, 324519791603188378650698611687438, 19347535480321334487547917, 649037107321575820053579732877327, 31345, 31345, 62688, 649037107326298186540847425126428, [9]⟩,
⟨5205, 324519791603188378650698611687440, 19347535480321334487547921, 649037107321575820053579732877327, 7987, 7987, 15974, 649037107326298186540847425126432, [9]⟩,
⟨5205, 649037107321575838063580195848206, 649037107321575820049181686366221, 649037107321575820053579732877327, 16406, 16406, 32812, 1298074214643151640098363372732444, [4]⟩,
⟨5205, 649037107321575838063580195852304, 649037107321575820049181686370319, 649037107321575820053579732881425, 17810, 17810, 35619, 1298074214643151640098363372740640, [4]⟩,
⟨5205, 649037107321575838063580212625424, 649037107321575820049181703143439, 649037107321575820053579749654545, 13666, 13666, 27330, 1298074214643151640098363406286880, [4]⟩,
⟨5221, 79228167236630820531908902927, 79228167236630820531908640782, 79228167236630820531908640848, 15672, 15672, 31344, 158456334473261641063817281566, [0]⟩,
⟨5221, 5071840345674569469200076636175, 5070602405635284088925177511950, 5070621748448397922991972810768, 9974, 9974, 19947, 10141204811270568177850355023902, [9]⟩,
⟨5376, 4722384497336874434572, 18014467229220875, 73804990762067427341, 5699, 5699, 11398, 36028934458441752, [7]⟩,
⟨5376, 4722384497336874434574, 18014467229220877, 73804990762067427343, 17917, 17917, 35834, 36028934458441756, [7]⟩,
⟨5376, 19347535498331403669733390, 19342813131848534024519693, 19342886918824828862726159, 5699, 5699, 11398, 38685626263697068049039388, [7]⟩,
⟨5376, 79228167236648834930418384910, 79228162514282352060773171213, 79228162588069328355611377679, 1425, 1425, 2850, 158456325028564704121546342428, [7]⟩,
⟨5376, 79228167236648834930418384912, 79228162514282352060773171215, 79228162588069328355611377681, 17917, 17917, 35834, 158456325028564704121546342432, [7]⟩,
⟨5376, 324518553658426744797623249797132, 18014467229220875, 79228162514282352060773171213, 25645, 25645, 51290, 36028934458441752, [10]⟩,
⟨5376, 324518553658426744797623249797134, 18014467229220877, 79228162514282352060773171215, 13427, 13427, 26854, 36028934458441756, [10]⟩,
⟨5376, 324518553658500531773918088003598, 73804990762067427341, 79228162588069328355611377679, 1425, 1425, 2850, 147609981524134854684, [10]⟩,
⟨5376, 324518553658500531773918088003600, 73804990762067427343, 79228162588069328355611377681, 13427, 13427, 26854, 147609981524134854688, [10]⟩,
⟨5376, 324518553960658199701280543473678, 302231472918124522897421, 79228464745737255718066847759, 25645, 25645, 51290, 604462945836249045794844, [10]⟩,
⟨5376, 324518553960658199701280543473680, 302231472918124522897423, 79228464745737255718066847761, 9845, 9845, 19688, 604462945836249045794848, [10]⟩,
⟨5377, 4722384497336874434574, 18014467229220877, 73804990762067427343, 1943, 1943, 3886, 36028934458441756, [7]⟩,
⟨5377, 79228167236648834930418384912, 79228162514282352060773171215, 79228162588069328355611377681, 15672, 15672, 31344, 158456325028564704121546342432, [7]⟩,
⟨5377, 324518553658426744797623249797134, 18014467229220877, 79228162514282352060773171215, 10363, 10363, 20724, 36028934458441756, [10]⟩,
⟨5377, 324518553658500531773918088003600, 73804990762067427343, 79228162588069328355611377681, 15672, 15672, 31344, 147609981524134854688, [10]⟩,
⟨5381, 4722384497336874434574, 18014467228958798, 73804990762067165198, 17183, 17183, 34366, 36028934457917468, [0, 7]⟩,
⟨5381, 19347535498331403669733392, 19342813131848534024257616, 19342886918824828862464016, 18694, 18694, 37388, 38685626263697068048515104, [0, 7]⟩,
⟨5381, 1237940039303394742128082957, 18014467228958730, 2475880078588775017027207184, 2031, 2031, 4060, 2475880078606789484256165914, []⟩,
⟨5381, 1237940039303394742128083023, 18014467228958798, 2475880078588775017027207248, 15672, 15672, 31344, 2475880078606789484256166046, []⟩,
⟨5381, 79228167236648834930418384912, 79228162514282352060772909136, 79228162588069328355611115536, 9498, 9498, 18996, 158456325028564704121545818144, [0, 7]⟩,
⟨5381, 5071840340952221000728940904463, 5070602400912935620454041780238, 5073078280991506381003840028688, 7210, 7210, 14420, 10143680681904442001457881808926, []⟩,
⟨5381, 324518553658426744797623249534989, 18014467228958730, 649037107316853471580779270111248, 5397, 5397, 10794, 649037107316853489595246499069978, []⟩,
⟨5381, 324518553658500531773918087741455, 73804990762067165198, 649037107316927258557074108317712, 15672, 15672, 31344, 649037107317001063547836175482910, []⟩,
⟨5381, 324518553960658199701280543211535, 302231472918124522635278, 649037107619084926484436563787792, 15758, 15758, 31516, 649037107921316399402561086423070, []⟩,
⟨5392, 4722384497268154957837, 18014398509744140, 73804990693347950606, 13427, 13427, 26854, 36028797019488282, [7]⟩,
⟨5392, 19347535498331334950256655, 19342813131848465305042958, 19342886918824760143249424, 19667, 19667, 39332, 38685626263696930610085918, [7]⟩,
⟨5392, 79228167236648834861698908175, 79228162514282351992053694478, 79228162588069328286891900944, 13427, 13427, 26854, 158456325028564703984107388958, [7]⟩,
⟨5392, 324518553658426744797554530320397, 18014398509744140, 79228162514282351992053694478, 17917, 17917, 35834, 36028797019488282, [10]⟩,
⟨5392, 324518553658500531773849368526863, 73804990693347950606, 79228162588069328286891900944, 17917, 17917, 35834, 147609981386695901214, [10]⟩,
⟨5392, 324518553960658199701211823996943, 302231472918055803420686, 79228464745737255649347371024, 22322, 22322, 44642, 604462945836111606841374, [10]⟩,
⟨5393, 19347535498331334950256655, 19342813131848465305042958, 19342886918824760143249424, 7708, 7708, 15414, 38685626263696930610085918, [7]⟩,
⟨5393, 324518553960658199701211823996943, 302231472918055803420686, 79228464745737255649347371024, 15672, 15672, 31344, 604462945836111606841374, [10]⟩,
⟨5396, 73804990762067165196, 73804990693347688459, 73804990693364465677, 1425, 1425, 2850, 147609981386695376920, [2]⟩,
⟨5396, 4722384497268154695690, 18014398509481993, 73804990693347688459, 1425, 1425, 2850, 36028797018963988, [7]⟩,
⟨5396, 4722384497268154695756, 18014398509482059, 73804990693347688525, 1425, 1425, 2850, 36028797018964120, [7]⟩,
⟨5396, 4722384497268154699788, 18014398509486091, 73804990693347692557, 1425, 1425, 2850, 36028797018972184, [7]⟩,
⟨5396, 4722384497268154699854, 18014398509486157, 73804990693347692623, 1425, 1425, 2850, 36028797018972316, [7]⟩,
⟨5396, 4722384497268155219982, 18014398510006285, 73804990693348212751, 19471, 19471, 38942, 36028797020012572, [7]⟩,
⟨5396, 4722384497268171472908, 18014398526259211, 73804990693364465677, 1425, 1425, 2850, 36028797052518424, [7]⟩,
⟨5396, 4722384497268171472974, 18014398526259277, 73804990693364465743, 1425, 1425, 2850, 36028797052518556, [7]⟩,
⟨5396, 302231472918124522635276, 302231472918055803158539, 302231472918055819935757, 1425, 1425, 2850, 604462945836111606317080, [2]⟩,
⟨5396, 302231472918124522635342, 302231472918055803158605, 302231472918055819935823, 1425, 1425, 2850, 604462945836111606317212, [2]⟩,
⟨5396, 19342813131848534024257548, 19342813131848465304780811, 19342813131848465321558029, 29919, 29919, 59838, 38685626263696930609561624, [2]⟩,
⟨5396, 19342886918824828862464014, 19342886918824760142987277, 19342886918824760159764495, 29919, 29919, 59838, 38685773837649520285974556, [2]⟩,
⟨5396, 19342886918824828862464080, 19342886918824760142987343, 19342886918824760159764561, 1425, 1425, 2850, 38685773837649520285974688, [2]⟩,
⟨5396, 19347535498331334949994508, 19342813131848465304780811, 19342886918824760142987277, 1425, 1425, 2850, 38685626263696930609561624, [7]⟩,
⟨5396, 19347535498331334949994574, 19342813131848465304780877, 19342886918824760142987343, 4276, 4276, 8550, 38685626263696930609561756, [7]⟩,
⟨5396, 19347535498331334949998606, 19342813131848465304784909, 19342886918824760142991375, 1425, 1425, 2850, 38685626263696930609569820, [7]⟩,
⟨5396, 19347535498331334949998672, 19342813131848465304784975, 19342886918824760142991441, 1425, 1425, 2850, 38685626263696930609569952, [7]⟩,
⟨5396, 19347535498331334950518800, 19342813131848465305305103, 19342886918824760143511569, 12585, 12585, 25170, 38685626263696930610610208, [7]⟩,
⟨5396, 19347535498331334966771726, 19342813131848465321558029, 19342886918824760159764495, 1425, 1425, 2850, 38685626263696930643116060, [7]⟩,
⟨5396, 19347535498331334966771792, 19342813131848465321558095, 19342886918824760159764561, 1425, 1425, 2850, 38685626263696930643116192, [7]⟩,
⟨5396, 19645044586752191317934160, 19645044586752122598457423, 19645044586752122615234641, 1425, 1425, 2850, 39290089173504245196914848, [2]⟩,
⟨5396, 2475880078588775017027207182, 2475880078588774948307730445, 2475880078588774948324507663, 17055, 17055, 34108, 4951760157177549896615460892, [2]⟩,
⟨5396, 2475880078588775017027207248, 2475880078588774948307730511, 2475880078588774948324507729, 10600, 10600, 21200, 4951760157177549896615461024, [2]⟩,
⟨5396, 79228162514282352060772909068, 79228162514282351992053432331, 79228162514282351992070209549, 1425, 1425, 2850, 158456325028564703984106864664, [2]⟩,
⟨5396, 79228162514282352060772909134, 79228162514282351992053432397, 79228162514282351992070209615, 31345, 31345, 62688, 158456325028564703984106864796, [2]⟩,
⟨5396, 79228162588069328355611115534, 79228162588069328286891638797, 79228162588069328286908416015, 29919, 29919, 59838, 158456325176138656573783277596, [2]⟩,
⟨5396, 79228162588069328355611115600, 79228162588069328286891638863, 79228162588069328286908416081, 1425, 1425, 2850, 158456325176138656573783277728, [2]⟩,
⟨5396, 79228167236648834861698646028, 79228162514282351992053432331, 79228162588069328286891638797, 1425, 1425, 2850, 158456325028564703984106864664, [7]⟩,
⟨5396, 79228167236648834861698650192, 79228162514282351992053436495, 79228162588069328286891642961, 1425, 1425, 2850, 158456325028564703984106872992, [7]⟩,
⟨5396, 79228167236648834861699170320, 79228162514282351992053956623, 79228162588069328286892163089, 2138, 2138, 4275, 158456325028564703984107913248, [7]⟩,
⟨5396, 79228464745737255718066585614, 79228464745737255649347108877, 79228464745737255649363886095, 1425, 1425, 2850, 158456929491474511298694217756, [2]⟩,
⟨5396, 79228464745737255718066585680, 79228464745737255649347108943, 79228464745737255649363886161, 1425, 1425, 2850, 158456929491474511298694217888, [2]⟩,
⟨5396, 5070602400912935620454041780236, 5070602400912935620385322303499, 5070602400912935620385339080717, 1425, 1425, 2850, 10141204801825871240770644607000, [2]⟩,
⟨5396, 5070602400986722596748879986702, 5070602400986722596680160509965, 5070602400986722596680177287183, 1425, 1425, 2850, 10141204801973445193360321019932, [2]⟩,
⟨5396, 5070602405635302103254967517196, 5070602400912935620385322303499, 5070602400986722596680160509965, 2851, 2851, 5700, 10141204801825871240770644607000, [7]⟩,
⟨5396, 5070602405635302103254967521294, 5070602400912935620385322307597, 5070602400986722596680160514063, 1425, 1425, 2850, 10141204801825871240770644615196, [7]⟩,
⟨5396, 5070602405635302103254984294414, 5070602400912935620385339080717, 5070602400986722596680177287183, 1425, 1425, 2850, 10141204801825871240770678161436, [7]⟩,
⟨5396, 5070602703144390524111335456782, 5070602703144390524042615980045, 5070602703144390524042632757263, 1425, 1425, 2850, 10141205406288781048085231960092, [2]⟩,
⟨5396, 5070621743726049454520837079054, 5070621743726049454452117602317, 5070621743726049454452134379535, 1425, 1425, 2850, 10141243487452098908904235204636, [2]⟩,
⟨5396, 5070621748448415937321762816014, 5070621743726049454452117602317, 5070621743799836430746955808783, 1425, 1425, 2850, 10141243487452098908904235204636, [7]⟩,
⟨5396, 5070621748448415937321762820112, 5070621743726049454452117606415, 5070621743799836430746955812881, 1425, 1425, 2850, 10141243487452098908904235212832, [7]⟩,
⟨5396, 5073078280991506381003840028688, 5073078280991506380935120551951, 5073078280991506380935137329169, 2138, 2138, 4275, 10146156561983012761870241103904, [2]⟩,
⟨5396, 5149830563427199958047585730574, 5149830563427199957978866253837, 5149830563427199957978883031055, 1425, 1425, 2850, 10299661126854399915957732507676, [2]⟩,
⟨5396, 5149830563500986934342423937040, 5149830563500986934273704460303, 5149830563500986934273721237521, 1425, 1425, 2850, 10299661127001973868547408920608, [2]⟩,
⟨5396, 5149830568149566440848511467534, 5149830563427199957978866253837, 5149830563500986934273704460303, 29919, 29919, 59838, 10299661126854399915957732507676, [7]⟩,
⟨5396, 5149830865658654861704879407120, 5149830865658654861636159930383, 5149830865658654861636176707601, 1425, 1425, 2850, 10299661731317309723272319860768, [2]⟩,
⟨5396, 324518553658426744797554530320397, 18014398510006285, 649037107316853471580710550634509, 648, 648, 1296, 649037107316853489595109060640794, []⟩,
⟨5396, 324518553658426744797623249797134, 18014398510006285, 649037107316853471580710567411727, 11225, 11225, 22450, 649037107316853489595109060640796, [2]⟩,
⟨5396, 324518553658500531773849368526863, 73804990693348212751, 649037107316927258557005388840975, 11874, 11874, 23746, 649037107317001063547698737053726, []⟩,
⟨5396, 324518553960658199701211823996943, 302231472918055803682831, 649037107619084926484367844311055, 15672, 15672, 31344, 649037107921316399402423647993886, []⟩,
⟨5396, 324518553960658199701280543473680, 302231472918055803682831, 649037107619084926484367861088273, 15672, 15672, 31344, 649037107921316399402423647993888, [2]⟩,
⟨5396, 324519791598466030177829429182477, 2475880078588774948307730445, 649037107316853471580710550634509, 14292, 14292, 28582, 649039583196932060355658858364954, []⟩,
⟨5396, 324519791598466030177829429186575, 2475880078588774948307734543, 649037107316853471580710550638607, 15672, 15672, 31344, 649039583196932060355658858373150, []⟩,
⟨5396, 324519791598466030177829445959695, 2475880078588774948324507663, 649037107316853471580710567411727, 14292, 14292, 28582, 649039583196932060355658891919390, []⟩,
⟨5396, 324519791603188396660699074400272, 2475880078588774948307734543, 649037107316927258557005388845073, 15672, 15672, 31344, 649039583196932060355658858373152, [7]⟩,
⟨5396, 649037107316927258557074108317712, 649037107316927258557005388840975, 649037107316927258557005405618193, 3067, 3067, 6132, 1298074214633854517114010777681952, [2]⟩,
⟨5396, 649037107321575838063580195848206, 649037107316853471580710550634509, 649037107316927258557005388840975, 16406, 16406, 32812, 1298074214633706943161421101269020, [7]⟩,
⟨5396, 649037107321575838063580195852304, 649037107316853471580710550638607, 649037107316927258557005388845073, 15672, 15672, 31344, 1298074214633706943161421101277216, [7]⟩,
⟨5396, 649037107321575838063580212625424, 649037107316853471580710567411727, 649037107316927258557005405618193, 5830, 5830, 11658, 1298074214633706943161421134823456, [7]⟩,
⟨5396, 649037107619084926484436563787792, 649037107619084926484367844311055, 649037107619084926484367861088273, 15672, 15672, 31344, 1298074215238169852968735688622112, [2]⟩,
⟨5397, 18014467228958730, 18014398509481991, 18014398526259213, 1425, 1425, 2850, 36028797018963988, [2]⟩,
⟨5397, 18014467228958796, 18014398509482061, 18014398526259275, 1425, 1425, 2850, 36028797018964120, [2]⟩,
⟨5397, 73804990762067165262, 73804990693347688525, 73804990693364465743, 1425, 1425, 2850, 147609981386695377052, [2]⟩,
⟨5397, 4722384497268154695690, 18014398509481991, 73804990693347688461, 31345, 31345, 62688, 36028797018963988, [7]⟩,
⟨5397, 4722384497268154695756, 18014398509482059, 73804990693347688525, 31345, 31345, 62688, 36028797018964120, [7]⟩,
⟨5397, 4722384497268154957837, 18014398510006285, 73804990693347688461, 11139, 11139, 22278, 36028797019488282, [7]⟩,
⟨5397, 4722384497268154957837, 18014398509481995, 73804990693348212751, 3023, 3023, 6045, 36028797019488282, [7]⟩,
⟨5397, 4722384497268155219982, 18014398510006285, 73804990693348212751, 130, 130, 260, 36028797020012572, [7]⟩,
⟨5397, 19342813131848534024257548, 19342813131848465304780813, 19342813131848465321558027, 2851, 2851, 5700, 38685626263696930609561624, [2]⟩,
⟨5397, 19342813131848534024257614, 19342813131848465304780877, 19342813131848465321558095, 29919, 29919, 59838, 38685626263696930609561756, [2]⟩,
⟨5397, 19342886918824828862464014, 19342886918824760142987277, 19342886918824760159764495, 2851, 2851, 5700, 38685773837649520285974556, [2]⟩,
⟨5397, 19347535498331334950518800, 19342813131848465305305103, 19342886918824760143511569, 14961, 14961, 29920, 38685626263696930610610208, [7]⟩,
⟨5397, 19645044586752191317934094, 19645044586752122598457357, 19645044586752122615234575, 2851, 2851, 5700, 39290089173504245196914716, [2]⟩,
⟨5397, 1237940039303394742128082957, 18014398509481997, 2475880078588774948324507661, 13083, 13083, 26164, 2475880078606789346817212442, [2]⟩,
⟨5397, 2475880078588775017027207182, 2475880078588774948307730445, 2475880078588774948324507663, 1124, 1124, 2246, 4951760157177549896615460892, [2]⟩,
⟨5397, 2475880078588775017027207248, 2475880078588774948307730511, 2475880078588774948324507729, 16947, 16947, 33892, 4951760157177549896615461024, [2]⟩,
⟨5397, 79228162514282352060772909068, 79228162514282351992053432331, 79228162514282351992070209549, 31345, 31345, 62688, 158456325028564703984106864664, [2]⟩,
⟨5397, 79228162514282352060772909134, 79228162514282351992053432397, 79228162514282351992070209615, 1425, 1425, 2850, 158456325028564703984106864796, [2]⟩,
⟨5397, 79228167236648834861698646094, 79228162514282351992053432397, 79228162588069328286891638863, 1425, 1425, 2850, 158456325028564703984106864796, [7]⟩,
⟨5397, 79228167236648834861698650126, 79228162514282351992053436429, 79228162588069328286891642895, 1425, 1425, 2850, 158456325028564703984106872860, [7]⟩,
⟨5397, 79228167236648834861698908175, 79228162514282351992053956623, 79228162588069328286891638799, 9196, 9196, 18392, 158456325028564703984107388958, [7]⟩,
⟨5397, 79228167236648834861699170320, 79228162514282351992053956623, 79228162588069328286892163089, 17810, 17810, 35619, 158456325028564703984107913248, [7]⟩,
⟨5397, 79228167236648834861715423246, 79228162514282351992070209549, 79228162588069328286908416015, 1425, 1425, 2850, 158456325028564703984140419100, [7]⟩,
⟨5397, 79228167236648834861715423312, 79228162514282351992070209615, 79228162588069328286908416081, 1425, 1425, 2850, 158456325028564703984140419232, [7]⟩,
⟨5397, 5070602405635302103254967517196, 5070602400912935620385322303499, 5070602400986722596680160509965, 29919, 29919, 59838, 10141204801825871240770644607000, [7]⟩,
⟨5397, 5070602405635302103254984294414, 5070602400912935620385339080717, 5070602400986722596680177287183, 31345, 31345, 62688, 10141204801825871240770678161436, [7]⟩,
⟨5397, 5070621743726049454520837079054, 5070621743726049454452117602317, 5070621743726049454452134379535, 31345, 31345, 62688, 10141243487452098908904235204636, [2]⟩,
⟨5397, 5070621743799836430815675285520, 5070621743799836430746955808783, 5070621743799836430746972586001, 1425, 1425, 2850, 10141243487599672861493911617568, [2]⟩,
⟨5397, 5070621748448415937321779593232, 5070621743726049454452134379535, 5070621743799836430746972586001, 1425, 1425, 2850, 10141243487452098908904268759072, [7]⟩,
⟨5397, 5070622045957504358178130755600, 5070622045957504358109411278863, 5070622045957504358109428056081, 1425, 1425, 2850, 10141244091915008716218822557728, [2]⟩,
⟨5397, 5071840340952221000728940904463, 5070602400912935620385322303501, 5073078280991506380935137329169, 7901, 7901, 15802, 10143680681904442001320442855454, [2]⟩,
⟨5397, 5073078280991506381003840028688, 5073078280991506380935120551951, 5073078280991506380935137329169, 17810, 17810, 35619, 10146156561983012761870241103904, [2]⟩,
⟨5397, 5149830568149566440848511467534, 5149830563427199957978866253837, 5149830563500986934273704460303, 2851, 2851, 5700, 10299661126854399915957732507676, [7]⟩,
⟨5397, 5149830568149566440848511471632, 5149830563427199957978866257935, 5149830563500986934273704464401, 1425, 1425, 2850, 10299661126854399915957732515872, [7]⟩,
⟨5397, 5149830568149566440848528244752, 5149830563427199957978883031055, 5149830563500986934273721237521, 1425, 1425, 2850, 10299661126854399915957766062112, [7]⟩,
⟨5397, 324518553658426744797623249534989, 18014398509481995, 649037107316853471580710567411727, 16924, 16924, 33848, 649037107316853489595109060116506, [2]⟩,
⟨5397, 324518553658426744797623249797132, 18014398510006283, 649037107316853471580710567411725, 7125, 7125, 14248, 649037107316853489595109060640792, [2]⟩,
⟨5397, 324518553658426744797623249797134, 18014398510006285, 649037107316853471580710567411727, 14420, 14420, 28840, 649037107316853489595109060640796, [2]⟩,
⟨5397, 324518553658500531773918087741455, 73804990693347688461, 649037107316927258557005405618193, 6649, 6649, 13298, 649037107317001063547698736529438, [2]⟩,
⟨5397, 324518553658500531773918088003598, 73804990693348212749, 649037107316927258557005405618191, 31345, 31345, 62688, 649037107317001063547698737053724, [2]⟩,
⟨5397, 324518553658500531773918088003600, 73804990693348212751, 649037107316927258557005405618193, 9845, 9845, 19688, 649037107317001063547698737053728, [2]⟩,
⟨5397, 324518553663149111280424175271949, 73804990693347688461, 649037107316853471580710550634509, 13558, 13558, 27114, 649037107316853489595109060116506, [7]⟩,
⟨5397, 324518553663149111280424175276047, 18014398509486093, 649037107316927258557005388845073, 13558, 13558, 27114, 649037107316853489595109060124702, [7]⟩,
⟨5397, 324518553960658199701280543211535, 302231472918055803158541, 649037107619084926484367861088273, 16924, 16924, 33848, 649037107921316399402423647469598, [2]⟩,
⟨5397, 324518553960658199701280543473678, 302231472918055803682829, 649037107619084926484367861088271, 7125, 7125, 14248, 649037107921316399402423647993884, [2]⟩,
⟨5397, 324518553960658199701280543473680, 302231472918055803682831, 649037107619084926484367861088273, 14420, 14420, 28840, 649037107921316399402423647993888, [2]⟩,
⟨5397, 324519791603188396660699074396172, 2475880078588774948307730443, 649037107316927258557005388840973, 29919, 29919, 59838, 649039583196932060355658858364952, [7]⟩,
⟨5397, 324519791603188396660699074396174, 2475880078588774948307730445, 649037107316927258557005388840975, 17789, 17789, 35576, 649039583196932060355658858364956, [7]⟩,
⟨5397, 324519791603188396660699074400270, 2475880078588774948307734541, 649037107316927258557005388845071, 29919, 29919, 59838, 649039583196932060355658858373148, [7]⟩,
⟨5397, 324519791603188396660699074400272, 2475880078588774948307734543, 649037107316927258557005388845073, 17789, 17789, 35576, 649039583196932060355658858373152, [7]⟩,
⟨5397, 324519791603188396660699091173390, 2475880078588774948324507661, 649037107316927258557005405618191, 31345, 31345, 62688, 649039583196932060355658891919388, [7]⟩,
⟨5397, 649037107316853471580779270111246, 649037107316853471580710550634509, 649037107316853471580710567411727, 12995, 12995, 25990, 1298074214633706943161421101269020, [2]⟩,
⟨5397, 649037107316927258557074108317712, 649037107316927258557005388840975, 649037107316927258557005405618193, 8809, 8809, 17616, 1298074214633854517114010777681952, [2]⟩,
⟨5397, 649037107321575838063580195848206, 649037107316853471580710550634509, 649037107316927258557005388840975, 16364, 16364, 32726, 1298074214633706943161421101269020, [7]⟩,
⟨5397, 649037107321575838063580212625424, 649037107316853471580710567411727, 649037107316927258557005405618193, 6046, 6046, 12090, 1298074214633706943161421134823456, [7]⟩,
⟨5441, 4722366482938364952589, 68719738890, 9444732965808010166288, 16406, 16406, 32812, 9444732965876729905178, []⟩,
⟨5441, 19347535480317005160251407, 19342813113834135515037710, 19352257846799874805465104, 18350, 18350, 36698, 38695070960634010320502814, []⟩,
⟨5441, 1237940039285380343618863117, 68719738890, 2475880078570760618517987344, 4103, 4103, 8204, 2475880078570760687237726234, []⟩,
⟨5441, 1237940039285661818595573775, 281543696449550, 2475880078571042093494698000, 15672, 15672, 31344, 2475880078571323637191147550, []⟩,
⟨5441, 1237940040438301848225710095, 1152921573326585870, 2475880079723682123124834320, 4103, 4103, 8204, 2475880080876603696451420190, []⟩,
⟨5441, 79228167236630820531908902927, 79228162514264337662263689230, 79228171958997303401554116624, 15672, 15672, 31344, 158456334473261641063817805854, []⟩,
⟨5441, 324518553658426744797623249797134, 281543696449550, 79228162514264337662263689230, 16105, 16105, 32208, 137439477788, [5, 10]⟩,
⟨5441, 324518553658500531773918088003600, 73787257838534656016, 79228162588051313957101895696, 10923, 10923, 21846, 147573952727115890720, [5, 10]⟩,
⟨5441, 324518553960658199701280543473680, 302231455185200990126096, 79228464745719241319557365776, 9930, 9930, 19860, 604462909807452026830880, [5, 10]⟩,
⟨5444, 68719738890, 68719476745, 68719476811, 1425, 1425, 2850, 137438953492, [0]⟩,
⟨5444, 281543696449548, 281543696187403, 281543696187469, 1425, 1425, 2850, 563087392374808, [0]⟩,
⟨5444, 18014467228958730, 68719476745, 281543696187403, 1425, 1425, 2850, 137438953492, [5]⟩,
⟨5444, 18014467228958796, 68719476811, 281543696187469, 1425, 1425, 2850, 137438953624, [5]⟩,
⟨5444, 1152921573326585868, 1152921573326323723, 1152921573326323789, 1425, 1425, 2850, 2305843146652647448, [0]⟩,
⟨5444, 73786976363557945356, 73786976363557683211, 73786976363557683277, 2851, 2851, 5700, 147573952727115366424, [0]⟩,
⟨5444, 73787257838534656014, 73787257838534393869, 73787257838534393935, 1425, 1425, 2850, 147574515677068787740, [0]⟩,
⟨5444, 73804990762067165262, 73786976363557683277, 73787257838534393935, 1425, 1425, 2850, 147573952727115366556, [5]⟩,
⟨5444, 9444732965808010166286, 9444732965808009904141, 9444732965808009904207, 15499, 15499, 30998, 18889465931616019808284, [0]⟩,
⟨5444, 302231454903726013415436, 302231454903726013153291, 302231454903726013153357, 1425, 1425, 2850, 604462909807452026306584, [0]⟩,
⟨5444, 302231455185200990126094, 302231455185200989863949, 302231455185200989864015, 2851, 2851, 5700, 604462910370401979727900, [0]⟩,
⟨5444, 19342813113834135515037708, 19342813113834135514775563, 19342813113834135514775629, 1425, 1425, 2850, 38685626227668271029551128, [0]⟩,
⟨5444, 19342813114115610491748366, 19342813114115610491486221, 19342813114115610491486287, 1425, 1425, 2850, 38685626228231220982972444, [0]⟩,
⟨5444, 19342813131848534024257548, 19342813113834135514775563, 19342813114115610491486221, 2851, 2851, 5700, 38685626227668271029551128, [5]⟩,
⟨5444, 19342813131848534024257614, 19342813113834135514775629, 19342813114115610491486287, 29919, 29919, 59838, 38685626227668271029551260, [5]⟩,
⟨5444, 19342814266755640121884686, 19342814266755640121622541, 19342814266755640121622607, 1425, 1425, 2850, 38685628533511280243245084, [0]⟩,
⟨5444, 19342886900810430353244174, 19342886900810430352982029, 19342886900810430352982095, 1425, 1425, 2850, 38685773801620860705964060, [0]⟩,
⟨5444, 19342886918824828862464014, 19342886900810430352982029, 19342886901091905329692687, 2851, 2851, 5700, 38685773801620860705964060, [5]⟩,
⟨5444, 19342888053731934960091152, 19342888053731934959829007, 19342888053731934959829073, 1425, 1425, 2850, 38685776107463869919658016, [0]⟩,
⟨5444, 19352257846799874805465104, 19352257846799874805202959, 19352257846799874805203025, 1425, 1425, 2850, 38704515693599749610405920, [0]⟩,
⟨5444, 19645044586752191317934094, 19645044568737792808452109, 19645044569019267785162767, 2851, 2851, 5700, 39290089137475585616904220, [5]⟩,
⟨5444, 19645045721659297415561232, 19645045721659297415299087, 19645045721659297415299153, 1425, 1425, 2850, 39290091443318594830598176, [0]⟩,
⟨5444, 1237944761651863213263814669, 9444732965808009904141, 2475880078570760618517725197, 15846, 15846, 31690, 2475889523303726426527629338, []⟩,
⟨5444, 1237944761651863213263814735, 9444732965808009904207, 2475880078570760618517725263, 15846, 15846, 31690, 2475889523303726426527629470, []⟩,
⟨5444, 2475880078570760618517987342, 2475880078570760618517725197, 2475880078570760618517725263, 1209, 1209, 2418, 4951760157141521237035450396, [0]⟩,
⟨5444, 2475880078571042093494698000, 2475880078571042093494435855, 2475880078571042093494435921, 11874, 11874, 23746, 4951760157142084186988871712, [0]⟩,
⟨5444, 2475880078588775017027207182, 2475880078570760618517725197, 2475880078571042093494435855, 1124, 1124, 2246, 4951760157141521237035450396, [5]⟩,
⟨5444, 2475880078588775017027207248, 2475880078570760618517725263, 2475880078571042093494435921, 9111, 9111, 18220, 4951760157141521237035450528, [5]⟩,
⟨5444, 2475880079723682123124834320, 2475880079723682123124572175, 2475880079723682123124572241, 15672, 15672, 31344, 4951760159447364246249144352, [0]⟩,
⟨5444, 79228162514282352060772909068, 79228162514264337662263427083, 79228162514264619137240137741, 31345, 31345, 62688, 158456325028528675324526854168, [5]⟩,
⟨5444, 79228162514282352060772909134, 79228162514264337662263427149, 79228162514264619137240137807, 1425, 1425, 2850, 158456325028528675324526854300, [5]⟩,
⟨5444, 79228162515417259166870536206, 79228162515417259166870274061, 79228162515417259166870274127, 1425, 1425, 2850, 158456325030834518333740548124, [0]⟩,
⟨5444, 79228162588051595432078606352, 79228162588051595432078344207, 79228162588051595432078344273, 1425, 1425, 2850, 158456325176103190864156688416, [0]⟩,
⟨5444, 79228162589204235461708742672, 79228162589204235461708480527, 79228162589204235461708480593, 1425, 1425, 2850, 158456325178408470923416961056, [0]⟩,
⟨5444, 79228171958997303401554116624, 79228171958997303401553854479, 79228171958997303401553854545, 1750, 1750, 3498, 158456343917994606803107708960, [0]⟩,
⟨5444, 79228464745719241319557365774, 79228464745719241319557103629, 79228464745719241319557103695, 31345, 31345, 62688, 158456929491438482639114207260, [0]⟩,
⟨5444, 79228464746872162824164212752, 79228464746872162824163950607, 79228464746872162824163950673, 1425, 1425, 2850, 158456929493744325648327901216, [0]⟩,
⟨5444, 5070621743726049454520837079054, 5070621743726031440122327597069, 5070621743726031721597304307727, 31345, 31345, 62688, 10141243487452062880244655194140, [5]⟩,
⟨5444, 5070621743799836430815675285520, 5070621743799818416417165803535, 5070621743799818697892142514193, 1425, 1425, 2850, 10141243487599636832834331607072, [5]⟩,
⟨5444, 5070622045957504358178130755600, 5070622045957486343779621273615, 5070622045957486625254597984273, 1425, 1425, 2850, 10141244091914972687559242547232, [5]⟩,
⟨5444, 5071840345674569469200076636175, 5070602410357650571794822725647, 5073078280991488366605330546703, 15672, 15672, 31344, 10143680691349138938400153272350, []⟩,
⟨5444, 5071840345674587483598586118160, 5070602410357650571794822725647, 5073078280991488648080307257361, 15672, 15672, 31344, 10143680691349138938400153272352, [5]⟩,
⟨5444, 5073078280991506381003840028688, 5073078280991488366605330546703, 5073078280991488648080307257361, 15672, 15672, 31344, 10146156561982976733210661093408, [5]⟩,
⟨5444, 324519791598466012163499639177229, 2475880078570760618517725197, 649037107316853453566380760629261, 13168, 13168, 26336, 649039583196932024326999278354458, []⟩,
⟨5444, 324519791598466012163499639439374, 2475880078570760618517725263, 649037107316853453566380760629261, 5181, 5181, 10362, 649039583196932024326999278354460, [0]⟩,
⟨5444, 324519791598466012444974615887887, 2475880078571042093494435855, 649037107316853453847855737339919, 18350, 18350, 36698, 649039583196932024889949231775774, []⟩,
⟨5444, 324519791598467165085004246024207, 2475880079723682123124572175, 649037107316854606487885367476239, 15672, 15672, 31344, 649039583196934330170008492048414, []⟩,
⟨5444, 324519791598467165085004246286352, 2475880079723682123124572241, 649037107316854606487885367476239, 15672, 15672, 31344, 649039583196934330170008492048416, [0]⟩,
⟨5444, 649037107316853471580779270111246, 649037107316853453566380760629261, 649037107316853453847855737339919, 12995, 12995, 25990, 1298074214633706907132761521258524, [5]⟩,
⟨5444, 649037107316927258557074108317712, 649037107316927240542675598835727, 649037107316927240824150575546385, 16645, 16645, 33288, 1298074214633854481085351197671456, [5]⟩,
⟨5444, 649037107619084926484436563787792, 649037107619084908470038054305807, 649037107619084908751513031016465, 2138, 2138, 4275, 1298074215238169816940076108611616, [5]⟩,
⟨5445, 68719738890, 68719476745, 68719476811, 31345, 31345, 62688, 137438953492, [0]⟩,
⟨5445, 73786976363557945356, 73786976363557683211, 73786976363557683277, 29919, 29919, 59838, 147573952727115366424, [0]⟩,
⟨5445, 73804990762067165196, 73786976363557683213, 73787257838534393867, 1425, 1425, 2850, 147573952727115366424, [5]⟩,
⟨5445, 74939897868164792334, 74939897868164530189, 74939897868164530255, 2851, 2851, 5700, 149879795736329060380, [0]⟩,
⟨5445, 4722366482938364952589, 68719476749, 9444732965808009904205, 1943, 1943, 3886, 9444732965876729380890, [0]⟩,
⟨5445, 9444732965808010166286, 9444732965808009904141, 9444732965808009904207, 16105, 16105, 32208, 18889465931616019808284, [0]⟩,
⟨5445, 302231454903726013415436, 302231454903726013153291, 302231454903726013153357, 31345, 31345, 62688, 604462909807452026306584, [0]⟩,
⟨5445, 302231455185200990126094, 302231455185200989863949, 302231455185200989864015, 29919, 29919, 59838, 604462910370401979727900, [0]⟩,
⟨5445, 302231472918124522635276, 302231454903726013153291, 302231455185200989863949, 1425, 1425, 2850, 604462909807452026306584, [5]⟩,
⟨5445, 302231472918124522635342, 302231454903726013153357, 302231455185200989864015, 1425, 1425, 2850, 604462909807452026306716, [5]⟩,
⟨5445, 302232607825230620262414, 302232607825230620000269, 302232607825230620000335, 4276, 4276, 8550, 604465215650461240000540, [0]⟩,
⟨5445, 19342813131848534024257548, 19342813113834135514775565, 19342813114115610491486219, 29919, 29919, 59838, 38685626227668271029551128, [5]⟩,
⟨5445, 19342886901091905329954832, 19342886901091905329692687, 19342886901091905329692753, 1425, 1425, 2850, 38685773802183810659385376, [0]⟩,
⟨5445, 19342886918824828862464014, 19342886900810430352982029, 19342886901091905329692687, 29919, 29919, 59838, 38685773801620860705964060, [5]⟩,
⟨5445, 19342886918824828862464080, 19342886900810430352982095, 19342886901091905329692753, 1425, 1425, 2850, 38685773801620860705964192, [5]⟩,
⟨5445, 19352257846799874805465104, 19352257846799874805202959, 19352257846799874805203025, 15672, 15672, 31344, 38704515693599749610405920, [0]⟩,
⟨5445, 19645044568737792808714254, 19645044568737792808452109, 19645044568737792808452175, 31345, 31345, 62688, 39290089137475585616904220, [0]⟩,
⟨5445, 19645044569019267785424912, 19645044569019267785162767, 19645044569019267785162833, 1425, 1425, 2850, 39290089138038535570325536, [0]⟩,
⟨5445, 19645044586752191317934160, 19645044568737792808452175, 19645044569019267785162833, 1425, 1425, 2850, 39290089137475585616904352, [5]⟩,
⟨5445, 1237940039285380343618863117, 68719476749, 2475880078570760618517725261, 15587, 15587, 31172, 2475880078570760687237201946, [0]⟩,
⟨5445, 1237940039285661818595573775, 281543696187405, 2475880078571042093494435921, 17098, 17098, 34194, 2475880078571323637190623262, [0]⟩,
⟨5445, 1237940039303394742128082957, 281543696187405, 2475880078570760618517725197, 3843, 3843, 7685, 2475880078570760687237201946, [5]⟩,
⟨5445, 1237940039303394742128082957, 68719476749, 2475880078571042093494435853, 13816, 13816, 27631, 2475880078570760687237201946, [5]⟩,
⟨5445, 1237940039303394742128083023, 68719476813, 2475880078571042093494435921, 5787, 5787, 11572, 2475880078570760687237202078, [5]⟩,
⟨5445, 1237940040438301848225710095, 1152921573326323725, 2475880079723682123124572241, 15587, 15587, 31172, 2475880080876603696450895902, [0]⟩,
⟨5445, 1237944761669877611773296652, 9444732965808009904139, 2475880078571042093494435853, 28494, 28494, 56988, 2475889523303726426527629336, [5]⟩,
⟨5445, 1237944761669877611773296654, 9444732965808009904141, 2475880078571042093494435855, 13686, 13686, 27372, 2475889523303726426527629340, [5]⟩,
⟨5445, 1237944761669877611773296718, 9444732965808009904205, 2475880078571042093494435919, 31345, 31345, 62688, 2475889523303726426527629468, [5]⟩,
⟨5445, 1237944761669877611773296720, 9444732965808009904207, 2475880078571042093494435921, 1513, 1513, 3024, 2475889523303726426527629472, [5]⟩,
⟨5445, 2475880078570760618517987342, 2475880078570760618517725197, 2475880078570760618517725263, 26553, 26553, 53104, 4951760157141521237035450396, [0]⟩,
⟨5445, 2475880078588775017027207182, 2475880078570760618517725197, 2475880078571042093494435855, 17055, 17055, 34108, 4951760157141521237035450396, [5]⟩,
⟨5445, 2475880078588775017027207248, 2475880078570760618517725263, 2475880078571042093494435921, 2765, 2765, 5528, 4951760157141521237035450528, [5]⟩,
⟨5445, 79228162514264337662263689228, 79228162514264337662263427083, 79228162514264337662263427149, 1425, 1425, 2850, 158456325028528675324526854168, [0]⟩,
⟨5445, 79228162514264619137240399886, 79228162514264619137240137741, 79228162514264619137240137807, 1425, 1425, 2850, 158456325028529238274480275484, [0]⟩,
⟨5445, 79228162514282352060772909068, 79228162514264337662263427083, 79228162514264619137240137741, 1425, 1425, 2850, 158456325028528675324526854168, [5]⟩,
⟨5445, 79228162514282352060772909134, 79228162514264337662263427149, 79228162514264619137240137807, 31345, 31345, 62688, 158456325028528675324526854300, [5]⟩,
⟨5445, 79228162588051313957101895694, 79228162588051313957101633549, 79228162588051313957101633615, 4276, 4276, 8550, 158456325176102627914203267100, [0]⟩,
⟨5445, 79228162588069328355611115534, 79228162588051313957101633549, 79228162588051595432078344207, 29919, 29919, 59838, 158456325176102627914203267100, [5]⟩,
⟨5445, 79228162588069328355611115600, 79228162588051313957101633615, 79228162588051595432078344273, 1425, 1425, 2850, 158456325176102627914203267232, [5]⟩,
⟨5445, 79228171958997303401554116624, 79228171958997303401553854479, 79228171958997303401553854545, 17681, 17681, 35360, 158456343917994606803107708960, [0]⟩,
⟨5445, 79228464745719241319557365774, 79228464745719241319557103629, 79228464745719241319557103695, 1425, 1425, 2850, 158456929491438482639114207260, [0]⟩,
⟨5445, 79228464745719522794534076432, 79228464745719522794533814287, 79228464745719522794533814353, 1425, 1425, 2850, 158456929491439045589067628576, [0]⟩,
⟨5445, 79228464745737255718066585614, 79228464745719241319557103629, 79228464745719522794533814287, 1425, 1425, 2850, 158456929491438482639114207260, [5]⟩,
⟨5445, 79228464745737255718066585680, 79228464745719241319557103695, 79228464745719522794533814353, 1425, 1425, 2850, 158456929491438482639114207392, [5]⟩,
⟨5445, 5070602400912935620454041780236, 5070602400912917606055532298251, 5070602400912917887530509008909, 1425, 1425, 2850, 10141204801825835212111064596504, [5]⟩,
⟨5445, 5070602400986722596748879986702, 5070602400986704582350370504717, 5070602400986704863825347215375, 1425, 1425, 2850, 10141204801973409164700741009436, [5]⟩,
⟨5445, 5070602703144390524111335456782, 5070602703144372509712825974797, 5070602703144372791187802685455, 1425, 1425, 2850, 10141205406288745019425651949596, [5]⟩,
⟨5445, 5070621743726049454520837079054, 5070621743726031440122327597069, 5070621743726031721597304307727, 1425, 1425, 2850, 10141243487452062880244655194140, [5]⟩,
⟨5445, 5071840340952221000728940904463, 5070602400912917606055532298253, 5073078280991488648080307257361, 17658, 17658, 35316, 10143680681904405972660862844958, [5]⟩,
⟨5445, 5071840345674587483598586118158, 5070602410357650571794822725645, 5073078280991488648080307257359, 28494, 28494, 56988, 10143680691349138938400153272348, [5]⟩,
⟨5445, 5071840345674587483598586118160, 5070602410357650571794822725647, 5073078280991488648080307257361, 13686, 13686, 27372, 10143680691349138938400153272352, [5]⟩,
⟨5445, 5149830563427199958047585730574, 5149830563427181943649076248589, 5149830563427182225124052959247, 1425, 1425, 2850, 10299661126854363887298152497180, [5]⟩,
⟨5445, 5149830563500986934342423937040, 5149830563500968919943914455055, 5149830563500969201418891165713, 1425, 1425, 2850, 10299661127001937839887828910112, [5]⟩,
⟨5445, 5149830865658654861704879407120, 5149830865658636847306369925135, 5149830865658637128781346635793, 1425, 1425, 2850, 10299661731317273694612739850272, [5]⟩,
⟨5445, 324518553658426744797623249534989, 68719476747, 649037107316853453847855737339919, 10448, 10448, 20896, 649037107316853453566449480106010, [5]⟩,
⟨5445, 324518553960658199701280543211535, 302231455185200989863951, 649037107619084908470038054305807, 88, 88, 174, 649037107921316363373764067459102, [5]⟩,
⟨5445, 324519791598466012163499639439372, 2475880078570760618517725261, 649037107316853453566380760629259, 8550, 8550, 17098, 649039583196932024326999278354456, [0]⟩,
⟨5445, 324519791598466012163499639439374, 2475880078570760618517725261, 649037107316853453566380760629263, 15758, 15758, 31516, 649039583196932024326999278354460, [0]⟩,
⟨5445, 324519791598466012444974616150030, 2475880078571042093494435919, 649037107316853453847855737339917, 8550, 8550, 17098, 649039583196932024889949231775772, [0]⟩,
⟨5445, 324519791598466012444974616150032, 2475880078571042093494435921, 649037107316853453847855737339919, 4188, 4188, 8376, 649039583196932024889949231775776, [0]⟩,
⟨5445, 324519791598467165085004246286350, 2475880079723682123124572239, 649037107316854606487885367476237, 1425, 1425, 2850, 649039583196934330170008492048412, [0]⟩,
⟨5445, 324519791598467165085004246286352, 2475880079723682123124572241, 649037107316854606487885367476239, 15758, 15758, 31516, 649039583196934330170008492048416, [0]⟩,
⟨5445, 649037107316927258557074108317712, 649037107316927240542675598835727, 649037107316927240824150575546385, 10903, 10903, 21804, 1298074214633854481085351197671456, [5]⟩,
⟨5445, 649037107619084926484436563787792, 649037107619084908470038054305807, 649037107619084908751513031016465, 17810, 17810, 35619, 1298074215238169816940076108611616, [5]⟩,
⟨5456, 68719738890, 262153, 1074003979, 31345, 31345, 62688, 524308, [3]⟩,
⟨5456, 73786976363557945356, 73786976294838468619, 73786976295912210445, 29919, 29919, 59838, 147573952589676937240, [3]⟩,
⟨5456, 74939897868164792334, 74939897799445315597, 74939897800519057423, 2851, 2851, 5700, 149879795598890631196, [3]⟩,
⟨5456, 4722384497268154957837, 36028797019226125, 9444732965739290689549, 5181, 5181, 10362, 9444768994536309915674, []⟩,
⟨5456, 4722384497336874434574, 36028797019226125, 9444732965740364431375, 4965, 4965, 9930, 9444768994536309915676, [3]⟩,
⟨5456, 9444732965808010166286, 9444732965739290689549, 9444732965740364431375, 16105, 16105, 32208, 18889465931478581379100, [3]⟩,
⟨5456, 302231454903726013415436, 302231454903657293938699, 302231454903658367680525, 31345, 31345, 62688, 604462909807314587877400, [3]⟩,
⟨5456, 302231455185200990126094, 302231455185132270649357, 302231455185133344391183, 29919, 29919, 59838, 604462910370264541298716, [3]⟩,
⟨5456, 302232607825230620262414, 302232607825161900785677, 302232607825162974527503, 4276, 4276, 8550, 604465215650323801571356, [3]⟩,
⟨5456, 19342886901091905329954832, 19342886901091836610478095, 19342886901091837684219921, 1425, 1425, 2850, 38685773802183673220956192, [3]⟩,
⟨5456, 19347535498331334950256655, 19342813149862863814524943, 19352257846799806085988367, 15672, 15672, 31344, 38695070996662669900513310, []⟩,
⟨5456, 19347535498331403669733392, 19342813149862863814524943, 19352257846799807159730193, 15672, 15672, 31344, 38695070996662669900513312, [3]⟩,
⟨5456, 19352257846799874805465104, 19352257846799806085988367, 19352257846799807159730193, 15672, 15672, 31344, 38704515693599612171976736, [3]⟩,
⟨5456, 19645044568737792808714254, 19645044568737724089237517, 19645044568737725162979343, 31345, 31345, 62688, 39290089137475448178475036, [3]⟩,
⟨5456, 19645044569019267785424912, 19645044569019199065948175, 19645044569019200139690001, 1425, 1425, 2850, 39290089138038398131896352, [3]⟩,
⟨5456, 1237944761651863144544600077, 9444732965739290689549, 2475880078570760549798510605, 4794, 4794, 9586, 2475889523303726289089200154, []⟩,
⟨5456, 1237944761651863145618341903, 9444732965740364431375, 2475880078570760550872252431, 4794, 4794, 9586, 2475889523303726291236683806, []⟩,
⟨5456, 1237944761651867542591111183, 9444732970137337200655, 2475880078570764947845021711, 15672, 15672, 31344, 2475889523303735085182222366, []⟩,
⟨5456, 2475880078570760618517987342, 2475880078570760549798510605, 2475880078570760550872252431, 26553, 26553, 53104, 4951760157141521099597021212, [3]⟩,
⟨5456, 2475880078571042093494698000, 2475880078571042024775221263, 2475880078571042025848963089, 7836, 7836, 15672, 4951760157142084049550442528, [3]⟩,
⟨5456, 2475880079723682123124834320, 2475880079723682054405357583, 2475880079723682055479099409, 2138, 2138, 4275, 4951760159447364108810715168, [3]⟩,
⟨5456, 79228162514264337662263689228, 79228162514264337593544212491, 79228162514264337594617954317, 1425, 1425, 2850, 158456325028528675187088424984, [3]⟩,
⟨5456, 79228162514264619137240399886, 79228162514264619068520923149, 79228162514264619069594664975, 1425, 1425, 2850, 158456325028529238137041846300, [3]⟩,
⟨5456, 79228162588051313957101895694, 79228162588051313888382418957, 79228162588051313889456160783, 4276, 4276, 8550, 158456325176102627776764837916, [3]⟩,
⟨5456, 79228167236648834861698908175, 79228162514300366390563176463, 79228171958997303332834639887, 10146, 10146, 20292, 158456334473297669723397816350, []⟩,
⟨5456, 79228171958997303401554116624, 79228171958997303332834639887, 79228171958997303333908381713, 15931, 15931, 31862, 158456343917994606665669279776, [3]⟩,
⟨5456, 79228464745719241319557365774, 79228464745719241250837889037, 79228464745719241251911630863, 1425, 1425, 2850, 158456929491438482501675778076, [3]⟩,
⟨5456, 79228464745719522794534076432, 79228464745719522725814599695, 79228464745719522726888341521, 1425, 1425, 2850, 158456929491439045451629199392, [3]⟩,
⟨5456, 324518553658426726787554067349516, 4398046773259, 79228162514264341991590723597, 1425, 1425, 2850, 8796093546520, [10]⟩,
⟨5456, 324518553658426727064630997549068, 281474976972811, 79228162514264619068520923149, 1425, 1425, 2850, 562949953945624, [10]⟩,
⟨5456, 324518553658426727064632071290894, 281476050714637, 79228162514264619069594664975, 1425, 1425, 2850, 562952101429276, [10]⟩,
⟨5456, 324518553658426727069029044060174, 285873023483917, 79228162514264623466567434255, 1425, 1425, 2850, 571746046967836, [10]⟩,
⟨5456, 324518553658426762811953039802382, 36028797019226125, 79228162514300366390563176463, 21198, 21198, 42396, 72057594038452252, [10]⟩,
⟨5456, 324518553658427879704660627685388, 1152921504607109131, 79228162515417259098151059469, 31345, 31345, 62688, 2305843009214218264, [10]⟩,
⟨5456, 324518553658427879704661701427214, 1152921505680850957, 79228162515417259099224801295, 2851, 2851, 5700, 2305843011361701916, [10]⟩,
⟨5456, 324518553658427879709058674196494, 1152925902653620237, 79228162515417263496197570575, 1425, 1425, 2850, 2305851805307240476, [10]⟩,
⟨5456, 324518553658500513759450859044876, 73786976294838468619, 79228162588051313888382418957, 1425, 1425, 2850, 147573952589676937240, [10]⟩,
⟨5456, 324518553658500513763848905555982, 73786980692884979725, 79228162588051318286428930063, 1425, 1425, 2850, 147573961385769959452, [10]⟩,
⟨5456, 324518553658500514040925835755534, 73787257769815179277, 79228162588051595363359129615, 31345, 31345, 62688, 147574515539630358556, [10]⟩,
⟨5456, 324518553658500514040926909497360, 73787257770888921103, 79228162588051595364432871441, 1425, 1425, 2850, 147574515541777842208, [10]⟩,
⟨5456, 324518553658500549788247878008848, 73823005091857432591, 79228162588087342685401382929, 2138, 2138, 4275, 147646010183714865184, [10]⟩,
⟨5456, 324518553658501666685353512402960, 74939902197491826703, 79228162589204239791035777041, 1425, 1425, 2850, 149879804394983653408, [10]⟩,
⟨5456, 324518553667871459748895311265806, 9444732965739290689549, 79228171958997303332834639887, 5269, 5269, 10536, 18889465931478581379100, [10]⟩,
⟨5456, 324518553667871459748896385007632, 9444732965740364431375, 79228171958997303333908381713, 5483, 5483, 10966, 18889465931480728862752, [10]⟩,
⟨5456, 324518553667871459753293357776912, 9444732970137337200655, 79228171958997307730881150993, 15672, 15672, 31344, 18889465940274674401312, [10]⟩,
⟨5456, 324518553960658181691211361026062, 302231454908055340449805, 79228464745719245648884400143, 1425, 1425, 2850, 604462909816110680899612, [10]⟩,
⟨5456, 324518553960658181968288291225614, 302231455185132270649357, 79228464745719522725814599695, 1425, 1425, 2850, 604462910370264541298716, [10]⟩,
⟨5456, 324518553960658181968289364967440, 302231455185133344391183, 79228464745719522726888341521, 1425, 1425, 2850, 604462910370266688782368, [10]⟩,
⟨5456, 324518553960658181972686337736720, 302231455189530317160463, 79228464745719527123861110801, 1425, 1425, 2850, 604462910379060634320928, [10]⟩,
⟨5456, 324518553960658217715610333478928, 302231490932454312902671, 79228464745755270047856853009, 13622, 13622, 27244, 604462981864908625805344, [10]⟩,
⟨5456, 324518553960659334612715967873040, 302232607829559947296783, 79228464746872167153491247121, 1425, 1425, 2850, 604465215659119894593568, [10]⟩,
⟨5456, 324519791603188378650698611687440, 2475880078570764947845021711, 79228171958997307730881150993, 15672, 15672, 31344, 2475889523303735085182222368, [10]⟩,
⟨5457, 68719738890, 262151, 1074003981, 1425, 1425, 2850, 524308, [3]⟩,
⟨5457, 281543696449548, 281474976972813, 281476050714635, 1425, 1425, 2850, 562949953945624, [3]⟩,
⟨5457, 1152921573326585868, 1152921504607109131, 1152921505680850957, 1425, 1425, 2850, 2305843009214218264, [3]⟩,
⟨5457, 73786976363557945356, 73786976294838468619, 73786976295912210445, 2851, 2851, 5700, 147573952589676937240, [3]⟩,
⟨5457, 73787257838534656014, 73787257769815179277, 73787257770888921103, 1425, 1425, 2850, 147574515539630358556, [3]⟩,
⟨5457, 4722366482938364952589, 262155, 9444732965740364431375, 14420, 14420, 28840, 9444732965739290951706, [3]⟩,
⟨5457, 4722384497336874434572, 36028797019226123, 9444732965740364431373, 27071, 27071, 54140, 9444768994536309915672, [3]⟩,
⟨5457, 4722384497336874434574, 36028797019226125, 9444732965740364431375, 16924, 16924, 33848, 9444768994536309915676, [3]⟩,
⟨5457, 9444732965808010166286, 9444732965739290689549, 9444732965740364431375, 15499, 15499, 30998, 18889465931478581379100, [3]⟩,
⟨5457, 302231454903726013415436, 302231454903657293938699, 302231454903658367680525, 1425, 1425, 2850, 604462909807314587877400, [3]⟩,
⟨5457, 302231455185200990126094, 302231455185132270649357, 302231455185133344391183, 2851, 2851, 5700, 604462910370264541298716, [3]⟩,
⟨5457, 19342813113834135515037708, 19342813113834066795560973, 19342813113834067869302795, 1425, 1425, 2850, 38685626227668133591121944, [3]⟩,
⟨5457, 19342813114115610491748366, 19342813114115541772271629, 19342813114115542846013455, 1425, 1425, 2850, 38685626228231083544543260, [3]⟩,
⟨5457, 19342814266755640121884686, 19342814266755571402407949, 19342814266755572476149775, 1425, 1425, 2850, 38685628533511142804815900, [3]⟩,
⟨5457, 19342886900810430353244174, 19342886900810361633767437, 19342886900810362707509263, 1425, 1425, 2850, 38685773801620723267534876, [3]⟩,
⟨5457, 19342888053731934960091152, 19342888053731866240614415, 19342888053731867314356241, 1425, 1425, 2850, 38685776107463732481228832, [3]⟩,
⟨5457, 19347535480317005160251407, 19342813113834066795560973, 19352257846799807159730193, 14420, 14420, 28840, 38695070960633872881549342, [3]⟩,
⟨5457, 19347535498331403669733390, 19342813149862863814524941, 19352257846799807159730191, 27071, 27071, 54140, 38695070996662669900513308, [3]⟩,
⟨5457, 19347535498331403669733392, 19342813149862863814524943, 19352257846799807159730193, 15499, 15499, 30998, 38695070996662669900513312, [3]⟩,
⟨5457, 19352257846799874805465104, 19352257846799806085988367, 19352257846799807159730193, 1425, 1425, 2850, 38704515693599612171976736, [3]⟩,
⟨5457, 19645045721659297415561232, 19645045721659228696084495, 19645045721659229769826321, 1425, 1425, 2850, 39290091443318457392168992, [3]⟩,
⟨5457, 1237940039285380343618863117, 262157, 2475880078570760550872252429, 13083, 13083, 26164, 2475880078570760549798772762, [3]⟩,
⟨5457, 1237940040438301848225710095, 1152921504607109133, 2475880079723682055479099409, 13083, 13083, 26164, 2475880080876603559012466718, [3]⟩,
⟨5457, 2475880078570760618517987342, 2475880078570760549798510605, 2475880078570760550872252431, 1209, 1209, 2418, 4951760157141521099597021212, [3]⟩,
⟨5457, 2475880078571042093494698000, 2475880078571042024775221263, 2475880078571042025848963089, 19710, 19710, 39418, 4951760157142084049550442528, [3]⟩,
⟨5457, 2475880079723682123124834320, 2475880079723682054405357583, 2475880079723682055479099409, 17810, 17810, 35619, 4951760159447364108810715168, [3]⟩,
⟨5457, 79228162515417259166870536206, 79228162515417259098151059469, 79228162515417259099224801295, 1425, 1425, 2850, 158456325030834518196302118940, [3]⟩,
⟨5457, 79228162588051595432078606352, 79228162588051595363359129615, 79228162588051595364432871441, 1425, 1425, 2850, 158456325176103190726718259232, [3]⟩,
⟨5457, 79228162589204235461708742672, 79228162589204235392989265935, 79228162589204235394063007761, 1425, 1425, 2850, 158456325178408470785978531872, [3]⟩,
⟨5457, 79228167236648834930418384910, 79228162514300366390563176461, 79228171958997303333908381711, 31345, 31345, 62688, 158456334473297669723397816348, [3]⟩,
⟨5457, 79228167236648834930418384912, 79228162514300366390563176463, 79228171958997303333908381713, 6780, 6780, 13558, 158456334473297669723397816352, [3]⟩,
⟨5457, 79228464745719241319557365774, 79228464745719241250837889037, 79228464745719241251911630863, 31345, 31345, 62688, 158456929491438482501675778076, [3]⟩,
⟨5457, 79228464746872162824164212752, 79228464746872162755444736015, 79228464746872162756518477841, 1425, 1425, 2850, 158456929493744325510889472032, [3]⟩,
⟨5457, 324518553658426726783156020838410, 262153, 79228162514264337593544212491, 1425, 1425, 2850, 524308, [10]⟩,
⟨5457, 324518553658426726783157094580236, 1074003981, 79228162514264337594617954315, 1425, 1425, 2850, 2148007960, [10]⟩,
⟨5457, 324518553658426727064630997549068, 281474976972811, 79228162514264619068520923149, 31345, 31345, 62688, 562949953945624, [10]⟩,
⟨5457, 324518553658426727064632071290894, 281476050714637, 79228162514264619069594664975, 31345, 31345, 62688, 562952101429276, [10]⟩,
⟨5457, 324518553658426744797554530320397, 262157, 79228162514300366390563176461, 14204, 14204, 28408, 36028797019488282, [10]⟩,
⟨5457, 324518553658427879704660627685388, 1152921504607109133, 79228162515417259098151059467, 1425, 1425, 2850, 2305843009214218264, [10]⟩,
⟨5457, 324518553658427879704661701427214, 1152921505680850957, 79228162515417259099224801295, 1425, 1425, 2850, 2305843011361701916, [10]⟩,
⟨5457, 324518553658500513759451932786702, 73786976295912210445, 79228162588051313889456160783, 1425, 1425, 2850, 147573952591824420892, [10]⟩,
⟨5457, 324518553658500514040925835755534, 73787257769815179277, 79228162588051595363359129615, 1425, 1425, 2850, 147574515539630358556, [10]⟩,
⟨5457, 324518553658500514045323882266640, 73787262167861690383, 79228162588051599761405640721, 1425, 1425, 2850, 147574524335723380768, [10]⟩,
⟨5457, 324518553658500531773849368526863, 73786976294838468621, 79228162588087342685401382929, 2979, 2979, 5958, 147609981386695901214, [10]⟩,
⟨5457, 324518553658500549788247878008848, 73823005091857432591, 79228162588087342685401382929, 17810, 17810, 35619, 147646010183714865184, [10]⟩,
⟨5457, 324518553658501666680955465891854, 74939897799445315597, 79228162589204235392989265935, 31345, 31345, 62688, 149879795598890631196, [10]⟩,
⟨5457, 324518553658501666680956539633680, 74939897800519057423, 79228162589204235394063007761, 1425, 1425, 2850, 149879795601038114848, [10]⟩,
⟨5457, 324518553663149093266025666052109, 9444732965739290689549, 79228162514264337593544212493, 13730, 13730, 27459, 9444732965739290951706, [10]⟩,
⟨5457, 324518553663149093266025666052109, 262157, 79228171958997303332834639885, 4059, 4059, 8117, 9444732965739290951706, [10]⟩,
⟨5457, 324518553663149093270423712563215, 4398046773261, 79228171958997307730881150993, 17789, 17789, 35576, 9444732974535383973918, [10]⟩,
⟨5457, 324518553667871459748895311265806, 9444732965739290689549, 79228171958997303332834639887, 13168, 13168, 26336, 18889465931478581379100, [10]⟩,
⟨5457, 324518553667871459748896385007632, 9444732965740364431375, 79228171958997303333908381713, 6390, 6390, 12780, 18889465931480728862752, [10]⟩,
⟨5457, 324518553960658181686813314514956, 302231454903657293938701, 79228464745719241250837889035, 1425, 1425, 2850, 604462909807314587877400, [10]⟩,
⟨5457, 324518553960658181686814388256782, 302231454903658367680525, 79228464745719241251911630863, 1425, 1425, 2850, 604462909807316735361052, [10]⟩,
⟨5457, 324518553960658217715610333478928, 302231490932454312902671, 79228464745755270047856853009, 13925, 13925, 27848, 604462981864908625805344, [10]⟩,
⟨5457, 324518553960659334608317921361934, 302232607825161900785677, 79228464746872162755444736015, 29919, 29919, 59838, 604465215650323801571356, [10]⟩,
⟨5457, 324518553960659334608318995103760, 302232607825162974527503, 79228464746872162756518477841, 1425, 1425, 2850, 604465215650325949055008, [10]⟩,
⟨5457, 324519791603188378646300565176332, 2475880078570760549798510603, 79228171958997303332834639885, 1425, 1425, 2850, 2475889523303726289089200152, [10]⟩,
⟨5457, 324519791603188378646300565176334, 2475880078570760549798510605, 79228171958997303332834639887, 13558, 13558, 27114, 2475889523303726289089200156, [10]⟩,
⟨5457, 324519791603188378646301638918158, 2475880078570760550872252429, 79228171958997303333908381711, 31345, 31345, 62688, 2475889523303726291236683804, [10]⟩,
⟨5457, 324519791603188378646301638918160, 2475880078570760550872252431, 79228171958997303333908381713, 18176, 18176, 36352, 2475889523303726291236683808, [10]⟩,
⟨5457, 324519791603188378650698611687438, 2475880078570764947845021709, 79228171958997307730881150991, 1425, 1425, 2850, 2475889523303735085182222364, [10]⟩,
⟨5457, 324519791603188378650698611687440, 2475880078570764947845021711, 79228171958997307730881150993, 13558, 13558, 27114, 2475889523303735085182222368, [10]⟩,
⟨5460, 281543696449548, 281474977234956, 281612415664140, 31345, 31345, 62688, 563087392899096, []⟩,
⟨5460, 18014467228958730, 137438953482, 36028797018963978, 31345, 31345, 62688, 36028934457917460, []⟩,
⟨5460, 18014467228958796, 137438953548, 36028797018964044, 31345, 31345, 62688, 36028934457917592, []⟩,
⟨5460, 1152921573326585868, 1152921504607371276, 1152921642045800460, 31345, 31345, 62688, 2305843146653171736, []⟩,
⟨5460, 73787257838534656014, 73787257769815441422, 73787257907253870606, 31345, 31345, 62688, 147574515677069312028, []⟩,
⟨5460, 73804990762067165196, 73786976432277159948, 73823005091857170444, 31345, 31345, 62688, 147609981524134330392, []⟩,
⟨5460, 73804990762067165262, 73786976432277160014, 73823005091857170510, 31345, 31345, 62688, 147609981524134330524, []⟩,
⟨5460, 74939897868164792334, 74939897799445577742, 74939897936884006926, 29919, 29919, 59838, 149879795736329584668, []⟩,
⟨5460, 4722384497268154699788, 36028797018968076, 9444732965739290431500, 31345, 31345, 62688, 9444768994536309399576, []⟩,
⟨5460, 4722384497268154699854, 36028797018968142, 9444732965739290431566, 31345, 31345, 62688, 9444768994536309399708, []⟩,
⟨5460, 4722384497268155219982, 36028797019488270, 9444732965739290951694, 13168, 13168, 26336, 9444768994536310439964, []⟩,
⟨5460, 4722384497268171472908, 36028797035741196, 9444732965739307204620, 31345, 31345, 62688, 9444768994536342945816, []⟩,
⟨5460, 4722384497268171472974, 36028797035741262, 9444732965739307204686, 31345, 31345, 62688, 9444768994536342945948, []⟩,
⟨5460, 4722384497336874434574, 36028797019488270, 9444732965876729380878, 6607, 6607, 13212, 9444768994673748869148, []⟩,
⟨5460, 9444732965808010166286, 9444732965739290951694, 9444732965876729380878, 1166, 1166, 2332, 18889465931616020332572, []⟩,
⟨5460, 302231472918124522635276, 302231454903794732630028, 302231490932454312640524, 31345, 31345, 62688, 604462945836249045270552, []⟩,
⟨5460, 302231472918124522635342, 302231454903794732630094, 302231490932454312640590, 31345, 31345, 62688, 604462945836249045270684, []⟩,
⟨5460, 302232607825230620262414, 302232607825161901047822, 302232607825299339477006, 28494, 28494, 56988, 604465215650461240524828, []⟩,
⟨5460, 19342813113834135515037708, 19342813113834066795823116, 19342813113834204234252300, 31345, 31345, 62688, 38685626227668271030075416, []⟩,
⟨5460, 19342813114115610491748366, 19342813114115541772533774, 19342813114115679210962958, 31345, 31345, 62688, 38685626228231220983496732, []⟩,
⟨5460, 19342813131848534024257614, 19342813113834204234252366, 19342813149862863814262862, 2851, 2851, 5700, 38685626263697068048515228, []⟩,
⟨5460, 19342814266755640121884686, 19342814266755571402670094, 19342814266755708841099278, 31345, 31345, 62688, 38685628533511280243769372, []⟩,
⟨5460, 19342886900810430353244174, 19342886900810361634029582, 19342886900810499072458766, 31345, 31345, 62688, 38685773801620860706488348, []⟩,
⟨5460, 19342886901091905329954832, 19342886901091836610740240, 19342886901091974049169424, 31345, 31345, 62688, 38685773802183810659909664, []⟩,
⟨5460, 19342886918824828862464080, 19342886900810499072458832, 19342886936839158652469328, 31345, 31345, 62688, 38685773837649657724928160, []⟩,
⟨5460, 19342888053731934960091152, 19342888053731866240876560, 19342888053732003679305744, 31345, 31345, 62688, 38685776107463869920182304, []⟩,
⟨5460, 19347535498331334949994508, 19342813149862863814262796, 19352257846799806085726220, 31345, 31345, 62688, 38695070996662669899989016, []⟩,
⟨5460, 19347535498331334949994574, 19342813149862863814262862, 19352257846799806085726286, 28494, 28494, 56988, 38695070996662669899989148, []⟩,
⟨5460, 19347535498331334949998606, 19342813149862863814266894, 19352257846799806085730318, 31345, 31345, 62688, 38695070996662669899997212, []⟩,
⟨5460, 19347535498331334949998672, 19342813149862863814266960, 19352257846799806085730384, 31345, 31345, 62688, 38695070996662669899997344, []⟩,
⟨5460, 19347535498331334950518800, 19342813149862863814787088, 19352257846799806086250512, 15672, 15672, 31344, 38695070996662669901037600, []⟩,
⟨5460, 19347535498331334966771726, 19342813149862863831040014, 19352257846799806102503438, 31345, 31345, 62688, 38695070996662669933543452, []⟩,
⟨5460, 19347535498331334966771792, 19342813149862863831040080, 19352257846799806102503504, 31345, 31345, 62688, 38695070996662669933543584, []⟩,
⟨5460, 19347535498331403669733392, 19342813149862863814787088, 19352257846799943524679696, 15672, 15672, 31344, 38695070996662807339466784, []⟩,
⟨5460, 19352257846799874805465104, 19352257846799806086250512, 19352257846799943524679696, 15672, 15672, 31344, 38704515693599749610930208, []⟩,
⟨5460, 19645044568737792808714254, 19645044568737724089499662, 19645044568737861527928846, 1425, 1425, 2850, 39290089137475585617428508, []⟩,
⟨5460, 19645044569019267785424912, 19645044569019199066210320, 19645044569019336504639504, 31345, 31345, 62688, 39290089138038535570849824, []⟩,
⟨5460, 19645044586752191317934094, 19645044568737861527928846, 19645044604766521107939342, 29919, 29919, 59838, 39290089173504382635868188, []⟩,
⟨5460, 19645044586752191317934160, 19645044568737861527928912, 19645044604766521107939408, 31345, 31345, 62688, 39290089173504382635868320, []⟩,
⟨5460, 19645045721659297415561232, 19645045721659228696346640, 19645045721659366134775824, 31345, 31345, 62688, 39290091443318594831122464, []⟩,
⟨5460, 1237944761651863144544337930, 9444732965739290427402, 2475880078570760549798248458, 31345, 31345, 62688, 2475889523303726289088675860, []⟩,
⟨5460, 1237944761651863144544337996, 9444732965739290427468, 2475880078570760549798248524, 31345, 31345, 62688, 2475889523303726289088675992, []⟩,
⟨5460, 1237944761651863144544862222, 9444732965739290951694, 2475880078570760549798772750, 2677, 2677, 5354, 2475889523303726289089724444, []⟩,
⟨5460, 1237944761651863145618079756, 9444732965740364169228, 2475880078570760550871990284, 31345, 31345, 62688, 2475889523303726291236159512, []⟩,
⟨5460, 1237944761651863145618079822, 9444732965740364169294, 2475880078570760550871990350, 31345, 31345, 62688, 2475889523303726291236159644, []⟩,
⟨5460, 1237944761651863145618083854, 9444732965740364173326, 2475880078570760550871994382, 31345, 31345, 62688, 2475889523303726291236167708, []⟩,
⟨5460, 1237944761651863145618083920, 9444732965740364173392, 2475880078570760550871994448, 31345, 31345, 62688, 2475889523303726291236167840, []⟩,
⟨5460, 1237944761651863145618604048, 9444732965740364693520, 2475880078570760550872514576, 15672, 15672, 31344, 2475889523303726291237208096, []⟩,
⟨5460, 1237944761651863145634856974, 9444732965740380946446, 2475880078570760550888767502, 1425, 1425, 2850, 2475889523303726291269713948, []⟩,
⟨5460, 1237944761651863145634857040, 9444732965740380946512, 2475880078570760550888767568, 31345, 31345, 62688, 2475889523303726291269714080, []⟩,
⟨5460, 1237944761651863281983291406, 9444732965876729380878, 2475880078570760687237201934, 9586, 9586, 19170, 2475889523303726563966582812, []⟩,
⟨5460, 1237944761651863281983291472, 9444732965876729380944, 2475880078570760687237202000, 15672, 15672, 31344, 2475889523303726563966582944, []⟩,
⟨5460, 1237944761651867542590849036, 9444732970137336938508, 2475880078570764947844759564, 31345, 31345, 62688, 2475889523303735085181698072, []⟩,
⟨5460, 1237944761651867542590849102, 9444732970137336938574, 2475880078570764947844759630, 31345, 31345, 62688, 2475889523303735085181698204, []⟩,
⟨5460, 1237944761651867542590853200, 9444732970137336942672, 2475880078570764947844763728, 31345, 31345, 62688, 2475889523303735085181706400, []⟩,
⟨5460, 1237944761651867542591373328, 9444732970137337462800, 2475880078570764947845283856, 15672, 15672, 31344, 2475889523303735085182746656, []⟩,
⟨5460, 1237944761651867542607626320, 9444732970137353715792, 2475880078570764947861536848, 31345, 31345, 62688, 2475889523303735085215252640, []⟩,
⟨5460, 1237944761669877611773296654, 9444732965876729380878, 2475880078606789346817212430, 13988, 13988, 27976, 2475889523339755223546593308, []⟩,
⟨5460, 1237944761669877611773296720, 9444732965876729380944, 2475880078606789346817212496, 15672, 15672, 31344, 2475889523339755223546593440, []⟩,
⟨5460, 2475880078570760618517987342, 2475880078570760549798772750, 2475880078570760687237201934, 5010, 5010, 10018, 4951760157141521237035974684, []⟩,
⟨5460, 2475880078571042093494698000, 2475880078571042024775483408, 2475880078571042162213912592, 15672, 15672, 31344, 4951760157142084186989396000, []⟩,
⟨5460, 2475880078588775017027207182, 2475880078570760687237201934, 2475880078606789346817212430, 14594, 14594, 29186, 4951760157177550034054414364, []⟩,
⟨5460, 2475880078588775017027207248, 2475880078570760687237202000, 2475880078606789346817212496, 15672, 15672, 31344, 4951760157177550034054414496, []⟩,
⟨5460, 2475880079723682123124834320, 2475880079723682054405619728, 2475880079723682191844048912, 15672, 15672, 31344, 4951760159447364246249668640, []⟩,
⟨5460, 79228162514264337662263689228, 79228162514264337593544474636, 79228162514264337730982903820, 31345, 31345, 62688, 158456325028528675324527378456, []⟩,
⟨5460, 79228162514264619137240399886, 79228162514264619068521185294, 79228162514264619205959614478, 31345, 31345, 62688, 158456325028529238274480799772, []⟩,
⟨5460, 79228162515417259166870536206, 79228162515417259098151321614, 79228162515417259235589750798, 31345, 31345, 62688, 158456325030834518333741072412, []⟩,
⟨5460, 79228162588051313957101895694, 79228162588051313888382681102, 79228162588051314025821110286, 28494, 28494, 56988, 158456325176102627914203791388, []⟩,
⟨5460, 79228162588051595432078606352, 79228162588051595363359391760, 79228162588051595500797820944, 31345, 31345, 62688, 158456325176103190864157212704, []⟩,
⟨5460, 79228162588069328355611115534, 79228162588051314025821110286, 79228162588087342685401120782, 2851, 2851, 5700, 158456325176138656711222231068, []⟩,
⟨5460, 79228162588069328355611115600, 79228162588051314025821110352, 79228162588087342685401120848, 31345, 31345, 62688, 158456325176138656711222231200, []⟩,
⟨5460, 79228162589204235461708742672, 79228162589204235392989528080, 79228162589204235530427957264, 31345, 31345, 62688, 158456325178408470923417485344, []⟩,
⟨5460, 79228167236648834861698646028, 79228162514300366390562914316, 79228171958997303332834377740, 31345, 31345, 62688, 158456334473297669723397292056, []⟩,
⟨5460, 79228167236648834861698646094, 79228162514300366390562914382, 79228171958997303332834377806, 31345, 31345, 62688, 158456334473297669723397292188, []⟩,
⟨5460, 79228167236648834861698650126, 79228162514300366390562918414, 79228171958997303332834381838, 31345, 31345, 62688, 158456334473297669723397300252, []⟩,
⟨5460, 79228167236648834861698650192, 79228162514300366390562918480, 79228171958997303332834381904, 31345, 31345, 62688, 158456334473297669723397300384, []⟩,
⟨5460, 79228167236648834861699170320, 79228162514300366390563438608, 79228171958997303332834902032, 15672, 15672, 31344, 158456334473297669723398340640, []⟩,
⟨5460, 79228167236648834861715423246, 79228162514300366390579691534, 79228171958997303332851154958, 31345, 31345, 62688, 158456334473297669723430846492, []⟩,
⟨5460, 79228167236648834861715423312, 79228162514300366390579691600, 79228171958997303332851155024, 31345, 31345, 62688, 158456334473297669723430846624, []⟩,
⟨5460, 79228167236648834930418384912, 79228162514300366390563438608, 79228171958997303470273331216, 15672, 15672, 31344, 158456334473297669860836769824, []⟩,
⟨5460, 79228171958997303401554116624, 79228171958997303332834902032, 79228171958997303470273331216, 15672, 15672, 31344, 158456343917994606803108233248, []⟩,
⟨5460, 79228464745719522794534076432, 79228464745719522725814861840, 79228464745719522863253291024, 31345, 31345, 62688, 158456929491439045589068152864, []⟩,
⟨5460, 79228464745737255718066585614, 79228464745719241388276580366, 79228464745755270047856590862, 31345, 31345, 62688, 158456929491474511436133171228, []⟩,
⟨5460, 79228464745737255718066585680, 79228464745719241388276580432, 79228464745755270047856590928, 31345, 31345, 62688, 158456929491474511436133171360, []⟩,
⟨5460, 79228464746872162824164212752, 79228464746872162755444998160, 79228464746872162892883427344, 31345, 31345, 62688, 158456929493744325648328425504, []⟩,
⟨5460, 5070602400912935620454041780236, 5070602400912917606124251774988, 5070602400912953634783831785484, 31345, 31345, 62688, 10141204801825871240908083560472, []⟩,
⟨5460, 5070602400986722596748879986702, 5070602400986704582419089981454, 5070602400986740611078669991950, 31345, 31345, 62688, 10141204801973445193497759973404, []⟩,
⟨5460, 5070602405635302103254967521294, 5070602400912953634783831789582, 5070602410357650571726103253006, 31345, 31345, 62688, 10141204811270604206509935042588, []⟩,
⟨5460, 5070602703144390524111335456782, 5070602703144372509781545451534, 5070602703144408538441125462030, 31345, 31345, 62688, 10141205406288781048222670913564, []⟩,
⟨5460, 5070621743799836430815675285520, 5070621743799818416485885280272, 5070621743799854445145465290768, 31345, 31345, 62688, 10141243487599672861631350571040, []⟩,
⟨5460, 5070621748448415937321762816014, 5070621743726067468850627084302, 5070621753170764405792898547726, 31345, 31345, 62688, 10141243496896831874643525632028, []⟩,
⟨5460, 5070621748448415937321762820112, 5070621743726067468850627088400, 5070621753170764405792898551824, 31345, 31345, 62688, 10141243496896831874643525640224, []⟩,
⟨5460, 5070621748448415937321779593232, 5070621743726067468850643861520, 5070621753170764405792915324944, 31345, 31345, 62688, 10141243496896831874643559186464, []⟩,
⟨5460, 5070622045957504358178130755600, 5070622045957486343848340750352, 5070622045957522372507920760848, 31345, 31345, 62688, 10141244091915008716356261511200, []⟩,
⟨5460, 5071840345674569469131357159436, 5070602410357650571726103248908, 5073078280991488366536611069964, 31345, 31345, 62688, 10143680691349138938262714318872, []⟩,
⟨5460, 5071840345674569469131373936654, 5070602410357650571726120026126, 5073078280991488366536627847182, 31345, 31345, 62688, 10143680691349138938262747873308, []⟩,
⟨5460, 5071840345674569469132430901262, 5070602410357650571727176990734, 5073078280991488366537684811790, 31345, 31345, 62688, 10143680691349138938264861802524, []⟩,
⟨5460, 5071840345674569469132430905360, 5070602410357650571727176994832, 5073078280991488366537684815888, 31345, 31345, 62688, 10143680691349138938264861810720, []⟩,
⟨5460, 5071840345674569469132447678480, 5070602410357650571727193767952, 5073078280991488366537701589008, 31345, 31345, 62688, 10143680691349138938264895356960, []⟩,
⟨5460, 5071840345674569469268796112912, 5070602410357650571863542202384, 5073078280991488366674050023440, 15672, 15672, 31344, 10143680691349138938537592225824, []⟩,
⟨5460, 5071840345674569473529403670542, 5070602410357650576124149760014, 5073078280991488370934657581070, 31345, 31345, 62688, 10143680691349138947058807341084, []⟩,
⟨5460, 5071840345674569473529403674640, 5070602410357650576124149764112, 5073078280991488370934657585168, 31345, 31345, 62688, 10143680691349138947058807349280, []⟩,
⟨5460, 5071840345674569473529420447760, 5070602410357650576124166537232, 5073078280991488370934674358288, 31345, 31345, 62688, 10143680691349138947058840895520, []⟩,
⟨5460, 5071840345674587483598586118160, 5070602410357650571863542202384, 5073078280991524395333630033936, 15672, 15672, 31344, 10143680691349174967197172236320, []⟩,
⟨5460, 5073078280991506381003840028688, 5073078280991488366674050023440, 5073078280991524395333630033936, 15672, 15672, 31344, 10146156561983012762007680057376, []⟩,
⟨5460, 5149830563427199958047585730574, 5149830563427181943717795725326, 5149830563427217972377375735822, 31345, 31345, 62688, 10299661126854399916095171461148, []⟩,
⟨5460, 5149830563500986934342423937040, 5149830563500968920012633931792, 5149830563501004948672213942288, 31345, 31345, 62688, 10299661127001973868684847874080, []⟩,
⟨5460, 5149830568149566440848511471632, 5149830563427217972377375739920, 5149830572871914909319647203344, 31345, 31345, 62688, 10299661136299132881697022943264, []⟩,
⟨5460, 5149830568149566440848528244752, 5149830563427217972377392513040, 5149830572871914909319663976464, 31345, 31345, 62688, 10299661136299132881697056489504, []⟩,
⟨5460, 5149830865658654861704879407120, 5149830865658636847375089401872, 5149830865658672876034669412368, 31345, 31345, 62688, 10299661731317309723409758814240, []⟩,
⟨5460, 324518553658426726783156020838410, 524298, 649037107316853453566312041152522, 31345, 31345, 62688, 649037107316853453566312041676820, []⟩,
⟨5460, 324518553658426726783157094580236, 1074266124, 649037107316853453566313114894348, 31345, 31345, 62688, 649037107316853453566314189160472, []⟩,
⟨5460, 324518553658426726787554067349516, 4398047035404, 649037107316853453570710087663628, 31345, 31345, 62688, 649037107316853453575108134699032, []⟩,
⟨5460, 324518553658426727069029044060174, 285873023746062, 649037107316853453852185064374286, 31345, 31345, 62688, 649037107316853454138058088120348, []⟩,
⟨5460, 324518553658426762811953039802382, 36028797019488270, 649037107316853489595109060116494, 11572, 11572, 23142, 649037107316853525623906079604764, []⟩,
⟨5460, 324518553658427879704661701427214, 1152921505681113102, 649037107316854606487817721741326, 28494, 28494, 56988, 649037107316855759409323402854428, []⟩,
⟨5460, 324518553658427879709058674196494, 1152925902653882382, 649037107316854606492214694510606, 31345, 31345, 62688, 649037107316855759418117348392988, []⟩,
⟨5460, 324518553658500513759450859044876, 73786976294838730764, 649037107316927240542606879358988, 31345, 31345, 62688, 649037107317001027518901718089752, []⟩,
⟨5460, 324518553658500513759451932786702, 73786976295912472590, 649037107316927240542607953100814, 31345, 31345, 62688, 649037107317001027518903865573404, []⟩,
⟨5460, 324518553658500513763848905555982, 73786980692885241870, 649037107316927240547004925870094, 31345, 31345, 62688, 649037107317001027527697811111964, []⟩,
⟨5460, 324518553658500514040926909497360, 73787257770889183248, 649037107316927240824082929811472, 31345, 31345, 62688, 649037107317001028081853818994720, []⟩,
⟨5460, 324518553658500514045323882266640, 73787262167861952528, 649037107316927240828479902580752, 31345, 31345, 62688, 649037107317001028090647764533280, []⟩,
⟨5460, 324518553658500531773918088003600, 73823005091857694736, 649037107316927240542744318312464, 15672, 15672, 31344, 649037107317001063547836176007200, []⟩,
⟨5460, 324518553658500549788247878008848, 73823005091857694736, 649037107316927276571403898322960, 15672, 15672, 31344, 649037107317001099576495756017696, []⟩,
⟨5460, 324518553658501666680955465891854, 74939897799445577742, 649037107316928393464111486205966, 1425, 1425, 2850, 649037107317003333361910931783708, []⟩,
⟨5460, 324518553658501666680956539633680, 74939897800519319568, 649037107316928393464112559947792, 31345, 31345, 62688, 649037107317003333361913079267360, []⟩,
⟨5460, 324518553658501666685353512402960, 74939902197492088848, 649037107316928393468509532717072, 31345, 31345, 62688, 649037107317003333370707024805920, []⟩,
⟨5460, 324518553667871459748895311265806, 9444732965739290951694, 649037107326298186532051331579918, 14335, 14335, 28668, 649037107335742919497790622531612, []⟩,
⟨5460, 324518553667871459748896385007632, 9444732965740364693520, 649037107326298186532052405321744, 15672, 15672, 31344, 649037107335742919497792770015264, []⟩,
⟨5460, 324518553667871459753293357776912, 9444732970137337462800, 649037107326298186536449378091024, 15672, 15672, 31344, 649037107335742919506586715553824, []⟩,
⟨5460, 324518553960658181686813314514956, 302231454903657294200844, 649037107619084908469969334829068, 31345, 31345, 62688, 649037107921316363373626629029912, []⟩,
⟨5460, 324518553960658181686814388256782, 302231454903658367942670, 649037107619084908469970408570894, 31345, 31345, 62688, 649037107921316363373628776513564, []⟩,
⟨5460, 324518553960658181691211361026062, 302231454908055340711950, 649037107619084908474367381340174, 31345, 31345, 62688, 649037107921316363382422722052124, []⟩,
⟨5460, 324518553960658181968288291225614, 302231455185132270911502, 649037107619084908751444311539726, 31345, 31345, 62688, 649037107921316363936576582451228, []⟩,
⟨5460, 324518553960658181968289364967440, 302231455185133344653328, 649037107619084908751445385281552, 31345, 31345, 62688, 649037107921316363936578729934880, []⟩,
⟨5460, 324518553960658181972686337736720, 302231455189530317422608, 649037107619084908755842358050832, 31345, 31345, 62688, 649037107921316363945372675473440, []⟩,
⟨5460, 324518553960658199701280543473680, 302231490932454313164816, 649037107619084908470106773782544, 15672, 15672, 31344, 649037107921316399402561086947360, []⟩,
⟨5460, 324518553960658217715610333478928, 302231490932454313164816, 649037107619084944498766353793040, 15672, 15672, 31344, 649037107921316435431220666957856, []⟩,
⟨5460, 324518553960659334608317921361934, 302232607825161901047822, 649037107619086061391473941676046, 2851, 2851, 5700, 649037107921318669216635842723868, []⟩,
⟨5460, 324518553960659334608318995103760, 302232607825162974789648, 649037107619086061391475015417872, 31345, 31345, 62688, 649037107921318669216637990207520, []⟩,
⟨5460, 324518553960659334612715967873040, 302232607829559947558928, 649037107619086061395871988187152, 31345, 31345, 62688, 649037107921318669225431935746080, []⟩,
⟨5460, 324519791598466012163430919704588, 2475880078570760549798252556, 649037107316853453566312041156620, 31345, 31345, 62688, 649039583196932024326861839409176, []⟩,
⟨5460, 324519791598466012163430936477708, 2475880078570760549815025676, 649037107316853453566312057929740, 31345, 31345, 62688, 649039583196932024326861872955416, []⟩,
⟨5460, 324519791598466012163432010219534, 2475880078570760550888767502, 649037107316853453566313131671566, 29919, 29919, 59838, 649039583196932024326864020439068, []⟩,
⟨5460, 324519791598466012163499639439374, 2475880078570760549798772750, 649037107316853453566449480105998, 9412, 9412, 18824, 649039583196932024326999278878748, []⟩,
⟨5460, 324519791598466012163568358653966, 2475880078570760687237201934, 649037107316853453566449480105998, 2159, 2159, 4318, 649039583196932024327136717307932, []⟩,
⟨5460, 324519791598466012167828966215694, 2475880078570764947844763662, 649037107316853453570710087667726, 31345, 31345, 62688, 649039583196932024335657932431388, []⟩,
⟨5460, 324519791598466012167828982988814, 2475880078570764947861536782, 649037107316853453570710104440846, 31345, 31345, 62688, 649039583196932024335657965977628, []⟩,
⟨5460, 324519791598466012444905896411148, 2475880078571042024774959116, 649037107316853453847787017863180, 31345, 31345, 62688, 649039583196932024889811792822296, []⟩,
⟨5460, 324519791598466012444905896415246, 2475880078571042024774963214, 649037107316853453847787017867278, 31345, 31345, 62688, 649039583196932024889811792830492, []⟩,
⟨5460, 324519791598466012444905913188366, 2475880078571042024791736334, 649037107316853453847787034640398, 31345, 31345, 62688, 649039583196932024889811826376732, []⟩,
⟨5460, 324519791598466012444906970152974, 2475880078571042025848700942, 649037107316853453847788091605006, 31345, 31345, 62688, 649039583196932024889813940305948, []⟩,
⟨5460, 324519791598466012444906970157072, 2475880078571042025848705040, 649037107316853453847788091609104, 31345, 31345, 62688, 649039583196932024889813940314144, []⟩,
⟨5460, 324519791598466012444906986930192, 2475880078571042025865478160, 649037107316853453847788108382224, 31345, 31345, 62688, 649039583196932024889813973860384, []⟩,
⟨5460, 324519791598466012444974616150032, 2475880078571042024775483408, 649037107316853453847924456816656, 15672, 15672, 31344, 649039583196932024889949232300064, []⟩,
⟨5460, 324519791598466012445043335364624, 2475880078571042162213912592, 649037107316853453847924456816656, 15672, 15672, 31344, 649039583196932024890086670729248, []⟩,
⟨5460, 324519791598466012449303942926352, 2475880078571046422821474320, 649037107316853453852185064378384, 31345, 31345, 62688, 649039583196932024898607885852704, []⟩,
⟨5460, 324519791598466012449303959699472, 2475880078571046422838247440, 649037107316853453852185081151504, 31345, 31345, 62688, 649039583196932024898607919398944, []⟩,
⟨5460, 324519791598466048192227938668560, 2475880078606789346817216528, 649037107316853489595109060120592, 15672, 15672, 31344, 649039583196932096384455877337120, []⟩,
⟨5460, 324519791598466048192227955441680, 2475880078606789346833989648, 649037107316853489595109076893712, 15672, 15672, 31344, 649039583196932096384455910883360, []⟩,
⟨5460, 324519791598467165084935526547468, 2475880079723682054405095436, 649037107316854606487816647999500, 31345, 31345, 62688, 649039583196934330169871053094936, []⟩,
⟨5460, 324519791598467165084935526551566, 2475880079723682054405099534, 649037107316854606487816648003598, 31345, 31345, 62688, 649039583196934330169871053103132, []⟩,
⟨5460, 324519791598467165084935543324686, 2475880079723682054421872654, 649037107316854606487816664776718, 31345, 31345, 62688, 649039583196934330169871086649372, []⟩,
⟨5460, 324519791598467165084936600289294, 2475880079723682055478837262, 649037107316854606487817721741326, 2851, 2851, 5700, 649039583196934330169873200578588, []⟩,
⟨5460, 324519791598467165084936600293392, 2475880079723682055478841360, 649037107316854606487817721745424, 31345, 31345, 62688, 649039583196934330169873200586784, []⟩,
⟨5460, 324519791598467165084936617066512, 2475880079723682055495614480, 649037107316854606487817738518544, 31345, 31345, 62688, 649039583196934330169873234133024, []⟩,
⟨5460, 324519791598467165085004246286352, 2475880079723682054405619728, 649037107316854606487954086952976, 15672, 15672, 31344, 649039583196934330170008492572704, []⟩,
⟨5460, 324519791598467165085072965500944, 2475880079723682191844048912, 649037107316854606487954086952976, 15672, 15672, 31344, 649039583196934330170145931001888, []⟩,
⟨5460, 324519791598467165089333573062672, 2475880079723686452451610640, 649037107316854606492214694514704, 31345, 31345, 62688, 649039583196934330178667146125344, []⟩,
⟨5460, 324519791598467165089333589835792, 2475880079723686452468383760, 649037107316854606492214711287824, 31345, 31345, 62688, 649039583196934330178667179671584, []⟩,
⟨5460, 324519791603188378646300565176334, 2475880078570760549798772750, 649037107326298186532051331579918, 14247, 14247, 28494, 649039583206376757292601130352668, []⟩,
⟨5460, 324519791603188378646301638918160, 2475880078570760550872514576, 649037107326298186532052405321744, 15672, 15672, 31344, 649039583206376757292603277836320, []⟩,
⟨5460, 324519791603188378650698611687440, 2475880078570764947845283856, 649037107326298186536449378091024, 15672, 15672, 31344, 649039583206376757301397223374880, []⟩,
⟨5460, 324519791603188396660699074396174, 2475880078606789346817212430, 649037107326298186532051331579918, 2765, 2765, 5528, 649039583206376793321398148792348, []⟩,
⟨5460, 324519791603188396660699074400272, 2475880078606789346817216528, 649037107326298186532051331584016, 15672, 15672, 31344, 649039583206376793321398148800544, []⟩,
⟨5460, 324519791603188396660699091173392, 2475880078606789346833989648, 649037107326298186532051348357136, 15672, 15672, 31344, 649039583206376793321398182346784, []⟩,
⟨5460, 649037107316853471580779270111246, 649037107316853453566449480105998, 649037107316853489595109060116494, 19775, 19775, 39548, 1298074214633706943161558540222492, []⟩,
⟨5460, 649037107316927258557074108317712, 649037107316927240542744318312464, 649037107316927276571403898322960, 15672, 15672, 31344, 1298074214633854517114148216635424, []⟩,
⟨5460, 649037107321575838063580195852304, 649037107316853489595109060120592, 649037107326298186532051331584016, 15672, 15672, 31344, 1298074214643151676127160391704608, []⟩,
⟨5460, 649037107321575838063580212625424, 649037107316853489595109076893712, 649037107326298186532051348357136, 15672, 15672, 31344, 1298074214643151676127160425250848, []⟩,
⟨5460, 649037107619084926484436563787792, 649037107619084908470106773782544, 649037107619084944498766353793040, 15672, 15672, 31344, 1298074215238169852968873127575584, []⟩]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6000 in
def SS : List Sp := [
⟨5440, 68719738890, 31344, [(5445, true), (5456, true)]⟩,
⟨5440, 68719738890, 1425, [(5444, true), (5457, true)]⟩,
⟨5440, 1152921573326585868, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 1152921573326585868, 1425, [(5444, true), (5457, true)]⟩,
⟨5440, 281543696449548, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 281543696449548, 1425, [(5444, true), (5457, true)]⟩,
⟨5380, 18014467228958730, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 18014467228958730, 1425, [(5397, true), (5444, true)]⟩,
⟨5380, 18014467228958796, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 18014467228958796, 1425, [(5397, true), (5444, true)]⟩,
⟨5380, 5070602400912935620454041780236, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 5070602400912935620454041780236, 1425, [(5396, true), (5445, true)]⟩,
⟨5440, 302231454903726013415436, 31344, [(5445, true), (5456, true)]⟩,
⟨5440, 302231454903726013415436, 1425, [(5444, true), (5457, true)]⟩,
⟨5440, 302232607825230620262414, 28494, [(5441, true), (5460, true)]⟩,
⟨5440, 302232607825230620262414, 4275, [(5445, true), (5456, true)]⟩,
⟨5440, 302231455185200990126094, 29919, [(5445, true), (5456, true)]⟩,
⟨5440, 302231455185200990126094, 2850, [(5444, true), (5457, true)]⟩,
⟨5380, 302231472918124522635276, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 302231472918124522635276, 1425, [(5396, true), (5445, true)]⟩,
⟨5380, 302231472918124522635342, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 302231472918124522635342, 1425, [(5396, true), (5445, true)]⟩,
⟨5380, 5070602703144390524111335456782, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 5070602703144390524111335456782, 1425, [(5396, true), (5445, true)]⟩,
⟨5440, 73786976363557945356, 29919, [(5445, true), (5456, true)]⟩,
⟨5440, 73786976363557945356, 2850, [(5444, true), (5457, true)]⟩,
⟨5440, 74939897868164792334, 29919, [(5441, true), (5460, true)]⟩,
⟨5440, 74939897868164792334, 2850, [(5445, true), (5456, true)]⟩,
⟨5440, 73787257838534656014, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 73787257838534656014, 1425, [(5444, true), (5457, true)]⟩,
⟨5380, 73804990762067165196, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 73804990762067165196, 1425, [(5396, true), (5445, true)]⟩,
⟨5380, 73804990762067165262, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 73804990762067165262, 1425, [(5397, true), (5444, true)]⟩,
⟨5380, 5070602400986722596748879986702, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 5070602400986722596748879986702, 1425, [(5396, true), (5445, true)]⟩,
⟨5440, 9444732965808010166286, 1166, [(5441, true), (5460, true)]⟩,
⟨5440, 9444732965808010166286, 16104, [(5445, true), (5456, true)]⟩,
⟨5440, 9444732965808010166286, 15499, [(5444, true), (5457, true)]⟩,
⟨5120, 4722384497336874434572, 27070, [(5124, true), (5457, true)]⟩,
⟨5120, 4722384497336874434572, 5699, [(5205, true), (5376, true)]⟩,
⟨5120, 4722384497336874434574, 6606, [(5121, true), (5460, true)]⟩,
⟨5120, 4722384497336874434574, 4965, [(5125, true), (5456, true)]⟩,
⟨5120, 4722384497336874434574, 16924, [(5124, true), (5457, true)]⟩,
⟨5120, 4722384497336874434574, 17917, [(5205, true), (5376, true)]⟩,
⟨5120, 4722384497336874434574, 1943, [(5204, true), (5377, true)]⟩,
⟨5120, 4722384497336874434574, 17183, [(5200, true), (5381, true)]⟩,
⟨5140, 4722384497268154695690, 1425, [(5205, true), (5396, true)]⟩,
⟨5140, 4722384497268154695690, 31344, [(5204, true), (5397, true)]⟩,
⟨5140, 4722384497268154695756, 1425, [(5205, true), (5396, true)]⟩,
⟨5140, 4722384497268154695756, 31344, [(5204, true), (5397, true)]⟩,
⟨5140, 5070602405635302103254967517196, 2850, [(5205, true), (5396, true)]⟩,
⟨5140, 5070602405635302103254967517196, 29919, [(5204, true), (5397, true)]⟩,
⟨5140, 4722384497268171472908, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 4722384497268171472908, 1425, [(5205, true), (5396, true)]⟩,
⟨5140, 4722384497268171472974, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 4722384497268171472974, 1425, [(5205, true), (5396, true)]⟩,
⟨5140, 5070602405635302103254984294414, 1425, [(5205, true), (5396, true)]⟩,
⟨5140, 5070602405635302103254984294414, 31344, [(5204, true), (5397, true)]⟩,
⟨5140, 4722384497268154699788, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 4722384497268154699788, 1425, [(5205, true), (5396, true)]⟩,
⟨5140, 4722384497268154699854, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 4722384497268154699854, 1425, [(5205, true), (5396, true)]⟩,
⟨5140, 5070602405635302103254967521294, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 5070602405635302103254967521294, 1425, [(5205, true), (5396, true)]⟩,
⟨5140, 4722384497268155219982, 13168, [(5141, true), (5460, true)]⟩,
⟨5140, 4722384497268155219982, 19471, [(5205, true), (5396, true)]⟩,
⟨5140, 4722384497268155219982, 130, [(5204, true), (5397, true)]⟩,
⟨5136, 4722384497268154957837, 5181, [(5141, true), (5456, true)]⟩,
⟨5136, 4722384497268154957837, 13427, [(5205, true), (5392, true)]⟩,
⟨5136, 4722384497268154957837, 14161, [(5200, true), (5397, true)]⟩,
⟨5184, 4722366482938364952589, 16406, [(5204, true), (5441, true)]⟩,
⟨5184, 4722366482938364952589, 1943, [(5200, true), (5445, true)]⟩,
⟨5184, 4722366482938364952589, 14420, [(5188, true), (5457, true)]⟩,
⟨5440, 79228162514264337662263689228, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 79228162514264337662263689228, 1425, [(5445, true), (5456, true)]⟩,
⟨5440, 79228162515417259166870536206, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 79228162515417259166870536206, 1425, [(5444, true), (5457, true)]⟩,
⟨5440, 79228162514264619137240399886, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 79228162514264619137240399886, 1425, [(5445, true), (5456, true)]⟩,
⟨5380, 79228162514282352060772909068, 31344, [(5397, true), (5444, true)]⟩,
⟨5380, 79228162514282352060772909068, 1425, [(5396, true), (5445, true)]⟩,
⟨5380, 79228162514282352060772909134, 1425, [(5397, true), (5444, true)]⟩,
⟨5380, 79228162514282352060772909134, 31344, [(5396, true), (5445, true)]⟩,
⟨5380, 5149830563427199958047585730574, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 5149830563427199958047585730574, 1425, [(5396, true), (5445, true)]⟩,
⟨5440, 79228464745719241319557365774, 1425, [(5445, true), (5456, true)]⟩,
⟨5440, 79228464745719241319557365774, 31344, [(5444, true), (5457, true)]⟩,
⟨5440, 79228464746872162824164212752, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 79228464746872162824164212752, 1425, [(5444, true), (5457, true)]⟩,
⟨5440, 79228464745719522794534076432, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 79228464745719522794534076432, 1425, [(5445, true), (5456, true)]⟩,
⟨5380, 79228464745737255718066585614, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 79228464745737255718066585614, 1425, [(5396, true), (5445, true)]⟩,
⟨5380, 79228464745737255718066585680, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 79228464745737255718066585680, 1425, [(5396, true), (5445, true)]⟩,
⟨5380, 5149830865658654861704879407120, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 5149830865658654861704879407120, 1425, [(5396, true), (5445, true)]⟩,
⟨5440, 79228162588051313957101895694, 28494, [(5441, true), (5460, true)]⟩,
⟨5440, 79228162588051313957101895694, 4275, [(5445, true), (5456, true)]⟩,
⟨5440, 79228162589204235461708742672, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 79228162589204235461708742672, 1425, [(5444, true), (5457, true)]⟩,
⟨5440, 79228162588051595432078606352, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 79228162588051595432078606352, 1425, [(5444, true), (5457, true)]⟩,
⟨5380, 79228162588069328355611115534, 2850, [(5381, true), (5460, true)]⟩,
⟨5380, 79228162588069328355611115534, 29919, [(5396, true), (5445, true)]⟩,
⟨5380, 79228162588069328355611115600, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 79228162588069328355611115600, 1425, [(5396, true), (5445, true)]⟩,
⟨5380, 5149830563500986934342423937040, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 5149830563500986934342423937040, 1425, [(5396, true), (5445, true)]⟩,
⟨5440, 79228171958997303401554116624, 15672, [(5441, true), (5460, true)]⟩,
⟨5440, 79228171958997303401554116624, 1166, [(5441, true), (5444, true), (5445, false)]⟩,
⟨5440, 79228171958997303401554116624, 15931, [(5445, true), (5456, true)]⟩,
⟨5120, 79228167236648834930418384910, 31344, [(5124, true), (5457, true)]⟩,
⟨5120, 79228167236648834930418384910, 1425, [(5205, true), (5376, true)]⟩,
⟨5120, 79228167236648834930418384912, 15672, [(5121, true), (5460, true)]⟩,
⟨5120, 79228167236648834930418384912, 6779, [(5124, true), (5457, true)]⟩,
⟨5120, 79228167236648834930418384912, 17917, [(5205, true), (5376, true)]⟩,
⟨5120, 79228167236648834930418384912, 15672, [(5204, true), (5377, true)]⟩,
⟨5120, 79228167236648834930418384912, 9498, [(5200, true), (5381, true)]⟩,
⟨5140, 79228167236648834861698646028, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 79228167236648834861698646028, 1425, [(5205, true), (5396, true)]⟩,
⟨5140, 79228167236648834861698646094, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 79228167236648834861698646094, 1425, [(5204, true), (5397, true)]⟩,
⟨5140, 5149830568149566440848511467534, 29919, [(5205, true), (5396, true)]⟩,
⟨5140, 5149830568149566440848511467534, 2850, [(5204, true), (5397, true)]⟩,
⟨5140, 79228167236648834861715423246, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 79228167236648834861715423246, 1425, [(5204, true), (5397, true)]⟩,
⟨5140, 79228167236648834861715423312, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 79228167236648834861715423312, 1425, [(5204, true), (5397, true)]⟩,
⟨5140, 5149830568149566440848528244752, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 5149830568149566440848528244752, 1425, [(5204, true), (5397, true)]⟩,
⟨5140, 79228167236648834861698650126, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 79228167236648834861698650126, 1425, [(5204, true), (5397, true)]⟩,
⟨5140, 79228167236648834861698650192, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 79228167236648834861698650192, 1425, [(5205, true), (5396, true)]⟩,
⟨5140, 5149830568149566440848511471632, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 5149830568149566440848511471632, 1425, [(5204, true), (5397, true)]⟩,
⟨5140, 79228167236648834861699170320, 1425, [(5396, true), (5141, true), (5397, false)]⟩,
⟨5140, 79228167236648834861699170320, 15672, [(5141, true), (5460, true)]⟩,
⟨5140, 79228167236648834861699170320, 15672, [(5204, true), (5397, true)]⟩,
⟨5136, 79228167236648834861698908175, 10146, [(5141, true), (5456, true)]⟩,
⟨5136, 79228167236648834861698908175, 13427, [(5205, true), (5392, true)]⟩,
⟨5136, 79228167236648834861698908175, 9196, [(5200, true), (5397, true)]⟩,
⟨5184, 79228167236630820531908902927, 15672, [(5204, true), (5441, true)]⟩,
⟨5184, 79228167236630820531908902927, 6649, [(5185, true), (5188, true), (5189, false)]⟩,
⟨5184, 79228167236630820531908902927, 10448, [(5188, true), (5221, true), (5225, false)]⟩,
⟨5440, 19342813113834135515037708, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 19342813113834135515037708, 1425, [(5444, true), (5457, true)]⟩,
⟨5440, 19342814266755640121884686, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 19342814266755640121884686, 1425, [(5444, true), (5457, true)]⟩,
⟨5440, 19342813114115610491748366, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 19342813114115610491748366, 1425, [(5444, true), (5457, true)]⟩,
⟨5380, 19342813131848534024257548, 2850, [(5397, true), (5444, true)]⟩,
⟨5380, 19342813131848534024257548, 29919, [(5396, true), (5445, true)]⟩,
⟨5380, 19342813131848534024257614, 2850, [(5381, true), (5460, true)]⟩,
⟨5380, 19342813131848534024257614, 29919, [(5397, true), (5444, true)]⟩,
⟨5380, 5070621743726049454520837079054, 31344, [(5397, true), (5444, true)]⟩,
⟨5380, 5070621743726049454520837079054, 1425, [(5396, true), (5445, true)]⟩,
⟨5440, 19645044568737792808714254, 1425, [(5441, true), (5460, true)]⟩,
⟨5440, 19645044568737792808714254, 31344, [(5445, true), (5456, true)]⟩,
⟨5440, 19645045721659297415561232, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 19645045721659297415561232, 1425, [(5444, true), (5457, true)]⟩,
⟨5440, 19645044569019267785424912, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 19645044569019267785424912, 1425, [(5445, true), (5456, true)]⟩,
⟨5380, 19645044586752191317934094, 29919, [(5381, true), (5460, true)]⟩,
⟨5380, 19645044586752191317934094, 2850, [(5397, true), (5444, true)]⟩,
⟨5380, 19645044586752191317934160, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 19645044586752191317934160, 1425, [(5396, true), (5445, true)]⟩,
⟨5380, 5070622045957504358178130755600, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 5070622045957504358178130755600, 1425, [(5397, true), (5444, true)]⟩,
⟨5440, 19342886900810430353244174, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 19342886900810430353244174, 1425, [(5444, true), (5457, true)]⟩,
⟨5440, 19342888053731934960091152, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 19342888053731934960091152, 1425, [(5444, true), (5457, true)]⟩,
⟨5440, 19342886901091905329954832, 31344, [(5441, true), (5460, true)]⟩,
⟨5440, 19342886901091905329954832, 1425, [(5445, true), (5456, true)]⟩,
⟨5380, 19342886918824828862464014, 2850, [(5397, true), (5444, true)]⟩,
⟨5380, 19342886918824828862464014, 29919, [(5396, true), (5445, true)]⟩,
⟨5380, 19342886918824828862464080, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 19342886918824828862464080, 1425, [(5396, true), (5445, true)]⟩,
⟨5380, 5070621743799836430815675285520, 31344, [(5381, true), (5460, true)]⟩,
⟨5380, 5070621743799836430815675285520, 1425, [(5397, true), (5444, true)]⟩,
⟨5440, 19352257846799874805465104, 15672, [(5441, true), (5460, true)]⟩,
⟨5440, 19352257846799874805465104, 15672, [(5445, true), (5456, true)]⟩,
⟨5440, 19352257846799874805465104, 1425, [(5444, true), (5457, true)]⟩,
⟨5120, 19347535498331403669733390, 27070, [(5124, true), (5457, true)]⟩,
⟨5120, 19347535498331403669733390, 5699, [(5205, true), (5376, true)]⟩,
⟨5120, 19347535498331403669733392, 15672, [(5121, true), (5460, true)]⟩,
⟨5120, 19347535498331403669733392, 15672, [(5125, true), (5456, true)]⟩,
⟨5120, 19347535498331403669733392, 15499, [(5124, true), (5457, true)]⟩,
⟨5120, 19347535498331403669733392, 18694, [(5200, true), (5381, true)]⟩,
⟨5140, 19347535498331334949994508, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 19347535498331334949994508, 1425, [(5205, true), (5396, true)]⟩,
⟨5140, 19347535498331334949994574, 28494, [(5141, true), (5460, true)]⟩,
⟨5140, 19347535498331334949994574, 4275, [(5205, true), (5396, true)]⟩,
⟨5140, 5070621748448415937321762816014, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 5070621748448415937321762816014, 1425, [(5205, true), (5396, true)]⟩,
⟨5140, 19347535498331334966771726, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 19347535498331334966771726, 1425, [(5205, true), (5396, true)]⟩,
⟨5140, 19347535498331334966771792, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 19347535498331334966771792, 1425, [(5205, true), (5396, true)]⟩,
⟨5140, 5070621748448415937321779593232, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 5070621748448415937321779593232, 1425, [(5204, true), (5397, true)]⟩,
⟨5140, 19347535498331334949998606, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 19347535498331334949998606, 1425, [(5205, true), (5396, true)]⟩,
⟨5140, 19347535498331334949998672, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 19347535498331334949998672, 1425, [(5205, true), (5396, true)]⟩,
⟨5140, 5070621748448415937321762820112, 31344, [(5141, true), (5460, true)]⟩,
⟨5140, 5070621748448415937321762820112, 1425, [(5205, true), (5396, true)]⟩,
⟨5140, 19347535498331334950518800, 5224, [(5396, true), (5141, true), (5397, false)]⟩,
⟨5140, 19347535498331334950518800, 15672, [(5141, true), (5460, true)]⟩,
⟨5140, 19347535498331334950518800, 4749, [(5205, true), (5396, true)]⟩,
⟨5140, 19347535498331334950518800, 7124, [(5204, true), (5397, true)]⟩,
⟨5136, 19347535498331334950256655, 5138, [(5392, true), (5137, true), (5393, false)]⟩,
⟨5136, 19347535498331334950256655, 15672, [(5141, true), (5456, true)]⟩,
⟨5136, 19347535498331334950256655, 11959, [(5205, true), (5392, true)]⟩,
⟨5184, 19347535480317005160251407, 18349, [(5204, true), (5441, true)]⟩,
⟨5184, 19347535480317005160251407, 14420, [(5188, true), (5457, true)]⟩,
⟨5440, 2475880078570760618517987342, 5009, [(5441, true), (5460, true)]⟩,
⟨5440, 2475880078570760618517987342, 26552, [(5445, true), (5456, true)]⟩,
⟨5440, 2475880078570760618517987342, 1209, [(5444, true), (5457, true)]⟩,
⟨5440, 2475880079723682123124834320, 1425, [(5456, true), (5441, true), (5457, false)]⟩,
⟨5440, 2475880079723682123124834320, 15672, [(5441, true), (5460, true)]⟩,
⟨5440, 2475880079723682123124834320, 15672, [(5444, true), (5457, true)]⟩,
⟨5440, 2475880078571042093494698000, 5224, [(5456, true), (5441, true), (5457, false)]⟩,
⟨5440, 2475880078571042093494698000, 15672, [(5441, true), (5460, true)]⟩,
⟨5440, 2475880078571042093494698000, 11873, [(5444, true), (5457, true)]⟩,
⟨5380, 2475880078588775017027207182, 14593, [(5381, true), (5460, true)]⟩,
⟨5380, 2475880078588775017027207182, 1123, [(5397, true), (5444, true)]⟩,
⟨5380, 2475880078588775017027207182, 17054, [(5396, true), (5445, true)]⟩,
⟨5380, 2475880078588775017027207248, 15672, [(5381, true), (5460, true)]⟩,
⟨5380, 2475880078588775017027207248, 5224, [(5381, true), (5396, true), (5397, false)]⟩,
⟨5380, 2475880078588775017027207248, 9110, [(5397, true), (5444, true)]⟩,
⟨5380, 2475880078588775017027207248, 2764, [(5396, true), (5445, true)]⟩,
⟨5380, 5073078280991506381003840028688, 15672, [(5381, true), (5460, true)]⟩,
⟨5380, 5073078280991506381003840028688, 1425, [(5381, true), (5396, true), (5397, false)]⟩,
⟨5380, 5073078280991506381003840028688, 15672, [(5397, true), (5444, true)]⟩,
⟨4100, 1237944761669877611773296652, 28494, [(4116, true), (5445, true)]⟩,
⟨4100, 1237944761669877611773296652, 4275, [(4437, true), (5124, true)]⟩,
⟨4100, 1237944761669877611773296654, 13988, [(4101, true), (5460, true)]⟩,
⟨4100, 1237944761669877611773296654, 13686, [(4116, true), (5445, true)]⟩,
⟨4100, 1237944761669877611773296654, 14420, [(4437, true), (5124, true)]⟩,
⟨4100, 1237944761669877611773296654, 5181, [(4436, true), (5125, true)]⟩,
⟨4100, 1237944761669877611773296654, 18263, [(4420, true), (5141, true)]⟩,
⟨4100, 1237944761669877611773296718, 31344, [(4116, true), (5445, true)]⟩,
⟨4100, 1237944761669877611773296718, 1425, [(4437, true), (5124, true)]⟩,
⟨4100, 1237944761669877611773296720, 15672, [(4101, true), (5460, true)]⟩,
⟨4100, 1237944761669877611773296720, 1512, [(4116, true), (5445, true)]⟩,
⟨4100, 1237944761669877611773296720, 14420, [(4437, true), (5124, true)]⟩,
⟨4100, 1237944761669877611773296720, 15672, [(4436, true), (5125, true)]⟩,
⟨4100, 1237944761669877611773296720, 18263, [(4420, true), (5141, true)]⟩,
⟨4100, 5071840345674587483598586118158, 28494, [(4116, true), (5445, true)]⟩,
⟨4100, 5071840345674587483598586118158, 4275, [(4437, true), (5124, true)]⟩,
⟨4100, 5071840345674587483598586118160, 15672, [(4101, true), (5460, true)]⟩,
⟨4100, 5071840345674587483598586118160, 15672, [(4117, true), (5444, true)]⟩,
⟨4100, 5071840345674587483598586118160, 13686, [(4116, true), (5445, true)]⟩,
⟨4100, 5071840345674587483598586118160, 10146, [(4437, true), (5124, true)]⟩,
⟨4100, 5071840345674587483598586118160, 10362, [(4420, true), (5141, true)]⟩,
⟨21, 324519791603188396660699074396172, 29919, [(85, true), (5397, true)]⟩,
⟨21, 324519791603188396660699074396172, 2850, [(1366, true), (4116, true)]⟩,
⟨21, 324519791603188396660699074396174, 2764, [(22, true), (5460, true)]⟩,
⟨21, 324519791603188396660699074396174, 17788, [(85, true), (5397, true)]⟩,
⟨21, 324519791603188396660699074396174, 864, [(1365, true), (4117, true)]⟩,
⟨21, 324519791603188396660699074396174, 17658, [(1366, true), (4116, true)]⟩,
⟨21, 324519791603188396660699074396174, 26465, [(1301, true), (4181, true)]⟩,
⟨21, 324519791603188396660699091173390, 31344, [(85, true), (5397, true)]⟩,
⟨21, 324519791603188396660699091173390, 1425, [(1366, true), (4116, true)]⟩,
⟨21, 324519791603188396660699091173392, 15672, [(22, true), (5460, true)]⟩,
⟨21, 324519791603188396660699091173392, 15672, [(1365, true), (4117, true)]⟩,
⟨21, 324519791603188396660699091173392, 17658, [(1366, true), (4116, true)]⟩,
⟨21, 324519791603188396660699091173392, 16536, [(1301, true), (4181, true)]⟩,
⟨21, 324519791603188396660699074400270, 29919, [(85, true), (5397, true)]⟩,
⟨21, 324519791603188396660699074400270, 2850, [(1366, true), (4116, true)]⟩,
⟨21, 324519791603188396660699074400272, 15672, [(22, true), (5460, true)]⟩,
⟨21, 324519791603188396660699074400272, 17788, [(85, true), (5397, true)]⟩,
⟨21, 324519791603188396660699074400272, 15672, [(86, true), (5396, true)]⟩,
⟨21, 324519791603188396660699074400272, 16406, [(1301, true), (4181, true)]⟩,
⟨4180, 1237944761651863144544337930, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 1237944761651863144544337930, 1425, [(4436, true), (5205, true)]⟩,
⟨4180, 1237944761651863144544337996, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 1237944761651863144544337996, 1425, [(4436, true), (5205, true)]⟩,
⟨4180, 5071840345674569469131357159436, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 5071840345674569469131357159436, 1425, [(4437, true), (5204, true)]⟩,
⟨4180, 1237944761651863144561115148, 31344, [(4437, true), (5204, true)]⟩,
⟨4180, 1237944761651863144561115148, 1425, [(4436, true), (5205, true)]⟩,
⟨4180, 1237944761651863144561115214, 31344, [(4437, true), (5204, true)]⟩,
⟨4180, 1237944761651863144561115214, 1425, [(4436, true), (5205, true)]⟩,
⟨4180, 5071840345674569469131373936654, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 5071840345674569469131373936654, 1425, [(4436, true), (5205, true)]⟩,
⟨4180, 1237944761651863144544342028, 1425, [(4437, true), (5204, true)]⟩,
⟨4180, 1237944761651863144544342028, 31344, [(4436, true), (5205, true)]⟩,
⟨4180, 1237944761651863144544342094, 31344, [(4437, true), (5204, true)]⟩,
⟨4180, 1237944761651863144544342094, 1425, [(4436, true), (5205, true)]⟩,
⟨4180, 5071840345674569469131357163534, 1425, [(4437, true), (5204, true)]⟩,
⟨4180, 5071840345674569469131357163534, 31344, [(4436, true), (5205, true)]⟩,
⟨81, 324519791603188378646300565176332, 1425, [(85, true), (5457, true)]⟩,
⟨81, 324519791603188378646300565176332, 22796, [(337, true), (5205, true)]⟩,
⟨81, 324519791603188378646300565176332, 8549, [(338, true), (5204, true)]⟩,
⟨81, 324519791603188378646300565176334, 13557, [(85, true), (5457, true)]⟩,
⟨81, 324519791603188378646300565176334, 14247, [(82, true), (5460, true)]⟩,
⟨81, 324519791603188378646300565176334, 19126, [(342, true), (5200, true)]⟩,
⟨81, 324519791603188378646300565176334, 15586, [(337, true), (5205, true)]⟩,
⟨81, 324519791603188378646300565176334, 3023, [(338, true), (5204, true)]⟩,
⟨4180, 1237944761651863144544862222, 2677, [(4181, true), (5460, true)]⟩,
⟨4180, 1237944761651863144544862222, 2850, [(4437, true), (5204, true)]⟩,
⟨4180, 1237944761651863144544862222, 27242, [(4436, true), (5205, true)]⟩,
⟨4176, 1237944761651863144544600077, 4793, [(4181, true), (5456, true)]⟩,
⟨4176, 1237944761651863144544600077, 12218, [(4437, true), (5200, true)]⟩,
⟨4176, 1237944761651863144544600077, 15758, [(4432, true), (5205, true)]⟩,
⟨4180, 1237944761651867542590849036, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 1237944761651867542590849036, 1425, [(4436, true), (5205, true)]⟩,
⟨4180, 1237944761651867542590849102, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 1237944761651867542590849102, 1425, [(4436, true), (5205, true)]⟩,
⟨4180, 5071840345674569473529403670542, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 5071840345674569473529403670542, 1425, [(4437, true), (5204, true)]⟩,
⟨4180, 1237944761651867542607626254, 31344, [(4437, true), (5204, true)]⟩,
⟨4180, 1237944761651867542607626254, 1425, [(4436, true), (5205, true)]⟩,
⟨4180, 1237944761651867542607626320, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 1237944761651867542607626320, 1425, [(4436, true), (5205, true)]⟩,
⟨4180, 5071840345674569473529420447760, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 5071840345674569473529420447760, 1425, [(4436, true), (5205, true)]⟩,
⟨4180, 1237944761651867542590853134, 1425, [(4437, true), (5204, true)]⟩,
⟨4180, 1237944761651867542590853134, 31344, [(4436, true), (5205, true)]⟩,
⟨4180, 1237944761651867542590853200, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 1237944761651867542590853200, 1425, [(4437, true), (5204, true)]⟩,
⟨4180, 5071840345674569473529403674640, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 5071840345674569473529403674640, 1425, [(4437, true), (5204, true)]⟩,
⟨81, 324519791603188378650698611687438, 1425, [(85, true), (5457, true)]⟩,
⟨81, 324519791603188378650698611687438, 31344, [(337, true), (5205, true)]⟩,
⟨81, 324519791603188378650698611687440, 13557, [(85, true), (5457, true)]⟩,
⟨81, 324519791603188378650698611687440, 15672, [(86, true), (5456, true)]⟩,
⟨81, 324519791603188378650698611687440, 15672, [(82, true), (5460, true)]⟩,
⟨81, 324519791603188378650698611687440, 12650, [(342, true), (5200, true)]⟩,
⟨81, 324519791603188378650698611687440, 7987, [(337, true), (5205, true)]⟩,
⟨4180, 1237944761651867542591373328, 15672, [(4181, true), (5460, true)]⟩,
⟨4180, 1237944761651867542591373328, 2807, [(4181, true), (4436, true), (4437, false)]⟩,
⟨4180, 1237944761651867542591373328, 14291, [(4437, true), (5204, true)]⟩,
⟨4176, 1237944761651867542591111183, 15672, [(4181, true), (5456, true)]⟩,
⟨4176, 1237944761651867542591111183, 10448, [(4177, true), (4432, true), (4433, false)]⟩,
⟨4176, 1237944761651867542591111183, 6649, [(4432, true), (5205, true)]⟩,
⟨4180, 1237944761651863145618079756, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 1237944761651863145618079756, 1425, [(4436, true), (5205, true)]⟩,
⟨4180, 1237944761651863145618079822, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 1237944761651863145618079822, 1425, [(4436, true), (5205, true)]⟩,
⟨4180, 5071840345674569469132430901262, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 5071840345674569469132430901262, 1425, [(4436, true), (5205, true)]⟩,
⟨4180, 1237944761651863145634856974, 1425, [(4181, true), (5460, true)]⟩,
⟨4180, 1237944761651863145634856974, 31344, [(4437, true), (5204, true)]⟩,
⟨4180, 1237944761651863145634857040, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 1237944761651863145634857040, 1425, [(4437, true), (5204, true)]⟩,
⟨4180, 5071840345674569469132447678480, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 5071840345674569469132447678480, 1425, [(4437, true), (5204, true)]⟩,
⟨4180, 1237944761651863145618083854, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 1237944761651863145618083854, 1425, [(4437, true), (5204, true)]⟩,
⟨4180, 1237944761651863145618083920, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 1237944761651863145618083920, 1425, [(4436, true), (5205, true)]⟩,
⟨4180, 5071840345674569469132430905360, 31344, [(4181, true), (5460, true)]⟩,
⟨4180, 5071840345674569469132430905360, 1425, [(4437, true), (5204, true)]⟩,
⟨81, 324519791603188378646301638918158, 31344, [(85, true), (5457, true)]⟩,
⟨81, 324519791603188378646301638918158, 1425, [(337, true), (5205, true)]⟩,
⟨81, 324519791603188378646301638918160, 18176, [(85, true), (5457, true)]⟩,
⟨81, 324519791603188378646301638918160, 15672, [(82, true), (5460, true)]⟩,
⟨81, 324519791603188378646301638918160, 432, [(342, true), (5200, true)]⟩,
⟨81, 324519791603188378646301638918160, 15586, [(337, true), (5205, true)]⟩,
⟨81, 324519791603188378646301638918160, 15672, [(338, true), (5204, true)]⟩,
⟨4180, 1237944761651863145618604048, 15672, [(4181, true), (5460, true)]⟩,
⟨4180, 1237944761651863145618604048, 1425, [(4181, true), (4436, true), (4437, false)]⟩,
⟨4180, 1237944761651863145618604048, 15672, [(4437, true), (5204, true)]⟩,
⟨4176, 1237944761651863145618341903, 4793, [(4181, true), (5456, true)]⟩,
⟨4176, 1237944761651863145618341903, 12218, [(4437, true), (5200, true)]⟩,
⟨4176, 1237944761651863145618341903, 15758, [(4432, true), (5205, true)]⟩,
⟨4180, 1237944761651863281983291406, 9585, [(4181, true), (5460, true)]⟩,
⟨4180, 1237944761651863281983291406, 12995, [(4437, true), (5204, true)]⟩,
⟨4180, 1237944761651863281983291406, 10189, [(4436, true), (5205, true)]⟩,
⟨4180, 1237944761651863281983291472, 1425, [(5204, true), (4181, true), (5205, false)]⟩,
⟨4180, 1237944761651863281983291472, 15672, [(4181, true), (5460, true)]⟩,
⟨4180, 1237944761651863281983291472, 15672, [(4436, true), (5205, true)]⟩,
⟨4180, 5071840345674569469268796112912, 5224, [(5204, true), (4181, true), (5205, false)]⟩,
⟨4180, 5071840345674569469268796112912, 15672, [(4181, true), (5460, true)]⟩,
⟨4180, 5071840345674569469268796112912, 2764, [(4437, true), (5204, true)]⟩,
⟨4180, 5071840345674569469268796112912, 9110, [(4436, true), (5205, true)]⟩,
⟨4164, 1237944761651863213263814669, 15845, [(4181, true), (5444, true)]⟩,
⟨4164, 1237944761651863213263814669, 16924, [(4437, true), (5188, true)]⟩,
⟨4164, 1237944761651863213263814735, 15845, [(4181, true), (5444, true)]⟩,
⟨4164, 1237944761651863213263814735, 16924, [(4437, true), (5188, true)]⟩,
⟨4164, 5071840345674569469200076636175, 10448, [(5188, true), (4165, true), (5189, false)]⟩,
⟨4164, 5071840345674569469200076636175, 6649, [(5188, true), (4197, true), (5221, false)]⟩,
⟨4164, 5071840345674569469200076636175, 15672, [(4181, true), (5444, true)]⟩,
⟨341, 324519791598466012163430919700490, 29919, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598466012163430919700490, 2850, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598466012163430936477708, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598466012163430936477708, 1425, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598466012163430919704588, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598466012163430919704588, 1425, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598466012167828966211596, 2850, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598466012167828966211596, 29919, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598466012167828982988814, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598466012167828982988814, 1425, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598466012167828966215694, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598466012167828966215694, 1425, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598466012163431993442316, 2850, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598466012163431993442316, 29919, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598466012163432010219534, 29919, [(342, true), (5460, true)]⟩,
⟨341, 324519791598466012163432010219534, 2850, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598466012163431993446414, 1425, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598466012163431993446414, 31344, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598466012163568358653966, 2159, [(342, true), (5460, true)]⟩,
⟨341, 324519791598466012163568358653966, 15586, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598466012163568358653966, 15025, [(1366, true), (4436, true)]⟩,
⟨321, 324519791598466012163499639439372, 8549, [(337, true), (5445, true)]⟩,
⟨321, 324519791598466012163499639439372, 24220, [(1345, true), (4437, true)]⟩,
⟨321, 324519791598466012163499639439374, 15758, [(337, true), (5445, true)]⟩,
⟨321, 324519791598466012163499639439374, 5181, [(338, true), (5444, true)]⟩,
⟨321, 324519791598466012163499639439374, 9412, [(322, true), (5460, true)]⟩,
⟨321, 324519791598466012163499639439374, 18263, [(1362, true), (4420, true)]⟩,
⟨321, 324519791598466012163499639439374, 16924, [(1345, true), (4437, true)]⟩,
⟨4416, 1237940039285380343618863117, 4102, [(4436, true), (5441, true)]⟩,
⟨4416, 1237940039285380343618863117, 15586, [(4432, true), (5445, true)]⟩,
⟨4416, 1237940039285380343618863117, 13082, [(4420, true), (5457, true)]⟩,
⟨325, 324519791598466012163499639177229, 13168, [(342, true), (5444, true)]⟩,
⟨325, 324519791598466012163499639177229, 5181, [(1366, true), (4420, true)]⟩,
⟨325, 324519791598466012163499639177229, 14420, [(1349, true), (4437, true)]⟩,
⟨341, 324519791598467165084935526547468, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598467165084935526547468, 1425, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598467165084935543324686, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598467165084935543324686, 1425, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598467165084935526551566, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598467165084935526551566, 1425, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598467165089333573058574, 31344, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598467165089333573058574, 1425, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598467165089333589835792, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598467165089333589835792, 1425, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598467165089333573062672, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598467165089333573062672, 1425, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598467165084936600289294, 2850, [(342, true), (5460, true)]⟩,
⟨341, 324519791598467165084936600289294, 29919, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598467165084936617066512, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598467165084936617066512, 1425, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598467165084936600293392, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598467165084936600293392, 1425, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598467165085072965500944, 15672, [(342, true), (5460, true)]⟩,
⟨341, 324519791598467165085072965500944, 5224, [(342, true), (1365, true), (1366, false)]⟩,
⟨341, 324519791598467165085072965500944, 11873, [(1366, true), (4436, true)]⟩,
⟨321, 324519791598467165085004246286350, 1425, [(337, true), (5445, true)]⟩,
⟨321, 324519791598467165085004246286350, 31344, [(1345, true), (4437, true)]⟩,
⟨321, 324519791598467165085004246286352, 15758, [(337, true), (5445, true)]⟩,
⟨321, 324519791598467165085004246286352, 15672, [(338, true), (5444, true)]⟩,
⟨321, 324519791598467165085004246286352, 15672, [(322, true), (5460, true)]⟩,
⟨321, 324519791598467165085004246286352, 18435, [(1345, true), (4437, true)]⟩,
⟨4416, 1237940040438301848225710095, 4102, [(4436, true), (5441, true)]⟩,
⟨4416, 1237940040438301848225710095, 15586, [(4432, true), (5445, true)]⟩,
⟨4416, 1237940040438301848225710095, 13082, [(4420, true), (5457, true)]⟩,
⟨325, 324519791598467165085004246024207, 15672, [(342, true), (5444, true)]⟩,
⟨325, 324519791598467165085004246024207, 10448, [(326, true), (1349, true), (1350, false)]⟩,
⟨325, 324519791598467165085004246024207, 6649, [(358, true), (1349, true), (1382, false)]⟩,
⟨341, 324519791598466012444905896411148, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598466012444905896411148, 1425, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598466012444905913188366, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598466012444905913188366, 1425, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598466012444905896415246, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598466012444905896415246, 1425, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598466012449303942922254, 31344, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598466012449303942922254, 1425, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598466012449303959699472, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598466012449303959699472, 1425, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598466012449303942926352, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598466012449303942926352, 1425, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598466012444906970152974, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598466012444906970152974, 1425, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598466012444906986930192, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598466012444906986930192, 1425, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598466012444906970157072, 31344, [(342, true), (5460, true)]⟩,
⟨341, 324519791598466012444906970157072, 1425, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598466012445043335364624, 15672, [(342, true), (5460, true)]⟩,
⟨341, 324519791598466012445043335364624, 1425, [(342, true), (1365, true), (1366, false)]⟩,
⟨341, 324519791598466012445043335364624, 15672, [(1366, true), (4436, true)]⟩,
⟨321, 324519791598466012444974616150030, 8549, [(337, true), (5445, true)]⟩,
⟨321, 324519791598466012444974616150030, 24220, [(1345, true), (4437, true)]⟩,
⟨321, 324519791598466012444974616150032, 4188, [(337, true), (5445, true)]⟩,
⟨321, 324519791598466012444974616150032, 15672, [(322, true), (5460, true)]⟩,
⟨321, 324519791598466012444974616150032, 13082, [(1362, true), (4420, true)]⟩,
⟨321, 324519791598466012444974616150032, 16924, [(1345, true), (4437, true)]⟩,
⟨321, 324519791598466012444974616150032, 15672, [(1346, true), (4436, true)]⟩,
⟨4416, 1237940039285661818595573775, 15672, [(4436, true), (5441, true)]⟩,
⟨4416, 1237940039285661818595573775, 17097, [(4432, true), (5445, true)]⟩,
⟨325, 324519791598466012444974615887887, 18349, [(342, true), (5444, true)]⟩,
⟨325, 324519791598466012444974615887887, 14420, [(1349, true), (4437, true)]⟩,
⟨341, 324519791598466048192227938664462, 8635, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598466048192227938664462, 24134, [(1366, true), (4436, true)]⟩,
⟨341, 324519791598466048192227955441680, 15672, [(342, true), (5460, true)]⟩,
⟨341, 324519791598466048192227955441680, 1425, [(342, true), (4436, true), (4437, false)]⟩,
⟨341, 324519791598466048192227955441680, 15672, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598466048192227938668560, 15672, [(342, true), (5460, true)]⟩,
⟨341, 324519791598466048192227938668560, 5224, [(342, true), (4436, true), (4437, false)]⟩,
⟨341, 324519791598466048192227938668560, 2807, [(1365, true), (4437, true)]⟩,
⟨341, 324519791598466048192227938668560, 9067, [(1366, true), (4436, true)]⟩,
⟨4356, 1237940039303394742128082957, 2030, [(4436, true), (5381, true)]⟩,
⟨4356, 1237940039303394742128082957, 13082, [(4420, true), (5397, true)]⟩,
⟨4356, 1237940039303394742128082957, 17658, [(4372, true), (5445, true)]⟩,
⟨4356, 1237940039303394742128083023, 15672, [(4436, true), (5381, true)]⟩,
⟨4356, 1237940039303394742128083023, 864, [(4357, true), (4372, true), (4373, false)]⟩,
⟨4356, 1237940039303394742128083023, 5786, [(4372, true), (5445, true)]⟩,
⟨4356, 1237940039303394742128083023, 10448, [(4372, true), (4501, true), (4517, false)]⟩,
⟨4356, 5071840340952221000728940904463, 7210, [(4436, true), (5381, true)]⟩,
⟨4356, 5071840340952221000728940904463, 7901, [(4420, true), (5397, true)]⟩,
⟨4356, 5071840340952221000728940904463, 17658, [(4372, true), (5445, true)]⟩,
⟨277, 324519791598466030177829429182477, 14291, [(342, true), (5396, true)]⟩,
⟨277, 324519791598466030177829429182477, 13686, [(1366, true), (4372, true)]⟩,
⟨277, 324519791598466030177829429182477, 4793, [(1301, true), (4437, true)]⟩,
⟨277, 324519791598466030177829445959695, 14291, [(342, true), (5396, true)]⟩,
⟨277, 324519791598466030177829445959695, 13686, [(1366, true), (4372, true)]⟩,
⟨277, 324519791598466030177829445959695, 4793, [(1301, true), (4437, true)]⟩,
⟨277, 324519791598466030177829429186575, 15672, [(342, true), (5396, true)]⟩,
⟨277, 324519791598466030177829429186575, 10448, [(278, true), (4372, true), (4373, false)]⟩,
⟨277, 324519791598466030177829429186575, 6649, [(4372, true), (406, true), (4501, false)]⟩,
⟨1361, 324518553658426726783156020838410, 1425, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553658426726783156020838410, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553658426726787554067349516, 1425, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553658426726787554067349516, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553658426726783157094580236, 1425, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553658426726783157094580236, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553658427879704660627685388, 1425, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553658427879704660627685388, 31344, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553658427879709058674196494, 1425, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553658427879709058674196494, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553658427879704661701427214, 1425, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553658427879704661701427214, 2850, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553658427879704661701427214, 28494, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553658426727064630997549068, 31344, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553658426727064630997549068, 1425, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553658426727069029044060174, 1425, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553658426727069029044060174, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553658426727064632071290894, 31344, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553658426727064632071290894, 1425, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553658426762811953039802382, 21198, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553658426762811953039802382, 11571, [(1362, true), (5460, true)]⟩,
⟨5380, 649037107316853471580779270111246, 19774, [(5381, true), (5460, true)]⟩,
⟨5380, 649037107316853471580779270111246, 12995, [(5397, true), (5444, true)]⟩,
⟨1281, 324518553658426744797623249797132, 25645, [(1366, true), (5376, true)]⟩,
⟨1281, 324518553658426744797623249797132, 7124, [(1345, true), (5397, true)]⟩,
⟨1281, 324518553658426744797623249797134, 10362, [(1365, true), (5377, true)]⟩,
⟨1281, 324518553658426744797623249797134, 13427, [(1366, true), (5376, true)]⟩,
⟨1281, 324518553658426744797623249797134, 14420, [(1345, true), (5397, true)]⟩,
⟨1281, 324518553658426744797623249797134, 11225, [(1346, true), (5396, true)]⟩,
⟨1281, 324518553658426744797623249797134, 16104, [(1301, true), (5441, true)]⟩,
⟨1285, 324518553658426744797623249534989, 5397, [(1365, true), (5381, true)]⟩,
⟨1285, 324518553658426744797623249534989, 16924, [(1349, true), (5397, true)]⟩,
⟨1285, 324518553658426744797623249534989, 10448, [(1301, true), (5445, true)]⟩,
⟨1297, 324518553658426744797554530320397, 17917, [(1366, true), (5392, true)]⟩,
⟨1297, 324518553658426744797554530320397, 648, [(1362, true), (5396, true)]⟩,
⟨1297, 324518553658426744797554530320397, 14204, [(1301, true), (5457, true)]⟩,
⟨1361, 324518553960658181686813314514956, 1425, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553960658181686813314514956, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553960658181691211361026062, 1425, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553960658181691211361026062, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553960658181686814388256782, 1425, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553960658181686814388256782, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553960659334608317921361934, 29919, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553960659334608317921361934, 2850, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553960659334612715967873040, 1425, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553960659334612715967873040, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553960659334608318995103760, 1425, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553960659334608318995103760, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553960658181968288291225614, 1425, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553960658181968288291225614, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553960658181972686337736720, 1425, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553960658181972686337736720, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553960658181968289364967440, 1425, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553960658181968289364967440, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553960658217715610333478928, 5224, [(5456, true), (1362, true), (5457, false)]⟩,
⟨1361, 324518553960658217715610333478928, 6088, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553960658217715610333478928, 5786, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553960658217715610333478928, 15672, [(1362, true), (5460, true)]⟩,
⟨5380, 649037107619084926484436563787792, 1425, [(5444, true), (5381, true), (5445, false)]⟩,
⟨5380, 649037107619084926484436563787792, 15672, [(5381, true), (5460, true)]⟩,
⟨5380, 649037107619084926484436563787792, 15672, [(5396, true), (5445, true)]⟩,
⟨1281, 324518553960658199701280543473678, 25645, [(1366, true), (5376, true)]⟩,
⟨1281, 324518553960658199701280543473678, 7124, [(1345, true), (5397, true)]⟩,
⟨1281, 324518553960658199701280543473680, 9844, [(1366, true), (5376, true)]⟩,
⟨1281, 324518553960658199701280543473680, 14420, [(1345, true), (5397, true)]⟩,
⟨1281, 324518553960658199701280543473680, 15672, [(1346, true), (5396, true)]⟩,
⟨1281, 324518553960658199701280543473680, 15672, [(1282, true), (5460, true)]⟩,
⟨1281, 324518553960658199701280543473680, 9930, [(1301, true), (5441, true)]⟩,
⟨1285, 324518553960658199701280543211535, 15758, [(1365, true), (5381, true)]⟩,
⟨1285, 324518553960658199701280543211535, 16924, [(1349, true), (5397, true)]⟩,
⟨1285, 324518553960658199701280543211535, 87, [(1301, true), (5445, true)]⟩,
⟨1297, 324518553960658199701211823996943, 10448, [(5392, true), (1298, true), (5393, false)]⟩,
⟨1297, 324518553960658199701211823996943, 6649, [(1366, true), (5392, true)]⟩,
⟨1297, 324518553960658199701211823996943, 15672, [(1362, true), (5396, true)]⟩,
⟨1361, 324518553658500513759450859044876, 1425, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553658500513759450859044876, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553658500513763848905555982, 1425, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553658500513763848905555982, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553658500513759451932786702, 1425, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553658500513759451932786702, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553658501666680955465891854, 31344, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553658501666680955465891854, 1425, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553658501666685353512402960, 1425, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553658501666685353512402960, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553658501666680956539633680, 1425, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553658501666680956539633680, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553658500514040925835755534, 1425, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553658500514040925835755534, 31344, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553658500514045323882266640, 1425, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553658500514045323882266640, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553658500514040926909497360, 1425, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553658500514040926909497360, 31344, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553658500549788247878008848, 1425, [(5456, true), (1362, true), (5457, false)]⟩,
⟨1361, 324518553658500549788247878008848, 15672, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553658500549788247878008848, 15672, [(1362, true), (5460, true)]⟩,
⟨5380, 649037107316927258557074108317712, 5224, [(5444, true), (5381, true), (5445, false)]⟩,
⟨5380, 649037107316927258557074108317712, 15672, [(5381, true), (5460, true)]⟩,
⟨5380, 649037107316927258557074108317712, 8808, [(5397, true), (5444, true)]⟩,
⟨5380, 649037107316927258557074108317712, 3066, [(5396, true), (5445, true)]⟩,
⟨1281, 324518553658500531773918088003598, 1425, [(1366, true), (5376, true)]⟩,
⟨1281, 324518553658500531773918088003598, 31344, [(1345, true), (5397, true)]⟩,
⟨1281, 324518553658500531773918088003600, 15672, [(1365, true), (5377, true)]⟩,
⟨1281, 324518553658500531773918088003600, 13427, [(1366, true), (5376, true)]⟩,
⟨1281, 324518553658500531773918088003600, 9844, [(1345, true), (5397, true)]⟩,
⟨1281, 324518553658500531773918088003600, 15672, [(1282, true), (5460, true)]⟩,
⟨1281, 324518553658500531773918088003600, 10923, [(1301, true), (5441, true)]⟩,
⟨1285, 324518553658500531773918087741455, 15672, [(1365, true), (5381, true)]⟩,
⟨1285, 324518553658500531773918087741455, 10448, [(1382, true), (1349, true), (1446, false)]⟩,
⟨1285, 324518553658500531773918087741455, 6649, [(1349, true), (5397, true)]⟩,
⟨1297, 324518553658500531773849368526863, 17917, [(1366, true), (5392, true)]⟩,
⟨1297, 324518553658500531773849368526863, 11873, [(1362, true), (5396, true)]⟩,
⟨1297, 324518553658500531773849368526863, 2979, [(1301, true), (5457, true)]⟩,
⟨1361, 324518553667871459748895311265806, 13168, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553667871459748895311265806, 5268, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553667871459748895311265806, 14334, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553667871459753293357776912, 1425, [(1365, true), (1362, true), (1366, false)]⟩,
⟨1361, 324518553667871459753293357776912, 15672, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553667871459753293357776912, 15672, [(1362, true), (5460, true)]⟩,
⟨1361, 324518553667871459748896385007632, 6390, [(1365, true), (5457, true)]⟩,
⟨1361, 324518553667871459748896385007632, 5224, [(1365, true), (1362, true), (1366, false)]⟩,
⟨1361, 324518553667871459748896385007632, 5483, [(1366, true), (5456, true)]⟩,
⟨1361, 324518553667871459748896385007632, 15672, [(1362, true), (5460, true)]⟩,
⟨5140, 649037107321575838063580195848206, 16406, [(5205, true), (5396, true)]⟩,
⟨5140, 649037107321575838063580195848206, 16363, [(5204, true), (5397, true)]⟩,
⟨5140, 649037107321575838063580212625424, 15672, [(5141, true), (5460, true)]⟩,
⟨5140, 649037107321575838063580212625424, 5224, [(5141, true), (5204, true), (5205, false)]⟩,
⟨5140, 649037107321575838063580212625424, 5829, [(5205, true), (5396, true)]⟩,
⟨5140, 649037107321575838063580212625424, 6045, [(5204, true), (5397, true)]⟩,
⟨5140, 649037107321575838063580195852304, 15672, [(5141, true), (5460, true)]⟩,
⟨5140, 649037107321575838063580195852304, 1425, [(5141, true), (5204, true), (5205, false)]⟩,
⟨5140, 649037107321575838063580195852304, 15672, [(5205, true), (5396, true)]⟩,
⟨1045, 324518553663149111280424175271949, 17313, [(1365, true), (5141, true)]⟩,
⟨1045, 324518553663149111280424175271949, 1900, [(1301, true), (5205, true)]⟩,
⟨1045, 324518553663149111280424175271949, 13557, [(1109, true), (5397, true)]⟩,
⟨1045, 324518553663149111280424192049167, 15672, [(1365, true), (5141, true)]⟩,
⟨1045, 324518553663149111280424192049167, 10448, [(1622, true), (1109, true), (1686, false)]⟩,
⟨1045, 324518553663149111280424192049167, 6649, [(1046, true), (1109, true), (1110, false)]⟩,
⟨1045, 324518553663149111280424175276047, 18176, [(1365, true), (5141, true)]⟩,
⟨1045, 324518553663149111280424175276047, 1037, [(1301, true), (5205, true)]⟩,
⟨1045, 324518553663149111280424175276047, 13557, [(1109, true), (5397, true)]⟩,
⟨1105, 324518553663149093266025666052109, 3023, [(1366, true), (5200, true)]⟩,
⟨1105, 324518553663149093266025666052109, 11959, [(1362, true), (5204, true)]⟩,
⟨1105, 324518553663149093266025666052109, 17788, [(1109, true), (5457, true)]⟩,
⟨1105, 324518553663149093270423712563215, 14981, [(1362, true), (5204, true)]⟩,
⟨1105, 324518553663149093270423712563215, 17788, [(1109, true), (5457, true)]⟩,
⟨1105, 324518553663149093266026739793935, 15672, [(1362, true), (5204, true)]⟩,
⟨1105, 324518553663149093266026739793935, 10448, [(1618, true), (1109, true), (1622, false)]⟩,
⟨1105, 324518553663149093266026739793935, 6649, [(1109, true), (1106, true), (1110, false)]⟩]

def totalCarry : P := carry0 ++ carry1 ++ carry2 ++ carry3 ++ carry4 ++ carry5
set_option maxHeartbeats 4200000 in
theorem hchk : chk RL MS SS false expanded := by
  have ma : MS.all (mok RL) = true := by decide +kernel
  have sa : SS.all sok = true := by decide +kernel
  have r : ((mg (srt ([].flatMap (cv false))) (srt (flipSign totalCarry ++ (MS.flatMap mct ++ SS.flatMap sct)))).all fun t => nn t.2) = true := by decide +kernel
  have h : expanded.all validTerm = true ∧ Paid false expanded totalCarry :=
    join_checked (join_checked (join_checked (join_checked (join_checked bit0 bit1) bit2) bit3) bit4) bit5
  exact ⟨h.1, ma, sa, paid_finish h.2 (paid_direct false [] _ r)⟩
end BZ
namespace RingSix
open Matrix

/-- Eliminate a scalar off-diagonal block, without inverting A or D. -/
theorem block (A D : Matrix (Fin 6) (Fin 6) ℂ) (x : ℂ) :
    (fromBlocks A (x • 1) (x • 1) D).det = (A * D - x ^ 2 • 1).det := by
  by_cases hx : x = 0
  · subst x
    simp [det_fromBlocks_zero₂₁, det_mul]
  let B : Matrix (Fin 6) (Fin 6) ℂ := x • 1
  let P := fromBlocks D 1 (-B) (0 : Matrix (Fin 6) (Fin 6) ℂ)
  have ep : P * fromBlocks 1 0 (1 - D) 1 =
      fromBlocks (1 : Matrix (Fin 6) (Fin 6) ℂ) 1 (-B) 0 := by
    simp [P, fromBlocks_multiply]
  have hp : P.det = B.det := by
    apply_fun Matrix.det at ep
    simpa [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_one₁₁] using ep
  have em : fromBlocks A B B D * P = fromBlocks (A * D - x ^ 2 • 1) A 0 B := by
    simp [P, fromBlocks_multiply, B, smul_smul, sq, sub_eq_add_neg]
  have hb : B.det ≠ 0 := by simp [B, hx]
  apply mul_right_cancel₀ hb
  apply_fun Matrix.det at em
  rw [det_mul, hp, det_fromBlocks_zero₂₁] at em
  exact em
end RingSix
namespace RingSix
open Matrix
noncomputable def A (v:Fin 19→ℝ) (θ:Fin 7→ℝ):Matrix (Fin 6) (Fin 6) ℂ:=(let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1);x,C,x,0,0,0;0,x,C,x,0,0;0,0,x,C,x,0;0,0,0,x,C,x;y 0 1,0,0,0,x,C])
noncomputable def D (v:Fin 19→ℝ) (θ:Fin 7→ℝ):Matrix (Fin 6) (Fin 6) ℂ:=(let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16])

set_option maxHeartbeats 1200000 in
theorem eq_det (v : Fin 19 → ℝ) (θ : Fin 7 → ℝ) :
    (BZ.MM v θ).det = (A v θ * D v θ + ((v 0)^2 : ℂ) • 1).det := by
  let x := Complex.I * (v 0 : ℂ)
  have h : BZ.MM v θ = (fromBlocks (A v θ) (diagonal fun _ => x) (diagonal fun _ => x) (D v θ)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h, det_submatrix_equiv_self, ← smul_one_eq_diagonal, block]
  simp only [x, mul_pow, Complex.I_sq, neg_one_mul, neg_smul, sub_neg_eq_add]
end RingSix

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro v φ hv hl hc
  have h := BZ.fin v φ hv hl hc false BZ.MS BZ.SS BZ.hchk
  rw [RingSix.eq_det, RingSix.eq_det] at h
  exact h
