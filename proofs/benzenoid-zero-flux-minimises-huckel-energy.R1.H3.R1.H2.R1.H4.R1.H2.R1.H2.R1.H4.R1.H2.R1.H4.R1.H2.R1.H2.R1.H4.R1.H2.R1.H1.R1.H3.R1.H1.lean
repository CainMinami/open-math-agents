import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1

/-!
Step benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H1
Credit: @djinyus

The determinant is expanded by the kernel into packed monomials (six bits per exponent) with a cofactor
recursion proved equal to `Matrix.det`. After the substitutions v1 v2 = v15 + v3^2, v5 v6 = v16 + v7^2,
v12 v13 = v17 + v14^2, the difference det M(0) - det M(φ) is a combination of terms monomial * (1 - cos ψ).
The terms with a negative coefficient are absorbed by an explicit integer certificate, using
(1) a weighted AM-GM inequality between monomials and (2) 1 - cos(a_1 + .. + a_k) ≤ k * sum (1 - cos a_i), k = 2, 3.
-/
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
def sb (A B S W : ℕ) (k : ℕ) : List ℕ :=
  bif Nat.ble 1 (k / A % 64) && (Nat.ble 1 ((k - A) / B % 64) && (Nat.ble ((k - A - B) / W % 64) 62 &&
    (Nat.ble ((k - A - B) / S % 64) 62 && Nat.ble ((k - A - B + S) / S % 64) 62)))
  then [k - A - B + W, k - A - B + S + S] else [k]

theorem sb_spec (l : List ℝ) (a b s w : ℕ)
    (h : l.getD a 1 * l.getD b 1 = l.getD w 1 + l.getD s 1 ^ 2) (k : ℕ) :
    ((sb (64 ^ a) (64 ^ b) (64 ^ s) (64 ^ w) k).map (evK l)).sum = evK l k := by
  unfold sb
  cases hh : (Nat.ble 1 (k / 64 ^ a % 64) && (Nat.ble 1 ((k - 64 ^ a) / 64 ^ b % 64) &&
    (Nat.ble ((k - 64 ^ a - 64 ^ b) / 64 ^ w % 64) 62 && (Nat.ble ((k - 64 ^ a - 64 ^ b) / 64 ^ s % 64) 62 &&
      Nat.ble ((k - 64 ^ a - 64 ^ b + 64 ^ s) / 64 ^ s % 64) 62))))
  · simp
  · simp only [Bool.and_eq_true, Nat.ble_eq] at hh
    obtain ⟨h1, h2, h3, h4, h5⟩ := hh
    simp only [cond_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [evK_subA l a k h1, evK_subA l b _ h2, evK_addA l w _ h3, evK_addA l s _ h5, evK_addA l s _ h4]
    linear_combination (-(evK l (k - 64 ^ a - 64 ^ b))) * h

theorem flat_spec (l : List ℝ) (f : ℕ → List ℕ) (hf : ∀ k, ((f k).map (evK l)).sum = evK l k)
    (L : List ℕ) : ((L.flatMap f).map (evK l)).sum = (L.map (evK l)).sum := by
  induction L with
  | nil => rfl
  | cons k L ih => simp [List.flatMap_cons, hf, ih]

/-- one term of the determinant, converted -/
def cv (f1 f2 f3 : ℕ → List ℕ) (t : ℕ × ℤ) : P :=
  bif Nat.beq (cod 7 (t.1 / 64 ^ 15)) 5461 then [] else
    (((f1 (t.1 % 64 ^ 15)).flatMap f2).flatMap f3).map fun w =>
      (Nat.min (cod 7 (t.1 / 64 ^ 15)) (cod' 7 (t.1 / 64 ^ 15)) + 16384 * w,
        16384 * (sg 7 (t.1 / 64 ^ 15) * t.2))

theorem ac_mid (φ : List ℝ) (h : φ.length = 7) : ac φ 5461 = 0 := by
  match φ, h with
  | [a, b, c, d, e, f, g], _ => norm_num [ac]

theorem cv_spec (v15 vr φ : List ℝ) (hv : v15.length = 15) (hφ : φ.length = 7) (z : List ℝ)
    (hr : ∀ k, evK (v15 ++ z) k = evK vr k)
    (hz : ∀ k, k < 64 ^ 15 → evK (v15 ++ z) k = evK v15 k) (f1 f2 f3 : ℕ → List ℕ)
    (h1 : ∀ k, ((f1 k).map (evK vr)).sum = evK vr k) (h2 : ∀ k, ((f2 k).map (evK vr)).sum = evK vr k)
    (h3 : ∀ k, ((f3 k).map (evK vr)).sum = evK vr k) (t : ℕ × ℤ)
    (ht : okp 7 (t.1 / 64 ^ 15) = true) :
    ev (gv vr φ) (cv f1 f2 f3 t) = 16384 * ((sg 7 (t.1 / 64 ^ 15) : ℝ) * t.2) * (evK v15 t.1 *
      (1 - Real.cos (ak φ (t.1 / 64 ^ 15)))) := by
  obtain ⟨c1, c2⟩ := ac_cod φ (t.1 / 64 ^ 15) (by rw [hφ]; exact ht)
  obtain ⟨l1, l2⟩ := cod_lt 7 _ ht
  rw [hφ] at c1 c2
  unfold cv
  cases hb : Nat.beq (cod 7 (t.1 / 64 ^ 15)) 5461
  · set c := Nat.min (cod 7 (t.1 / 64 ^ 15)) (cod' 7 (t.1 / 64 ^ 15)) with hc
    have hcl : c < 16384 := lt_of_le_of_lt (Nat.min_le_left _ _) (by norm_num at l1; exact l1)
    have hcos : Real.cos (ac φ c) = Real.cos (ak φ (t.1 / 64 ^ 15)) := by
      rcases min_choice (cod 7 (t.1 / 64 ^ 15)) (cod' 7 (t.1 / 64 ^ 15)) with h | h
      · rw [hc, show Nat.min _ _ = _ from h, c1]
      · rw [hc, show Nat.min _ _ = _ from h, c2, Real.cos_neg]
    have hgen : ∀ (L : List ℕ) (x : ℤ), ev (gv vr φ) (L.map fun w => (c + 16384 * w, x)) =
        x * ((L.map (evK vr)).sum * (1 - Real.cos (ak φ (t.1 / 64 ^ 15)))) := by
      intro L x
      induction L with
      | nil => simp
      | cons w L ih =>
        simp only [List.map_cons, ev_cons, ih, List.sum_cons, gv_mk vr φ hφ c w hcl, hcos]; ring
    simp only [cond_false]
    rw [hgen, flat_spec _ _ h3, flat_spec _ _ h2, h1, ← hr, hz _ (Nat.mod_lt _ (by positivity))]
    have := evK_mod v15 t.1
    rw [hv] at this
    rw [this]; push_cast; ring
  · have := Nat.eq_of_beq_eq_true hb
    rw [this, ac_mid φ hφ] at c1
    rw [← c1]; simp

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
  Nat.ble (usR RL m.us).length 11 && (Nat.ble (m.c + 1) 16384 && (bd 31 18 m.e && (bd 31 18 m.f1 && (bd 31 18 m.f2 && (bd 40 18 m.C &&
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

theorem mv_spec (vr φ : List ℝ) (hl : vr.length = 18) (hφ : φ.length = 7) (hv : ∀ x ∈ vr, 0 ≤ x)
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

noncomputable def chk (RL : List Rl) (ms : List Mv) (ss : List Sp) (f1 f2 f3 : ℕ → List ℕ) (D : P) : Bool :=
  D.all (fun t => okp 7 (t.1 / 64 ^ 15)) && (ms.all (mok RL) && (ss.all sok &&
    (mg (srt (D.flatMap (cv f1 f2 f3))) (srt (ms.flatMap mct ++ ss.flatMap sct))).all fun t => nn t.2))

theorem flat_le (g : ℕ → ℝ) {α : Type} (f : α → P) (L : List α) (h : ∀ x ∈ L, ev g (f x) ≤ 0) :
    ev g (L.flatMap f) ≤ 0 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons, ev_append]
    linarith [h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem chk_spec (v15 z φ : List ℝ) (hv : v15.length = 15) (hz3 : z.length = 3) (hφ : φ.length = 7)
    (hpos : ∀ x ∈ v15 ++ z, 0 ≤ x) (RL : List Rl) (hR : ∀ r ∈ RL, Rok (v15 ++ z) r)
    (ms : List Mv) (ss : List Sp) (f1 f2 f3 : ℕ → List ℕ)
    (h1 : ∀ k, ((f1 k).map (evK (v15 ++ z))).sum = evK (v15 ++ z) k)
    (h2 : ∀ k, ((f2 k).map (evK (v15 ++ z))).sum = evK (v15 ++ z) k)
    (h3 : ∀ k, ((f3 k).map (evK (v15 ++ z))).sum = evK (v15 ++ z) k) (D : P)
    (h : chk RL ms ss f1 f2 f3 D = true) :
    0 ≤ (D.map fun t => ((sg 7 (t.1 / 64 ^ 15) : ℝ) * t.2) * (evK v15 t.1 *
      (1 - Real.cos (ak φ (t.1 / 64 ^ 15))))).sum := by
  simp only [chk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨a1, a2, a3, a4⟩ := h
  have b1 : ev (gv (v15 ++ z) φ) (ms.flatMap mct ++ ss.flatMap sct) ≤ 0 := by
    rw [ev_append]
    have := flat_le (gv (v15 ++ z) φ) mct ms fun m hm =>
      mv_spec _ φ (by simp [hv, hz3]) hφ hpos RL hR m (a2 m hm)
    have := flat_le (gv (v15 ++ z) φ) sct ss fun s hs => sp_spec _ φ hφ hpos s (a3 s hs)
    linarith
  have gn : ∀ k, 0 ≤ gv (v15 ++ z) φ k := fun k =>
    mul_nonneg (evK_nonneg _ hpos _) (one_sub_cos_nonneg _)
  have b2 : ∀ p : P, (∀ t ∈ p, nn t.2 = true) → 0 ≤ ev (gv (v15 ++ z) φ) p := by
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
  have b3 := b2 _ a4
  rw [ev_mg, srt_ev, srt_ev] at b3
  have hzz : ∀ k, k < 64 ^ 15 → evK (v15 ++ z) k = evK v15 k := by
    intro k hk
    rw [evK_append, hv, Nat.div_eq_of_lt hk, evK_zero, mul_one]
  have b4 : ev (gv (v15 ++ z) φ) (D.flatMap (cv f1 f2 f3)) = 16384 * (D.map fun t =>
      ((sg 7 (t.1 / 64 ^ 15) : ℝ) * t.2) * (evK v15 t.1 * (1 - Real.cos (ak φ (t.1 / 64 ^ 15))))).sum := by
    clear a2 a3 a4 b1 b2 b3
    induction D with
    | nil => simp
    | cons t D ih =>
      rw [List.flatMap_cons, ev_append, ih fun s hs => a1 s (by simp [hs]),
        cv_spec v15 (v15 ++ z) φ hv hφ z (fun _ => rfl) hzz f1 f2 f3 h1 h2 h3 t (a1 t (by simp)),
        List.map_cons, List.sum_cons]
      ring
  linarith
def COLS : List (List P) :=
  [[[(0, 1), (1152921504606846978, 1), (302231454903657293676546, 1)], [(5846006549323611672814758673678245912690525470722, -1)], [(23945244253277206117809053357509624230514230005071874, -1)], [], [], [], [], [], [(23945242826029513411849172299223580994042798784118785, 1)], [], [], []],
   [[(374144419156711147060143336518181566865985526300674, -1)], [(0, 1), (4722366482869645213698, 1)], [], [(23945242826377962555576213285810076592052929432649729, 1)], [], [], [], [], [(23945242826029513411849172299223580994042798784118785, 1)], [], [], []],
   [[(23945334169881846593281560029525699548707822118109186, -1)], [], [(0, 1), (281474976710658, 1), (18014398509481986, 1)], [], [(85070591730234615865843933332918763522, 1)], [], [], [(23945242826029513411849172299223580994042798784118785, 1)], [], [], [], []],
   [[], [(23945242848330258610379795440759299266691160290099201, 1)], [], [(0, 1), (68719476738, 1)], [], [(20769187434139310514126383363391490, -1)], [], [], [], [(23945242826029513411849172299223580994042798784118785, 1)], [], []],
   [[], [], [(5444517870735015415413994000383268093954, 1)], [], [(0, 1), (4098, 1), (281474976710658, 1)], [], [(1237940039285380274899386370, -1)], [], [], [], [(23945242826029513411849172299223580994042798784118785, 1)], []],
   [[], [], [], [(1329227995784915872903811458326855682, -1)], [], [(0, 1), (16777218, 1), (1073741826, 1)], [(5070602400912917605986829598722, 1)], [], [], [(23945242826029513411849172299223580994042798784118785, 1)], [], []],
   [[], [], [], [], [(79228162514264337593544212482, -1)], [(324518553658426726783156037353474, 1)], [(0, 1), (66, 1), (16777218, 1)], [], [], [], [(23945242826029513411849172299223580994042798784118785, 1)], []],
   [[], [], [(23945242826029513411849172299223580994042798784118785, 1)], [], [], [], [], [(0, 1)], [(23945242826029513411849172299223580994042798784118785, 1)], [], [], [(23945242826029513411849172299223580994042798784118785, 1)]],
   [[(23945242826029513411849172299223580994042798784118785, 1)], [(23945242826029513411849172299223580994042798784118785, 1)], [], [], [], [], [], [(23945242826029513411849172299223580994042798784118785, 1)], [(0, 1)], [], [], []],
   [[], [], [], [(23945242826029513411849172299223580994042798784118785, 1)], [], [(23945242826029513411849172299223580994042798784118785, 1)], [], [], [], [(0, 1)], [], [(23945242826029513411849172299223580994042798784118785, 1)]],
   [[], [], [], [], [(23945242826029513411849172299223580994042798784118785, 1)], [], [(23945242826029513411849172299223580994042798784118785, 1)], [], [], [], [(0, 1)], [(23945242826029513411849172299223580994042798784118785, 1)]],
   [[], [], [], [], [], [], [], [(23945242826029513411849172299223580994042798784118785, 1)], [], [(23945242826029513411849172299223580994042798784118785, 1)], [(23945242826029513411849172299223580994042798784118785, 1)], [(0, 1)]]]
def RL : List Rl := [(524288, 64, 0), (524288, 4096, 0), (8796093022208, 1073741824, 0), (8796093022208, 68719476736, 0), (147573952589676412928, 18014398509481984, 0), (147573952589676412928, 1152921504606846976, 0), (38685626227668133590597632, 4722366482869645213696, 0), (38685626227668133590597632, 302231454903657293676544, 0), (262144, 0, 1), (4398046511104, 0, 1), (19342813113834066795298816, 0, 1), (64, 0, 0), (4096, 0, 0), (262144, 0, 0), (16777216, 0, 0), (1073741824, 0, 0), (68719476736, 0, 0), (4398046511104, 0, 0), (281474976710656, 0, 0), (18014398509481984, 0, 0), (1152921504606846976, 0, 0), (73786976294838206464, 0, 0), (4722366482869645213696, 0, 0), (302231454903657293676544, 0, 0), (19342813113834066795298816, 0, 0), (1237940039285380274899124224, 0, 0), (79228162514264337593543950336, 0, 0), (5070602400912917605986812821504, 0, 0)]
def MS : List Mv := [
⟨5460, 4796153745037523681297, 4722366764344638963728, 4869940435528058142738, 992, 992, 1984, 9592307199803977629730, [18, 3]⟩,
⟨4373, 4796153745037523681297, 4796153740640550649873, 4796153740639476908113, 31792, 31792, 63584, 9592307481278953816098, [0, 2]⟩,
⟨5442, 4796153745037523681297, 4722366768742685474832, 4869940439857385177106, 26624, 26624, 53248, 9592307208600070651938, [18]⟩,
⟨5442, 4796153745037523681297, 4722366487267708764176, 4723519690247292321810, 5168, 5168, 10336, 9444733256010394239010, [18, 5]⟩,
⟨4393, 4796153745037523681297, 4796153745037523419153, 4796153745037523419153, 496, 496, 1984, 9592307490075046838306, [8, 8]⟩,
⟨5458, 73787262167878467599, 281543713226766, 147573952589693452304, 7072, 7072, 14144, 147574234064687202334, [18, 3]⟩,
⟨5458, 73787262167878467599, 17039374, 1153202979600597008, 12360, 12360, 49440, 281475010789406, [18, 9, 9, 5]⟩,
⟨4377, 73787262167878467599, 73787257769831694351, 73787257838551171087, 496, 496, 1984, 147574515539663388702, [8, 8, 3]⟩,
⟨4389, 73787262167878467599, 73787262167878205455, 73787262167878205455, 15896, 15896, 63584, 147574524335756410910, [8, 8]⟩,
⟨5446, 73787262167878467599, 285873023483918, 1153207377630330896, 992, 992, 1984, 571746046967838, [14, 14, 5]⟩,
⟨5396, 4722366768742685474832, 4722366764413341663248, 4722366764344638963728, 6144, 6144, 12288, 9444733528689261150240, [14, 3]⟩,
⟨5441, 4722366768742685474832, 4722366768742685212688, 4722366487267708506128, 6144, 6144, 12288, 9444733256010393714720, [18, 1]⟩,
⟨5397, 4722366768742685474832, 4722366764413358178320, 4722366764344638701648, 26624, 26624, 53248, 9444733528689277403168, [0, 3]⟩,
⟨5442, 4722366768742685474832, 4722366487267708764176, 4722366768742685474832, 26624, 26624, 53248, 9444733256010394239008, [18]⟩,
⟨5249, 302231455189530333937680, 302231455189530333675536, 302231455189530333675536, 15896, 15896, 63584, 604462910379060667351072, [8, 8]⟩,
⟨5458, 302231455189530333937680, 302231455185132287426576, 302231455185132287426576, 15896, 15896, 63584, 604462910370264574853152, [9, 9]⟩,
⟨5413, 302231455189530333937680, 302231455189530333675536, 302231455189530333675536, 15896, 15896, 63584, 604462910379060667351072, [8, 8]⟩,
⟨5441, 302231455189530333937680, 302231455189530333675536, 302231455189530333679632, 2960, 2960, 5920, 604462910379060667351072, [1]⟩,
⟨5460, 302231455189530333937680, 302231455185132287426576, 302231455185201006903312, 63584, 63584, 127168, 604462910370264574853152, [3]⟩,
⟨5417, 302231455189530333937680, 302231455189530333675536, 302231455189530333675536, 15896, 15896, 63584, 604462910379060667351072, [8, 8]⟩,
⟨5397, 302231455189530333937680, 302231455185133360906256, 302231455185132287164496, 992, 992, 1984, 604462910370264574328864, [0, 2]⟩,
⟨5442, 302231455189530333937680, 302231454908055357227024, 302231455189530333937680, 992, 992, 1984, 604462910097585691164704, [18]⟩,
⟨5458, 1153207377647108112, 1153202979600597008, 1153203048320073744, 8688, 8688, 17376, 2306405959201194016, [3]⟩,
⟨5457, 1153207377647108112, 1153203048319811600, 1153202979600338960, 15904, 15904, 31808, 2306405959200669728, [1, 3]⟩,
⟨5441, 1153207377647108112, 1153207377646845968, 1153207377646850064, 31792, 31792, 63584, 2306414755293691936, [1]⟩,
⟨5460, 1153207377647108112, 1153203048303296528, 1153202979600597008, 31792, 31792, 63584, 2306405959184416800, [14, 3]⟩,
⟨5417, 1153207377647108112, 1153207377646845968, 1153207377646845968, 15896, 15896, 63584, 2306414755293691936, [8, 8]⟩,
⟨5445, 1153207377647108112, 1153207377646845968, 1153207377646845968, 5576, 5576, 22304, 2306414755293691936, [8, 8]⟩,
⟨5397, 1153207377647108112, 1153202980674076688, 1153202979600334928, 992, 992, 1984, 2306405959200669728, [0, 2]⟩,
⟨5442, 1153207377647108112, 1153207377647108112, 1153207377647108112, 31808, 31808, 63616, 2306414755294216224, []⟩,
⟨5249, 285873040261134, 285873039998990, 285873039998990, 2008, 2008, 8032, 571746079997980, [8, 8]⟩,
⟨5457, 285873040261134, 281543712964622, 16781326, 16176, 16176, 32352, 281475010265116, [18, 1, 3]⟩,
⟨5441, 285873040261134, 285873039998990, 285873039998990, 16256, 16256, 65024, 571746079997980, [8, 8]⟩,
⟨5460, 285873040261134, 281474976972814, 281474993750030, 31792, 31792, 127168, 562949970722844, [14, 9, 9]⟩,
⟨5417, 285873040261134, 285873039998990, 285873039998990, 31792, 31792, 127168, 571746079997980, [8, 8]⟩,
⟨5445, 285873040261134, 285873039998990, 285873039998990, 16224, 16224, 64896, 571746079997980, [8, 8]⟩,
⟨5397, 285873040261134, 281543712964622, 281474993487950, 5984, 5984, 11968, 562949986975772, [0, 3]⟩,
⟨5442, 285873040261134, 4398063550478, 4398063550478, 15168, 15168, 30336, 8796127100956, [18, 18]⟩,
⟨5458, 5070602400912917891859853082640, 5070602400912917887461806571536, 5070602400912917606055549337616, 31792, 31792, 63584, 10141204801825835493448636432416, [18, 3]⟩,
⟨5413, 5070602400912917891859853082640, 5070602400912917891859852820496, 5070602400912917891859852820496, 15896, 15896, 63584, 10141204801825835783719705640992, [8, 8]⟩,
⟨5396, 5070602400912917891859853082640, 5070602400912917887461806571536, 5070602400912917887530526048272, 992, 992, 1984, 10141204801825835774923613143072, [3]⟩,
⟨5441, 5070602400912917891859853082640, 5070602400912917891859852820494, 5070602400912917891859852824594, 992, 992, 1984, 10141204801825835783719705640992, [1]⟩,
⟨5460, 4723519690247292321808, 281474993750030, 4723519685917965287442, 31792, 31792, 63584, 4723519967324239560736, [3, 20, 22]⟩,
⟨5460, 4723519690247292321808, 4723519685849245810704, 4723519404442988576784, 984, 984, 1968, 9447039090223514910752, [18, 3]⟩,
⟨5417, 4723519690247292321808, 4722366768742685212688, 4723519690247292059664, 16384, 16384, 65536, 9445886458989977272352, [8, 8, 20]⟩,
⟨5458, 4722366768742685474830, 4722366764344638963726, 4722366482938381729806, 28304, 28304, 56608, 9444733247214301216796, [18, 3]⟩,
⟨5413, 4722366768742685474830, 285873023221836, 4722366768742685212688, 28304, 28304, 56608, 4722367054615708434460, [14, 0, 22]⟩,
⟨5396, 4722366768742685474830, 4722366764344622186510, 281474993750030, 2240, 2240, 8960, 4722367045819615936540, [14, 9, 9, 22]⟩,
⟨5441, 4722366768742685474830, 285873039998988, 4722366768742685212688, 2240, 2240, 8960, 4722367054615725211676, [8, 8, 22]⟩,
⟨5458, 302231455189530333937678, 302231454903657310715918, 302231454903726030192654, 28672, 28672, 57344, 604462909807314621431836, [18, 18, 3]⟩,
⟨5446, 302231455189530333937678, 285873023483918, 302231455189530317160462, 32768, 32768, 65536, 302231455475403340644380, [14, 14, 23]⟩,
⟨5401, 302231455189530333937678, 302231455185132287164430, 281543712964622, 16384, 16384, 65536, 302231455466607280652316, [8, 8, 3, 23]⟩,
⟨5445, 302231455189530333937678, 302231455189530333675532, 302231455189530333675536, 2048, 2048, 8192, 604462910379060667351068, [8, 8]⟩,
⟨5249, 1153207377647108110, 285873039998990, 1153207377646845966, 16384, 16384, 65536, 1153493250686844956, [8, 8, 20]⟩,
⟨5458, 1153207377647108110, 281474993750028, 1153202979600597008, 10748, 10748, 42992, 1153484454594347036, [9, 9, 20]⟩,
⟨5458, 1153207377647108110, 17039374, 1153202979600597006, 5640, 5640, 22560, 1153202979617636380, [18, 9, 9, 20]⟩,
⟨5413, 1153207377647108110, 1153207377630068750, 1153207377646845966, 16384, 16384, 65536, 2306414755276914716, [14, 8, 8]⟩,
⟨5460, 1153207377647108110, 1153202979583819790, 281474993750030, 16384, 16384, 65536, 1153484454577569820, [14, 9, 9, 20]⟩,
⟨5249, 285873040261132, 285873039998988, 285873039998988, 15896, 15896, 63584, 571746079997976, [8, 8]⟩,
⟨5413, 285873040261132, 285873023221770, 285873039998990, 496, 496, 1984, 571746063220760, [14, 8, 8]⟩,
⟨5460, 285873040261132, 262156, 17039372, 15896, 15896, 63584, 17301528, [14, 18, 18, 9, 9]⟩,
⟨5446, 285873040261132, 4398046773260, 285873023483916, 32768, 32768, 65536, 290271070257176, [14, 14, 18]⟩,
⟨5401, 285873040261132, 281474993487884, 281474993487884, 8192, 8192, 65536, 562949986975768, [8, 8, 9, 9]⟩,
⟨4437, 19342886900810362724024335, 73786976295928725519, 73786976295928725519, 5576, 5576, 22304, 147573952591857451038, [10, 10]⟩,
⟨1365, 19342886900810362724024335, 19342813113834067885817870, 19342813131848466395299856, 21632, 21632, 43264, 38685626227668135771635742, [4]⟩,
⟨4693, 19342886900810362724024335, 73786976295928725519, 73786976295928725519, 10816, 10816, 43264, 147573952591857451038, [10, 10]⟩,
⟨1109, 19342886900810362724024335, 19342813113834067885817870, 19342813131848466395299856, 11152, 11152, 22304, 38685626227668135771635742, [4]⟩,
⟨5205, 19342886900810362707247183, 302231454903658367418446, 147573952590750154832, 992, 992, 1984, 147573952591823896734, [7]⟩,
⟨2389, 19342886900810362707247183, 19342886900810362707247183, 19342886900810362707247183, 992, 992, 1984, 38685773801620725414494366, []⟩,
⟨4437, 19342886900810362707247183, 73786976295911948367, 4796153459165557162063, 31792, 31792, 63584, 147573952591823896734, [6]⟩,
⟨1109, 19342886900810362707247183, 19342813113834067869040718, 19342813131848466378522704, 31792, 31792, 63584, 38685626227668135738081438, [4]⟩,
⟨4437, 19342886900810361650282575, 73786976294854983759, 4796153459164500197455, 30816, 30816, 61632, 147573952589709967518, [6]⟩,
⟨1365, 19342886900810361650282575, 19342813113834066812076110, 19342813131848465321558096, 1968, 1968, 3936, 38685626227668133624152222, [4]⟩,
⟨4693, 19342886900810361650282575, 73786976294854983759, 73786976294854983759, 984, 984, 3936, 147573952589709967518, [10, 10]⟩,
⟨1109, 19342886900810361650282575, 19342813113834066812076110, 19342813131848465321558096, 30816, 30816, 61632, 38685626227668133624152222, [4]⟩,
⟨4437, 19342886900810361633505357, 73786976294838206541, 4796153459164483420237, 992, 992, 1984, 147573952589676413082, [6]⟩,
⟨1365, 19342886900810361633505357, 19342813113834066795298892, 19342813131848465304780878, 31792, 31792, 63584, 38685626227668133590597786, [4]⟩,
⟨4693, 19342886900810361633505357, 73786976294838206541, 73786976294838206541, 15896, 15896, 63584, 147573952589676413082, [10, 10]⟩,
⟨1109, 19342886900810361633505357, 19342813113834066795298892, 19342813131848465304780878, 992, 992, 1984, 38685626227668133590597786, [4]⟩,
⟨4437, 19342886901091837683957775, 73787257770888658959, 4796153740640533872655, 992, 992, 1984, 147574515541777317918, [6]⟩,
⟨1365, 19342886901091837683957775, 19342813114115542845751310, 19342813132129941355233296, 31792, 31792, 63584, 38685626228231085691502622, [4]⟩,
⟨4693, 19342886901091837683957775, 73787257770888658959, 73787257770888658959, 15896, 15896, 63584, 147574515541777317918, [10, 10]⟩,
⟨1109, 19342886901091837683957775, 19342813114115542845751310, 19342813132129941355233296, 992, 992, 1984, 38685626228231085691502622, [4]⟩,
⟨5205, 19342886900810362707251215, 302231454903658367422478, 147573952590750158864, 992, 992, 1984, 147573952591823904798, [7]⟩,
⟨2389, 19342886900810362707251215, 19342886900810362707251215, 19342886900810362707251215, 992, 992, 1984, 38685773801620725414502430, []⟩,
⟨4437, 19342886900810362707251215, 73786976295911952399, 4796153459165557166095, 31792, 31792, 63584, 147573952591823904798, [6]⟩,
⟨1109, 19342886900810362707251215, 19342813113834067869044750, 19342813131848466378526736, 31792, 31792, 63584, 38685626227668135738089502, [4]⟩,
⟨5205, 19342886900810362707247117, 302231454903658367418380, 147573952590750154766, 1968, 1968, 3936, 147573952591823896602, [7]⟩,
⟨2389, 19342886900810362707247117, 19342886900810362707247117, 19342886900810362707247117, 1968, 1968, 3936, 38685773801620725414494234, []⟩,
⟨4437, 19342886900810362707247117, 73786976295911948301, 4796153459165557161997, 63584, 63584, 127168, 147573952591823896602, [6]⟩,
⟨1109, 19342886900810362707247117, 19342813113834067869040652, 19342813131848466378522638, 63584, 63584, 127168, 38685626227668135738081306, [4]⟩,
⟨2389, 19342886901091836626993167, 19342886901091836626993167, 19342886901091836626993167, 31296, 31296, 62592, 38685773802183673253986334, []⟩,
⟨1105, 19342886901091836626993167, 19342813114115541788786702, 19342813132129940298268688, 30320, 30320, 60640, 38685626228231083577573406, [4]⟩,
⟨5201, 19342886901091836626993167, 302231455185132287164430, 147574234064669900816, 31792, 31792, 63584, 147574515539663388702, [7]⟩,
⟨1109, 19342886901091836626993167, 19342813114115541788786702, 19342813132129940298268688, 1488, 1488, 2976, 38685626228231083577573406, [4]⟩,
⟨5205, 19342886900810361650286607, 302231454903657310457870, 147573952589693194256, 14928, 14928, 29856, 147573952589709975582, [7]⟩,
⟨2389, 19342886900810361650286607, 19342886900810361650286607, 19342886900810361650286607, 13936, 13936, 27872, 38685773801620723300573214, []⟩,
⟨1105, 19342886900810361650286607, 19342813113834066812080142, 19342813131848465321562128, 6704, 6704, 13408, 38685626227668133624160286, [4]⟩,
⟨4433, 19342886900810361650286607, 73786976294854987791, 73786976294854987791, 3352, 3352, 13408, 147573952589709975582, [10, 10]⟩,
⟨1365, 19342886900810361650286607, 19342813113834066812080142, 19342813131848465321562128, 6704, 6704, 13408, 38685626227668133624160286, [4]⟩,
⟨4693, 19342886900810361650286607, 73786976294854987791, 73786976294854987791, 3352, 3352, 13408, 147573952589709975582, [10, 10]⟩,
⟨5201, 19342886900810361650286607, 302231454903657310457870, 147573952589693194256, 5440, 5440, 10880, 147573952589709975582, [7]⟩,
⟨2393, 19342886900810361650286607, 19342886900810361650286607, 19342886900810361650286607, 5440, 5440, 10880, 38685773801620723300573214, []⟩,
⟨1109, 19342886900810361650286607, 19342813113834066812080142, 19342813131848465321562128, 31792, 31792, 63584, 38685626227668133624160286, [4]⟩,
⟨5205, 19342886900810361650282509, 302231454903657310453772, 147573952589693190158, 992, 992, 1984, 147573952589709967386, [7]⟩,
⟨1105, 19342886900810361650282509, 19342813113834066812076044, 19342813131848465321558030, 14912, 14912, 29824, 38685626227668133624152090, [4]⟩,
⟨4433, 19342886900810361650282509, 73786976294854983693, 4796153459164500197389, 14912, 14912, 29824, 147573952589709967386, [6]⟩,
⟨4437, 19342886900810361650282509, 73786976294854983693, 4796153459164500197389, 10896, 10896, 21792, 147573952589709967386, [6]⟩,
⟨1365, 19342886900810361650282509, 19342813113834066812076044, 19342813131848465321558030, 72512, 72512, 145024, 38685626227668133624152090, [4]⟩,
⟨4693, 19342886900810361650282509, 73786976294854983693, 73786976294854983693, 36256, 36256, 145024, 147573952589709967386, [10, 10]⟩,
⟨1109, 19342886900810361650282509, 19342813113834066812076044, 19342813131848465321558030, 42688, 42688, 85376, 38685626227668133624152090, [4]⟩,
⟨5205, 19342886901091836610215949, 302231455185132270387212, 147574234064653123598, 31792, 31792, 63584, 147574515539629834266, [7]⟩,
⟨2389, 19342886901091836610215949, 19342886901091836610215949, 19342886901091836610215949, 31792, 31792, 63584, 38685773802183673220431898, []⟩,
⟨4437, 19342886901091836610215949, 73787257769814917133, 73787257769814917133, 496, 496, 1984, 147574515539629834266, [10, 10]⟩,
⟨1109, 19342886901091836610215949, 19342813114115541772009484, 19342813132129940281491470, 992, 992, 1984, 38685626228231083544018970, [4]⟩,
⟨4437, 19342886900810361633509389, 73786976294838210573, 73786976294838210573, 15896, 15896, 63584, 147573952589676421146, [10, 10]⟩,
⟨1365, 19342886900810361633509389, 19342813113834066795302924, 19342813131848465304784910, 992, 992, 1984, 38685626227668133590605850, [4]⟩,
⟨4693, 19342886900810361633509389, 73786976294838210573, 73786976294838210573, 496, 496, 1984, 147573952589676421146, [10, 10]⟩,
⟨1109, 19342886900810361633509389, 19342813113834066795302924, 19342813131848465304784910, 31792, 31792, 63584, 38685626227668133590605850, [4]⟩,
⟨5205, 19342886900810361633505291, 302231454903657293676554, 147573952589676412940, 25584, 25584, 51168, 147573952589676412950, [7]⟩,
⟨2389, 19342886900810361633505291, 19342886900810361633505291, 19342886900810361633505291, 25584, 25584, 51168, 38685773801620723267010582, []⟩,
⟨1365, 19342886900810361633505291, 19342813113834066795298826, 19342813131848465304780812, 39968, 39968, 79936, 38685626227668133590597654, [4]⟩,
⟨4693, 19342886900810361633505291, 73786976294838206475, 73786976294838206475, 19984, 19984, 79936, 147573952589676412950, [10, 10]⟩,
⟨5205, 19342886901091837700734991, 302231454903658384195598, 147574234065743642640, 5408, 5408, 10816, 147574234066834161694, [18, 7]⟩,
⟨2389, 19342886901091837700734991, 19342886901091837683957775, 19342886901091837683957775, 5408, 5408, 10816, 38685773802183675367915550, [14, 14]⟩,
⟨5397, 19342886901091837700734991, 281476067229710, 1153202980674076688, 13688, 13688, 54752, 562952134459422, [5, 10, 10]⟩,
⟨2197, 19342886901091837700734991, 19342886901091837683957773, 19342886901091837700734993, 27376, 27376, 54752, 38685773802183675384692766, [14]⟩,
⟨5205, 19342886900810362724028431, 302231454903658367422478, 147573952590766936080, 1968, 1968, 3936, 147573952591840682014, [14, 7]⟩,
⟨2389, 19342886900810362724028431, 19342886900810362724024335, 19342886900810362724024335, 1968, 1968, 3936, 38685773801620725448048670, [12, 12]⟩,
⟨1365, 19342886900810362724028431, 19342813131848465321558030, 19342813113834067885821968, 30816, 30816, 61632, 38685626227668134697898014, [12, 15, 4]⟩,
⟨4693, 19342886900810362724028431, 73786976295911952399, 73786976294854987791, 15408, 15408, 61632, 147573952590766940190, [14, 15, 10, 10]⟩,
⟨4437, 19342886900810362724024333, 73786976294854983693, 73786976295928725517, 16384, 16384, 65536, 147573952590783709210, [15, 10, 10]⟩,
⟨1109, 19342886900810362724024333, 19342813131848466378522636, 19342813113834067885817870, 3776, 3776, 7552, 38685626227668135754858522, [14, 4]⟩,
⟨1109, 19342886900810362724024333, 19342813113834067885817868, 19342813131848466395299854, 29000, 29000, 58000, 38685626227668135771635738, [4]⟩,
⟨4437, 19342886901091837683957839, 73787257770888659021, 4796153740640533872721, 31296, 31296, 62592, 147574515541777318046, [6]⟩,
⟨1365, 19342886901091837683957839, 19342813114115541772009550, 19342813132129941355233360, 1488, 1488, 2976, 38685626228231084617760926, [15, 4]⟩,
⟨4693, 19342886901091837683957839, 73786976295911948367, 73786976295911948367, 744, 744, 2976, 147573952591823896734, [18, 18, 10, 10]⟩,
⟨1109, 19342886901091837683957839, 19342813131848466378522702, 19342813114115542845751376, 31296, 31296, 62592, 38685626227949610714792094, [18, 4]⟩,
⟨5205, 1257282926186190637606371343, 1238242270740283933266542606, 1237940186859332865649278992, 31792, 31792, 63584, 2475880226144713141622145054, [7]⟩,
⟨2389, 1257282926186190637606371343, 1257282926186190636532629519, 1257282926186190637606371343, 31792, 31792, 63584, 2514565852372381274139000862, [15]⟩,
⟨4437, 1257282926186190637606371343, 1237940113072356569737330701, 1237944835438839440456286225, 992, 992, 1984, 2475880226144713140548403230, [15, 6]⟩,
⟨1109, 1257282926186190637606371343, 1257282852399214342768164878, 1257282852417228741277646864, 992, 992, 1984, 2514565704798428685536329758, [4]⟩,
⟨5205, 19342886900810362707247181, 1073741900, 1152921505680588878, 15896, 15896, 63584, 2147483802, [5, 10, 10]⟩,
⟨2389, 19342886900810362707247181, 19342886900810362707247179, 19342886900810362707247183, 31792, 31792, 63584, 38685773801620725414494362, []⟩,
⟨1365, 19342886900810362707247181, 19342813113834067869040716, 19342813131848466378522702, 992, 992, 1984, 38685626227668135738081434, [4]⟩,
⟨4693, 19342886900810362707247181, 73786976294838206475, 73786976295911948367, 496, 496, 1984, 147573952590750154842, [11, 15, 10, 10]⟩,
⟨4437, 19342886901091836626993231, 4796153740639460130895, 73787257769831694415, 32768, 32768, 65536, 147574515539646611614, [14, 6]⟩,
⟨1109, 19342886901091836626993231, 19342813114115541788786702, 19342813131848465321558096, 984, 984, 1968, 38685626227949608600862814, [18, 11, 4]⟩,
⟨1109, 19342886901091836626993231, 19342813131848465304780878, 19342813114115541788786768, 30808, 30808, 61616, 38685626227949608584085662, [14, 18, 4]⟩,
⟨1109, 19342886901091836626993231, 19342813113834066812076110, 19342813132129940298268752, 984, 984, 1968, 38685626227949608600862878, [18, 4]⟩,
⟨5205, 1257282926186190636549406735, 1238242270740283932209577998, 1237940186859332864592314384, 31792, 31792, 63584, 2475880226144713139508215838, [7]⟩,
⟨2389, 1257282926186190636549406735, 1257282926186190636532629519, 1257282926186190636549406735, 31792, 31792, 63584, 2514565852372381273082036254, [14]⟩,
⟨1365, 1257282926186190636549406735, 19342813131848465321558030, 1257282852399214341711200272, 992, 992, 1984, 1276625665513048408523276318, [25, 4]⟩,
⟨4693, 1257282926186190636549406735, 1237940113072356569754107919, 1237940113072356569754107919, 496, 496, 1984, 2475880226144713139508215838, [10, 10]⟩,
⟨1365, 19342886900810361650282573, 19342813113834066795298892, 19342813131848465321558094, 32768, 32768, 65536, 38685626227668133607375002, [14, 4]⟩,
⟨4693, 19342886900810361650282573, 73786976294838206539, 73786976294854983759, 16384, 16384, 65536, 147573952589693190298, [14, 10, 10]⟩,
⟨5205, 19342886901091836610216013, 281474976710732, 147574234064653123662, 496, 496, 1984, 147574515539629834394, [10, 10]⟩,
⟨2389, 19342886901091836610216013, 19342886901091836610216011, 19342886901091836610216015, 992, 992, 1984, 38685773802183673220432026, []⟩,
⟨4437, 19342886901091836610216013, 73787257769814917131, 73787257769814917199, 8684, 8684, 34736, 147574515539629834330, [11, 10, 10]⟩,
⟨4437, 19342886901091836610216013, 73787257769814917133, 73787257769814917197, 7212, 7212, 28848, 147574515539629834330, [11, 10, 10]⟩,
⟨1109, 19342886901091836610216013, 19342813131848465304780812, 19342813114115541772009550, 31792, 31792, 63584, 38685626227949608567308378, [18, 11, 4]⟩,
⟨5205, 1257282926186190636532629517, 1238242270740283932192800780, 1237940186859332864575537166, 31792, 31792, 63584, 2475880226144713139474661402, [7]⟩,
⟨2389, 1257282926186190636532629517, 1257282926186190636532629517, 1257282926186190636532629517, 31792, 31792, 63584, 2514565852372381273065259034, []⟩,
⟨4437, 1257282926186190636532629517, 1237940113072356569737330701, 1237940113072356569737330701, 496, 496, 1984, 2475880226144713139474661402, [10, 10]⟩,
⟨1109, 1257282926186190636532629517, 1257282852399214341694423052, 1257282852417228740203905038, 992, 992, 1984, 2514565704798428683388846106, [4]⟩,
⟨4437, 19342886900810361633505355, 73786976294838206475, 73786976294838206539, 16384, 16384, 65536, 147573952589676413014, [11, 10, 10]⟩,
⟨1109, 19342886900810361633505355, 19342813113834066795298890, 19342813131848465304780876, 2952, 2952, 5904, 38685626227668133590597782, [4]⟩,
⟨1109, 19342886900810361633505355, 19342813113834066795298826, 19342813113834066795298892, 29824, 29824, 59648, 38685626227668133590597718, [11, 21, 21]⟩,
⟨5205, 19342886901091837683957773, 281476050452490, 147574234065726865424, 16384, 16384, 65536, 147574515541777317914, [10, 10]⟩,
⟨2389, 19342886901091837683957773, 19342886901091837683957773, 19342886901091837683957773, 32768, 32768, 65536, 38685773802183675367915546, []⟩,
⟨1365, 19342886900810362707251213, 19342813113834067869044748, 19342813113834067869044750, 32768, 32768, 65536, 38685626227668135738089498, [21, 21]⟩,
⟨4693, 19342886900810362707251213, 73786976295911948299, 73786976295911952399, 16384, 16384, 65536, 147573952591823900698, [12, 10, 10]⟩,
⟨1365, 19342886900810362707247115, 19342813113834066795298826, 19342813131848466378522636, 32768, 32768, 65536, 38685626227668134664339478, [15, 4]⟩,
⟨4693, 19342886900810362707247115, 73786976294838206473, 73786976295911948301, 16384, 16384, 65536, 147573952590750154774, [15, 10, 10]⟩,
⟨4437, 19342886901091836626993165, 73787257769814917133, 73787257769831694349, 32768, 32768, 131072, 147574515539646611482, [14, 10, 10]⟩,
⟨1109, 19342886901091836626993165, 19342813114115541788786700, 19342813131848465321558030, 52680, 52680, 105360, 38685626227949608600862746, [18, 4]⟩,
⟨1109, 19342886901091836626993165, 19342813113834066812076044, 19342813132129940281491470, 12864, 12864, 25728, 38685626227949608584085530, [14, 18, 4]⟩,
⟨2197, 19342886901091836626993165, 19342886901091836626993165, 19342886901091836626993165, 31792, 31792, 63584, 38685773802183673253986330, []⟩,
⟨1105, 19342886900810361650286605, 19342813113834066812076044, 19342813113834066812080142, 15904, 15904, 31808, 38685626227668133624156186, [12, 21, 21]⟩,
⟨4433, 19342886900810361650286605, 73786976294854983693, 73786976294854983693, 7952, 7952, 31808, 147573952589709967386, [12, 12, 10, 10]⟩,
⟨1365, 19342886900810361650286605, 19342813113834066812080140, 19342813113834066812080142, 49648, 49648, 99296, 38685626227668133624160282, [21, 21]⟩,
⟨4693, 19342886900810361650286605, 73786976294838206475, 73786976294854987791, 7224, 7224, 28896, 147573952589693194266, [14, 12, 10, 10]⟩,
⟨4693, 19342886900810361650286605, 73786976294838210573, 73786976294854987789, 17600, 17600, 70400, 147573952589693198362, [14, 10, 10]⟩,
⟨4437, 19342886900810361650282507, 73786976294854983689, 73786976294854983693, 32768, 32768, 131072, 147573952589709967382, [10, 10]⟩,
⟨1109, 19342886900810361650282507, 19342813131848465304780810, 19342813113834066812076044, 31792, 31792, 63584, 38685626227668133607374870, [14, 4]⟩,
⟨1109, 19342886900810361650282507, 19342813113834066795298826, 19342813131848465321558028, 25728, 25728, 51456, 38685626227668133607374870, [14, 4]⟩,
⟨1109, 19342886900810361650282507, 19342813113834066795298826, 19342813113834066812076044, 8032, 8032, 16064, 38685626227668133607374870, [14, 21, 21]⟩,
⟨5205, 19342886901091836610215947, 281474976710666, 1153202979583557644, 984, 984, 3936, 562949953421334, [5, 10, 10]⟩,
⟨2389, 19342886901091836610215947, 19342886901091836610215947, 19342886901091836610215947, 1968, 1968, 3936, 38685773802183673220431894, []⟩,
⟨1365, 19342886901091836610215947, 19342813113834066795298826, 19342813132129940281491468, 30816, 30816, 61632, 38685626227949608567308310, [18, 4]⟩,
⟨4693, 19342886901091836610215947, 73786976294838206475, 73787257769814917131, 15408, 15408, 61632, 147574234064653123606, [18, 10, 10]⟩,
⟨4437, 19342886900810361633509387, 73786976294838210569, 4796153459164483424269, 31792, 31792, 63584, 147573952589676421142, [6]⟩,
⟨1365, 19342886900810361633509387, 19342813113834066795298824, 19342813131848465304784910, 992, 992, 1984, 38685626227668133590601750, [12, 4]⟩,
⟨4693, 19342886900810361633509387, 73786976294838206475, 73786976294838210571, 496, 496, 1984, 147573952589676417046, [12, 10, 10]⟩,
⟨1109, 19342886900810361633509387, 19342813113834066795302922, 19342813131848465304784908, 31792, 31792, 63584, 38685626227668133590605846, [4]⟩,
⟨5205, 19342886900810361633505289, 8, 147573952589676412938, 16384, 16384, 65536, 147573952589676412946, [10, 10]⟩,
⟨2389, 19342886900810361633505289, 19342886900810361633505287, 19342886900810361633505291, 31792, 31792, 63584, 38685773801620723267010578, []⟩,
⟨2389, 19342886900810361633505289, 19342886900810361633505289, 19342886900810361633505289, 984, 984, 1968, 38685773801620723267010578, []⟩,
⟨5457, 19342813114115541789048846, 302231455185132287164430, 281474993491982, 992, 992, 1984, 562949986975772, [1, 7]⟩,
⟨5396, 19342813114115541789048846, 281474993750028, 4722366764344638963728, 25648, 25648, 51296, 562949987500060, [6]⟩,
⟨5460, 19342813114115541789048846, 262156, 4722366764344638963728, 30808, 30808, 61616, 281474994012188, [14, 18, 6]⟩,
⟨5460, 19342813114115541789048846, 281474993750030, 4722366764344638963726, 984, 984, 1968, 562949987500060, [6]⟩,
⟨5397, 19342813114115541789048846, 4722366764344638701582, 281474993487950, 7136, 7136, 14272, 562949986975772, [0, 6]⟩,
⟨1361, 19342813114115541789048846, 19342813114115541788786702, 19342813114115541788790798, 25648, 25648, 51296, 38685626228231083577573404, [1]⟩,
⟨1362, 19342813114115541789048846, 19342813113834066812338190, 19342813114115541789048846, 7136, 7136, 14272, 38685626227949608601387036, [18]⟩,
⟨1300, 19342813114115541789048846, 19342813114115541772271630, 19342813114115541789048846, 992, 992, 1984, 38685626228231083561320476, [14]⟩,
⟨1305, 19342813114115541789048846, 19342813114115541788786702, 19342813114115541788786702, 15896, 15896, 63584, 38685626228231083577573404, [8, 8]⟩,
⟨4633, 73787257769831956495, 73787257769831694351, 73787257769831694351, 8392, 8392, 33568, 147574515539663388702, [8, 8]⟩,
⟨5460, 73787257769831956495, 281474993750030, 1153202979600597008, 31808, 31808, 63616, 562949987500062, [5]⟩,
⟨5457, 73787257769831956495, 281474993487886, 147574234064669900816, 3664, 3664, 14656, 147574515539663388702, [8, 8]⟩,
⟨4437, 73787257769831956495, 73787257769831694351, 73787257769831694351, 12512, 12512, 50048, 147574515539663388702, [8, 8]⟩,
⟨4373, 73787257769831956495, 73787257769831694351, 73787257769814917199, 21160, 21160, 42320, 147574515539646611486, [14, 0]⟩,
⟨5458, 73787257769831956495, 281474993750030, 147573952589693452304, 10448, 10448, 20896, 147574234064687202334, [18]⟩,
⟨4372, 73787257769831956495, 73787257769831956495, 73787257769831956495, 7328, 7328, 14656, 147574515539663912990, []⟩,
⟨4377, 73787257769831956495, 73787257769831694351, 73787257769831694351, 15656, 15656, 62624, 147574515539663388702, [8, 8]⟩,
⟨5396, 73787257769831956495, 281474993750030, 1153202979600597008, 23360, 23360, 46720, 562949987500062, [5]⟩,
⟨5457, 4796153740708196646929, 4722366764413358182416, 4869940717003034591250, 30680, 30680, 61360, 9592307481416392769570, [1]⟩,
⟨5457, 4796153740708196646929, 4722366764413358178320, 4869940435528057884690, 1112, 1112, 2224, 9592307199941416058914, [18, 1]⟩,
⟨4373, 4796153740708196646929, 4796153740708196384785, 4796153740708196384849, 992, 992, 1984, 9592307481416392769570, [0]⟩,
⟨5458, 4796153740708196646929, 4722366764413358440464, 4869940435528058142738, 992, 992, 1984, 9592307199941416583202, [18]⟩,
⟨4372, 4796153740708196646929, 4796153740708179869713, 4796153740639477170193, 31792, 31792, 63584, 9592307481347657039906, [14, 16]⟩,
⟨5457, 73787257838551433231, 281474993491982, 147574234133389377552, 13328, 13328, 26656, 147574515608382865438, [1, 16]⟩,
⟨5457, 73787257838551433231, 281543712964622, 1153203048319811600, 984, 984, 3936, 563087425929246, [8, 8, 5]⟩,
⟨5397, 73787257838551433231, 281543712964622, 1153203048319811600, 7952, 7952, 31808, 563087425929246, [8, 8, 5]⟩,
⟨4441, 73787257838551433231, 73787257838551171087, 73786976363574464527, 1600, 1600, 3200, 147574234202125631518, [18, 1]⟩,
⟨4372, 73787257838551433231, 73787257769831956495, 73787257769831956495, 15296, 15296, 30592, 147574515539663912990, [16, 16]⟩,
⟨5396, 73787257838551433231, 281543696449550, 1153203048303296528, 1600, 1600, 3200, 563087392899102, [14, 14, 5]⟩,
⟨4440, 73787257838551433231, 73786976294855245839, 73786976363574722575, 15904, 15904, 31808, 147573952658429968414, [18, 18, 16]⟩,
⟨5460, 4796153740639477170191, 4722366764344622186510, 4722384497268171735056, 31792, 31792, 63584, 9444733247214284439582, [14, 18, 4]⟩,
⟨5397, 4796153740639477170191, 4722366764344638701582, 4722366764344638701648, 992, 992, 1984, 9444733528689277403166, [0, 21, 21]⟩,
⟨4377, 4796153740639477170191, 4796153740639476908047, 4796153740639476908047, 15896, 15896, 63584, 9592307481278953816094, [8, 8]⟩,
⟨4440, 4796153740639477170191, 4796153459164500459535, 4796153459164500459535, 992, 992, 1984, 9592306918329000919070, [18, 18]⟩,
⟨5457, 73787257769831956493, 281474993487884, 1153202979600334862, 15896, 15896, 63584, 562949986975770, [8, 8, 5]⟩,
⟨4436, 73787257769831956493, 73786976294838468621, 73786976294855245837, 992, 992, 1984, 147573952589693714458, [14, 18, 18]⟩,
⟨5401, 73787257769831956493, 281474993487884, 1153202979600334862, 496, 496, 1984, 562949986975770, [8, 8, 5]⟩,
⟨4372, 73787257769831956493, 73787257769815179275, 73787257769831956495, 18352, 18352, 36704, 147574515539647135770, [14]⟩,
⟨4372, 73787257769831956493, 73787257769815179275, 73787257769815179279, 13440, 13440, 26880, 147574515539630358554, [14, 14]⟩,
⟨5396, 73787257769831956493, 281474993750028, 1153202979583819790, 16880, 16880, 33760, 562949970722842, [14, 5]⟩,
⟨4440, 73787257769831956493, 73786976294855245837, 73786976294855245837, 15904, 15904, 31808, 147573952589710491674, [18, 18]⟩,
⟨5460, 19342886901091836627255311, 281474993750030, 147573952589693452304, 7952, 7952, 31808, 147574234064687202334, [18, 10, 10]⟩,
⟨2449, 19342886901091836627255311, 19342886901091836626993167, 19342886901091836626993167, 7952, 7952, 31808, 38685773802183673253986334, [8, 8]⟩,
⟨5396, 19342886901091836627255311, 281474993750030, 1153202979600597008, 8440, 8440, 33760, 562949987500062, [5, 10, 10]⟩,
⟨2385, 19342886901091836627255311, 19342886901091836626993167, 19342886900810361650286607, 16880, 16880, 33760, 38685773801902198277275678, [18, 1]⟩,
⟨5460, 281474993750030, 281474993750030, 281474993750030, 15408, 15408, 30816, 562949987500060, []⟩,
⟨5401, 281474993750030, 281474993487886, 281474993487886, 7704, 7704, 30816, 562949986975772, [8, 8]⟩,
⟨5396, 281474993750030, 281474976972814, 281474993750030, 17376, 17376, 34752, 562949970722844, [14]⟩,
⟨5460, 4722366764413358440464, 4722366764413341663248, 4722366482938381729808, 4064, 4064, 8128, 9444733247351723393056, [14, 18]⟩,
⟨5401, 4722366764413358440464, 4722366764413358178320, 4722366764413358178320, 2032, 2032, 8128, 9444733528826716356640, [8, 8]⟩,
⟨5396, 4722366764413358440464, 4722366764413358440464, 4722366764413358440464, 15896, 15896, 31792, 9444733528826716880928, []⟩,
⟨5396, 4722366764413358440464, 4722366764413341663248, 4722366764413341663248, 12824, 12824, 25648, 9444733528826683326496, [14, 14]⟩,
⟨5457, 4722366764413358440464, 4722366764413358178320, 4722366482938381471760, 28720, 28720, 57440, 9444733247351739645984, [18, 1]⟩,
⟨5458, 4722366764344638963726, 281474993750030, 4722366764344638963726, 3504, 3504, 7008, 4722367045819632713756, [22]⟩,
⟨5397, 4722366764344638963726, 4722366764344638701582, 4722366764344638701582, 1752, 1752, 7008, 9444733528689277403164, [8, 8]⟩,
⟨5396, 4722366764344638963726, 4722366764344622186510, 4722366764344622186510, 29280, 29280, 58560, 9444733528689244373020, [14, 14]⟩,
⟨5457, 4722366764344638963726, 4722366764344638701582, 4722366764344638701582, 14640, 14640, 58560, 9444733528689277403164, [8, 8]⟩,
⟨5458, 302231455185201006903312, 302231455185201006903312, 302231455185201006903312, 992, 992, 1984, 604462910370402013806624, []⟩,
⟨5397, 302231455185201006903312, 302231455185201006641168, 302231455185200989864016, 992, 992, 1984, 604462910370401996505120, [14, 0]⟩,
⟨5396, 302231455185201006903312, 302231455185200990126096, 302231455185200990126096, 15896, 15896, 31792, 604462910370401980252192, [14, 14]⟩,
⟨5396, 302231455185201006903312, 302231455185132287426576, 302231455185201006903312, 15896, 15896, 31792, 604462910370333294329888, [16]⟩,
⟨5457, 302231455185201006903312, 302231455185201006641168, 302231454903726029934608, 31792, 31792, 63584, 604462910088927036571680, [18, 1]⟩,
⟨5458, 1153203048320073744, 1153203048320073744, 1153203048320073744, 1968, 1968, 3936, 2306406096640147488, []⟩,
⟨5458, 1153203048320073744, 1152921573343363088, 1152921573343363088, 15904, 15904, 31808, 2305843146686726176, [18, 18]⟩,
⟨5397, 1153203048320073744, 1153203048319811600, 1153203048319811600, 8936, 8936, 35744, 2306406096639623200, [8, 8]⟩,
⟨5396, 1153203048320073744, 1153203048320073744, 1153203048320073744, 14912, 14912, 29824, 2306406096640147488, []⟩,
⟨5457, 1153203048320073744, 1153203048319811600, 1153203048319811600, 7456, 7456, 29824, 2306406096639623200, [8, 8]⟩,
⟨5458, 281543713226766, 281474993750030, 281543713226766, 49648, 49648, 99296, 563018706976796, [16]⟩,
⟨5397, 281543713226766, 281543712964622, 281543696187470, 49648, 49648, 99296, 563087409152028, [14, 0]⟩,
⟨5396, 281543713226766, 281474993750030, 281543713226766, 15904, 15904, 31808, 563018706976796, [16]⟩,
⟨5457, 281543713226766, 281543712964622, 68736258062, 15904, 15904, 31808, 281612449218588, [18, 1]⟩,
⟨5460, 302231455185132287426574, 302231455185132270649358, 302231455185132287426574, 4672, 4672, 9344, 604462910370264558075932, [14]⟩,
⟨5401, 302231455185132287426574, 302231455185132287164430, 302231455185132287164430, 2336, 2336, 9344, 604462910370264574328860, [8, 8]⟩,
⟨5266, 302231455185132287426574, 281474993750028, 302231455185132287426576, 31136, 31136, 62272, 302231455466607281176604, [23]⟩,
⟨5266, 302231455185132287426574, 302231455185132287426574, 302231455185132287426574, 13848, 13848, 27696, 604462910370264574853148, []⟩,
⟨5205, 302231455185132287426574, 302231455185132287164428, 302231455185132287164496, 31792, 31792, 63584, 604462910370264574328860, [0]⟩,
⟨5205, 302231455185132287426574, 302231455185132287164430, 302231455185132287168526, 13192, 13192, 26384, 604462910370264574328860, [1]⟩,
⟨5396, 302231455185132287426574, 281474976972812, 302231455185132287426576, 15904, 15904, 31808, 302231455466607264399388, [14, 23]⟩,
⟨5457, 302231455185132287426574, 302231455185132287164430, 302231455185132287168526, 15904, 15904, 31808, 604462910370264574328860, [1]⟩,
⟨5458, 1153202979600597006, 1152921504623886350, 1153202979600597006, 39088, 39088, 78176, 2306124484224483356, [18]⟩,
⟨5397, 1153202979600597006, 281474993487886, 1153202979600334862, 19544, 19544, 78176, 1153484454593822748, [8, 8, 20]⟩,
⟨5266, 1153202979600597006, 281474993750028, 1153202979600597008, 656, 656, 1312, 1153484454594347036, [20]⟩,
⟨5205, 1153202979600597006, 1153202979600334862, 281474993491982, 656, 656, 1312, 1153484454593822748, [1, 20]⟩,
⟨5396, 1153202979600597006, 1153202979583819790, 1153202979600597006, 25808, 25808, 51616, 2306405959184416796, [14]⟩,
⟨5457, 1153202979600597006, 1153202979600334862, 1153202979600334862, 12904, 12904, 51616, 2306405959200669724, [8, 8]⟩,
⟨5458, 281474993750028, 17039372, 281474993750028, 98304, 98304, 196608, 281475010789400, [18]⟩,
⟨5397, 281474993750028, 281474976710666, 281474993487950, 82248, 82248, 164496, 562949970198552, [14, 0]⟩,
⟨5397, 281474993750028, 281474976710666, 281474993487886, 8032, 8032, 32128, 562949970198552, [14, 8, 8]⟩,
⟨5460, 5070602400912917887530526048272, 5070602400912917887530509271056, 5070602400912917606055549337616, 31792, 31792, 63584, 10141204801825835493586058608672, [14, 18]⟩,
⟨5401, 5070602400912917887530526048272, 5070602400912917887530525786128, 5070602400912917887530525786128, 15896, 15896, 63584, 10141204801825835775061051572256, [8, 8]⟩,
⟨5396, 5070602400912917887530526048272, 5070602400912917887461806571536, 5070602400912917887461806571536, 992, 992, 1984, 10141204801825835774923613143072, [16, 16]⟩,
⟨5457, 5070602400912917887530526048272, 5070602400912917887530525786128, 5070602400912917887530525786128, 496, 496, 1984, 10141204801825835775061051572256, [8, 8]⟩,
⟨5458, 4723519685917965287440, 4723519685849245810704, 4723519685917965287440, 30816, 30816, 61632, 9447039371767211098144, [16]⟩,
⟨5397, 4723519685917965287440, 4723519685917965025296, 4723519685917948248144, 26632, 26632, 53264, 9447039371835913273376, [14, 0]⟩,
⟨5397, 4723519685917965287440, 4723519685917965025296, 4722366764344638701648, 4184, 4184, 8368, 9445886450262603726880, [0, 16, 20]⟩,
⟨5396, 4723519685917965287440, 4723519685849245810704, 1153203048320073744, 1968, 1968, 3936, 4724672888897565884448, [16, 22]⟩,
⟨5457, 4723519685917965287440, 4722366764413358178320, 4722366764413358182416, 1968, 1968, 3936, 9444733528826716356640, [1, 20, 20]⟩,
⟨5458, 4722366764413358440462, 4722366482869662253068, 4722366482938381729808, 31792, 31792, 63584, 9444732965808043982876, [18, 18, 16]⟩,
⟨5458, 4722366764413358440462, 4722366764413358440462, 4722366764413358440462, 984, 984, 1968, 9444733528826716880924, []⟩,
⟨5397, 4722366764413358440462, 4722366764413341401102, 4722366764344638701582, 16384, 16384, 65536, 9444733528757980102684, [14, 8, 8, 16]⟩,
⟨5458, 302231455185201006903310, 302231455185132287426574, 68736516110, 992, 992, 1984, 302231455185201023942684, [18, 16, 23]⟩,
⟨5397, 302231455185201006903310, 281543696187468, 302231455185201006641168, 992, 992, 1984, 302231455466744702828572, [14, 0, 23]⟩,
⟨5396, 302231455185201006903310, 281543696449550, 281543713226766, 31792, 31792, 63584, 563087409676316, [14, 23, 23]⟩,
⟨5457, 302231455185201006903310, 302231454903726029930510, 302231455185201006645262, 31792, 31792, 63584, 604462910088927036571676, [18, 1]⟩,
⟨5396, 1153203048320073742, 1153202979583819788, 1153203048303296528, 21832, 21832, 43664, 2306406027887116316, [14, 14, 16]⟩,
⟨5396, 1153203048320073742, 1153202979583819790, 1153202979583819790, 10944, 10944, 21888, 2306405959167639580, [14, 14, 16, 16]⟩,
⟨5457, 1153203048320073742, 1152921573343100942, 281543712964622, 16384, 16384, 65536, 1153203117056065564, [18, 8, 8, 20]⟩,
⟨5460, 281543713226764, 68736516108, 68736516108, 32768, 32768, 65536, 137473032216, [18, 18]⟩,
⟨5401, 281543713226764, 281474993487882, 281543712964622, 16384, 16384, 65536, 563018706452504, [8, 8, 16]⟩,
⟨5396, 5070602400912917887461806571534, 5070602400912917887461789794318, 5070602400912917887461806571534, 31792, 31792, 63584, 10141204801825835774923596365852, [14]⟩,
⟨5396, 5070602400912917887461806571534, 5070602400912917887461789794318, 281474993750030, 984, 984, 1968, 5070602400912918168936783544348, [14, 27]⟩,
⟨5457, 5070602400912917887461806571534, 281474993487884, 5070602400912917887461806313488, 31792, 31792, 63584, 5070602400912918168936799797276, [27, 1]⟩,
⟨5457, 5070602400912917887461806571534, 281474993487886, 5070602400912917887461806309390, 492, 492, 1968, 5070602400912918168936799797276, [27, 8, 8]⟩,
⟨5458, 4723519685849245810702, 4722366764344638963724, 4723519685849245810704, 984, 984, 1968, 9445886450193884774428, [20]⟩,
⟨5458, 4723519685849245810702, 4723519404374269100046, 4723519685849245810702, 31792, 31792, 63584, 9447039090223514910748, [18]⟩,
⟨5397, 4723519685849245810702, 4723519685849245548558, 1153202979583557710, 984, 984, 1968, 4724672888828829106204, [14, 0, 22]⟩,
⟨5397, 4723519685849245810702, 4722366764344638701582, 4723519685849245548622, 31792, 31792, 63584, 9445886450193884250140, [0, 20]⟩,
⟨5458, 4722366764344638963724, 4722366482869662253066, 4722366764344638963726, 31792, 31792, 63584, 9444733247214301216792, [18]⟩,
⟨5458, 4722366764344638963724, 4722366482869662253068, 4722366764344638963724, 984, 984, 1968, 9444733247214301216792, [18]⟩,
⟨5397, 4722366764344638963724, 4722366764344621924364, 4722366764344638701580, 16384, 16384, 65536, 9444733528689260625944, [14, 8, 8]⟩,
⟨5458, 302231455185132287426572, 302231454903657310715916, 302231454903657310715916, 32768, 32768, 65536, 604462909807314621431832, [18, 18]⟩,
⟨5397, 302231455185132287426572, 302231455185132287164426, 302231455185132270387278, 32768, 32768, 65536, 604462910370264557551640, [14, 0]⟩,
⟨5458, 1153202979600597004, 1152921504623886348, 1152921504623886348, 32768, 32768, 65536, 2305843009247772696, [18, 18]⟩,
⟨5397, 1153202979600597004, 281474976710666, 1153202979600334862, 16384, 16384, 65536, 1153484454577045528, [14, 8, 8, 20]⟩,
⟨5458, 281474993750026, 17039370, 281474993750026, 31792, 31792, 63584, 281475010789396, [18]⟩,
⟨5397, 281474993750026, 281474976710664, 281474993487884, 15896, 15896, 63584, 562949970198548, [14, 8, 8]⟩,
⟨5396, 281474993750026, 281474993750026, 281474993750026, 992, 992, 1984, 562949987500052, []⟩,
⟨5457, 281474993750026, 16777226, 281474993487882, 496, 496, 1984, 281475010265108, [18, 8, 8]⟩,
⟨1093, 19342886901096234673504271, 19342813114119939835297806, 19342813114119939835297808, 3688, 3688, 7376, 38685626228239879670595614, [21, 21]⟩,
⟨1093, 19342886901096234673504271, 19342813114119939818520590, 19342813132134338344779792, 29088, 29088, 58176, 38685626228239879653818398, [14, 4]⟩,
⟨4437, 19342886901096234673504271, 73787257769831694351, 73787257769831694351, 8192, 8192, 65536, 147574515539663388702, [9, 9, 10, 10]⟩,
⟨1365, 19342886900814759696797711, 19342813131848465304784910, 19342813113834135531556880, 32768, 32768, 65536, 38685626227668133607383070, [14, 3, 4]⟩,
⟨4709, 19342886900814759696797711, 73786980692884721679, 73786980692901498895, 16384, 16384, 65536, 147573961385786220574, [14, 10, 10]⟩,
⟨1349, 19342886900814759696793613, 19342813113838464841809932, 19342813131852863368069134, 17376, 17376, 34752, 38685626227676929700397082, [14, 4]⟩,
⟨4693, 19342886900814759696793613, 73786976294854983691, 73786976295928725519, 8688, 8688, 34752, 147573952589709967386, [2, 10, 10]⟩,
⟨2113, 19342886900814759696793613, 19342886900814759696793613, 19342886900814759696793613, 15408, 15408, 30816, 38685773801629519393587226, []⟩,
⟨5457, 19342886900814759696793613, 68736253964, 147573952589693190158, 7704, 7704, 30816, 147573952589709967386, [3, 10, 10]⟩,
⟨5189, 19342886901096234656727119, 302231455189530316898318, 147573956987722924112, 9152, 9152, 18304, 147574242860746145886, [18, 11, 7]⟩,
⟨5189, 19342886901096234656727119, 302231454908055340187726, 1153207377630068816, 5584, 5584, 11168, 290271069733022, [18, 5, 7]⟩,
⟨5189, 19342886901096234656727119, 18018796555993166, 302231455189530316898384, 18048, 18048, 36096, 290271069733022, [18, 4, 7]⟩,
⟨2389, 19342886901096234656727119, 19342886901091836610216013, 19342886901091837683957841, 31792, 31792, 63584, 38685773802183673220432030, [2]⟩,
⟨2389, 19342886901096234656727119, 19342886901091836610216015, 19342886900810430352982095, 984, 984, 1968, 38685773801902198243721374, [18, 3]⟩,
⟨1093, 1257282926186195034579140623, 1257282852399218739740934158, 1257282852417233138250416144, 992, 992, 1984, 2514565704798437479481868318, [4]⟩,
⟨4437, 1257282926186195034579140623, 1237940113072356569737330701, 1237944835438839508102021137, 992, 992, 1984, 2475880226144713139474661406, [3, 6]⟩,
⟨5189, 1257282926186195034579140623, 1238242270740288330239311886, 1237940186859337262622048272, 31792, 31792, 63584, 2475880226144721935567683614, [7]⟩,
⟨2389, 1257282926186195034579140623, 1257282926186190636532629517, 1257282926186190705252106257, 31792, 31792, 63584, 2514565852372381273065259038, [3]⟩,
⟨1365, 19342886900814759680016461, 19342813113834066795298890, 19342813131848534024257616, 984, 984, 1968, 38685626227668133590597786, [3, 4]⟩,
⟨1365, 19342886900814759680016461, 19342813113834067869040652, 19342813131848465304780878, 31792, 31792, 63584, 38685626227668133590597722, [11, 2, 4]⟩,
⟨4709, 19342886900814759680016461, 73786980692884717645, 73786980692884717645, 15404, 15404, 61616, 147573961385769435290, [10, 10]⟩,
⟨4709, 19342886900814759680016461, 73786980692884717581, 73786980692884717645, 984, 984, 3936, 147573961385769435226, [11, 10, 10]⟩,
⟨5189, 19342886901096234656727053, 285873023221772, 18300271532703758, 16384, 16384, 65536, 571746046443546, [4, 10, 10]⟩,
⟨2389, 19342886901096234656727053, 19342886900810361633505291, 19342886901091905329692687, 32768, 32768, 65536, 38685773801902198243721242, [18, 3]⟩,
⟨5189, 19342886900814759680020493, 4398046515212, 147573956987722924046, 16384, 16384, 65536, 147573961385769439258, [12, 10, 10]⟩,
⟨2389, 19342886900814759680020493, 19342886900810362707247117, 19342886900810361633509389, 32768, 32768, 65536, 38685773801620723267014682, [12, 2]⟩,
⟨5189, 19342886900814759680016395, 4398046511114, 147573956987722924044, 16384, 16384, 65536, 147573961385769435158, [10, 10]⟩,
⟨2389, 19342886900814759680016395, 19342886900810361633505289, 19342886900810362707247117, 32768, 32768, 65536, 38685773801620723267010582, [2]⟩,
⟨5458, 73786980692901756943, 17039374, 147573952589693452304, 9408, 9408, 37632, 147573952589710491678, [9, 9]⟩,
⟨5445, 73786980692901756943, 4398063292430, 147573956987739701264, 12496, 12496, 24992, 147573961385802989598, [1]⟩,
⟨4693, 73786980692901756943, 73786976295928725519, 73786976294854987791, 1488, 1488, 2976, 147573952589709967390, [1, 2]⟩,
⟨5442, 73786980692901756943, 4398063550478, 1152925902670397456, 1488, 1488, 2976, 8796127100958, [5]⟩,
⟨4709, 73786980692901756943, 73786980692901494799, 73786980692884717647, 18816, 18816, 37632, 147573961385786212382, [14, 0]⟩,
⟨4696, 73786980692901756943, 73786976294855245839, 73786976294855245839, 6248, 6248, 24992, 147573952589710491678, [9, 9]⟩,
⟨5458, 19342813113838464858849294, 17039374, 4722366482869662253070, 496, 496, 1984, 34078748, [9, 9, 6]⟩,
⟨5445, 19342813113838464858849294, 4398063288332, 4722366487267708506128, 12488, 12488, 24976, 8796126576668, [1, 6]⟩,
⟨5445, 19342813113838464858849294, 4722366487267708502030, 4398063292430, 19304, 19304, 38608, 8796126576668, [1, 6]⟩,
⟨1106, 19342813113838464858849294, 19342813113834066812338190, 19342813113834066812338190, 15896, 15896, 63584, 38685626227668133624676380, [9, 9]⟩,
⟨1093, 19342813113838464858849294, 19342813113838464858587150, 19342813113838464841809998, 992, 992, 1984, 38685626227676929700397084, [14, 0]⟩,
⟨5442, 147573956987739963408, 147573956987739963408, 147573956987739963408, 31792, 31792, 63584, 295147913975479926816, []⟩,
⟨5205, 147573956987739963408, 147573952590766931984, 147573952589693194256, 16880, 16880, 33760, 295147905179386380320, [1, 2]⟩,
⟨5205, 147573956987739963408, 147573952590766931984, 147573952589693190224, 14912, 14912, 29824, 295147905179386380320, [0, 2]⟩,
⟨5458, 147573956987739963408, 147573952589693452304, 147573952589693452304, 496, 496, 1984, 295147905179386904608, [9, 9]⟩,
⟨5189, 147573956987739963408, 147573956987739701264, 147573956987739701264, 496, 496, 1984, 295147913975479402528, [8, 8]⟩,
⟨5442, 302231472922453866709008, 302231454908055357227024, 302231472922453866709008, 992, 992, 1984, 604462927830509223936032, [19]⟩,
⟨5205, 302231472922453866709008, 302231472918056893677584, 302231472918055819935824, 992, 992, 1984, 604462945836111639871520, [0, 2]⟩,
⟨5458, 302231472922453866709008, 302231472918055820197904, 302231454903726030192656, 31792, 31792, 63584, 604462927821713130913824, [3, 19]⟩,
⟨5189, 302231472922453866709008, 302231472922453866446864, 302231472922453866450960, 31792, 31792, 63584, 604462945844907732893728, [1]⟩,
⟨5202, 1170940301179879440, 1170935903133368336, 1170935903133368336, 15896, 15896, 63584, 2341871806266736672, [9, 9]⟩,
⟨5445, 1170940301179879440, 1170940301179617296, 1170940301179621392, 1968, 1968, 3936, 2341880602359234592, [1]⟩,
⟨5445, 1170940301179879440, 1170940301179617296, 1152925902670139408, 29824, 29824, 59648, 2323866203849752608, [1, 19]⟩,
⟨5458, 1170940301179879440, 1170935903133368336, 1170935971852845072, 992, 992, 1984, 2341871806266736672, [3]⟩,
⟨5189, 1170940301179879440, 1170940301179617296, 1170940301162844176, 992, 992, 1984, 2341880602342457376, [14, 1]⟩,
⟨5442, 18018796573032462, 4398063550478, 18018796573032462, 31792, 31792, 63584, 18023194636582940, [19]⟩,
⟨5205, 18018796573032462, 18014399600001038, 18014398526263310, 31792, 31792, 63584, 36028797052518428, [1, 2]⟩,
⟨5458, 18018796573032462, 18014398526521358, 18014467245998094, 992, 992, 1984, 36028797053042716, [3]⟩,
⟨5189, 18018796573032462, 18018796572770318, 18018796572770318, 496, 496, 1984, 36037593145540636, [8, 8]⟩,
⟨5202, 302231455189530333937680, 302231455185132287426576, 302231455185132287426576, 15896, 15896, 63584, 604462910370264574853152, [9, 9]⟩,
⟨5206, 302231455189530333937680, 302231455185132287426576, 302231455185132287426576, 1480, 1480, 5920, 604462910370264574853152, [9, 9]⟩,
⟨5189, 302231455189530333937680, 302231455189530333675536, 302231455189530316902416, 29824, 29824, 59648, 604462910379060650573856, [14, 1]⟩,
⟨5205, 1153207377647108112, 1153202980674076688, 1153202979600338960, 21632, 21632, 43264, 2306405959200669728, [1, 2]⟩,
⟨5202, 1153207377647108112, 1153202979600597008, 1153202979600597008, 5576, 5576, 22304, 2306405959201194016, [9, 9]⟩,
⟨5202, 285873040261134, 281474993750030, 281474993750030, 15896, 15896, 63584, 562949987500060, [9, 9]⟩,
⟨5266, 285873040261134, 281474993750030, 281474993750030, 328, 328, 1312, 562949987500060, [9, 9]⟩,
⟨5206, 285873040261134, 281476050714638, 281474993750030, 4736, 4736, 9472, 562949970722844, [14, 2]⟩,
⟨5190, 285873040261134, 285873023483918, 285873023483918, 272, 272, 544, 571746046967836, [14, 14]⟩,
⟨5445, 302231454908055357227022, 302231454908055356964878, 302231454908055356964878, 9776, 9776, 39104, 604462909816110713929756, [8, 8]⟩,
⟨5202, 302231454908055357227022, 302231454903657310715918, 302231454903657310715918, 9776, 9776, 39104, 604462909807314621431836, [9, 9]⟩,
⟨5458, 302231454908055357227022, 302231454903657310715918, 302231454903726030192654, 13232, 13232, 26464, 604462909807314621431836, [3]⟩,
⟨5189, 302231454908055357227022, 302231454908055356964878, 302231454908055340187726, 13232, 13232, 26464, 604462909816110697152540, [14, 0]⟩,
⟨5445, 1152925902670397454, 1152925902670135310, 1152925902653362190, 1968, 1968, 3936, 2305851805323493404, [14, 1]⟩,
⟨5202, 1152925902670397454, 1152921504623886350, 1152921504623886350, 984, 984, 3936, 2305843009247772700, [9, 9]⟩,
⟨5458, 1152925902670397454, 1152921504623886350, 68736516110, 30816, 30816, 61632, 1152921504640925724, [3, 20]⟩,
⟨5189, 1152925902670397454, 1152925902670135310, 1152925902670135310, 15408, 15408, 61632, 2305851805340270620, [8, 8]⟩,
⟨5205, 4398063550476, 1090519052, 16781324, 4912, 4912, 9824, 33554456, [1, 2]⟩,
⟨5206, 4398063550476, 17039372, 17039372, 13936, 13936, 55744, 34078744, [9, 9]⟩,
⟨5442, 4398063550476, 4398063550476, 4398063550476, 4912, 4912, 9824, 8796127100952, []⟩,
⟨5441, 4398063550476, 4398063288330, 4398063292430, 27872, 27872, 55744, 8796126576664, [1]⟩,
⟨5205, 73787257770905436175, 281476067229710, 1153202980674076688, 10160, 10160, 20320, 562952134459422, [5]⟩,
⟨4437, 73787257770905436175, 73787257770905436175, 73787257770905436175, 1968, 1968, 3936, 147574515541810872350, []⟩,
⟨4437, 73787257770905436175, 73786976295928725519, 73787257770905436175, 20656, 20656, 41312, 147574234066834161694, [18]⟩,
⟨4373, 73787257770905436175, 73787257770905436175, 73787257770905436175, 10160, 10160, 20320, 147574515541810872350, []⟩,
⟨5269, 73787257770905436175, 281476067229710, 1153202980674076688, 22624, 22624, 45248, 562952134459422, [5]⟩,
⟨5397, 73787257770888659023, 281474976710734, 1153202980657299536, 29824, 29824, 59648, 562951027163294, [15, 5]⟩,
⟨4437, 73787257770888659023, 73787257770888659023, 73787257770888659023, 2960, 2960, 5920, 147574515541777318046, []⟩,
⟨4693, 73787257770888659023, 73786976295911948367, 73787257770888659023, 29824, 29824, 59648, 147574234066800607390, [18]⟩,
⟨5269, 73787257770888659023, 281476050452558, 1153202980657299536, 2960, 2960, 5920, 562952100905118, [5]⟩,
⟨5205, 73787257769831694415, 281474993487950, 1153202979600334928, 31792, 31792, 63584, 562949986975902, [5]⟩,
⟨4437, 73787257769831694415, 73786976294854983759, 73787257769831694415, 992, 992, 1984, 147574234064686678174, [18]⟩,
⟨4373, 73787257769831694415, 73787257769831694415, 73787257769831694415, 31648, 31648, 63296, 147574515539663388830, []⟩,
⟨4373, 73787257769831694415, 73787257769831694351, 73787257769831694415, 144, 144, 288, 147574515539663388766, [11]⟩,
⟨5269, 73787257769831694415, 281474993487950, 1153202979600334928, 992, 992, 1984, 562949986975902, [5]⟩,
⟨5205, 73787257769814917197, 281474976710732, 147573952589676413006, 992, 992, 1984, 147574234064653123738, [18]⟩,
⟨4437, 73787257769814917197, 73787257769814917133, 73786976294838206541, 1808, 1808, 3616, 147574234064653123674, [18, 11]⟩,
⟨4437, 73787257769814917197, 73786976294838206541, 73787257769814917197, 29984, 29984, 59968, 147574234064653123738, [18]⟩,
⟨4373, 73787257769814917197, 73787257769814917195, 73787257769814917199, 992, 992, 1984, 147574515539629834394, []⟩,
⟨5269, 73787257769814917197, 281474976710732, 1153202979583557710, 31792, 31792, 63584, 562949953421466, [5]⟩,
⟨5205, 73787257770888658957, 281476050452492, 1153202980657299470, 992, 992, 1984, 562952100904986, [5]⟩,
⟨4437, 73787257770888658957, 73787257769814917133, 73787257770888658957, 31792, 31792, 63584, 147574515540703576090, [15]⟩,
⟨4373, 73787257770888658957, 73787257769814917133, 73787257770888658957, 992, 992, 1984, 147574515540703576090, [15]⟩,
⟨5269, 73787257770888658957, 281476050452492, 1153202980657299470, 31792, 31792, 63584, 562952100904986, [5]⟩,
⟨5397, 73787257769831694349, 281474976710668, 1153202979600334862, 30816, 30816, 61632, 562949970198554, [14, 5]⟩,
⟨4437, 73787257769831694349, 73787257769814917133, 73787257769831694349, 18848, 18848, 37696, 147574515539646611482, [14]⟩,
⟨4693, 73787257769831694349, 73787257769814917131, 73787257769831694351, 16392, 16392, 32784, 147574515539646611482, [14]⟩,
⟨4693, 73787257769831694349, 73786976294854983693, 73787257769831694349, 14424, 14424, 28848, 147574234064686678042, [18]⟩,
⟨5457, 73787257769831694349, 281474993487884, 147574234064669900814, 15904, 15904, 31808, 147574515539663388698, []⟩,
⟨4633, 73787257769831694349, 73787257769831694349, 73787257769831694349, 15904, 15904, 31808, 147574515539663388698, []⟩,
⟨5269, 73787257769831694349, 281474993487884, 1153202979600334862, 18848, 18848, 37696, 562949986975770, [5]⟩,
⟨5397, 73787257769814917131, 281474976710666, 281474976710668, 992, 992, 1984, 562949953421334, [21, 21]⟩,
⟨4437, 73787257769814917131, 73786976294838206475, 73787257769814917131, 31792, 31792, 63584, 147574234064653123606, [18]⟩,
⟨4693, 73787257769814917131, 73786976294838206473, 73787257769814917133, 992, 992, 1984, 147574234064653123606, [18]⟩,
⟨5269, 73787257769814917131, 281474976710666, 1153202979583557644, 31792, 31792, 63584, 562949953421334, [5]⟩,
⟨5189, 73787262167878205455, 285873039998990, 1153207377646845968, 27792, 27792, 55584, 571746079997982, [5]⟩,
⟨5413, 73787262167878205455, 285873039998990, 1153207377646845968, 31792, 31792, 63584, 571746079997982, [5]⟩,
⟨4437, 73787262167878205455, 73787257769831694351, 73787257770905436175, 7264, 7264, 14528, 147574515539663388702, [2]⟩,
⟨5445, 73787262167878205455, 285873039998990, 147574238462716411920, 14040, 14040, 28080, 147574524335756410910, []⟩,
⟨5445, 73787262167878205455, 285873039998990, 147574238462699634704, 984, 984, 1968, 147574524335739633694, [14]⟩,
⟨4693, 73787262167878205455, 73787257769831694351, 73787257770905436175, 7456, 7456, 14912, 147574515539663388702, [2]⟩,
⟨4709, 73787262167878205455, 73787262167878205455, 73787262167878205455, 9784, 9784, 19568, 147574524335756410910, []⟩,
⟨4709, 73787262167878205455, 73786980692901494799, 73787262167878205455, 12232, 12232, 24464, 147574242860779700254, [18]⟩,
⟨5253, 73787262167878205455, 285873039998990, 1153207377646845968, 23104, 23104, 46208, 571746079997982, [5]⟩,
⟨5249, 73787262167878205455, 285873039998990, 1153207377646845968, 11408, 11408, 22816, 571746079997982, [5]⟩,
⟨4433, 73787262167878205455, 73787257769831694351, 73787257769831694351, 3112, 3112, 12448, 147574515539663388702, [9, 9]⟩,
⟨5189, 73787262167861428303, 285873023221838, 147573956987722924112, 9680, 9680, 19360, 147574242860746145950, [18]⟩,
⟨4373, 73787262167861428303, 73787257769814917199, 73787257770888659023, 9680, 9680, 19360, 147574515539629834398, [2]⟩,
⟨4437, 73787262167861428303, 73787257769814917199, 73787257838534393935, 23104, 23104, 46208, 147574515539629834398, [3]⟩,
⟨5253, 73787262167861428303, 285873023221838, 1153207377630068816, 23104, 23104, 46208, 571746046443678, [5]⟩,
⟨5189, 73787262167861428237, 285873023221772, 147574238462699634702, 30816, 30816, 61632, 147574524335722856474, []⟩,
⟨4373, 73787262167861428237, 73787257769814917133, 73787257838534393869, 30816, 30816, 61632, 147574515539629834266, [3]⟩,
⟨4437, 73787262167861428237, 73787257769814917133, 73787257838534393869, 1968, 1968, 3936, 147574515539629834266, [3]⟩,
⟨5253, 73787262167861428237, 285873023221772, 1153207377630068750, 1968, 1968, 3936, 571746046443546, [5]⟩,
⟨2385, 19342886901091836626993167, 19342886901091836626993167, 19342886901091836626993167, 4432, 4432, 8864, 38685773802183673253986334, []⟩,
⟨2385, 19342886900810361650286607, 19342886900810361650286607, 19342886900810361650286607, 992, 992, 1984, 38685773801620723300573214, []⟩,
⟨4441, 19342886900810361650286607, 73786976294854987791, 73786976294854987791, 15896, 15896, 63584, 147573952589709975582, [10, 10]⟩,
⟨2385, 19342886900810361650282509, 19342886900810361650282509, 19342886900810361650282509, 992, 992, 1984, 38685773801620723300565018, []⟩,
⟨4441, 19342886900810361650282509, 73786976294854983693, 4796153459164500197389, 31792, 31792, 63584, 147573952589709967386, [6]⟩,
⟨5457, 73787262167878205455, 281474993487886, 147574234064669900816, 11008, 11008, 44032, 147574515539663388702, [9, 9]⟩,
⟨4441, 73787262167878205455, 73787257769831694351, 73787257769831694351, 15896, 15896, 63584, 147574515539663388702, [9, 9]⟩,
⟨4697, 73787262167878205455, 73787257769831694351, 73787257769831694351, 12168, 12168, 48672, 147574515539663388702, [9, 9]⟩,
⟨4633, 73787262167878205455, 73787257769831694351, 73787257769831694351, 7512, 7512, 30048, 147574515539663388702, [9, 9]⟩,
⟨4697, 73786980692901498895, 73786976294854987791, 73786976294854987791, 15896, 15896, 63584, 147573952589709975582, [9, 9]⟩,
⟨5445, 73786980692901498895, 4398063292430, 147573956987739705360, 31792, 31792, 63584, 147573961385802997790, []⟩,
⟨5441, 73786980692901498895, 4398063292430, 147573956987739705360, 992, 992, 1984, 147573961385802997790, []⟩,
⟨4693, 73786980692901498895, 73786976294854987791, 73786976295928729615, 992, 992, 1984, 147573952589709975582, [2]⟩,
⟨5457, 73786980692901494797, 16777228, 147573952589693190158, 10944, 10944, 43776, 147573952589709967386, [9, 9]⟩,
⟨5445, 73786980692901494797, 4398063288332, 18018796572770318, 10896, 10896, 21792, 8796126576666, [4]⟩,
⟨4697, 73786980692901494797, 73786976294854983693, 73786976294854983693, 5448, 5448, 21792, 147573952589709967386, [9, 9]⟩,
⟨4709, 73786980692901494797, 73786980692901494797, 73786980692901494797, 9920, 9920, 19840, 147573961385802989594, []⟩,
⟨4709, 73786980692901494797, 73786980692884717581, 73786980692901494797, 11968, 11968, 23936, 147573961385786212378, [14]⟩,
⟨5457, 19342813113838464858591246, 302231454903657310457870, 68736258062, 23584, 23584, 47168, 33562652, [3, 7]⟩,
⟨1093, 19342813113838464858591246, 19342813113838464858591246, 19342813113838464858591246, 15896, 15896, 31792, 38685626227676929717182492, []⟩,
⟨1093, 19342813113838464858591246, 19342813113838464841814030, 19342813113838464841814030, 7216, 7216, 14432, 38685626227676929683628060, [14, 14]⟩,
⟨1093, 19342813113838464858591246, 19342813113838464858587150, 19342813113838464858587150, 480, 480, 960, 38685626227676929717174300, [12, 12]⟩,
⟨1105, 19342813113838464858591246, 19342813113834066812080142, 19342813113834066812080142, 4600, 4600, 18400, 38685626227668133624160284, [9, 9]⟩,
⟨5445, 19342813113838464858591246, 4398063292428, 4722366487267708506128, 9200, 9200, 18400, 8796126584860, [6]⟩,
⟨1345, 19342813131852863368069134, 19342813131852863368069134, 19342813131852863368069134, 15904, 15904, 31808, 38685626263705726736138268, []⟩,
⟨5205, 19342813131852863368069134, 18014398526259212, 302231472918056893677584, 15904, 15904, 31808, 36028797052518428, [2, 7]⟩,
⟨1105, 19342813131852863368069134, 19342813131848465321558030, 19342813131848465321558030, 8440, 8440, 33760, 38685626263696930643116060, [9, 9]⟩,
⟨5445, 19342813131852863368069134, 302231472922453849669646, 18018796572770318, 16880, 16880, 33760, 36037593128763420, [14, 7]⟩,
⟨5441, 19342813114119939835297806, 4398063288332, 4722366768742685212688, 23408, 23408, 46816, 290271103287324, [18, 6]⟩,
⟨5441, 19342813114119939835297806, 285873039998990, 285873039998990, 11624, 11624, 46496, 571746079997980, [10, 10]⟩,
⟨1109, 19342813114119939835297806, 19342813114115541788786702, 19342813114115541788786702, 23328, 23328, 93312, 38685626228231083577573404, [9, 9]⟩,
⟨5457, 19342813114119939835297806, 4722366764344638701582, 281543712964622, 2512, 2512, 5024, 562949986975772, [3, 6]⟩,
⟨5445, 19342813114119939835297806, 285873039998990, 4722366768742685212686, 16384, 16384, 32768, 571746079997980, [6]⟩,
⟨1093, 19342813114119939835297806, 19342813114119939818520590, 19342813114119939835297806, 2512, 2512, 5024, 38685626228239879653818396, [14]⟩,
⟨1105, 19342813114119939835297806, 19342813114115541788786702, 19342813114115541788786702, 8192, 8192, 32768, 38685626228231083577573404, [9, 9]⟩,
⟨5441, 19342813113838464858587148, 4398063288330, 4722366487267708502030, 16880, 16880, 33760, 8796126576664, [6]⟩,
⟨1109, 19342813113838464858587148, 19342813113834066812076042, 19342813113834067885817870, 16880, 16880, 33760, 38685626227668133624152088, [2]⟩,
⟨5457, 19342813113838464858587148, 4722366482869661990924, 68736253964, 15904, 15904, 31808, 33554456, [3, 6]⟩,
⟨1093, 19342813113838464858587148, 19342813113838464858587148, 19342813113838464858587148, 15904, 15904, 31808, 38685626227676929717174296, []⟩,
⟨5441, 147574238462716411920, 147574238462716411920, 147574238462716411920, 20528, 20528, 41056, 295148476925432823840, []⟩,
⟨5205, 147574238462716411920, 147574234064669900816, 147574234064669900816, 3668, 3668, 14672, 295148468129339801632, [9, 9]⟩,
⟨5457, 147574238462716411920, 147574234064669900816, 147574234064669900816, 3052, 3052, 12208, 295148468129339801632, [9, 9]⟩,
⟨5189, 147574238462716411920, 147573956987739701264, 147574238462716411920, 12256, 12256, 24512, 295148195450456113184, [18]⟩,
⟨5441, 302231473203928843157520, 302231473203928843157520, 302231473203928843157520, 992, 992, 1984, 604462946407857686315040, []⟩,
⟨5205, 302231473203928843157520, 302231473199530796646416, 302231473199531870388240, 992, 992, 1984, 604462946399061593292832, [2]⟩,
⟨5445, 302231473203928843157520, 302231455189530333675536, 302231473203928843157520, 31792, 31792, 63584, 604462928393459176833056, [19]⟩,
⟨5201, 302231473203928843157520, 302231473199530796646416, 302231473199530796646416, 15896, 15896, 63584, 604462946399061593292832, [9, 9]⟩,
⟨5457, 1171221776156327952, 1171217378109816848, 1171217446829293584, 992, 992, 1984, 2342434756219633696, [3]⟩,
⟨5189, 1171221776156327952, 1171221776156327952, 1171221776156327952, 992, 992, 1984, 2342443552312655904, []⟩,
⟨5445, 1171221776156327952, 1171221776156327952, 1171221776156327952, 31792, 31792, 63584, 2342443552312655904, []⟩,
⟨5201, 1171221776156327952, 1171217378109816848, 1171217378109816848, 15896, 15896, 63584, 2342434756219633696, [9, 9]⟩,
⟨5457, 18300271549480974, 18295873502969870, 18295942222446606, 15408, 15408, 30816, 36591747005939740, [3]⟩,
⟨5189, 18300271549480974, 18300271532703758, 18300271549480974, 11400, 11400, 22800, 36600543082184732, [14]⟩,
⟨5189, 18300271549480974, 18300271532703758, 285873039998990, 4008, 4008, 8016, 18586144572702748, [14, 19]⟩,
⟨5445, 18300271549480974, 285873039998990, 285873039998990, 3848, 3848, 7696, 571746079997980, [19, 19]⟩,
⟨5445, 18300271549480974, 18300271532703758, 18300271549480974, 13528, 13528, 27056, 36600543082184732, [14]⟩,
⟨5201, 18300271549480974, 18295873502969870, 18295873502969870, 8688, 8688, 34752, 36591747005939740, [9, 9]⟩,
⟨5457, 147573956987739705360, 147573952589693194256, 1152921573343105040, 15904, 15904, 31808, 147573952589709975584, [3, 5]⟩,
⟨5189, 147573956987739705360, 147573956987739705360, 147573956987739705360, 15904, 15904, 31808, 295147913975479410720, []⟩,
⟨5445, 147573956987739705360, 147573956987739705360, 147573956987739705360, 16880, 16880, 33760, 295147913975479410720, []⟩,
⟨5201, 147573956987739705360, 147573952589693194256, 147573952589693194256, 8440, 8440, 33760, 295147905179386388512, [9, 9]⟩,
⟨5441, 302231472922453866450960, 302231454908055356968976, 302231472922453866450960, 992, 992, 1984, 604462927830509223419936, [19]⟩,
⟨5205, 302231472922453866450960, 302231472918056876904464, 302231472918055819939856, 992, 992, 1984, 604462945836111623102496, [14, 2]⟩,
⟨5445, 302231472922453866450960, 302231472922453866450960, 302231472922453866450960, 31792, 31792, 63584, 604462945844907732901920, []⟩,
⟨5201, 302231472922453866450960, 302231472918055819939856, 302231472918055819939856, 15896, 15896, 63584, 604462945836111639879712, [9, 9]⟩,
⟨5441, 1170940301179621392, 1152925902670139408, 1170940301179621392, 30816, 30816, 61632, 2323866203849760800, [19]⟩,
⟨5205, 1170940301179621392, 1170935904206848016, 1170935903133110288, 30816, 30816, 61632, 2341871806266216480, [12, 2]⟩,
⟨5445, 1170940301179621392, 1170940301162844176, 1152925902670139408, 1968, 1968, 3936, 2323866203832983584, [14, 19]⟩,
⟨5201, 1170940301179621392, 1170935903133110288, 1170935903133110288, 984, 984, 3936, 2341871806266220576, [9, 9]⟩,
⟨5457, 18018796572774414, 18014398526263310, 18014398526263310, 10040, 10040, 40160, 36028797052526620, [9, 9]⟩,
⟨5457, 18018796572774414, 16781326, 18014467245740046, 12696, 12696, 25392, 18014398543044636, [3, 19]⟩,
⟨5189, 18018796572774414, 18018796572774414, 18018796572774414, 14832, 14832, 29664, 36037593145548828, []⟩,
⟨5189, 18018796572774414, 18018796555997198, 18018796555997198, 15896, 15896, 31792, 36037593111994396, [14, 14]⟩,
⟨5189, 18018796572774414, 18018796572770318, 18018796572774414, 2048, 2048, 4096, 36037593145544732, [12]⟩,
⟨5441, 302231455189530333679632, 302231454908055356968976, 302231454908055356968976, 984, 984, 1968, 604462909816110713937952, [18, 18]⟩,
⟨5441, 302231455189530333679632, 302231455189530333675536, 302231454908055356968976, 28840, 28840, 57680, 604462910097585690644512, [18, 12]⟩,
⟨5205, 302231455189530333679632, 302231455185133344133136, 302231455185132287168528, 29824, 29824, 59648, 604462910370264557559840, [14, 2]⟩,
⟨5457, 302231455189530333679632, 302231455185132287168528, 302231455185201006645264, 2960, 2960, 5920, 604462910370264574337056, [3]⟩,
⟨5189, 302231455189530333679632, 302231455189530316902416, 302231455189530333679632, 1976, 1976, 3952, 604462910379060650582048, [14]⟩,
⟨5189, 302231455189530333679632, 302231455189530333675536, 302231455189530333675536, 984, 984, 1968, 604462910379060667351072, [12, 12]⟩,
⟨5441, 1153207377646850064, 1153207377646850064, 1153207377646850064, 992, 992, 1984, 2306414755293700128, []⟩,
⟨5205, 1153207377646850064, 1153202980657303568, 1153202979600338960, 992, 992, 1984, 2306405959183900704, [14, 2]⟩,
⟨5445, 1153207377646850064, 1153207377630072848, 1153207377646850064, 31792, 31792, 63584, 2306414755276922912, [14]⟩,
⟨5201, 1153207377646850064, 1153202979600338960, 1153202979600338960, 15896, 15896, 63584, 2306405959200677920, [9, 9]⟩,
⟨5441, 285873040003086, 285873040003086, 285873040003086, 22000, 22000, 44000, 571746080006172, []⟩,
⟨5441, 285873040003086, 285873039998990, 4398063292430, 7832, 7832, 15664, 290271103291420, [18, 12]⟩,
⟨5205, 285873040003086, 281476050456590, 281474993491982, 29824, 29824, 59648, 562949970206748, [14, 2]⟩,
⟨5445, 285873040003086, 285873023225870, 285873040003086, 2960, 2960, 5920, 571746063228956, [14]⟩,
⟨5201, 285873040003086, 281474993491982, 281474993491982, 1480, 1480, 5920, 562949986983964, [9, 9]⟩,
⟨5441, 302231454908055356968974, 302231454908055356968974, 302231454908055356968974, 16880, 16880, 33760, 604462909816110713937948, []⟩,
⟨5205, 302231454908055356968974, 302231454903658367422478, 302231454903657310457870, 16880, 16880, 33760, 604462909807314604138524, [14, 2]⟩,
⟨5457, 302231454908055356968974, 302231454903657310457870, 302231454903726029934606, 15904, 15904, 31808, 604462909807314620915740, [3]⟩,
⟨5189, 302231454908055356968974, 302231454908055356968974, 302231454908055356968974, 15904, 15904, 31808, 604462909816110713937948, []⟩,
⟨5441, 1152925902670139406, 1152925902670139404, 1152925902670139408, 992, 992, 1984, 2305851805340278812, []⟩,
⟨5205, 1152925902670139406, 1152921505680592910, 1152921504623628302, 992, 992, 1984, 2305843009230479388, [14, 2]⟩,
⟨5445, 1152925902670139406, 1152925902670139406, 1152925902670139406, 31792, 31792, 63584, 2305851805340278812, []⟩,
⟨5201, 1152925902670139406, 1152921504623628302, 1152921504623628302, 15896, 15896, 63584, 2305843009247256604, [9, 9]⟩,
⟨5441, 4398063292428, 4398063288330, 4398063292430, 26896, 26896, 53792, 8796126580760, [12]⟩,
⟨5205, 4398063292428, 16781324, 16781324, 13448, 13448, 53792, 33562648, [9, 9]⟩,
⟨5457, 4398063292428, 16777226, 16781326, 2944, 2944, 11776, 33558552, [12, 9, 9]⟩,
⟨5189, 4398063292428, 4398063288332, 4398063292428, 5888, 5888, 11776, 8796126580760, [12]⟩,
⟨5457, 147573956987739701262, 147573952589693190158, 147573952658412666894, 992, 992, 1984, 295147905179386380316, [3]⟩,
⟨5189, 147573956987739701262, 147573956987739701262, 1152925902670135310, 992, 992, 1984, 147573961385802989596, [5]⟩,
⟨5445, 147573956987739701262, 1152925902670135310, 1152925902670135310, 31792, 31792, 63584, 8796126576668, [5, 5]⟩,
⟨5201, 147573956987739701262, 147573952589693190158, 147573952589693190158, 15896, 15896, 63584, 295147905179386380316, [9, 9]⟩,
⟨5457, 302231472922453866446862, 302231472918055819935758, 302231472918055819935758, 496, 496, 1984, 604462945836111639871516, [9, 9]⟩,
⟨5189, 302231472922453866446862, 302231472922453849669646, 302231472922453866446862, 992, 992, 1984, 604462945844907716116508, [14]⟩,
⟨5445, 302231472922453866446862, 302231472922453849669646, 18018796572770318, 31792, 31792, 63584, 302231490941250422439964, [14, 23]⟩,
⟨5201, 302231472922453866446862, 302231472918055819935758, 302231472918055819935758, 15896, 15896, 63584, 604462945836111639871516, [9, 9]⟩,
⟨5441, 1170940301179617294, 1170940301179617294, 1170940301179617294, 992, 992, 1984, 2341880602359234588, []⟩,
⟨5205, 1170940301179617294, 1170935903133106188, 1170935904206848016, 992, 992, 1984, 2341871806266212380, [2]⟩,
⟨5457, 1170940301179617294, 1170935903133106190, 1170935971852582926, 31792, 31792, 63584, 2341871806266212380, [3]⟩,
⟨5189, 1170940301179617294, 1170940301162840078, 1170940301179617294, 31792, 31792, 63584, 2341880602342457372, [14]⟩,
⟨5457, 18018796572770316, 16777228, 18014398526259212, 14384, 14384, 57536, 18014398543036440, [9, 9, 19]⟩,
⟨5189, 18018796572770316, 4398046511114, 18018796572770318, 28768, 28768, 57536, 18023194619281432, [14, 19]⟩,
⟨5445, 18018796572770316, 18018796572770314, 18018796572770318, 4016, 4016, 8032, 36037593145540632, []⟩,
⟨5201, 18018796572770316, 18014398526259212, 18014398526259212, 2008, 2008, 8032, 36028797052518424, [9, 9]⟩,
⟨5457, 302231455189530333675534, 302231455185132287164430, 302231455185132287164430, 27736, 27736, 110944, 604462910370264574328860, [9, 9]⟩,
⟨5189, 302231455189530333675534, 302231455189530316898318, 302231455189530333675534, 38152, 38152, 76304, 604462910379060650573852, [14]⟩,
⟨5189, 302231455189530333675534, 302231455189530316898318, 302231455189530316898318, 17320, 17320, 34640, 604462910379060633796636, [14, 14]⟩,
⟨5445, 302231455189530333675534, 302231454908055356964878, 302231455189530333675534, 10080, 10080, 20160, 604462910097585690640412, [18]⟩,
⟨5201, 302231455189530333675534, 302231455185132287164430, 302231455185132287164430, 5040, 5040, 20160, 604462910370264574328860, [9, 9]⟩,
⟨5441, 1153207377646845966, 1152925902670135310, 1153207377646845966, 31792, 31792, 63584, 2306133280316981276, [18]⟩,
⟨5205, 1153207377646845966, 1153202979600334862, 1152921505697366030, 31792, 31792, 63584, 2306124484223959068, [18, 2]⟩,
⟨5457, 1153207377646845966, 1153202979600334862, 1153203048319811598, 33760, 33760, 67520, 2306405959200669724, [3]⟩,
⟨5189, 1153207377646845966, 1153207377630068748, 1153207377646845968, 4008, 4008, 8016, 2306414755276914716, [14]⟩,
⟨5189, 1153207377646845966, 1153207377630068750, 1153207377646845966, 29752, 29752, 59504, 2306414755276914716, [14]⟩,
⟨5441, 285873039998988, 4398063288332, 285873039998988, 9920, 9920, 19840, 290271103287320, [18]⟩,
⟨5205, 285873039998988, 16777226, 281476067229710, 9920, 9920, 19840, 281475010265112, [18, 2]⟩,
⟨5445, 285873039998988, 4398046511114, 285873039998990, 55632, 55632, 111264, 290271086510104, [14, 18]⟩,
⟨5201, 285873039998988, 281474993487884, 281474993487884, 27816, 27816, 111264, 562949986975768, [9, 9]⟩,
⟨5441, 302231454908055356964876, 302231454908055356964874, 302231454908055356964878, 31792, 31792, 63584, 604462909816110713929752, []⟩,
⟨5205, 302231454908055356964876, 302231454903657310453772, 302231454903658384195596, 31792, 31792, 63584, 604462909807314620907544, [2]⟩,
⟨5445, 302231454908055356964876, 302231454908055356964876, 302231454908055356964876, 992, 992, 1984, 604462909816110713929752, []⟩,
⟨5201, 302231454908055356964876, 302231454903657310453772, 302231454903657310453772, 496, 496, 1984, 604462909807314620907544, [9, 9]⟩,
⟨5457, 1152925902670135308, 1152921504623624202, 1152921573343100942, 15408, 15408, 30816, 2305843009247248408, [3]⟩,
⟨5457, 1152925902670135308, 16777228, 1152921504623624204, 5256, 5256, 21024, 1152921504640401432, [9, 9, 20]⟩,
⟨5189, 1152925902670135308, 4398063288332, 1152925902670135308, 25920, 25920, 51840, 1152930300733423640, [20]⟩,
⟨5445, 1152925902670135308, 1152925902670135306, 1152925902670135310, 6864, 6864, 13728, 2305851805340270616, []⟩,
⟨5201, 1152925902670135308, 1152921504623624204, 1152921504623624204, 3432, 3432, 13728, 2305843009247248408, [9, 9]⟩,
⟨5441, 4398063288330, 4398063288328, 4398063288332, 30256, 30256, 60512, 8796126576660, []⟩,
⟨5205, 4398063288330, 16777226, 1090519050, 30256, 30256, 60512, 33554452, [2]⟩,
⟨5457, 4398063288330, 16777224, 16777228, 1224, 1224, 4896, 33554452, [9, 9]⟩,
⟨5457, 4398063288330, 16777226, 16777226, 40, 40, 160, 33554452, [9, 9]⟩,
⟨5189, 4398063288330, 4398046511114, 4398063288330, 2528, 2528, 5056, 8796109799444, [14]⟩,
⟨4372, 73787257770888921103, 73787257770888921103, 73787257770888921103, 1968, 1968, 3936, 147574515541777842206, []⟩,
⟨5205, 73787257770888921103, 281476050456590, 147574234065726865424, 1968, 1968, 3936, 147574515541777317918, [1]⟩,
⟨5270, 73787257770888921103, 281476050714638, 1153202980657561616, 30816, 30816, 61632, 562952101429278, [5]⟩,
⟨4437, 73787257770888921103, 73787257770888658959, 73787257770888658959, 15408, 15408, 61632, 147574515541777317918, [8, 8]⟩,
⟨5266, 73787257769831956495, 281474993750030, 1153202979600597008, 31136, 31136, 62272, 562949987500062, [5]⟩,
⟨4433, 73787257769831956495, 73787257769831694351, 73786976294854987791, 6112, 6112, 12224, 147574234064686678046, [18, 1]⟩,
⟨5206, 73787257769831956495, 281474993750030, 1153202979600597008, 27072, 27072, 54144, 562949987500062, [5]⟩,
⟨5396, 73787257769815179277, 281474976972812, 1153202979583819790, 30816, 30816, 61632, 562949953945626, [5]⟩,
⟨5397, 73787257769815179277, 1153202979583557644, 281474976710734, 1968, 1968, 3936, 562949953421338, [0, 5]⟩,
⟨4693, 73787257769815179277, 73787257769814917133, 73787257769814917133, 15408, 15408, 61632, 147574515539629834266, [8, 8]⟩,
⟨4692, 73787257769815179277, 73786976294838468621, 73786976294838468621, 1968, 1968, 3936, 147573952589676937242, [18, 18]⟩,
⟨5396, 73787262167861690383, 281474976972814, 1153202980657561616, 14432, 14432, 28864, 562949953945630, [2, 5]⟩,
⟨4709, 73787262167861690383, 73787262167861428239, 73786980692884721679, 14432, 14432, 28864, 147574242860746145822, [18, 1]⟩,
⟨4372, 73787262167861690383, 73787257769815179279, 73787257769815179279, 9176, 9176, 36704, 147574515539630358558, [9, 9]⟩,
⟨5189, 73787262167861690383, 285873023221838, 147574238462699634704, 18352, 18352, 36704, 147574524335722856478, [0]⟩,
⟨5401, 19342813114115541788786702, 281474993487886, 281474993487886, 4220, 4220, 16880, 562949986975772, [10, 10]⟩,
⟨1109, 19342813114115541788786702, 19342813114115541788786702, 19342813114115541788786702, 24336, 24336, 48672, 38685626228231083577573404, []⟩,
⟨1105, 19342813114115541788786702, 19342813114115541788786702, 19342813114115541788786702, 8448, 8448, 16896, 38685626228231083577573404, []⟩,
⟨5457, 302231455185132287164430, 302231455185132287164430, 302231455185132287164430, 11520, 11520, 23040, 604462910370264574328860, []⟩,
⟨5269, 302231455185132287164430, 302231455185132287164430, 302231455185132287164430, 11520, 11520, 23040, 604462910370264574328860, []⟩,
⟨5205, 302231455185132287164430, 302231455185132287164430, 302231455185132287164430, 21264, 21264, 42528, 604462910370264574328860, []⟩,
⟨5401, 302231455185132287164430, 302231455185132287164430, 302231455185132287164430, 21264, 21264, 42528, 604462910370264574328860, []⟩,
⟨5457, 1153202979600334862, 1153202979600334862, 1153202979600334862, 17904, 17904, 35808, 2306405959200669724, []⟩,
⟨5269, 1153202979600334862, 1153202979600334862, 1153202979600334862, 17904, 17904, 35808, 2306405959200669724, []⟩,
⟨5205, 1153202979600334862, 1153202979600334862, 1153202979600334862, 14880, 14880, 29760, 2306405959200669724, []⟩,
⟨5401, 1153202979600334862, 1153202979600334862, 1153202979600334862, 14880, 14880, 29760, 2306405959200669724, []⟩,
⟨5205, 281474993487884, 281474993487884, 281474993487884, 32768, 32768, 65536, 562949986975768, []⟩,
⟨5401, 281474993487884, 281474993487884, 281474993487884, 32768, 32768, 65536, 562949986975768, []⟩,
⟨4373, 19342886901091836626993167, 73787257769831694351, 73787257769831694351, 984, 984, 3936, 147574515539663388702, [10, 10]⟩,
⟨2453, 19342886901091836626993167, 19342886901091836626993167, 19342886901091836626993167, 31792, 31792, 63584, 38685773802183673253986334, []⟩,
⟨2197, 19342886901091836626993167, 19342886901091836626993167, 19342886901091836626993167, 31792, 31792, 63584, 38685773802183673253986334, []⟩,
⟨5457, 19342886901091836626993165, 281474993487884, 1153202979600334862, 15896, 15896, 63584, 562949986975770, [5, 10, 10]⟩,
⟨5269, 19342886901091836626993165, 302231455185132270387212, 1153202979600334862, 992, 992, 1984, 562949970198554, [14, 5, 7]⟩,
⟨2385, 19342886901091836626993165, 19342886900810361650282509, 19342886900810361650282509, 992, 992, 1984, 38685773801620723300565018, [18, 18]⟩,
⟨5417, 73787262167878205453, 285873039998988, 1153207377646845966, 16880, 16880, 33760, 571746079997978, [5]⟩,
⟨4693, 73787262167878205453, 73786976294854983693, 73787257769831694349, 8440, 8440, 33760, 147574234064686678042, [18, 9, 9]⟩,
⟨5201, 73787262167878205453, 281474993487884, 1153202979600334862, 7952, 7952, 31808, 562949986975770, [9, 9, 5]⟩,
⟨4389, 73787262167878205453, 73787262167861428237, 73787262167861428237, 15904, 15904, 31808, 147574524335722856474, [14, 14]⟩,
⟨4697, 73787257769831956495, 73787257769831694351, 73787257769831694351, 3728, 3728, 14912, 147574515539663388702, [8, 8]⟩,
⟨5269, 73787257769831956493, 281474993487884, 1153202979600334862, 7952, 7952, 31808, 562949986975770, [8, 8, 5]⟩,
⟨4697, 73787257769831956493, 73786976294854983693, 73786976294854983693, 8440, 8440, 33760, 147573952589709967386, [18, 18, 8, 8]⟩,
⟨5460, 19342813114119939835559950, 302231454903658367680526, 281474993750030, 7456, 7456, 14912, 281474994012188, [14, 18, 2, 7]⟩,
⟨5253, 19342813114119939835559950, 285873039998990, 285873023221838, 8688, 8688, 34752, 571746063220764, [14, 0, 10, 10]⟩,
⟨1362, 19342813114119939835559950, 19342813113834066812338188, 19342813114115610508525584, 8688, 8688, 17376, 38685626227949608601387036, [18, 3]⟩,
⟨1362, 19342813114119939835559950, 19342813113834066812338188, 19342813113834135531814928, 8688, 8688, 17376, 38685626227668133624676380, [18, 18, 3]⟩,
⟨1173, 19342813114119939835559950, 19342813114115541788786702, 19342813114115541788786702, 1988, 1988, 15904, 38685626228231083577573404, [8, 8, 9, 9]⟩,
⟨5442, 19342813114119939835559950, 4398063550476, 302231455189530333937680, 7952, 7952, 15904, 290271103811612, [18, 7]⟩,
⟨1153, 19342813114119939835559950, 19342813114119939835297806, 19342813114119939835297806, 3728, 3728, 14912, 38685626228239879670595612, [8, 8]⟩,
⟨5253, 302231455189530333937680, 302231455189530333675536, 302231455189530316898384, 1968, 1968, 3936, 604462910379060650573856, [14, 0]⟩,
⟨5253, 1153207377647108112, 1153207377646845968, 1153207377630068816, 8688, 8688, 17376, 2306414755276914720, [14, 0]⟩,
⟨5254, 1153207377647108112, 1153207377630330896, 1153207377630330896, 15904, 15904, 31808, 2306414755260661792, [14, 14]⟩,
⟨5269, 1153207377647108112, 1153202980674076688, 1153202979600334928, 9184, 9184, 18368, 2306405959200669728, [0, 2]⟩,
⟨5270, 1153207377647108112, 1153202979600597008, 1153202979600597008, 15404, 15404, 61616, 2306405959201194016, [9, 9]⟩,
⟨5270, 1153207377647108112, 1153202980657561616, 1153202979600597008, 984, 984, 1968, 2306405959184416800, [14, 2]⟩,
⟨5254, 285873040261134, 285873023483918, 285873023483918, 15904, 15904, 31808, 571746046967836, [14, 14]⟩,
⟨5269, 285873040261134, 281476067229710, 281474993487950, 9184, 9184, 18368, 562949986975772, [0, 2]⟩,
⟨5270, 285873040261134, 281474993750030, 281474993750030, 15896, 15896, 63584, 562949987500060, [9, 9]⟩,
⟨5253, 302231455189530333937678, 285873023221772, 302231455189530333675536, 14336, 14336, 57344, 302231455475403356897308, [14, 8, 8, 23]⟩,
⟨5266, 302231455189530333937678, 302231455185132287426574, 302231455185132287426574, 2048, 2048, 8192, 604462910370264574853148, [9, 9]⟩,
⟨5202, 285873040261132, 17039372, 17039372, 496, 496, 1984, 34078744, [18, 18, 9, 9]⟩,
⟨1365, 19342886901096234673766415, 19342813114115541788786702, 19342813131848466378522704, 3936, 3936, 7872, 38685626227949608584085534, [14, 18, 0, 2, 4]⟩,
⟨1365, 19342886901096234673766415, 19342813132129940281491470, 19342813114115542845751376, 63576, 63576, 127152, 38685626228231083544018974, [14, 14, 0, 2, 4]⟩,
⟨5190, 19342886901096234673766415, 1152925902653620238, 302231455189530317160464, 31792, 31792, 63584, 290271070257182, [14, 14, 18, 5, 7]⟩,
⟨5270, 19342886901096234673766415, 1153202979583819790, 302231455185132287426576, 15896, 15896, 63584, 562949970722846, [14, 9, 9, 5, 7]⟩,
⟨4648, 19342886901096234673766415, 73787262167878467599, 73787262167878467599, 33752, 33752, 135008, 147574524335756935198, [10, 10]⟩,
⟨2369, 19342886901096234673766415, 19342886900814759696793615, 19342886900814759696793615, 15896, 15896, 63584, 38685773801629519393587230, [18, 18, 8, 8]⟩,
⟨2449, 19342886901096234673766415, 19342886901091836626993167, 19342886901091836626993167, 7948, 7948, 63584, 38685773802183673253986334, [8, 8, 9, 9]⟩,
⟨1365, 19342886901096234673766413, 19342813132129940298268684, 19342813114115542862528526, 15896, 15896, 63584, 38685626228231083577573402, [8, 8, 2, 4]⟩,
⟨5396, 19342886901096234673766413, 1153202979583819788, 281474993750030, 248, 248, 1984, 562949970722842, [14, 9, 9, 5, 10, 10]⟩,
⟨4648, 19342886901096234673766413, 73787262167878467597, 73787262167878467597, 15896, 15896, 63584, 147574524335756935194, [10, 10]⟩,
⟨2113, 19342886901096234673766413, 19342886900814759696793613, 19342886900814759696793613, 496, 496, 1984, 38685773801629519393587226, [18, 18, 8, 8]⟩,
⟨2453, 19342886901096234673766417, 19342886901091837700734993, 19342886901091836626993233, 31824, 31824, 63648, 38685773802183673253986338, [0, 2]⟩,
⟨2177, 19342886901096234673766417, 19342886901096234673504273, 19342886901096234673504273, 11652, 11652, 46608, 38685773802192469347008546, [8, 8]⟩,
⟨2454, 19342886901096234673766417, 19342886901091837684219921, 19342886901091836627255313, 17376, 17376, 34752, 38685773802183673237733410, [14, 2]⟩,
⟨2194, 19342886901096234673766417, 19342886901091836627255313, 19342886901091836627255313, 15924, 15924, 63696, 38685773802183673254510626, [9, 9]⟩,
⟨2470, 19342886901096234673766417, 19342886901096234656989201, 19342886901096234656989201, 15912, 15912, 31824, 38685773802192469313978402, [14, 14]⟩,
⟨2405, 19342886901096234673766417, 19342886901096234673504273, 19342886901096234673504273, 15912, 15912, 63648, 38685773802192469347008546, [8, 8]⟩,
⟨2409, 19342886901096234673766417, 19342886901096234673504273, 19342886901096234673504273, 15912, 15912, 63648, 38685773802192469347008546, [8, 8]⟩,
⟨2182, 19342886901096234673766417, 19342886901096234656989201, 19342886901096234656989201, 15912, 15912, 31824, 38685773802192469313978402, [14, 14]⟩,
⟨2369, 19342886901096234673766417, 19342886901096234673504273, 19342886901096234673504273, 15900, 15900, 63600, 38685773802192469347008546, [8, 8]⟩,
⟨2438, 19342886901096234673766417, 19342886901096234656989201, 19342886901096234656989201, 15912, 15912, 31824, 38685773802192469313978402, [14, 14]⟩,
⟨2389, 19342886901096234673766417, 19342886901091837700734993, 19342886901091836626993233, 31800, 31800, 63600, 38685773802183673253986338, [0, 2]⟩,
⟨2198, 19342886901096234673766417, 19342886901091837684219921, 19342886901091836627255313, 31800, 31800, 63600, 38685773802183673237733410, [14, 2]⟩,
⟨2370, 19342886901096234673766417, 19342886900814759697055761, 19342886900814759697055761, 15912, 15912, 31824, 38685773801629519394111522, [18, 18]⟩,
⟨2408, 19342886901096234673766417, 19342886900814759697055761, 19342886900814759697055761, 15912, 15912, 31824, 38685773801629519394111522, [18, 18]⟩,
⟨2433, 19342886901096234673766417, 19342886901096234673504273, 19342886901096234673504273, 15912, 15912, 63648, 38685773802192469347008546, [8, 8]⟩,
⟨2437, 19342886901096234673766417, 19342886901096234673504273, 19342886901096234673504273, 15912, 15912, 63648, 38685773802192469347008546, [8, 8]⟩,
⟨2469, 19342886901096234673766417, 19342886901096234673504273, 19342886901096234673504273, 15912, 15912, 63648, 38685773802192469347008546, [8, 8]⟩,
⟨2197, 19342886901096234673766417, 19342886901091837700734993, 19342886901091836626993233, 4440, 4440, 8880, 38685773802183673253986338, [0, 2]⟩,
⟨1349, 19342813114119939835559952, 19342813114119939835297808, 19342813114119939818520656, 56640, 56640, 113280, 38685626228239879653818400, [14, 0]⟩,
⟨1349, 19342813114119939835559952, 19342813114119939835297808, 19342813113838464858591248, 6984, 6984, 13968, 38685626227958404693884960, [18, 1]⟩,
⟨1346, 19342813114119939835559952, 19342813113838464858849296, 19342813114119939835559952, 31824, 31824, 63648, 38685626227958404694409248, [18]⟩,
⟨1365, 19342813114119939835559952, 19342813114115610508263440, 19342813114115541788786768, 39024, 39024, 78048, 38685626228231083577573408, [0, 3]⟩,
⟨1365, 19342813114119939835559952, 19342813114115542862528528, 19342813114115541788790800, 10488, 10488, 20976, 38685626228231083577573408, [1, 2]⟩,
⟨1381, 19342813114119939835559952, 19342813114119939835297808, 19342813113838464858591248, 16064, 16064, 32128, 38685626227958404693884960, [18, 1]⟩,
⟨1381, 19342813114119939835559952, 19342813114119939835297808, 19342813114119939835297808, 7868, 7868, 31472, 38685626228239879670595616, [8, 8]⟩,
⟨1381, 19342813114119939835559952, 19342813114119939835297808, 19342813114119939818524688, 31824, 31824, 63648, 38685626228239879653818400, [14, 1]⟩,
⟨1170, 19342813114119939835559952, 19342813114115541789048848, 19342813114115541789048848, 11640, 11640, 46560, 38685626228231083578097696, [9, 9]⟩,
⟨1153, 19342813114119939835559952, 19342813114119939835297808, 19342813114119939835297808, 15900, 15900, 63600, 38685626228239879670595616, [8, 8]⟩,
⟨1366, 19342813114119939835559952, 19342813114115541789048848, 19342813114115610508525584, 31800, 31800, 63600, 38685626228231083578097696, [3]⟩,
⟨1384, 19342813114119939835559952, 19342813113838464858849296, 19342813114119939835559952, 31800, 31800, 63600, 38685626227958404694409248, [18]⟩,
⟨1364, 19342813114119939835559952, 19342813114115541789048848, 19342813114115610508525584, 8688, 8688, 17376, 38685626228231083578097696, [3]⟩,
⟨1364, 19342813114119939835559952, 19342813114115541789048848, 19342813113834135531814928, 23136, 23136, 46272, 38685626227949608601387040, [18, 3]⟩,
⟨1174, 19342813114119939835559952, 19342813114115542846013456, 19342813114115541789048848, 17376, 17376, 34752, 38685626228231083561320480, [14, 2]⟩,
⟨1385, 19342813114119939835559952, 19342813114119939835297808, 19342813113838464858591248, 7872, 7872, 15744, 38685626227958404693884960, [18, 1]⟩,
⟨1385, 19342813114119939835559952, 19342813114119939835297808, 19342813114119939835297808, 11976, 11976, 47904, 38685626228239879670595616, [8, 8]⟩,
⟨1345, 19342813114119939835559952, 19342813114119939835297808, 19342813114119939835297808, 15912, 15912, 63648, 38685626228239879670595616, [8, 8]⟩,
⟨1109, 19342813114119939835559952, 19342813114115542862528528, 19342813114115541788790800, 4608, 4608, 9216, 38685626228231083577573408, [1, 2]⟩,
⟨1109, 19342813114119939835559952, 19342813114115542862528528, 19342813114115541788786768, 984, 984, 1968, 38685626228231083577573408, [0, 2]⟩,
⟨1300, 19342813114119939835559952, 19342813114115541789048848, 19342813114115541789048848, 3696, 3696, 14784, 38685626228231083578097696, [9, 9]⟩,
⟨1093, 19342813114119939835559952, 19342813114119939835297808, 19342813114119939818520656, 15912, 15912, 31824, 38685626228239879653818400, [14, 0]⟩,
⟨1108, 19342813114119939835559952, 19342813114115541789048848, 19342813114115541789048848, 10908, 10908, 43632, 38685626228231083578097696, [9, 9]⟩,
⟨1430, 19342813114119939835559952, 19342813114115542846013456, 19342813114115541789048848, 31800, 31800, 63600, 38685626228231083561320480, [14, 2]⟩,
⟨1285, 19342813114119939835559952, 19342813114119939835297808, 19342813114119939835297808, 3528, 3528, 14112, 38685626228239879670595616, [8, 8]⟩,
⟨1409, 19342813114119939835559952, 19342813114119939835297808, 19342813114119939835297808, 8700, 8700, 34800, 38685626228239879670595616, [8, 8]⟩,
⟨1301, 19342813114119939835559952, 19342813114115542862528528, 19342813114115541788786768, 31800, 31800, 63600, 38685626228231083577573408, [0, 2]⟩,
⟨1106, 19342813114119939835559952, 19342813114115541789048848, 19342813114115541789048848, 15900, 15900, 63600, 38685626228231083578097696, [9, 9]⟩,
⟨1429, 19342813114119939835559952, 19342813114115542862528528, 19342813114115541788786768, 31800, 31800, 63600, 38685626228231083577573408, [0, 2]⟩,
⟨1284, 19342813114119939835559952, 19342813114119939818782736, 19342813114119939818782736, 15912, 15912, 31824, 38685626228239879637565472, [14, 14]⟩,
⟨1093, 19342813114119939835301904, 19342813114119939835301904, 19342813114119939835301904, 15912, 15912, 31824, 38685626228239879670603808, []⟩,
⟨1093, 19342813114119939835301904, 19342813114119939835297808, 19342813114119939835297808, 4752, 4752, 9504, 38685626228239879670595616, [12, 12]⟩,
⟨1345, 19342813114119939835301904, 19342813113838464858591248, 19342813114119939835301904, 7872, 7872, 15744, 38685626227958404693893152, [18]⟩,
⟨1381, 19342813114119939835301904, 19342813113838464858591248, 19342813114119939835301904, 15744, 15744, 31488, 38685626227958404693893152, [18]⟩,
⟨1385, 19342813114119939835301904, 19342813113838464858591248, 19342813114119939835301904, 9528, 9528, 19056, 38685626227958404693893152, [18]⟩,
⟨1365, 19342813114119939835301904, 19342813114115541788790800, 19342813114115610508267536, 21312, 21312, 42624, 38685626228231083577581600, [3]⟩,
⟨1105, 19342813114119939835301904, 19342813114115541788790800, 19342813114115541788790800, 15900, 15900, 63600, 38685626228231083577581600, [9, 9]⟩,
⟨1109, 19342813114119939835301904, 19342813114115542862528528, 19342813114115541788790800, 26232, 26232, 52464, 38685626228231083577577504, [12, 2]⟩,
⟨1317, 19342813114119939835301904, 19342813114119939835297808, 19342813114119939835297808, 7224, 7224, 14448, 38685626228239879670595616, [12, 12]⟩,
⟨1157, 19342813114119939835301904, 19342813114119939835297808, 19342813114119939835297808, 7224, 7224, 14448, 38685626228239879670595616, [12, 12]⟩,
⟨1365, 19342813131852863368073232, 19342813131848465321562128, 19342813131848466395303952, 25104, 25104, 50208, 38685626263696930643124256, [2]⟩,
⟨1381, 19342813131852863368073232, 19342813131852863351296016, 19342813131852863368073232, 14424, 14424, 28848, 38685626263705726719369248, [14]⟩,
⟨1105, 19342813131852863368073232, 19342813131848465321562128, 19342813131848465321562128, 12552, 12552, 50208, 38685626263696930643124256, [9, 9]⟩,
⟨1349, 19342813131852863368073232, 19342813131852863351296016, 19342813113838464858591248, 24840, 24840, 49680, 38685626245691328209887264, [14, 19]⟩,
⟨1349, 19342813131852863368073232, 19342813131852863368069136, 19342813131852863368069136, 9936, 9936, 19872, 38685626263705726736138272, [12, 12]⟩,
⟨1093, 19342813131852863368073232, 19342813131852863368073232, 19342813131852863368073232, 14936, 14936, 29872, 38685626263705726736146464, []⟩,
⟨1093, 19342813131852863368073232, 19342813131852863351296016, 19342813131852863351296016, 7216, 7216, 14432, 38685626263705726702592032, [14, 14]⟩,
⟨1093, 19342813131852863368073232, 19342813131852863368069136, 19342813131852863368073232, 1944, 1944, 3888, 38685626263705726736142368, [12]⟩,
⟨1345, 19342813131852863368073232, 19342813113838464858591248, 19342813131852863368073232, 9672, 9672, 19344, 38685626245691328226664480, [19]⟩,
⟨1385, 19342813131852863368073232, 19342813113838464858591248, 19342813131852863368073232, 14424, 14424, 28848, 38685626245691328226664480, [19]⟩,
⟨1349, 19342813132134338344779792, 19342813132134338328002576, 19342813131852863368069136, 1776, 1776, 3552, 38685626263987201696071712, [14, 18]⟩,
⟨1093, 19342813132134338344779792, 19342813132134338328002576, 19342813132134338328002576, 14696, 14696, 29392, 38685626264268676656005152, [14, 14]⟩,
⟨1093, 19342813132134338344779792, 19342813114119939835297808, 19342813132134338344779792, 2704, 2704, 5408, 38685626246254278180077600, [19]⟩,
⟨1345, 19342813132134338344779792, 19342813132134338344779792, 19342813132134338344779792, 15912, 15912, 31824, 38685626264268676689559584, []⟩,
⟨1381, 19342813132134338344779792, 19342813131852863368069136, 19342813132134338344779792, 1200, 1200, 2400, 38685626263987201712848928, [18]⟩,
⟨1385, 19342813132134338344779792, 19342813132134338344779792, 19342813132134338344779792, 15912, 15912, 31824, 38685626264268676689559584, []⟩,
⟨1365, 19342813132134338344779792, 19342813132129940298268688, 19342813114115610508263440, 31824, 31824, 63648, 38685626246245482087055392, [3, 19]⟩,
⟨1105, 19342813132134338344779792, 19342813132129940298268688, 19342813132129940298268688, 744, 744, 2976, 38685626264259880596537376, [9, 9]⟩,
⟨1109, 19342813132134338344779792, 19342813132129941355233296, 19342813132129940298268688, 30336, 30336, 60672, 38685626264259880579760160, [14, 2]⟩,
⟨1317, 19342813132134338344779792, 19342813114119939835297808, 19342813114119939835297808, 8688, 8688, 17376, 38685626228239879670595616, [19, 19]⟩,
⟨1321, 19342813132134338344779792, 19342813114119939835297808, 19342813114119939835297808, 8688, 8688, 17376, 38685626228239879670595616, [19, 19]⟩,
⟨1413, 19342813132134338344779792, 19342813114119939835297808, 19342813114119939835297808, 7224, 7224, 14448, 38685626228239879670595616, [19, 19]⟩,
⟨1409, 19342813132134338344779792, 19342813114119939835297808, 19342813114119939835297808, 7224, 7224, 14448, 38685626228239879670595616, [19, 19]⟩,
⟨1349, 19342813131852863368331280, 19342813131852863368069136, 19342813131852863351291984, 10176, 10176, 20352, 38685626263705726719361056, [14, 0]⟩,
⟨1346, 19342813131852863368331280, 19342813131852863368331280, 19342813131852863368331280, 15912, 15912, 31824, 38685626263705726736662560, []⟩,
⟨1384, 19342813131852863368331280, 19342813131852863368331280, 19342813131852863368331280, 15912, 15912, 31824, 38685626263705726736662560, []⟩,
⟨1365, 19342813131852863368331280, 19342813131848466395299856, 19342813131848465321558096, 10176, 10176, 20352, 38685626263696930643116064, [0, 2]⟩,
⟨1106, 19342813131852863368331280, 19342813131848465321820176, 19342813131848465321820176, 8700, 8700, 34800, 38685626263696930643640352, [9, 9]⟩,
⟨1366, 19342813131852863368331280, 19342813131848534024519696, 19342813131848465321820176, 15912, 15912, 31824, 38685626263696930626863136, [14, 3]⟩,
⟨1364, 19342813131852863368331280, 19342813131848465321820176, 19342813113834135531814928, 8688, 8688, 17376, 38685626245682532134158368, [3, 19]⟩,
⟨1108, 19342813131852863368331280, 19342813131848465321820176, 19342813131848465321820176, 15912, 15912, 63648, 38685626263696930643640352, [9, 9]⟩,
⟨1348, 19342813131852863368331280, 19342813131852863351554064, 19342813131852863351554064, 7224, 7224, 14448, 38685626263705726703108128, [14, 14]⟩,
⟨1092, 19342813131852863368331280, 19342813131852863351554064, 19342813131852863351554064, 14448, 14448, 28896, 38685626263705726703108128, [14, 14]⟩,
⟨4438, 19342886900810361650544655, 73786976294855245839, 4796153459164500459535, 31824, 31824, 63648, 147573952589710491678, [6]⟩,
⟨5460, 19342886900810361650544655, 4722366482869662253070, 147573952589693452304, 19752, 19752, 39504, 147573952589710491678, [6]⟩,
⟨5460, 19342886900810361650544655, 17039374, 147573952589693452304, 31836, 31836, 127344, 147573952589710491678, [10, 10]⟩,
⟨4440, 19342886900810361650544655, 73786976294855245839, 73786976294855245839, 7956, 7956, 31824, 147573952589710491678, [10, 10]⟩,
⟨1110, 19342886900810361650544655, 19342813113834066812338190, 19342813131848465321820176, 31824, 31824, 63648, 38685626227668133624676382, [4]⟩,
⟨4436, 19342886900810361650544655, 73786976294855245839, 73786976294855245839, 4344, 4344, 17376, 147573952589710491678, [10, 10]⟩,
⟨5458, 19342886900810361650544655, 17039374, 147573952589693452304, 3900, 3900, 15600, 147573952589710491678, [10, 10]⟩,
⟨2388, 19342886900810361650544655, 19342886900810361650544655, 19342886900810361650544655, 31848, 31848, 63696, 38685773801620723301089310, []⟩,
⟨2390, 19342886900810361650544655, 19342886900810361650544655, 19342886900810361650544655, 19440, 19440, 38880, 38685773801620723301089310, []⟩,
⟨4434, 19342886900810361650544655, 73786976294855245839, 73786976294855245839, 15912, 15912, 63648, 147573952589710491678, [10, 10]⟩,
⟨1366, 19342886900810361650544655, 19342813113834066812338190, 19342813131848465321820176, 15912, 15912, 31824, 38685626227668133624676382, [4]⟩,
⟨1364, 19342886900810361650544655, 19342813113834066812338190, 19342813131848465321820176, 23112, 23112, 46224, 38685626227668133624676382, [4]⟩,
⟨2386, 19342886900810361650544655, 19342886900810361650544655, 19342886900810361650544655, 9600, 9600, 19200, 38685773801620723301089310, []⟩,
⟨5206, 19342886900810361650544655, 302231454903657310715918, 147573952589693452304, 31848, 31848, 63696, 147573952589710491678, [7]⟩,
⟨5204, 19342886900810361650544655, 302231454903657310715918, 147573952589693452304, 20352, 20352, 40704, 147573952589710491678, [7]⟩,
⟨4692, 19342886900810361650544655, 73786976294855245839, 73786976294855245839, 15900, 15900, 63600, 147573952589710491678, [10, 10]⟩,
⟨2392, 19342886900810361650544655, 19342886900810361650544655, 19342886900810361650544655, 15912, 15912, 31824, 38685773801620723301089310, []⟩,
⟨4694, 19342886900810361650544655, 73786976294855245839, 73786976294855245839, 15912, 15912, 63648, 147573952589710491678, [10, 10]⟩,
⟨5445, 19342886900814759680016397, 4722366487267691724812, 147573956987722924046, 34752, 34752, 69504, 147573961385769435162, [6]⟩,
⟨5189, 19342886900814759680016397, 302231454908055340187660, 147573956987722924046, 34752, 34752, 69504, 147573961385769435162, [7]⟩,
⟨4709, 19342886900814759680016397, 73786980692884717581, 73786980692884717581, 25320, 25320, 101280, 147573961385769435162, [10, 10]⟩,
⟨2405, 19342886900814759680016397, 19342886900814759680016397, 19342886900814759680016397, 47712, 47712, 95424, 38685773801629519360032794, []⟩,
⟨1381, 19342886900814759680016397, 19342813113838464841809932, 19342813131852863351291918, 63600, 63600, 127200, 38685626227676929683619866, [4]⟩,
⟨1093, 19342886900814759680016397, 19342813113838464841809932, 19342813131852863351291918, 63600, 63600, 127200, 38685626227676929683619866, [4]⟩,
⟨2373, 19342886900814759680020495, 19342886900814759680020495, 19342886900814759680020495, 17376, 17376, 34752, 38685773801629519360040990, []⟩,
⟨5445, 19342886900814759680020495, 302231454908055340191758, 147573956987722928144, 31800, 31800, 63600, 147573961385769443358, [7]⟩,
⟨5189, 19342886900814759680020495, 302231454908055340191758, 147573956987722928144, 31800, 31800, 63600, 147573961385769443358, [7]⟩,
⟨2405, 19342886900814759680020495, 19342886900814759680020495, 19342886900814759680020495, 31800, 31800, 63600, 38685773801629519360040990, []⟩,
⟨1381, 19342886900814759680020495, 19342813113838464841814030, 19342813131852863351296016, 17376, 17376, 34752, 38685626227676929683628062, [4]⟩,
⟨1093, 19342886900814759680020495, 19342813113838464841814030, 19342813131852863351296016, 17376, 17376, 34752, 38685626227676929683628062, [4]⟩,
⟨5445, 19342886901096234656727055, 4722366768742668435470, 147574238462699634704, 30816, 30816, 61632, 147574524335722856478, [6]⟩,
⟨5189, 19342886901096234656727055, 302231455189530316898318, 147574238462699634704, 13440, 13440, 26880, 147574524335722856478, [7]⟩,
⟨1349, 19342886901096234656727055, 19342813114119939818520590, 19342813132134338328002576, 17376, 17376, 34752, 38685626228239879637041182, [4]⟩,
⟨4709, 19342886901096234656727055, 73787262167861428239, 73787262167861428239, 8688, 8688, 34752, 147574524335722856478, [10, 10]⟩,
⟨2405, 19342886901096234656727055, 19342886901096234656727055, 19342886901096234656727055, 31824, 31824, 63648, 38685773802192469313454110, []⟩,
⟨1381, 19342886901096234656727055, 19342813114119939818520590, 19342813132134338328002576, 2472, 2472, 4944, 38685626228239879637041182, [4]⟩,
⟨2181, 19342886901096234656727055, 19342886901096234656727055, 19342886901096234656727055, 15912, 15912, 31824, 38685773802192469313454110, []⟩,
⟨1093, 19342886901096234656727055, 19342813114119939818520590, 19342813132134338328002576, 2472, 2472, 4944, 38685626228239879637041182, [4]⟩,
⟨2469, 19342886901096234656727055, 19342886901096234656727055, 19342886901096234656727055, 15912, 15912, 31824, 38685773802192469313454110, []⟩,
⟨2373, 19342886900814759680016463, 19342886900814759680016463, 19342886900814759680016463, 4416, 4416, 8832, 38685773801629519360032926, []⟩,
⟨5445, 19342886900814759680016463, 302231454908055340187726, 147573956987722924112, 18384, 18384, 36768, 147573961385769435294, [7]⟩,
⟨5189, 19342886900814759680016463, 302231454908055340187726, 147573956987722924112, 13008, 13008, 26016, 147573961385769435294, [7]⟩,
⟨1349, 19342886900814759680016463, 19342813113838464841809998, 19342813131852863351291984, 4416, 4416, 8832, 38685626227676929683619998, [4]⟩,
⟨4709, 19342886900814759680016463, 73786980692884717647, 73786980692884717647, 6504, 6504, 26016, 147573961385769435294, [10, 10]⟩,
⟨2405, 19342886900814759680016463, 19342886900814759680016463, 19342886900814759680016463, 31824, 31824, 63648, 38685773801629519360032926, []⟩,
⟨1381, 19342886900814759680016463, 19342813113838464841809998, 19342813131852863351291984, 31824, 31824, 63648, 38685626227676929683619998, [4]⟩,
⟨1093, 19342886900814759680016463, 19342813113838464841809998, 19342813131852863351291984, 30864, 30864, 61728, 38685626227676929683619998, [4]⟩,
⟨2373, 19342886900814759696793615, 19342886900814759696793615, 19342886900814759696793615, 16632, 16632, 33264, 38685773801629519393587230, []⟩,
⟨5445, 19342886900814759696793615, 4722366487267708502030, 147573956987739701264, 19344, 19344, 38688, 147573961385802989598, [6]⟩,
⟨5189, 19342886900814759696793615, 302231454908055356964878, 147573956987739701264, 18576, 18576, 37152, 147573961385802989598, [7]⟩,
⟨4709, 19342886900814759696793615, 73786980692901494799, 73786980692901494799, 384, 384, 1536, 147573961385802989598, [10, 10]⟩,
⟨2405, 19342886900814759696793615, 19342886900814759696793615, 19342886900814759696793615, 31800, 31800, 63600, 38685773801629519393587230, []⟩,
⟨1381, 19342886900814759696793615, 19342813113838464858587150, 19342813131852863368069136, 30624, 30624, 61248, 38685626227676929717174302, [4]⟩,
⟨1093, 19342886900814759696793615, 19342813113838464858587150, 19342813131852863368069136, 29856, 29856, 59712, 38685626227676929717174302, [4]⟩,
⟨2389, 19342886901091905346732049, 19342886901091905346469905, 19342886900810430369763345, 33312, 33312, 66624, 38685773801902335716229154, [18, 1]⟩,
⟨2393, 19342886901091905346732049, 19342886901091905346469905, 19342886901091905346469905, 15912, 15912, 63648, 38685773802183810692939810, [8, 8]⟩,
⟨2454, 19342886901091905346732049, 19342886901091905329954833, 19342886901091905329954833, 1480, 1480, 2960, 38685773802183810659909666, [14, 14]⟩,
⟨2454, 19342886901091905346732049, 19342886901091836627255313, 19342886901091905346732049, 14432, 14432, 28864, 38685773802183741973987362, [16]⟩,
⟨2453, 19342886901091905346732049, 19342886901091905346469905, 19342886901091905329692753, 1488, 1488, 2976, 38685773802183810676162594, [14, 0]⟩,
⟨2386, 19342886901091905346732049, 19342886900810430370021393, 19342886900810430370021393, 1488, 1488, 2976, 38685773801620860740042786, [18, 18]⟩,
⟨2392, 19342886901091905346732049, 19342886900810430370021393, 19342886900810430370021393, 15912, 15912, 31824, 38685773801620860740042786, [18, 18]⟩,
⟨2449, 19342886901091905346732049, 19342886901091905346469905, 19342886901091905346469905, 15912, 15912, 63648, 38685773802183810692939810, [8, 8]⟩,
⟨2388, 19342886901091905346732049, 19342886900810430370021393, 19342886900810430370021393, 15912, 15912, 31824, 38685773801620860740042786, [18, 18]⟩,
⟨1365, 19342813114115610508525584, 19342813114115610508263440, 19342813114115610491490320, 8712, 8712, 17424, 38685626228231220999749664, [14, 1]⟩,
⟨1305, 19342813114115610508525584, 19342813114115610508263440, 19342813114115610508263440, 15912, 15912, 63648, 38685626228231221016526880, [8, 8]⟩,
⟨1364, 19342813114115610508525584, 19342813114115610508525584, 19342813114115610508525584, 11552, 11552, 23104, 38685626228231221017051168, []⟩,
⟨1364, 19342813114115610508525584, 19342813114115610491748368, 19342813114115610508525584, 31816, 31816, 63632, 38685626228231221000273952, [14]⟩,
⟨1366, 19342813114115610508525584, 19342813113834135531814928, 19342813114115610508525584, 26160, 26160, 52320, 38685626227949746040340512, [18]⟩,
⟨1362, 19342813114115610508525584, 19342813113834135531814928, 19342813114115610508525584, 23136, 23136, 46272, 38685626227949746040340512, [18]⟩,
⟨1300, 19342813114115610508525584, 19342813114115610491748368, 19342813114115610508525584, 7376, 7376, 14752, 38685626228231221000273952, [14]⟩,
⟨1300, 19342813114115610508525584, 19342813114115610491748368, 19342813114115541789048848, 24448, 24448, 48896, 38685626228231152280797216, [14, 16]⟩,
⟨1368, 19342813114115610508525584, 19342813113834135531814928, 19342813114115610508525584, 31800, 31800, 63600, 38685626227949746040340512, [18]⟩,
⟨1369, 19342813114115610508525584, 19342813114115610508263440, 19342813114115610508263440, 15900, 15900, 63600, 38685626228231221016526880, [8, 8]⟩,
⟨1361, 19342813114115610508525584, 19342813114115610508263440, 19342813113834135531556880, 31824, 31824, 63648, 38685626227949746039816224, [18, 1]⟩,
⟨1301, 19342813114115610508525584, 19342813114115610508263440, 19342813114115610508263440, 1476, 1476, 5904, 38685626228231221016526880, [8, 8]⟩,
⟨1429, 19342813114115610508525584, 19342813114115610508263440, 19342813114115610508263504, 31800, 31800, 63600, 38685626228231221016526880, [0]⟩,
⟨1321, 19342813114119939835559952, 19342813114119939835297808, 19342813114119939835297808, 7212, 7212, 28848, 38685626228239879670595616, [8, 8]⟩,
⟨1413, 19342813114119939835559952, 19342813114119939835297808, 19342813114119939818520656, 17376, 17376, 34752, 38685626228239879653818400, [14, 0]⟩,
⟨1316, 19342813114119939835559952, 19342813114119939818782736, 19342813114119939818782736, 15912, 15912, 31824, 38685626228239879637565472, [14, 14]⟩,
⟨1446, 19342813114119939835559952, 19342813114119939818782736, 19342813114119939818782736, 15912, 15912, 31824, 38685626228239879637565472, [14, 14]⟩,
⟨1414, 19342813114119939835559952, 19342813114119939818782736, 19342813114119939818782736, 15912, 15912, 31824, 38685626228239879637565472, [14, 14]⟩,
⟨2404, 19342886900814759680278543, 19342886900814759680278543, 19342886900814759680278543, 15912, 15912, 31824, 38685773801629519360557086, []⟩,
⟨5446, 19342886900814759680278543, 302231454908055340449806, 147573956987723186192, 31824, 31824, 63648, 147573961385769959454, [7]⟩,
⟨5188, 19342886900814759680278543, 302231454908055340449806, 147573956987723186192, 31848, 31848, 63696, 147573961385769959454, [7]⟩,
⟨2372, 19342886900814759680278543, 19342886900814759680278543, 19342886900814759680278543, 15912, 15912, 31824, 38685773801629519360557086, []⟩,
⟨5444, 19342886900814759680278543, 302231454908055340449806, 147573956987723186192, 31824, 31824, 63648, 147573961385769959454, [7]⟩,
⟨1348, 19342886900814759680278543, 19342813113838464842072078, 19342813131852863351554064, 2952, 2952, 5904, 38685626227676929684144158, [4]⟩,
⟨4710, 19342886900814759680278543, 73786980692884979727, 73786980692884979727, 15924, 15924, 63696, 147573961385769959454, [10, 10]⟩,
⟨1382, 19342886900814759680278543, 19342813113838464842072078, 19342813131852863351554064, 15912, 15912, 31824, 38685626227676929684144158, [4]⟩,
⟨2374, 19342886900814759680278543, 19342886900814759680278543, 19342886900814759680278543, 1488, 1488, 2976, 38685773801629519360557086, []⟩,
⟨1380, 19342886900814759680278543, 19342813113838464842072078, 19342813131852863351554064, 2952, 2952, 5904, 38685626227676929684144158, [4]⟩,
⟨1350, 19342886900814759680278543, 19342813113838464842072078, 19342813131852863351554064, 31824, 31824, 63648, 38685626227676929684144158, [4]⟩,
⟨5190, 19342886900814759680278543, 302231454908055340449806, 147573956987723186192, 12960, 12960, 25920, 147573961385769959454, [7]⟩,
⟨2406, 19342886900814759680278543, 19342886900814759680278543, 19342886900814759680278543, 15912, 15912, 31824, 38685773801629519360557086, []⟩,
⟨4708, 19342886900814759680278543, 73786980692884979727, 73786980692884979727, 8688, 8688, 34752, 147573961385769959454, [10, 10]⟩,
⟨1094, 19342886900814759680278543, 19342813113838464842072078, 19342813131852863351554064, 31824, 31824, 63648, 38685626227676929684144158, [4]⟩,
⟨1092, 19342886900814759680278543, 19342813113838464842072078, 19342813131852863351554064, 2976, 2976, 5952, 38685626227676929684144158, [4]⟩,
⟨1108, 19342886900810361633767437, 19342813113834066795560972, 19342813131848465305042958, 31800, 31800, 63600, 38685626227668133591121946, [4]⟩,
⟨1110, 19342886900810361633767437, 19342813113834066795560972, 19342813131848465305042958, 2952, 2952, 5904, 38685626227668133591121946, [4]⟩,
⟨4438, 19342886900810361633767437, 73786976294838468621, 4796153459164483682317, 63624, 63624, 127248, 147573952589676937242, [6]⟩,
⟨2390, 19342886900810361633767437, 19342886900810361633767437, 19342886900810361633767437, 32544, 32544, 65088, 38685773801620723267534874, []⟩,
⟨4694, 19342886900810361633767437, 73786976294838468621, 73786976294838468621, 15900, 15900, 63600, 147573952589676937242, [10, 10]⟩,
⟨4692, 19342886900810361633767437, 73786976294838468621, 73786976294838468621, 6852, 6852, 27408, 147573952589676937242, [10, 10]⟩,
⟨1364, 19342886900810361633767437, 19342813113834066795560972, 19342813131848465305042958, 52872, 52872, 105744, 38685626227668133591121946, [4]⟩,
⟨2388, 19342886900810361633767437, 19342886900810361633767437, 19342886900810361633767437, 47712, 47712, 95424, 38685773801620723267534874, []⟩,
⟨5206, 19342886900810361633767437, 302231454903657293938700, 147573952589676675086, 18120, 18120, 36240, 147573952589676937242, [7]⟩,
⟨5460, 19342886900810362707509263, 4722366482870719217678, 147573952590750416912, 49184, 49184, 98368, 147573952591824420894, [6]⟩,
⟨5460, 19342886900810362707509263, 1074003982, 302231472918056877162512, 31792, 31792, 63584, 2148007966, [4, 7]⟩,
⟨4436, 19342886900810362707509263, 73786976295912210447, 4796153459165557424143, 2952, 2952, 5904, 147573952591824420894, [6]⟩,
⟨1110, 19342886900810362707509263, 19342813113834067869302798, 19342813131848466378784784, 17376, 17376, 34752, 38685626227668135738605598, [4]⟩,
⟨4438, 19342886900810362707509263, 73786976295912210447, 4796153459165557424143, 31800, 31800, 63600, 147573952591824420894, [6]⟩,
⟨5204, 19342886900810362707509263, 302231454903658367680526, 147573952590750416912, 17376, 17376, 34752, 147573952591824420894, [7]⟩,
⟨1366, 19342886900810362707509263, 19342813113834067869302798, 19342813131848466378784784, 31800, 31800, 63600, 38685626227668135738605598, [4]⟩,
⟨4694, 19342886900810362707509263, 73786976295912210447, 73786976295912210447, 15900, 15900, 63600, 147573952591824420894, [10, 10]⟩,
⟨1364, 19342886900810362707509263, 19342813113834067869302798, 19342813131848466378784784, 17376, 17376, 34752, 38685626227668135738605598, [4]⟩,
⟨2388, 19342886900810362707509263, 19342886900810362707509263, 19342886900810362707509263, 31800, 31800, 63600, 38685773801620725415018526, []⟩,
⟨5206, 19342886900810362707509263, 302231454903658367680526, 147573952590750416912, 31800, 31800, 63600, 147573952591824420894, [7]⟩,
⟨5205, 19342886901091836626993167, 302231455185132287164430, 147574234064669900816, 71456, 17864, 71456, 147574515539663388702, [7]⟩,
⟨5205, 147574238462716411920, 147574234064669900816, 147574234065743642640, 6596, 26384, 26384, 295148468129339801632, [2]⟩,
⟨4437, 19342886901091836626993167, 73787257769831694351, 4796153740639476908047, 14920, 59680, 59680, 147574515539663388702, [6]⟩,
⟨4373, 73787257769831956495, 73787257769831694351, 73787257769831694415, 36, 144, 144, 147574515539663388702, [0]⟩,
⟨5457, 281474993750030, 281474993487886, 281474993491982, 8688, 34752, 34752, 562949986975772, [1]⟩,
⟨4373, 73787262167878205455, 73787257769831694351, 73787257770905436175, 8512, 34048, 34048, 147574515539663388702, [2]⟩,
⟨5457, 19342886901091836626993167, 302231455185132287164430, 147574234064669900816, 31792, 7948, 31792, 147574515539663388702, [7]⟩,
⟨5457, 19342886901091836626993167, 281474993487886, 4869940716934315114512, 7948, 31792, 31792, 147574515539663388702, [6]⟩,
⟨5457, 147574238462716411920, 147574234064669900816, 147574234133389377552, 3076, 12304, 12304, 295148468129339801632, [3]⟩,
⟨4693, 73787257769831956495, 73787257769831694351, 73787257769831694415, 7952, 31808, 31808, 147574515539663388702, [0]⟩,
⟨5401, 19342813114115541788786702, 281474993487886, 4722366764344638701582, 7948, 31792, 31792, 562949986975772, [6]⟩,
⟨5397, 19342813114115541788786702, 281474993487886, 4722366764344638701582, 4224, 16896, 16896, 562949986975772, [6]⟩]
def SS : List Sp := [
⟨4392, 4796153745037523681297, 31792, [(4373, true), (5442, false)]⟩,
⟨5416, 4722366768742685474832, 26624, [(5397, true), (5442, false)]⟩,
⟨5416, 4722366768742685474832, 6144, [(5441, false), (5396, true)]⟩,
⟨5416, 302231455189530333937680, 992, [(5397, true), (5442, false)]⟩,
⟨5416, 1153207377647108112, 992, [(5397, true), (5442, false)]⟩,
⟨5416, 1153207377647108112, 31792, [(5417, true), (5460, true)]⟩,
⟨5416, 285873040261134, 59568, [(5417, true), (5460, true)]⟩,
⟨5416, 4723519690247292321808, 32768, [(5417, true), (5460, true)]⟩,
⟨5416, 4722366768742685474830, 4480, [(5441, false), (5396, true)]⟩,
⟨5416, 302231455189530333937678, 32768, [(5401, true), (5446, false)]⟩,
⟨5416, 1153207377647108110, 32768, [(5413, true), (5458, false)]⟩,
⟨2133, 19342886900810362724024335, 11152, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886900810362724024335, 21632, [(1365, true), (4693, false)]⟩,
⟨2133, 19342886900810362707247183, 31792, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886900810362707247183, 992, [(2389, true), (5205, true)]⟩,
⟨2133, 19342886900810361650282575, 30816, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886900810361650282575, 1968, [(1365, true), (4693, false)]⟩,
⟨2133, 19342886900810361633505357, 31792, [(1365, true), (4693, false)]⟩,
⟨2133, 19342886901091837683957775, 992, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886901091837683957775, 31792, [(1365, true), (4693, false)]⟩,
⟨2133, 19342886900810362707251215, 992, [(2389, true), (5205, true)]⟩,
⟨2133, 19342886900810362707247117, 63584, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886901091836626993167, 1488, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886901091836626993167, 31296, [(2389, true), (5205, true)]⟩,
⟨2133, 19342886900810361650286607, 6704, [(4433, false), (1105, true)]⟩,
⟨2133, 19342886900810361650286607, 13936, [(2389, true), (5205, true)]⟩,
⟨2133, 19342886900810361650282509, 10896, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886900810361650282509, 72512, [(1365, true), (4693, false)]⟩,
⟨2133, 19342886901091836610215949, 31792, [(2389, true), (5205, true)]⟩,
⟨2133, 19342886900810361633509389, 992, [(1365, true), (4693, false)]⟩,
⟨2133, 19342886900810361633505291, 39968, [(1365, true), (4693, false)]⟩,
⟨2133, 19342886901091837700734991, 5408, [(2389, true), (5205, true)]⟩,
⟨2133, 19342886900810362724028431, 30816, [(1365, true), (4693, false)]⟩,
⟨2133, 1257282926186190637606371343, 31792, [(2389, true), (5205, true)]⟩,
⟨2133, 19342886900810362707247181, 992, [(1365, true), (4693, false)]⟩,
⟨2133, 19342886900810362707247181, 31792, [(2389, true), (5205, true)]⟩,
⟨2133, 1257282926186190636549406735, 992, [(1365, true), (4693, false)]⟩,
⟨2133, 1257282926186190636549406735, 31792, [(2389, true), (5205, true)]⟩,
⟨2133, 19342886900810361650282573, 32768, [(1365, true), (4693, false)]⟩,
⟨2133, 1257282926186190636532629517, 992, [(4437, false), (1109, true)]⟩,
⟨2133, 1257282926186190636532629517, 31792, [(2389, true), (5205, true)]⟩,
⟨2133, 19342886900810362707251213, 32768, [(1365, true), (4693, false)]⟩,
⟨2133, 19342886900810362707247115, 32768, [(1365, true), (4693, false)]⟩,
⟨2133, 19342886900810361650282507, 65536, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886901091836610215947, 30816, [(1365, true), (4693, false)]⟩,
⟨2133, 19342886900810361633509387, 31792, [(4437, false), (1109, true)]⟩,
⟨1426, 19342813114115541789048846, 7136, [(5397, false), (1362, true)]⟩,
⟨1426, 19342813114115541789048846, 25648, [(1361, true), (5396, false)]⟩,
⟨1304, 19342813114115541789048846, 31792, [(1305, true), (5460, true)]⟩,
⟨4376, 73787257769831956495, 7328, [(5457, false), (4372, true)]⟩,
⟨4376, 4796153740708196646929, 992, [(4373, true), (5458, false)]⟩,
⟨4376, 73787257838551433231, 1600, [(4441, true), (5396, true)]⟩,
⟨4376, 4796153740639477170191, 31792, [(4377, true), (5460, true)]⟩,
⟨4376, 73787257769831956493, 992, [(5401, true), (4436, true)]⟩,
⟨2450, 19342886901091836627255311, 16880, [(2385, true), (5396, false)]⟩,
⟨5400, 281474993750030, 17376, [(5457, false), (5396, true)]⟩,
⟨5400, 4722366764413358440464, 28720, [(5457, false), (5396, true)]⟩,
⟨5400, 4722366764344638963726, 3504, [(5397, true), (5458, false)]⟩,
⟨5400, 302231455185201006903312, 31792, [(5457, false), (5396, true)]⟩,
⟨5400, 302231455185201006903312, 992, [(5397, true), (5458, false)]⟩,
⟨5400, 1153203048320073744, 17872, [(5397, true), (5458, false)]⟩,
⟨5400, 281543713226766, 15904, [(5457, false), (5396, true)]⟩,
⟨5400, 281543713226766, 49648, [(5397, true), (5458, false)]⟩,
⟨5400, 302231455185132287426574, 15904, [(5457, false), (5396, true)]⟩,
⟨5400, 302231455185132287426574, 4672, [(5401, true), (5460, true)]⟩,
⟨5400, 1153202979600597006, 25808, [(5457, false), (5396, true)]⟩,
⟨5400, 1153202979600597006, 39088, [(5397, true), (5458, false)]⟩,
⟨5400, 281474993750028, 98304, [(5397, true), (5458, false)]⟩,
⟨5400, 5070602400912917887530526048272, 992, [(5457, false), (5396, true)]⟩,
⟨5400, 4722366764413358440462, 32768, [(5397, true), (5458, false)]⟩,
⟨5400, 1153203048320073742, 32768, [(5457, false), (5396, true)]⟩,
⟨5400, 281543713226764, 32768, [(5401, true), (5460, true)]⟩,
⟨5400, 281474993750026, 31792, [(5397, true), (5458, false)]⟩,
⟨2117, 19342886901096234673504271, 32768, [(4437, false), (1093, true)]⟩,
⟨2117, 1257282926186195034579140623, 31792, [(2389, true), (5189, true)]⟩,
⟨2117, 1257282926186195034579140623, 992, [(4437, false), (1093, true)]⟩,
⟨2117, 19342886900814759680016461, 32768, [(1365, true), (4709, false)]⟩,
⟨2117, 19342886901096234656727053, 32768, [(2389, true), (5189, true)]⟩,
⟨2117, 19342886900814759680020493, 32768, [(2389, true), (5189, true)]⟩,
⟨4712, 73786980692901756943, 18816, [(4709, true), (5458, false)]⟩,
⟨4712, 73786980692901756943, 1488, [(4693, true), (5442, false)]⟩,
⟨1090, 19342813113838464858849294, 992, [(1093, true), (5458, true)]⟩,
⟨5186, 147573956987739963408, 31792, [(5205, true), (5442, true)]⟩,
⟨5186, 302231472922453866709008, 992, [(5205, true), (5442, true)]⟩,
⟨5186, 1170940301179879440, 992, [(5189, true), (5458, true)]⟩,
⟨5186, 1170940301179879440, 31792, [(5445, true), (5202, true)]⟩,
⟨5186, 18018796573032462, 992, [(5189, true), (5458, true)]⟩,
⟨5186, 18018796573032462, 31792, [(5205, true), (5442, true)]⟩,
⟨5186, 302231455189530333937680, 2960, [(5441, true), (5206, true)]⟩,
⟨5186, 302231455189530333937680, 29824, [(5189, true), (5458, true)]⟩,
⟨5186, 285873040261134, 720, [(5441, true), (5206, true)]⟩,
⟨5186, 285873040261134, 272, [(5457, true), (5190, true)]⟩,
⟨5186, 302231454908055357227022, 13232, [(5189, true), (5458, true)]⟩,
⟨5186, 1152925902670397454, 1968, [(5445, true), (5202, true)]⟩,
⟨5186, 4398063550476, 4912, [(5205, true), (5442, true)]⟩,
⟨4629, 73787257770905436175, 22624, [(4437, true), (5269, false)]⟩,
⟨4629, 73787257770888659023, 29824, [(4693, true), (5397, true)]⟩,
⟨4629, 73787257769831694415, 992, [(4437, true), (5269, false)]⟩,
⟨4629, 73787257769831694415, 31792, [(5205, false), (4373, true)]⟩,
⟨4629, 73787257769814917197, 31792, [(4437, true), (5269, false)]⟩,
⟨4629, 73787257769814917197, 992, [(5205, false), (4373, true)]⟩,
⟨4629, 73787257770888658957, 31792, [(4437, true), (5269, false)]⟩,
⟨4629, 73787257770888658957, 992, [(5205, false), (4373, true)]⟩,
⟨4629, 73787257769831694349, 18848, [(4437, true), (5269, false)]⟩,
⟨4629, 73787257769831694349, 15904, [(4633, true), (5457, true)]⟩,
⟨4629, 73787257769831694349, 30816, [(4693, true), (5397, true)]⟩,
⟨4629, 73787257769814917131, 31792, [(4437, true), (5269, false)]⟩,
⟨4645, 73787262167878205455, 2080, [(4437, true), (5253, false)]⟩,
⟨4645, 73787262167878205455, 7456, [(4693, true), (5413, true)]⟩,
⟨4645, 73787262167878205455, 17024, [(4373, true), (5189, false)]⟩,
⟨4645, 73787262167861428303, 23104, [(4437, true), (5253, false)]⟩,
⟨4645, 73787262167861428303, 9680, [(4373, true), (5189, false)]⟩,
⟨4645, 73787262167861428237, 30816, [(4373, true), (5189, false)]⟩,
⟨2129, 19342886901091836626993167, 4432, [(5205, true), (2385, true)]⟩,
⟨2129, 19342886900810361650282509, 31792, [(1109, true), (4441, false)]⟩,
⟨4713, 73786980692901498895, 992, [(4693, true), (5441, false)]⟩,
⟨4713, 73786980692901498895, 31792, [(5445, false), (4697, true)]⟩,
⟨4713, 73786980692901494797, 21888, [(4709, true), (5457, false)]⟩,
⟨4713, 73786980692901494797, 10896, [(5445, false), (4697, true)]⟩,
⟨1089, 19342813113838464858591246, 9200, [(5445, true), (1105, true)]⟩,
⟨1089, 19342813131852863368069134, 16880, [(5445, true), (1105, true)]⟩,
⟨1089, 19342813131852863368069134, 15904, [(5205, true), (1345, true)]⟩,
⟨1089, 19342813114119939835297806, 16384, [(5445, true), (1105, true)]⟩,
⟨1089, 19342813114119939835297806, 46656, [(1109, true), (5441, true)]⟩,
⟨5185, 147574238462716411920, 12256, [(5189, true), (5457, true)]⟩,
⟨5185, 147574238462716411920, 20528, [(5205, true), (5441, true)]⟩,
⟨5185, 302231473203928843157520, 992, [(5205, true), (5441, true)]⟩,
⟨5185, 1171221776156327952, 31792, [(5445, true), (5201, true)]⟩,
⟨5185, 1171221776156327952, 992, [(5189, true), (5457, true)]⟩,
⟨5185, 18300271549480974, 17376, [(5445, true), (5201, true)]⟩,
⟨5185, 147573956987739705360, 16880, [(5445, true), (5201, true)]⟩,
⟨5185, 147573956987739705360, 15904, [(5189, true), (5457, true)]⟩,
⟨5185, 302231472922453866450960, 31792, [(5445, true), (5201, true)]⟩,
⟨5185, 302231472922453866450960, 992, [(5205, true), (5441, true)]⟩,
⟨5185, 1170940301179621392, 1968, [(5445, true), (5201, true)]⟩,
⟨5185, 1170940301179621392, 30816, [(5205, true), (5441, true)]⟩,
⟨5185, 302231455189530333679632, 2960, [(5189, true), (5457, true)]⟩,
⟨5185, 1153207377646850064, 31792, [(5445, true), (5201, true)]⟩,
⟨5185, 285873040003086, 2960, [(5445, true), (5201, true)]⟩,
⟨5185, 285873040003086, 29824, [(5205, true), (5441, true)]⟩,
⟨5185, 302231454908055356968974, 15904, [(5189, true), (5457, true)]⟩,
⟨5185, 1152925902670139406, 992, [(5205, true), (5441, true)]⟩,
⟨5185, 4398063292428, 5888, [(5189, true), (5457, true)]⟩,
⟨5185, 4398063292428, 26896, [(5205, true), (5441, true)]⟩,
⟨5185, 147573956987739701262, 992, [(5189, true), (5457, true)]⟩,
⟨5185, 302231472922453866446862, 31792, [(5445, true), (5201, true)]⟩,
⟨5185, 1170940301179617294, 31792, [(5189, true), (5457, true)]⟩,
⟨5185, 302231455189530333675534, 10080, [(5445, true), (5201, true)]⟩,
⟨5185, 302231455189530333675534, 55472, [(5189, true), (5457, true)]⟩,
⟨5185, 1153207377646845966, 33760, [(5189, true), (5457, true)]⟩,
⟨5185, 285873039998988, 55632, [(5445, true), (5201, true)]⟩,
⟨5185, 285873039998988, 9920, [(5205, true), (5441, true)]⟩,
⟨5185, 302231454908055356964876, 31792, [(5205, true), (5441, true)]⟩,
⟨5185, 1152925902670135308, 25920, [(5189, true), (5457, true)]⟩,
⟨5185, 4398063288330, 2528, [(5189, true), (5457, true)]⟩,
⟨4628, 73787257770888921103, 1968, [(5205, false), (4372, true)]⟩,
⟨4628, 73787257769831956495, 15904, [(4693, true), (5396, true)]⟩,
⟨4628, 73787257769831956495, 10784, [(4373, true), (5206, false)]⟩,
⟨4644, 73787262167861690383, 18352, [(5189, false), (4372, true)]⟩,
⟨4644, 73787262167861690383, 14432, [(4709, true), (5396, true)]⟩,
⟨1169, 19342813114115541788786702, 8448, [(5397, false), (1105, true)]⟩,
⟨1169, 19342813114115541788786702, 24336, [(1109, true), (5401, false)]⟩,
⟨5265, 302231455185132287164430, 21264, [(5205, true), (5401, false)]⟩,
⟨5265, 302231455185132287164430, 11520, [(5269, true), (5457, true)]⟩,
⟨5265, 1153202979600334862, 14880, [(5205, true), (5401, false)]⟩,
⟨5265, 1153202979600334862, 17904, [(5269, true), (5457, true)]⟩,
⟨5265, 281474993487884, 32768, [(5205, true), (5401, false)]⟩,
⟨2193, 19342886901091836626993167, 31792, [(2453, true), (5201, true)]⟩,
⟨2193, 19342886901091836626993167, 31792, [(2197, true), (5457, true)]⟩,
⟨4649, 73787262167878205455, 15024, [(5445, false), (4633, true)]⟩,
⟨4632, 73787257769831956495, 25024, [(4437, true), (5266, false)]⟩,
⟨4632, 73787257769831956495, 7456, [(4697, true), (5396, true)]⟩,
⟨4632, 73787257769831956495, 16288, [(4377, true), (5206, false)]⟩,
⟨1154, 19342813114119939835559950, 17376, [(5253, true), (1362, true)]⟩,
⟨5250, 302231455189530333937680, 1968, [(5253, true), (5458, true)]⟩,
⟨5250, 302231455189530333937680, 31792, [(5413, false), (5202, true)]⟩,
⟨5250, 1153207377647108112, 9184, [(5269, true), (5442, true)]⟩,
⟨5250, 1153207377647108112, 8688, [(5253, true), (5458, true)]⟩,
⟨5250, 285873040261134, 656, [(5445, true), (5266, true)]⟩,
⟨5250, 285873040261134, 4016, [(5249, true), (5460, false)]⟩,
⟨5250, 285873040261134, 9184, [(5269, true), (5442, true)]⟩,
⟨5250, 285873040261134, 4016, [(5417, false), (5206, true)]⟩,
⟨5250, 302231455189530333937678, 4096, [(5445, true), (5266, true)]⟩,
⟨2178, 19342886901096234673766415, 67504, [(1365, true), (4648, false)]⟩,
⟨2178, 19342886901096234673766417, 10608, [(2405, true), (2409, false), (2182, true)]⟩,
⟨2178, 19342886901096234673766417, 11968, [(2453, false), (2437, true), (2194, true)]⟩,
⟨1154, 19342813114119939835559952, 3728, [(1109, true), (1409, true), (1364, false)]⟩,
⟨1154, 19342813114119939835559952, 11584, [(1301, false), (1349, true), (1106, true)]⟩,
⟨1154, 19342813114119939835559952, 10608, [(1093, true), (1345, true), (1284, false)]⟩,
⟨1089, 19342813114119939835301904, 1536, [(1381, true), (1093, true), (1385, false)]⟩,
⟨1089, 19342813114119939835301904, 8960, [(1365, true), (1381, false), (1105, true)]⟩,
⟨1089, 19342813131852863368073232, 6448, [(1349, false), (1093, true), (1345, true)]⟩,
⟨1089, 19342813131852863368073232, 9616, [(1381, true), (1093, true), (1385, false)]⟩,
⟨1089, 19342813132134338344779792, 800, [(1381, true), (1093, true), (1385, false)]⟩,
⟨1089, 19342813132134338344779792, 9808, [(1365, true), (1109, true), (1385, false)]⟩,
⟨1089, 19342813132134338344779792, 4816, [(1413, false), (1093, true), (1409, true)]⟩,
⟨1090, 19342813114119939835559952, 11584, [(1346, true), (1174, true), (1430, false)]⟩,
⟨1090, 19342813131852863368331280, 5792, [(1346, true), (1364, false), (1108, true)]⟩,
⟨1090, 19342813131852863368331280, 6784, [(1365, false), (1349, true), (1106, true)]⟩,
⟨2130, 19342886900810361650544655, 10608, [(4440, false), (1110, true), (5460, true)]⟩,
⟨2130, 19342886900810361650544655, 5792, [(2386, true), (4692, false), (4436, true)]⟩,
⟨2117, 19342886900814759680016397, 6288, [(5445, true), (2405, true), (5189, true)]⟩,
⟨2117, 19342886900814759680016397, 16880, [(4709, false), (5189, false), (1093, true)]⟩,
⟨2117, 19342886901096234656727055, 11584, [(5445, false), (1349, true), (4709, false)]⟩,
⟨2117, 19342886901096234656727055, 8960, [(5445, true), (2405, true), (5189, true)]⟩,
⟨2117, 19342886900814759680016463, 6128, [(5445, true), (2405, true), (5189, true)]⟩,
⟨2117, 19342886900814759680016463, 6128, [(1381, true), (5445, true), (4709, false)]⟩,
⟨2117, 19342886900814759680016463, 2544, [(4709, false), (5189, false), (1093, true)]⟩,
⟨2117, 19342886900814759680016463, 15088, [(1381, false), (2405, true), (1093, true)]⟩,
⟨2117, 19342886900814759696793615, 11088, [(2373, true), (5445, false), (5189, true)]⟩,
⟨2117, 19342886900814759696793615, 512, [(1381, true), (5445, true), (4709, false)]⟩,
⟨2450, 19342886901091905346732049, 992, [(2389, false), (2453, true), (2386, true)]⟩,
⟨1304, 19342813114115610508525584, 3888, [(1365, true), (1305, true), (1366, false)]⟩,
⟨1426, 19342813114115610508525584, 7712, [(1362, true), (1364, true), (1300, false)]⟩,
⟨1426, 19342813114115610508525584, 9616, [(1429, true), (1361, true), (1364, false)]⟩,
⟨2434, 19342886901096234673766417, 7264, [(2389, false), (2369, true), (2454, true)]⟩,
⟨1320, 19342813114119939835559952, 9616, [(1365, true), (1321, true), (1366, false)]⟩,
⟨2116, 19342886900814759680278543, 1968, [(5444, false), (1348, true), (4710, false)]⟩,
⟨2132, 19342886900810361650544655, 608, [(2388, true), (5460, false), (5204, true)]⟩,
⟨2118, 19342886900814759680278543, 1968, [(1094, true), (2404, true), (1380, false)]⟩,
⟨2134, 19342886900810361650544655, 2352, [(5460, false), (2390, true), (5204, true)]⟩,
⟨2134, 19342886900810361650544655, 15408, [(4692, false), (5460, false), (1364, true)]⟩,
⟨2134, 19342886900810362707509263, 9616, [(1110, true), (4438, false), (5460, false)]⟩,
⟨4392, 4796153745037523681297, 992, [(4393, true), (5460, true)]⟩,
⟨4392, 73787262167878467599, 992, [(4377, true), (5446, false)]⟩,
⟨4392, 73787262167878467599, 31792, [(4389, true), (5458, false)]⟩,
⟨5416, 302231455189530333937680, 31792, [(5417, true), (5460, true)]⟩,
⟨5416, 285873040261134, 5984, [(5397, true), (5442, false)]⟩,
⟨5416, 5070602400912917891859853082640, 992, [(5441, false), (5396, true)]⟩,
⟨5416, 5070602400912917891859853082640, 31792, [(5413, true), (5458, false)]⟩,
⟨5416, 4722366768742685474830, 28304, [(5413, true), (5458, false)]⟩,
⟨5416, 285873040261132, 32768, [(5401, true), (5446, false)]⟩,
⟨2133, 19342886900810361633505357, 992, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886900810362707251215, 31792, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886900810362707247117, 1968, [(2389, true), (5205, true)]⟩,
⟨2133, 19342886900810361650286607, 5440, [(2393, true), (5201, true)]⟩,
⟨2133, 19342886900810361650286607, 6704, [(1365, true), (4693, false)]⟩,
⟨2133, 19342886900810361650282509, 14912, [(4433, false), (1105, true)]⟩,
⟨2133, 19342886901091836610215949, 992, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886900810361633509389, 31792, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886900810361633505291, 25584, [(2389, true), (5205, true)]⟩,
⟨2133, 19342886901091837700734991, 27376, [(2197, true), (5397, true)]⟩,
⟨2133, 19342886900810362724028431, 1968, [(2389, true), (5205, true)]⟩,
⟨2133, 19342886900810362724024333, 32768, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886901091837683957839, 31296, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886901091837683957839, 1488, [(1365, true), (4693, false)]⟩,
⟨2133, 1257282926186190637606371343, 992, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886901091836626993231, 32768, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886901091836610216013, 31792, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886901091836610216013, 992, [(2389, true), (5205, true)]⟩,
⟨2133, 19342886900810361633505355, 32768, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886901091837683957773, 32768, [(2389, true), (5205, true)]⟩,
⟨2133, 19342886901091836626993165, 65536, [(4437, false), (1109, true)]⟩,
⟨2133, 19342886900810361650286605, 49648, [(1365, true), (4693, false)]⟩,
⟨2133, 19342886900810361650286605, 15904, [(4433, false), (1105, true)]⟩,
⟨2133, 19342886901091836610215947, 1968, [(2389, true), (5205, true)]⟩,
⟨2133, 19342886900810361633509387, 992, [(1365, true), (4693, false)]⟩,
⟨2133, 19342886900810361633505289, 32768, [(2389, true), (5205, true)]⟩,
⟨1304, 19342813114115541789048846, 992, [(5457, false), (1300, true)]⟩,
⟨4376, 73787257769831956495, 15024, [(4377, true), (5460, true)]⟩,
⟨4376, 73787257769831956495, 10448, [(4373, true), (5458, false)]⟩,
⟨4376, 4796153740708196646929, 31792, [(5457, false), (4372, true)]⟩,
⟨4376, 73787257838551433231, 15904, [(5397, true), (4440, true)]⟩,
⟨4376, 73787257838551433231, 15296, [(5457, false), (4372, true)]⟩,
⟨4376, 4796153740639477170191, 992, [(5397, true), (4440, true)]⟩,
⟨4376, 73787257769831956493, 31792, [(5457, false), (4372, true)]⟩,
⟨2450, 19342886901091836627255311, 15904, [(2449, true), (5460, false)]⟩,
⟨5400, 281474993750030, 15408, [(5401, true), (5460, true)]⟩,
⟨5400, 4722366764413358440464, 4064, [(5401, true), (5460, true)]⟩,
⟨5400, 4722366764344638963726, 29280, [(5457, false), (5396, true)]⟩,
⟨5400, 1153203048320073744, 14912, [(5457, false), (5396, true)]⟩,
⟨5400, 302231455185132287426574, 44976, [(5205, true), (5266, false)]⟩,
⟨5400, 1153202979600597006, 656, [(5205, true), (5266, false)]⟩,
⟨5400, 5070602400912917887530526048272, 31792, [(5401, true), (5460, true)]⟩,
⟨5400, 4723519685917965287440, 1968, [(5457, false), (5396, true)]⟩,
⟨5400, 4723519685917965287440, 30816, [(5397, true), (5458, false)]⟩,
⟨5400, 302231455185201006903310, 31792, [(5457, false), (5396, true)]⟩,
⟨5400, 302231455185201006903310, 992, [(5397, true), (5458, false)]⟩,
⟨5400, 5070602400912917887461806571534, 32768, [(5457, false), (5396, true)]⟩,
⟨5400, 4723519685849245810702, 32768, [(5397, true), (5458, false)]⟩,
⟨5400, 4722366764344638963724, 32768, [(5397, true), (5458, false)]⟩,
⟨5400, 302231455185132287426572, 32768, [(5397, true), (5458, false)]⟩,
⟨5400, 1153202979600597004, 32768, [(5397, true), (5458, false)]⟩,
⟨5400, 281474993750026, 992, [(5457, false), (5396, true)]⟩,
⟨2117, 19342886900814759696797711, 32768, [(1365, true), (4709, false)]⟩,
⟨2117, 19342886900814759696793613, 15408, [(5457, false), (2113, true)]⟩,
⟨2117, 19342886900814759696793613, 17376, [(4693, false), (1349, true)]⟩,
⟨2117, 19342886901096234656727119, 32768, [(2389, true), (5189, true)]⟩,
⟨2117, 19342886900814759680016395, 32768, [(2389, true), (5189, true)]⟩,
⟨4712, 73786980692901756943, 12496, [(5445, false), (4696, true)]⟩,
⟨1090, 19342813113838464858849294, 31792, [(5445, true), (1106, true)]⟩,
⟨5186, 147573956987739963408, 992, [(5189, true), (5458, true)]⟩,
⟨5186, 302231472922453866709008, 31792, [(5189, true), (5458, true)]⟩,
⟨5186, 1153207377647108112, 21632, [(5205, true), (5442, true)]⟩,
⟨5186, 1153207377647108112, 11152, [(5445, true), (5202, true)]⟩,
⟨5186, 285873040261134, 31792, [(5445, true), (5202, true)]⟩,
⟨5186, 302231454908055357227022, 19552, [(5445, true), (5202, true)]⟩,
⟨5186, 1152925902670397454, 30816, [(5189, true), (5458, true)]⟩,
⟨5186, 4398063550476, 27872, [(5441, true), (5206, true)]⟩,
⟨4629, 73787257770905436175, 10160, [(5205, false), (4373, true)]⟩,
⟨4629, 73787257770888659023, 2960, [(4437, true), (5269, false)]⟩,
⟨4629, 73787257769814917131, 992, [(4693, true), (5397, true)]⟩,
⟨4645, 73787262167878205455, 6224, [(4433, true), (5249, false)]⟩,
⟨4645, 73787262167861428237, 1968, [(4437, true), (5253, false)]⟩,
⟨2129, 19342886901091836626993167, 28352, [(4437, false), (1105, true)]⟩,
⟨2129, 19342886900810361650286607, 31792, [(1109, true), (4441, false)]⟩,
⟨2129, 19342886900810361650286607, 992, [(5205, true), (2385, true)]⟩,
⟨2129, 19342886900810361650282509, 992, [(5205, true), (2385, true)]⟩,
⟨4713, 73787262167878205455, 22016, [(4709, true), (5457, false)]⟩,
⟨4713, 73787262167878205455, 10768, [(5189, false), (4441, true)]⟩,
⟨1089, 19342813113838464858591246, 23584, [(1093, true), (5457, true)]⟩,
⟨1089, 19342813114119939835297806, 2512, [(1093, true), (5457, true)]⟩,
⟨1089, 19342813113838464858587148, 15904, [(1093, true), (5457, true)]⟩,
⟨1089, 19342813113838464858587148, 16880, [(1109, true), (5441, true)]⟩,
⟨5185, 302231473203928843157520, 31792, [(5445, true), (5201, true)]⟩,
⟨5185, 18300271549480974, 15408, [(5189, true), (5457, true)]⟩,
⟨5185, 18018796572774414, 32768, [(5189, true), (5457, true)]⟩,
⟨5185, 302231455189530333679632, 29824, [(5205, true), (5441, true)]⟩,
⟨5185, 1153207377646850064, 992, [(5205, true), (5441, true)]⟩,
⟨5185, 302231454908055356968974, 16880, [(5205, true), (5441, true)]⟩,
⟨5185, 1152925902670139406, 31792, [(5445, true), (5201, true)]⟩,
⟨5185, 147573956987739701262, 31792, [(5445, true), (5201, true)]⟩,
⟨5185, 302231472922453866446862, 992, [(5189, true), (5457, true)]⟩,
⟨5185, 1170940301179617294, 992, [(5205, true), (5441, true)]⟩,
⟨5185, 18018796572770316, 4016, [(5445, true), (5201, true)]⟩,
⟨5185, 18018796572770316, 28768, [(5189, true), (5457, true)]⟩,
⟨5185, 1153207377646845966, 31792, [(5205, true), (5441, true)]⟩,
⟨5185, 302231454908055356964876, 992, [(5445, true), (5201, true)]⟩,
⟨5185, 1152925902670135308, 6864, [(5445, true), (5201, true)]⟩,
⟨5185, 4398063288330, 30256, [(5205, true), (5441, true)]⟩,
⟨4628, 73787257770888921103, 30816, [(4437, true), (5270, false)]⟩,
⟨4628, 73787257769831956495, 6112, [(4433, true), (5266, false)]⟩,
⟨4628, 73787257769815179277, 1968, [(5397, true), (4692, true)]⟩,
⟨4628, 73787257769815179277, 30816, [(4693, true), (5396, true)]⟩,
⟨2193, 19342886901091836626993167, 1968, [(4373, false), (1105, true)]⟩,
⟨2193, 19342886901091836626993165, 992, [(5269, true), (2385, true)]⟩,
⟨2193, 19342886901091836626993165, 31792, [(2197, true), (5457, true)]⟩,
⟨4649, 73787262167878205455, 21024, [(5253, false), (4441, true)]⟩,
⟨4649, 73787262167878205455, 5184, [(4437, true), (5249, false)]⟩,
⟨4649, 73787262167878205455, 24336, [(5413, true), (4697, true)]⟩,
⟨4649, 73787262167878205453, 15904, [(4389, true), (5201, false)]⟩,
⟨4649, 73787262167878205453, 16880, [(4693, true), (5417, true)]⟩,
⟨4632, 73787257769831956495, 16784, [(4633, true), (5460, true)]⟩,
⟨4632, 73787257769831956493, 16880, [(4697, true), (5396, true)]⟩,
⟨4632, 73787257769831956493, 15904, [(5269, false), (4440, true)]⟩,
⟨1154, 19342813114119939835559950, 7952, [(1173, true), (5442, true)]⟩,
⟨1154, 19342813114119939835559950, 7456, [(1153, true), (5460, false)]⟩,
⟨5250, 302231455189530333937680, 31792, [(5249, true), (5460, false)]⟩,
⟨5250, 1153207377647108112, 31792, [(5441, true), (5270, true)]⟩,
⟨5250, 1153207377647108112, 15904, [(5457, true), (5254, true)]⟩,
⟨5250, 285873040261134, 31792, [(5441, true), (5270, true)]⟩,
⟨5250, 285873040261134, 15904, [(5457, true), (5254, true)]⟩,
⟨5250, 302231455189530333937678, 28672, [(5253, true), (5458, true)]⟩,
⟨5250, 1153207377647108110, 32768, [(5249, true), (5460, false)]⟩,
⟨5250, 285873040261132, 31792, [(5249, true), (5460, false)]⟩,
⟨5250, 285873040261132, 992, [(5413, false), (5202, true)]⟩,
⟨2178, 19342886901096234673766415, 31792, [(2369, true), (5270, true)]⟩,
⟨2178, 19342886901096234673766415, 31792, [(2449, true), (5190, true)]⟩,
⟨2178, 19342886901096234673766413, 992, [(2113, true), (5396, false)]⟩,
⟨2178, 19342886901096234673766413, 31792, [(1365, true), (4648, false)]⟩,
⟨2178, 19342886901096234673766417, 4320, [(2194, true), (2438, true), (2454, false)]⟩,
⟨2178, 19342886901096234673766417, 12944, [(2389, false), (2369, true), (2198, true)]⟩,
⟨2178, 19342886901096234673766417, 992, [(2389, true), (2405, false), (2194, true)]⟩,
⟨2178, 19342886901096234673766417, 8256, [(2453, false), (2433, true), (2198, true)]⟩,
⟨2178, 19342886901096234673766417, 992, [(2453, true), (2469, false), (2194, true)]⟩,
⟨2178, 19342886901096234673766417, 10608, [(2177, true), (2409, true), (2408, false)]⟩,
⟨2178, 19342886901096234673766417, 4928, [(2469, false), (2177, true), (2470, true)]⟩,
⟨1154, 19342813114119939835559952, 15520, [(1365, true), (1381, false), (1170, true)]⟩,
⟨1154, 19342813114119939835559952, 9616, [(1384, false), (1108, true), (1430, true)]⟩,
⟨1154, 19342813114119939835559952, 4928, [(1346, true), (1108, true), (1300, false)]⟩,
⟨1154, 19342813114119939835559952, 9616, [(1429, true), (1381, false), (1106, true)]⟩,
⟨1089, 19342813114119939835301904, 5248, [(1365, false), (1109, true), (1345, true)]⟩,
⟨1089, 19342813114119939835301904, 12240, [(1109, false), (1093, true), (1105, true)]⟩,
⟨1089, 19342813114119939835301904, 4816, [(1317, true), (1157, true), (1385, false)]⟩,
⟨1089, 19342813131852863368073232, 16736, [(1365, false), (1349, true), (1105, true)]⟩,
⟨1089, 19342813132134338344779792, 192, [(1349, false), (1093, true), (1345, true)]⟩,
⟨1089, 19342813132134338344779792, 992, [(1365, false), (1349, true), (1105, true)]⟩,
⟨1089, 19342813132134338344779792, 10416, [(1365, false), (1109, true), (1345, true)]⟩,
⟨1089, 19342813132134338344779792, 5792, [(1317, true), (1093, true), (1321, false)]⟩,
⟨1090, 19342813114119939835559952, 11584, [(1429, false), (1153, true), (1366, true)]⟩,
⟨1090, 19342813114119939835559952, 9616, [(1301, true), (1153, true), (1364, false)]⟩,
⟨1090, 19342813131852863368331280, 10608, [(1384, false), (1366, true), (1108, true)]⟩,
⟨1090, 19342813131852863368331280, 4816, [(1346, true), (1348, false), (1092, true)]⟩,
⟨1090, 19342813131852863368331280, 4816, [(1106, true), (1108, false), (1092, true)]⟩,
⟨2130, 19342886900810361650544655, 608, [(2386, true), (5206, true), (5460, true)]⟩,
⟨2130, 19342886900810361650544655, 5200, [(5458, true), (5206, true), (2388, true)]⟩,
⟨2130, 19342886900810361650544655, 10608, [(4434, true), (2390, true), (4694, false)]⟩,
⟨2117, 19342886900814759680016397, 16880, [(1381, true), (5445, true), (4709, false)]⟩,
⟨2117, 19342886900814759680016397, 25520, [(1381, false), (2405, true), (1093, true)]⟩,
⟨2117, 19342886900814759680020495, 11584, [(2373, true), (5445, false), (5189, true)]⟩,
⟨2117, 19342886900814759680020495, 9616, [(5445, true), (2405, true), (5189, true)]⟩,
⟨2117, 19342886900814759680020495, 11584, [(1381, false), (2405, true), (1093, true)]⟩,
⟨2117, 19342886901096234656727055, 1648, [(1381, false), (2405, true), (1093, true)]⟩,
⟨2117, 19342886901096234656727055, 10608, [(2181, true), (2405, true), (2469, false)]⟩,
⟨2117, 19342886900814759680016463, 2944, [(2373, true), (1349, false), (1093, true)]⟩,
⟨2117, 19342886900814759696793615, 1296, [(5445, true), (2405, true), (5189, true)]⟩,
⟨2117, 19342886900814759696793615, 19904, [(1381, false), (2405, true), (1093, true)]⟩,
⟨2450, 19342886901091905346732049, 10608, [(2389, true), (2393, false), (2454, true)]⟩,
⟨2450, 19342886901091905346732049, 10608, [(2389, true), (2449, true), (2388, false)]⟩,
⟨2450, 19342886901091905346732049, 10608, [(2449, true), (2393, true), (2392, false)]⟩,
⟨1304, 19342813114115610508525584, 11584, [(1368, true), (1364, false), (1300, true)]⟩,
⟨1304, 19342813114115610508525584, 7712, [(1305, true), (1361, true), (1362, false)]⟩,
⟨1304, 19342813114115610508525584, 9616, [(1305, true), (1369, false), (1368, true)]⟩,
⟨1426, 19342813114115610508525584, 1920, [(1365, true), (1361, true), (1300, false)]⟩,
⟨1426, 19342813114115610508525584, 1968, [(1301, false), (1361, true), (1366, true)]⟩,
⟨1426, 19342813114115610508525584, 11584, [(1429, true), (1369, false), (1366, true)]⟩,
⟨2434, 19342886901096234673766417, 9616, [(2405, false), (2469, true), (2370, true)]⟩,
⟨2434, 19342886901096234673766417, 992, [(2433, true), (2369, false), (2370, true)]⟩,
⟨2434, 19342886901096234673766417, 2960, [(2197, false), (2437, true), (2194, true)]⟩,
⟨2434, 19342886901096234673766417, 5680, [(2469, false), (2433, true), (2470, true)]⟩,
⟨2434, 19342886901096234673766417, 6288, [(2437, false), (2433, true), (2438, true)]⟩,
⟨1320, 19342813114119939835559952, 11584, [(1413, false), (1349, true), (1384, true)]⟩,
⟨1320, 19342813114119939835559952, 7760, [(1349, true), (1345, false), (1316, true)]⟩,
⟨1320, 19342813114119939835559952, 3824, [(1381, true), (1385, true), (1446, false)]⟩,
⟨1410, 19342813114119939835559952, 4704, [(1349, true), (1285, false), (1346, true)]⟩,
⟨1410, 19342813114119939835559952, 7872, [(1365, true), (1409, true), (1364, false)]⟩,
⟨1410, 19342813114119939835559952, 10608, [(1381, true), (1385, false), (1414, true)]⟩,
⟨1410, 19342813114119939835559952, 2848, [(1381, true), (1345, true), (1316, false)]⟩,
⟨1410, 19342813114119939835559952, 6784, [(1349, true), (1385, false), (1446, true)]⟩,
⟨2116, 19342886900814759680278543, 10608, [(2372, true), (5444, false), (5188, true)]⟩,
⟨2116, 19342886900814759680278543, 496, [(5446, false), (2374, true), (5188, true)]⟩,
⟨2116, 19342886900814759680278543, 9136, [(1350, true), (5446, false), (4710, false)]⟩,
⟨2116, 19342886900814759680278543, 8640, [(5190, true), (2404, true), (5444, true)]⟩,
⟨2116, 19342886900814759680278543, 496, [(1350, false), (2374, true), (1092, true)]⟩,
⟨2116, 19342886900814759680278543, 1488, [(4710, false), (5188, false), (1092, true)]⟩,
⟨2132, 19342886900810361633767437, 20704, [(4438, true), (2388, true), (4694, false)]⟩,
⟨2132, 19342886900810361633767437, 12080, [(5206, true), (4438, false), (1364, true)]⟩,
⟨2132, 19342886900810361650544655, 10992, [(5206, true), (2388, true), (5460, true)]⟩,
⟨2132, 19342886900810361650544655, 10608, [(4434, true), (2392, true), (4694, false)]⟩,
⟨2132, 19342886900810361650544655, 10608, [(4438, false), (1366, true), (5204, true)]⟩,
⟨2132, 19342886900810362707509263, 9616, [(1366, true), (5460, true), (4694, false)]⟩,
⟨2132, 19342886900810362707509263, 11584, [(5460, false), (1364, true), (4694, false)]⟩,
⟨2132, 19342886900810362707509263, 11584, [(4438, false), (1366, true), (5204, true)]⟩,
⟨2118, 19342886900814759680278543, 11584, [(4708, false), (1350, true), (5446, false)]⟩,
⟨2118, 19342886900814759680278543, 8640, [(1094, true), (4710, false), (5188, false)]⟩,
⟨2118, 19342886900814759680278543, 10608, [(1094, true), (1382, false), (2406, true)]⟩,
⟨2134, 19342886900810361633767437, 496, [(4438, true), (2390, true), (4694, false)]⟩,
⟨2134, 19342886900810361633767437, 9136, [(4692, false), (4438, true), (2388, true)]⟩,
⟨2134, 19342886900810361633767437, 1968, [(1110, true), (2388, true), (1364, false)]⟩,
⟨2134, 19342886900810361633767437, 21200, [(1364, false), (2390, true), (1108, true)]⟩,
⟨2134, 19342886900810361650544655, 10608, [(1110, true), (4438, false), (5460, false)]⟩,
⟨2134, 19342886900810361650544655, 4432, [(5206, true), (2388, true), (5460, false)]⟩,
⟨2134, 19342886900810362707509263, 1968, [(1110, true), (5460, true), (4436, false)]⟩,
⟨2134, 19342886900810362707509263, 21200, [(5206, true), (2388, true), (5460, false)]⟩]
def F1 : ℕ → List ℕ := sb (64 ^ 1) (64 ^ 2) (64 ^ 3) (64 ^ 15)
def F2 : ℕ → List ℕ := sb (64 ^ 5) (64 ^ 6) (64 ^ 7) (64 ^ 16)
def F3 : ℕ → List ℕ := sb (64 ^ 12) (64 ^ 13) (64 ^ 14) (64 ^ 17)
theorem hchk : chk RL MS SS F1 F2 F3 (pd 12 COLS) = true := by decide +kernel
theorem hgood : (COLS.all fun c => c.all fun e => e.all fun t => bd 2 30 t.1) = true := by decide +kernel

noncomputable def MM (v : Fin 18 → ℝ) (θ : Fin 7 → ℝ) : Matrix (Fin 12) (Fin 12) ℂ := (let I:=Complex.I;let x:=I*(v 0:ℂ);let d (i:Fin 18):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7) (s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:=d i*E j s;let y j s:=x*E j s;!![1,x,x,0,x,0,0,0,0,0,0,0;x,1,0,0,0,x,0,x,0,0,0,0;x,0,1,0,0,0,x,0,x,0,0,0;0,0,0,1,x,0,0,0,0,0,x,x;x,0,0,x,1,0,0,0,0,x,0,0;0,x,0,0,0,1+d 1+d 4,p 4 1 (1),-(p 3 0 (1)),0,0,0,0;0,0,x,0,0,p 4 1 (-1),1+d 4+d 5,0,-(p 7 2 (1)),0,0,0;0,x,0,0,0,-(p 3 0 (-1)),0,1+d 2+d 8,0,p 8 3 (1),0,0;0,0,x,0,0,0,-(p 7 2 (-1)),0,1+d 6,0,y 4 (1),0;0,0,0,0,x,0,0,p 8 3 (-1),0,1+d 8+d 9,0,-(I*(p 11 5 (1)));0,0,0,x,0,0,0,0,y 4 (-1),0,1+d 12,-(p 14 6 (1));0,0,0,x,0,0,0,0,0,-(I*(p 11 5 (-1))),-(p 14 6 (-1)),1+d 10+d 13])
def Lv (v : Fin 18 → ℝ) : List ℝ := [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14]
def Lz (v : Fin 18 → ℝ) : List ℝ := [v 15, v 16, v 17]
def Lp (θ : Fin 7 → ℝ) : List ℝ := [θ 0, θ 1, θ 2, θ 3, θ 4, θ 5, θ 6]
noncomputable def LL (v : Fin 18 → ℝ) (θ : Fin 7 → ℝ) : List ℂ := (Lv v).map Complex.ofReal ++ el (Lp θ)

theorem hG : Gd 30 COLS := by
  have h := hgood
  simp only [List.all_eq_true] at h
  exact h

set_option maxHeartbeats 4000000 in
theorem entries (v : Fin 18 → ℝ) (θ : Fin 7 → ℝ) (i j : Fin 12) :
    ev (evK (LL v θ)) ((COLS.getD j []).getD i []) = MM v θ (Fin.rev i) (Fin.rev j) := by
  fin_cases i <;> fin_cases j <;>
    simp [COLS, LL, Lv, Lp, el, evK, MM, Fin.rev] <;> ring

theorem det_eq (v : Fin 18 → ℝ) (θ : Fin 7 → ℝ) :
    (MM v θ).det = ev (evK (LL v θ)) (pd 12 COLS) := by
  rw [(pd_det (LL v θ) 12 (by norm_num) COLS rfl hG).2, ← Matrix.det_submatrix_equiv_self Fin.revPerm (MM v θ)]
  congr 1
  ext i j
  exact (entries v θ i j).symm

theorem evK_map (l : List ℝ) : ∀ k, evK (l.map Complex.ofReal) k = ((evK l k : ℝ) : ℂ) := by
  induction l with
  | nil => intro k; simp [evK]
  | cons x l ih => intro k; simp only [List.map_cons, evK, ih]; push_cast; ring

theorem re_term (v : Fin 18 → ℝ) (θ : Fin 7 → ℝ) (D : P) (h : ∀ t ∈ D, okp 7 (t.1 / 64 ^ 15) = true) :
    (ev (evK (LL v θ)) D).re = (D.map fun t => ((sg 7 (t.1 / 64 ^ 15) : ℝ) * t.2) * (evK (Lv v) t.1 *
      Real.cos (ak (Lp θ) (t.1 / 64 ^ 15)))).sum := by
  induction D with
  | nil => simp
  | cons t D ih =>
    have e : ((t.2 : ℂ) * evK (LL v θ) t.1).re = ((sg 7 (t.1 / 64 ^ 15) : ℝ) * t.2) * (evK (Lv v) t.1 *
      Real.cos (ak (Lp θ) (t.1 / 64 ^ 15))) := by
      have h1 := re_el (Lp θ) (t.1 / 64 ^ 15) (h t (by simp))
      rw [LL, evK_append, evK_map, List.length_map, show (Lv v).length = 15 from rfl,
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

theorem fin (v : Fin 18 → ℝ) (φ : Fin 7 → ℝ) (h0 : ∀ i, 0 ≤ v i)
    (h1 : ∀ p ∈ ([(1,3),(2,3),(5,7),(6,7),(9,11),(10,11),(12,14),(13,14)] : List (Fin 18 × Fin 18)), (v p.2) ^ 2 ≤ v p.1)
    (h2 : ∀ i, i ≠ 0 → v i ≤ ((if i = 3 ∨ i = 7 ∨ i = 14 then (1 : ℚ) / 2 else 1 : ℚ) : ℝ))
    (e1 : v 1 * v 2 = v 15 + v 3 ^ 2) (e2 : v 5 * v 6 = v 16 + v 7 ^ 2) (e3 : v 12 * v 13 = v 17 + v 14 ^ 2) :
    (MM v φ).det.re ≤ (MM v 0).det.re := by
  have hD : ∀ t ∈ pd 12 COLS, okp 7 (t.1 / 64 ^ 15) = true := by
    have h := hchk
    simp only [chk, Bool.and_eq_true] at h
    exact List.all_eq_true.mp h.1
  have hpos : ∀ x ∈ Lv v ++ Lz v, 0 ≤ x := by
    intro x hx
    simp only [Lv, Lz, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> exact h0 _
  have hR : ∀ r ∈ RL, Rok (Lv v ++ Lz v) r := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h1
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := h1
    have c : ∀ i : Fin 18, i ≠ 0 → v i ≤ 1 := by
      intro i hi
      refine (h2 i hi).trans ?_
      split_ifs <;> norm_num
    have c3 : v 3 ≤ 1 / 2 := by have := h2 3 (by decide); norm_num at this; linarith
    have c7 : v 7 ≤ 1 / 2 := by have := h2 7 (by decide); norm_num at this; linarith
    have c14 : v 14 ≤ 1 / 2 := by have := h2 14 (by decide); norm_num at this; linarith
    simp only [RL, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      refine ⟨(by decide +kernel : bd 2 18 _ = true), (by decide +kernel : bd 2 18 _ = true), ?_⟩ <;>
      simp [Lv, Lz, evK] <;>
      first | assumption | (exact c _ (by decide)) | linarith
  have key := chk_spec (Lv v) (Lz v) (Lp φ) rfl rfl rfl hpos RL hR MS SS F1 F2 F3
    (sb_spec _ 1 2 3 15 (by simpa [Lv, Lz] using e1)) (sb_spec _ 5 6 7 16 (by simpa [Lv, Lz] using e2))
    (sb_spec _ 12 13 14 17 (by simpa [Lv, Lz] using e3)) (pd 12 COLS) hchk
  rw [det_eq, det_eq, re_term v φ _ hD, re_term v 0 _ hD, ← sub_nonneg]
  simp only [ak0, Real.cos_zero]
  rw [sub_sum (pd 12 COLS) (fun t => (sg 7 (t.1 / 64 ^ 15) : ℝ) * t.2) (evK (Lv v)) (fun k => Real.cos (ak (Lp φ) (k / 64 ^ 15)))]
  exact key
end BZ

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro v φ h0 h1 h2 e1 e2 e3
  exact BZ.fin v φ h0 h1 (fun i hi => (h2 i hi).trans (by split_ifs <;> simp)) e1 e2 e3
