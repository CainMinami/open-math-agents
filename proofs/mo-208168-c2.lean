import OMAStatements.S_mo_208168_c2

open Finset
noncomputable section
namespace Grid
abbrev Q := Fin 7
-- Each term stores two rounded coordinate arrays and a table indexed by their sum.
abbrev Code (n m : ℕ) :=
  Q → (Fin n → Fin m) × (Fin n → Fin m) × (Fin (2*m) → Fin (8*m))

def size (c : ℕ) := (100*c)^2

lemma count (c : ℕ) (hc : 0 < c) :
    Fintype.card (Code (size c) (c * size c)) <
    Fintype.card (Fin (size c) → Fin (size c) → Bool) := by
  let t := 100*c
  let n := t^2
  let m := c*n
  have ht : 0 < t := by unfold t; positivity
  have hn : 0 < n := by unfold n; positivity
  have hm : m ≤ 2^(3*t) := by
    calc
      m ≤ t^3 := by unfold m n t; nlinarith [show 0 ≤ c^3 by positivity]
      _ ≤ (2^t)^3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = _ := by rw [← pow_mul, mul_comm t]
  have hb : 8*m ≤ 2^(3*t) := by
    calc
      8*m ≤ t^3 := by unfold m n t; nlinarith [show 0 ≤ c^3 by positivity]
      _ ≤ (2^t)^3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = _ := by rw [← pow_mul, mul_comm t]
  change Fintype.card (Code n m) < Fintype.card (Fin n → Fin n → Bool)
  simp only [Code, Q, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, ← pow_mul]
  calc
    _ ≤ ((2^(3*t))^n * ((2^(3*t))^n * (2^(3*t))^(2*m)))^7 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hm _)
        (Nat.mul_le_mul (Nat.pow_le_pow_left hm _) (Nat.pow_le_pow_left hb _))) _
    _ < _ := by
      simp only [← pow_mul, ← pow_add]
      apply Nat.pow_lt_pow_right (by decide : 1 < 2)
      unfold m n t
      have h : c^3 ≤ c^4 := Nat.pow_le_pow_right hc (by decide)
      nlinarith [show 0 < c^4 by positivity]

def decode {n m : ℕ} (w : Code n m) (i j : Fin n) : ℝ :=
  ∑ q, ((((w q).2.2 ⟨((w q).1 i).val + ((w q).2.1 j).val, by
    have := ((w q).1 i).isLt
    have := ((w q).2.1 j).isLt
    omega⟩).val : ℝ) - 4*m)

def bit (b : Bool) : ℝ := if b then 1 else 0

-- The 21-neighborhoods of the decoded tables cannot cover all binary patterns
-- at amplitude 100, since each such neighborhood contains at most one pattern.
lemma hard (c : ℕ) (hc : 0 < c) :
    ∃ b : Fin (size c) → Fin (size c) → Bool,
      ¬ ∃ w : Code (size c) (c * size c), ∀ i j,
        |100 * bit (b i j) - decode w i j| ≤ 21 := by
  by_contra h
  push Not at h
  choose w hw using h
  apply (count c hc).not_ge
  apply Fintype.card_le_of_injective w
  intro a b e
  funext i j
  have ha := hw a i j
  rw [e] at ha
  have hb := hw b i j
  cases aa : a i j <;> cases bb : b i j <;>
    simp [aa, bb, bit, abs_le] at ha hb ⊢ <;> linarith

def bucket {m : ℕ} (x : ℝ) (h : 0 ≤ x ∧ x < m) : Fin m :=
  ⟨⌊x⌋₊, (Nat.floor_lt h.1).mpr h.2⟩

lemma roundBound {m : ℕ} (x : ℝ) (h : 0 ≤ x ∧ x < m) :
    (bucket x h).val ≤ x ∧ x < (bucket x h).val + (1 : ℝ) :=
  ⟨Nat.floor_le h.1, Nat.lt_floor_add_one x⟩

-- Two input roundings and one output rounding cost at most 3 per term.
lemma encode {n m : ℕ} (hm : (100 : ℝ) ≤ m)
    (A B : Q → Fin n → ℝ) (H : Q → ℝ → ℝ)
    (ha : ∀ q i, 0 ≤ A q i ∧ A q i < m)
    (hb : ∀ q j, 0 ≤ B q j ∧ B q j < m)
    (hl : ∀ q x y, |H q x - H q y| ≤ |x - y|)
    (hz : ∀ q, |H q m| ≤ 100) :
    ∃ w : Code n m, ∀ i j,
      |(∑ q, H q (A q i + B q j)) - decode w i j| ≤ 21 := by
  have hh (q : Q) (s : Fin (2*m)) :
      0 ≤ H q s.val + 4*m ∧ H q s.val + 4*m < ((8*m : ℕ) : ℝ) := by
    have hs : (s.val : ℝ) < 2*m := by exact_mod_cast s.isLt
    have he := hl q s.val m
    have hd : |(s.val : ℝ) - m| ≤ m := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) s.val], by linarith⟩
    push_cast
    constructor <;> linarith [(abs_le.mp (he.trans hd)), abs_le.mp (hz q)]
  refine ⟨fun q => (fun i => bucket _ (ha q i), fun j => bucket _ (hb q j),
    fun s => bucket _ (hh q s)), ?_⟩
  intro i j
  unfold decode
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _q : Q, (3 : ℝ) := by
      apply sum_le_sum
      intro q _
      let s : Fin (2*m) := ⟨(bucket _ (ha q i)).val + (bucket _ (hb q j)).val,
        by have := (bucket _ (ha q i)).isLt
           have := (bucket _ (hb q j)).isLt
           omega⟩
      change |H q (A q i + B q j) - (((bucket _ (hh q s)).val : ℝ) - 4*m)| ≤ 3
      have he : |A q i + B q j - s.val| ≤ 2 := by
        dsimp [s]
        push_cast
        apply abs_le.mpr
        constructor <;> linarith [roundBound _ (ha q i), roundBound _ (hb q j)]
      have hf := abs_le.mp ((hl q _ _).trans he)
      apply abs_le.mpr
      constructor <;> linarith [roundBound _ (hh q s)]
    _ = 21 := by norm_num [Q]

abbrev I := Set.Icc (0 : ℝ) 1
abbrev X := Fin 3 → I

lemma extendData {α : Type} (P : α → X) (v : α → ℝ)
    (h : ∀ i j, |v i - v j| ≤ dist (P i) (P j)) :
    ∃ f : X → ℝ, LipschitzWith 1 f ∧ ∀ i, f (P i) = v i := by
  classical
  let g := Function.extend P v (fun _ => 0)
  have hg (i : α) : g (P i) = v i := by
    have hi : ∃ j, P j = P i := ⟨i, rfl⟩
    simp only [g, Function.extend, dif_pos hi]
    have he := h hi.choose i
    rw [hi.choose_spec, dist_self] at he
    exact sub_eq_zero.mp (abs_nonpos_iff.mp he)
  have gl : LipschitzOnWith 1 g (Set.range P) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simpa [hg, Real.dist_eq] using h i j
  obtain ⟨f, hf, ef⟩ := gl.extend_real
  exact ⟨f, hf, fun i => (ef (Set.mem_range_self i)).symm.trans (hg i)⟩

-- Layer k defeats constants bounded by k+1. Its height is 2^(-k),
-- and the mesh also bounds the amplitude of the prescribed values.
def coeff (k : ℕ) := 400*(k+1)^2
lemma cp (k : ℕ) : 0 < coeff k := by unfold coeff; positivity
abbrev N (k : ℕ) := size (coeff k)
lemma np (k : ℕ) : 0 < N k := by unfold N size coeff; positivity
def b (k : ℕ) := (hard (coeff k) (cp k)).choose
def r (k : ℕ) : ℝ := (1/2 : ℝ)^k
def d (k : ℕ) : ℝ := r k / (2*N k)
lemma dp (k : ℕ) : 0 < d k := by
  have := np k
  unfold d r
  positivity
lemma dr (k : ℕ) : d k ≤ r k / 2 := by
  have hn : (1 : ℝ) ≤ N k := by exact_mod_cast np k
  exact div_le_div_of_nonneg_left (by unfold r; positivity) (by norm_num) (by linarith)
lemma rp (k : ℕ) : 0 < r k := by unfold r; positivity
lemma ru (k : ℕ) : r k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

def x (k : ℕ) (i : Fin (N k)) : I :=
  ⟨i.val*d k, mul_nonneg (Nat.cast_nonneg _) (dp k).le, by
    have h : (i.val : ℝ) ≤ N k := by exact_mod_cast i.isLt.le
    have hn : (0 : ℝ) < N k := by exact_mod_cast np k
    apply (mul_le_mul_of_nonneg_right h (dp k).le).trans
    unfold d
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [ru k]⟩

def z (k : ℕ) : I := ⟨r k, (rp k).le, ru k⟩
def pt (k : ℕ) (i j : Fin (N k)) : X := ![x k i, x k j, z k]
def v (k : ℕ) (i j : Fin (N k)) := d k * bit (b k i j)

lemma vb (k : ℕ) (i j : Fin (N k)) : 0 ≤ v k i j ∧ v k i j ≤ d k := by
  unfold v bit
  split <;> simp [(dp k).le]

lemma sep {k : ℕ} {i j : Fin (N k)} (h : i ≠ j) :
    d k ≤ dist (x k i) (x k j) := by
  change d k ≤ dist ((i.val : ℝ)*d k) ((j.val : ℝ)*d k)
  rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos (dp k)]
  apply le_mul_of_one_le_left (dp k).le
  rcases lt_or_gt_of_ne h with e | e
  · have he : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from e)
    linarith [neg_le_abs ((i.val : ℝ)-j.val)]
  · have he : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from e)
    linarith [le_abs_self ((i.val : ℝ)-j.val)]

lemma cross {k l : ℕ} (e : k < l) (i j : Fin (N k)) (a t : Fin (N l)) :
    |v k i j - v l a t| ≤ dist (pt k i j) (pt l a t) := by
  apply le_trans _ (dist_le_pi_dist _ _ 2)
  change _ ≤ dist (r k) (r l)
  rw [Real.dist_eq]
  have he : r l ≤ r k / 2 := by
    have h : r l ≤ r (k+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) e
    simpa [r, pow_succ, div_eq_mul_inv] using h
  apply le_trans _ (le_abs_self _)
  apply abs_le.mpr
  constructor <;> linarith [vb k i j, vb l a t, dr k, dr l, rp l]

lemma target : ∃ f : X → ℝ, LipschitzWith 1 f ∧ ∀ k i j, f (pt k i j) = v k i j := by
  let α := Σ k, Fin (N k) × Fin (N k)
  let P : α → X := fun u => pt u.1 u.2.1 u.2.2
  let V : α → ℝ := fun u => v u.1 u.2.1 u.2.2
  suffices h : ∀ i j, |V i - V j| ≤ dist (P i) (P j) by
    obtain ⟨f, hf, ef⟩ := extendData P V h
    exact ⟨f, hf, fun k i j => ef ⟨k, i, j⟩⟩
  rintro ⟨k,i,j⟩ ⟨l,a,t⟩
  dsimp [P, V]
  rcases lt_trichotomy k l with e | e | e
  · exact cross e i j a t
  · subst l
    by_cases hi : i = a ∧ j = t
    · simp [hi.1, hi.2]
    have hd : |v k i j - v k a t| ≤ d k := by
      apply abs_le.mpr
      constructor <;> linarith [vb k i j, vb k a t]
    apply hd.trans
    by_cases h : i = a
    · exact (sep (show j ≠ t from fun ht => hi ⟨h, ht⟩)).trans
        (dist_le_pi_dist (pt k i j) (pt k a t) 1)
    · exact (sep h).trans (dist_le_pi_dist (pt k i j) (pt k a t) 0)
  · rw [abs_sub_comm, dist_comm]
    exact cross e a t i j

-- Measure input increments in units d/(100 K) and output increments in units d/100.
lemma impossible (k : ℕ) (Φ : Q → ℝ → ℝ) (ψ : Q → Fin 3 → I → ℝ)
    (hp : ∀ q u w, |Φ q u - Φ q w| ≤ ((k : ℝ)+1) * |u-w|)
    (hs : ∀ q p u w, |ψ q p u - ψ q p w| ≤ ((k : ℝ)+1) * dist u w)
    (hr : ∀ i j, v k i j = ∑ q, Φ q (∑ p, ψ q p (pt k i j p))) : False := by
  let K : ℝ := k+1
  let S := 100 / d k
  let D := S*K
  let m := coeff k * N k
  let o : Fin (N k) := ⟨0, np k⟩
  let base := fun q => ∑ p, ψ q p (pt k o o p)
  let A := fun q p i => D*(ψ q p (x k i) - ψ q p (x k o)) + (m : ℝ)/2
  let H := fun q (u : ℝ) =>
    S*(Φ q (base q + (u-m)/D) - Φ q (base q)) + S*v k o o/7
  have hk : 0 < K := by unfold K; positivity
  have hd := dp k
  have hS : 0 < S := by unfold S; positivity
  have hD : 0 < D := mul_pos hS hk
  have hn : (1 : ℝ) ≤ N k := by exact_mod_cast np k
  have em : (m : ℝ) = 400*K^2*N k := by simp [m, coeff, K]
  have hm : (100 : ℝ) ≤ m := by
    rw [em]
    have hK : 1 ≤ K := by unfold K; simp
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ K^2 by nlinarith)
      (show (0 : ℝ) ≤ N k by positivity)]
  have eqS : S*d k = 100 := div_mul_cancel₀ _ hd.ne'
  have ha (q : Q) (p : Fin 3) (i : Fin (N k)) :
      0 ≤ A q p i ∧ A q p i < m := by
    have hx : dist (x k i) (x k o) ≤ (N k : ℝ)*d k := by
      change dist ((i.val : ℝ)*d k) ((0 : ℕ) * d k) ≤ _
      rw [Real.dist_eq]
      simp only [Nat.cast_zero, zero_mul, sub_zero, abs_of_nonneg
        (mul_nonneg (Nat.cast_nonneg i.val) hd.le)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) hd.le
    have hbound : |D*(ψ q p (x k i) - ψ q p (x k o))| ≤ (m : ℝ)/4 := by
      rw [abs_mul, abs_of_pos hD]
      calc
        _ ≤ D*(K*((N k : ℝ)*d k)) := mul_le_mul_of_nonneg_left
          ((hs q p _ _).trans (mul_le_mul_of_nonneg_left hx hk.le)) hD.le
        _ = (S*d k)*K^2*N k := by unfold D; ring
        _ = _ := by rw [eqS, em]; ring
    unfold A
    constructor <;> linarith [abs_le.mp hbound]
  have hl (q : Q) (u w : ℝ) : |H q u - H q w| ≤ |u-w| := by
    unfold H
    rw [add_sub_add_right_eq_sub, ← mul_sub, sub_sub_sub_cancel_right,
      abs_mul, abs_of_pos hS]
    apply le_trans (mul_le_mul_of_nonneg_left (hp q _ _) hS.le)
    rw [add_sub_add_left_eq_sub, ← sub_div, sub_sub_sub_cancel_right,
      abs_div, abs_of_pos hD]
    change S * (K * (|u-w| / D)) ≤ _
    rw [← mul_assoc, show S*K = D from rfl, mul_div_cancel₀ _ hD.ne']
  have hz (q : Q) : |H q m| ≤ 100 := by
    simp only [H, sub_self, zero_div, add_zero, mul_zero, zero_add]
    have hv := mul_le_mul_of_nonneg_left (vb k o o).2 hS.le
    have hv' := mul_nonneg hS.le (vb k o o).1
    apply abs_le.mpr
    constructor <;> linarith
  obtain ⟨w, hw⟩ := encode hm (fun q => A q 0) (fun q => A q 1) H
    (fun q => ha q 0) (fun q => ha q 1) hl hz
  apply (hard (coeff k) (cp k)).choose_spec
  refine ⟨w, fun i j => ?_⟩
  have e (q : Q) :
      base q + (A q 0 i + A q 1 j - m)/D = ∑ p, ψ q p (pt k i j p) := by
    simp [A, base, Fin.sum_univ_three, pt]
    field_simp
    <;> ring
  have es : (∑ q, H q (A q 0 i + A q 1 j)) = 100*bit (b k i j) := by
    simp only [H, e, sum_add_distrib, ← mul_sum, sum_sub_distrib]
    unfold base
    rw [← hr i j, ← hr o o, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sub, show S*v k i j = 100*bit (b k i j) by
      unfold v; rw [← mul_assoc, eqS]]
    push_cast
    ring
  have hwi := hw i j
  rw [es] at hwi
  exact hwi

end Grid
open Grid

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208168_c2.main) := by
  intro h
  obtain ⟨f, hf, ef⟩ := target
  obtain ⟨Φ, ψ, hp, hs, hr⟩ := h 3 f ⟨1, hf⟩
  change ∀ q : Q, ∃ K, LipschitzWith K (Φ q) at hp
  change ∀ q : Q, ∀ p, ∃ K, LipschitzWith K (ψ q p) at hs
  choose L hL using hp
  choose M hM using hs
  obtain ⟨u, hu⟩ := (Set.finite_range L).bddAbove
  obtain ⟨w, hw⟩ := (Set.finite_range (fun a : Q × Fin 3 => M a.1 a.2)).bddAbove
  obtain ⟨k, hk⟩ := exists_nat_gt (max (u : ℝ) (w : ℝ))
  apply impossible k Φ ψ
  · intro q x y
    have he := (hL q).dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq] at he
    have hl : (L q : ℝ) ≤ u := by exact_mod_cast (show L q ≤ u from hu (Set.mem_range_self q))
    exact he.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left (u : ℝ) (w : ℝ)]) (abs_nonneg _))
  · intro q p x y
    have he := (hM q p).dist_le_mul x y
    rw [Real.dist_eq] at he
    have hm : (M q p : ℝ) ≤ w := by exact_mod_cast (show M q p ≤ w from hw ⟨(q,p), rfl⟩)
    exact he.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_right (u : ℝ) (w : ℝ)]) dist_nonneg)
  · intro i j
    rw [← ef]
    exact hr _
