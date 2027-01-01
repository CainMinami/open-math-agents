import OMAStatements.S_mo_473957_c2
import Mathlib

namespace Pentagon473957

open OMA.S_mo_473957_c2 Filter

/-- Denominator-free form of the bisector condition; it is closed under limits. -/
def Cnd (x y z p : Point) : Prop :=
  inner ℝ (p - y) (‖z - y‖ • (x - y) - ‖x - y‖ • (z - y)) = 0

lemma cnd_of_onBisector {x y z p : Point} (h : OnBisector x y z p) : Cnd x y z p := by
  unfold Cnd
  by_cases hx : x = y
  · simp [hx]
  by_cases hz : z = y
  · simp [hz]
  have hx' : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  have hz' : ‖z - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hz)
  have e : ‖z - y‖ • (x - y) - ‖x - y‖ • (z - y) =
      (‖x - y‖ * ‖z - y‖) • (dir y x - dir y z) := by
    have a : ‖x - y‖ * ‖z - y‖ * ‖x - y‖⁻¹ = ‖z - y‖ := by field_simp
    have b : ‖x - y‖ * ‖z - y‖ * ‖z - y‖⁻¹ = ‖x - y‖ := by field_simp
    rw [dir, dir, smul_sub (‖x - y‖ * ‖z - y‖), smul_smul, smul_smul, a, b]
  rw [e, inner_smul_right, h, mul_zero]

lemma cnd_symm {x y z p : Point} (h : Cnd x y z p) : Cnd z y x p := by
  unfold Cnd at *
  rw [← neg_sub (‖z - y‖ • (x - y)), inner_neg_right, h, neg_zero]

/-- If the bisector at `y` contains a further point of the line `yx`, the angle at `y` is zero. -/
lemma ray {x y z p : Point} (hx : x ≠ y) (_hz : z ≠ y) {s : ℝ} (hs : s ≠ 0)
    (hp : p - y = s • (x - y)) (h : Cnd x y z p) : SameRay ℝ (x - y) (z - y) := by
  unfold Cnd at h
  have hx' : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  rw [hp, inner_smul_left, inner_sub_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_mul_norm] at h
  have h1 : ‖z - y‖ * (‖x - y‖ * ‖x - y‖) - ‖x - y‖ * inner ℝ (x - y) (z - y) = 0 := by
    simpa [hs] using h
  have h2 : inner ℝ (x - y) (z - y) = ‖x - y‖ * ‖z - y‖ := by
    have : ‖x - y‖ * (inner ℝ (x - y) (z - y) - ‖x - y‖ * ‖z - y‖) = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · exact absurd h3 hx'
    · linarith
  rw [sameRay_iff_norm_smul_eq]
  exact (inner_eq_norm_mul_iff_real.1 h2).symm

/-- Twice the signed area of a triangle. -/
def cr (a b c : Point) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

lemma exists_coord {a b : Point} (h : a ≠ b) : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
  by_contra hn
  push Not at hn
  exact h (by ext i; fin_cases i <;> simp <;> linarith [hn.1, hn.2])

lemma par {a b c : Point} (h : a ≠ b) (hc : cr a b c = 0) : ∃ r : ℝ, c = a + r • (b - a) := by
  unfold cr at hc
  rcases exists_coord h with h0 | h0
  · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i; fin_cases i
    · simp; field_simp; ring
    · simp; field_simp; linarith
  · refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
    ext i; fin_cases i
    · simp; field_simp; linarith
    · simp; field_simp; ring

lemma cr_line (a d : Point) (r s t : ℝ) : cr (a + r • d) (a + s • d) (a + t • d) = 0 := by
  simp [cr]; ring

lemma cr_trans {a b c d : Point} (h : a ≠ b) (hc : cr a b c = 0) (hd : cr a b d = 0) :
    cr a c d = 0 ∧ cr b c d = 0 := by
  obtain ⟨r, hr⟩ := par h hc
  obtain ⟨s, hs⟩ := par h hd
  have ha : a = a + (0 : ℝ) • (b - a) := by simp
  have hb : b = a + (1 : ℝ) • (b - a) := by simp
  constructor
  · have := cr_line a (b - a) 0 r s
    rwa [← ha, ← hr, ← hs] at this
  · have := cr_line a (b - a) 1 r s
    rwa [← hb, ← hr, ← hs] at this

lemma cr_of_sameRay {x y z : Point} (h : SameRay ℝ (x - y) (z - y)) : cr y x z = 0 := by
  obtain ⟨u, a, b, -, -, -, h1, h2⟩ := h.exists_eq_smul
  have e1 : x = y + a • u := by rw [← h1]; abel
  have e2 : z = y + b • u := by rw [← h2]; abel
  have := cr_line y u 0 a b
  rw [zero_smul, add_zero, ← e1, ← e2] at this
  exact this

/-- At each vertex either the angle is zero or the two opposite points are on the bisector line. -/
lemma alt {x y z p q : Point} (hz : z ≠ y) (h1 : Cnd x y z p) (h2 : Cnd x y z q) :
    cr y x z = 0 ∨ cr y p q = 0 := by
  have hz' : ‖z - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hz)
  unfold Cnd at h1 h2
  by_cases hw : ‖z - y‖ • (x - y) - ‖x - y‖ • (z - y) = 0
  · left
    have h0 := congrArg (fun v : Point => v 0) hw
    have h1 := congrArg (fun v : Point => v 1) hw
    simp at h0 h1
    have : ‖z - y‖ * cr y x z = 0 := by
      unfold cr; linear_combination (z 1 - y 1) * h0 - (z 0 - y 0) * h1
    exact (mul_eq_zero.1 this).resolve_left hz'
  · right
    set w : Point := ‖z - y‖ • (x - y) - ‖x - y‖ • (z - y)
    simp [PiLp.inner_apply, Fin.sum_univ_two] at h1 h2
    have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hw (by ext i; fin_cases i <;> simp [hn.1, hn.2])
    unfold cr
    rcases hw' with h | h
    · refine (mul_eq_zero.1 (?_ : w 0 * _ = 0)).resolve_left h
      linear_combination (q 1 - y 1) * h1 - (p 1 - y 1) * h2
    · refine (mul_eq_zero.1 (?_ : w 1 * _ = 0)).resolve_left h
      linear_combination (p 0 - y 0) * h2 - (q 0 - y 0) * h1

/-- The closed conditions satisfied by a limit pentagon. -/
def Good (L : Fin 5 → Point) : Prop :=
  ∀ v, Cnd (L (v + 4)) (L v) (L (v + 1)) (L (v + 2)) ∧ Cnd (L (v + 4)) (L v) (L (v + 1)) (L (v + 3))

lemma Good.rot {L : Fin 5 → Point} (h : Good L) (k : Fin 5) : Good fun i => L (i + k) := by
  intro v
  have := h (v + k)
  simp only [add_right_comm v k] at this
  exact this

lemma good_of_limit {P : ℕ → Fin 5 → Point} {L : Fin 5 → Point}
    (hP : ∀ n, Step (P n) (P (n + 1))) (hL : ∀ i, Tendsto (fun n => P n i) atTop (nhds (L i))) :
    Good L := by
  have lim : ∀ x y z p : Fin 5, (∀ n, Cnd (P n x) (P n y) (P n z) (P (n + 1) p)) →
      Cnd (L x) (L y) (L z) (L p) := by
    intro x y z p h
    have hp : Tendsto (fun n => P (n + 1) p) atTop (nhds (L p)) :=
      (hL p).comp (tendsto_add_atTop_nat 1)
    have t := (hp.sub (hL y)).inner (𝕜 := ℝ)
      ((((hL z).sub (hL y)).norm.smul ((hL x).sub (hL y))).sub
        (((hL x).sub (hL y)).norm.smul ((hL z).sub (hL y))))
    refine tendsto_nhds_unique t ?_
    have : (fun n => (inner ℝ (P (n + 1) p - P n y)
        (‖P n z - P n y‖ • (P n x - P n y) - ‖P n x - P n y‖ • (P n z - P n y)) : ℝ)) =
        fun _ => 0 := funext h
    rw [this]; exact tendsto_const_nhds
  intro v
  constructor
  · refine lim _ _ _ _ fun n => cnd_of_onBisector ?_
    have := (hP n (v + 2)).2
    rw [show v + 2 + 2 = v + 4 by rw [add_assoc]; rfl, show v + 2 + 3 = v by rw [add_assoc]; exact add_zero v,
      show v + 2 + 4 = v + 1 by rw [add_assoc]; rfl] at this
    exact this
  · refine lim _ _ _ _ fun n => cnd_of_onBisector ?_
    have := (hP n (v + 3)).1
    rw [show v + 3 + 2 = v by rw [add_assoc]; exact add_zero v, show v + 3 + 3 = v + 1 by rw [add_assoc]; rfl,
      show v + 3 + 1 = v + 4 by rw [add_assoc]; rfl] at this
    exact this

/-- No limit with distinct adjacent vertices has `L 0 = L 2`. -/
lemma no_skip {L : Fin 5 → Point} (hG : Good L) (hadj : ∀ i, L i ≠ L (i + 1)) (h02 : L 0 = L 2) :
    False := by
  have a01 : L 0 ≠ L 1 := hadj 0
  have a23 : L 2 ≠ L 3 := hadj 2
  have a34 : L 3 ≠ L 4 := hadj 3
  have a40 : L 4 ≠ L 0 := hadj 4
  have c3 : Cnd (L 2) (L 3) (L 4) (L 0) := (hG 3).1
  have c4 : Cnd (L 3) (L 4) (L 0) (L 2) := (hG 4).2
  have c0 : Cnd (L 4) (L 0) (L 1) (L 3) := (hG 0).2
  have c2 : Cnd (L 1) (L 2) (L 3) (L 4) := (hG 2).1
  rw [← h02] at a23 c3 c4 c2
  have r3 := ray (s := 1) a23 a34.symm one_ne_zero (by simp) c3
  have r4 := ray (s := 1) a40.symm a34 one_ne_zero (by simp) (cnd_symm c4)
  have hu : L 0 - L 3 ≠ 0 := sub_ne_zero.2 a23
  obtain ⟨r, hr, e1⟩ := r3.exists_pos_left hu (sub_ne_zero.2 a34.symm)
  obtain ⟨s, hs, e2⟩ := r4.exists_pos_left (sub_ne_zero.2 a40.symm) (sub_ne_zero.2 a34)
  set u := L 0 - L 3 with hudef
  have f1 : L 4 - L 0 = (r - 1) • u := by rw [sub_smul, e1, one_smul, hudef]; abel
  have f2 : (s * (1 - r) + r) • u = 0 := by
    have g1 : L 0 - L 4 = (1 - r) • u := by rw [← neg_sub, f1, ← neg_smul]; congr 1; ring
    have g2 : L 3 - L 4 = -(r • u) := by rw [e1]; abel
    rw [g1, g2, smul_smul] at e2
    rw [add_smul, e2]; simp
  have f3 : s * (1 - r) + r = 0 := (smul_eq_zero.1 f2).resolve_right hu
  have hr1 : 0 < r - 1 := by
    by_contra hn
    have : 0 ≤ s * (1 - r) := mul_nonneg hs.le (by linarith)
    linarith
  have q0 := ray (s := -(r - 1)⁻¹) a40 a01.symm (neg_ne_zero.2 (inv_ne_zero hr1.ne'))
    (by rw [f1, smul_smul, neg_mul, inv_mul_cancel₀ hr1.ne', hudef]; simp) c0
  have q2 := ray (s := -(r - 1)) a23.symm a01.symm (neg_ne_zero.2 hr1.ne')
    (by rw [f1, neg_smul, ← smul_neg, hudef, neg_sub]) (cnd_symm c2)
  have q := q0.trans q2.symm fun h => absurd h (sub_ne_zero.2 a01.symm)
  obtain ⟨k, hk, e3⟩ := q.exists_pos_left (sub_ne_zero.2 a40) (sub_ne_zero.2 a23.symm)
  rw [f1, smul_smul] at e3
  have e4 : (k * (r - 1) + 1) • u = 0 := by rw [add_smul, e3, one_smul, hudef]; abel
  have := (smul_eq_zero.1 e4).resolve_right hu
  have : 0 < k * (r - 1) := mul_pos hk hr1
  linarith

lemma cr_perm {a b c : Point} (h : cr a b c = 0) :
    cr a c b = 0 ∧ cr b a c = 0 ∧ cr b c a = 0 ∧ cr c a b = 0 ∧ cr c b a = 0 := by
  unfold cr at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma all_collinear {L : Fin 5 → Point} (hG : Good L) (hinj : ∀ i j, i ≠ j → L i ≠ L j) :
    cr (L 0) (L 1) (L 2) = 0 ∧ cr (L 0) (L 1) (L 3) = 0 ∧ cr (L 0) (L 1) (L 4) = 0 := by
  let c : Fin 5 → Fin 5 → Fin 5 → Prop := fun i j k => cr (L i) (L j) (L k) = 0
  have pm : ∀ i j k, c i j k → c i k j ∧ c j i k ∧ c j k i ∧ c k i j ∧ c k j i :=
    fun i j k h => cr_perm h
  have tr : ∀ i j k l, i ≠ j → c i j k → c i j l → c i k l ∧ c j k l :=
    fun i j k l h h1 h2 => cr_trans (hinj i j h) h1 h2
  have g0 : c 0 4 1 ∨ c 0 2 3 := alt (hinj _ _ (by decide)) (hG 0).1 (hG 0).2
  have g1 : c 1 0 2 ∨ c 1 3 4 := alt (hinj _ _ (by decide)) (hG 1).1 (hG 1).2
  have g2 : c 2 1 3 ∨ c 2 4 0 := alt (hinj _ _ (by decide)) (hG 2).1 (hG 2).2
  have g3 : c 3 2 4 ∨ c 3 0 1 := alt (hinj _ _ (by decide)) (hG 3).1 (hG 3).2
  have g4 : c 4 3 0 ∨ c 4 1 2 := alt (hinj _ _ (by decide)) (hG 4).1 (hG 4).2
  have g0' : c 0 1 4 ∨ c 0 2 3 := g0.imp (fun h => (pm _ _ _ h).1) id
  have g1' : c 0 1 2 ∨ c 1 3 4 := g1.imp (fun h => (pm _ _ _ h).2.1) id
  have g2' : c 1 2 3 ∨ c 0 2 4 := g2.imp (fun h => (pm _ _ _ h).2.1) (fun h => (pm _ _ _ h).2.2.2.1)
  have g3' : c 2 3 4 ∨ c 0 1 3 := g3.imp (fun h => (pm _ _ _ h).2.1) (fun h => (pm _ _ _ h).2.2.1)
  have g4' : c 0 3 4 ∨ c 1 2 4 := g4.imp (fun h => (pm _ _ _ h).2.2.2.2) (fun h => (pm _ _ _ h).2.2.1)
  -- the ten triples, with the exchange rule written out on sorted triples
  have ex : ∀ i j k l, i < j → j < k → k < l →
      (c i j k → c i j l → c i k l ∧ c j k l) ∧ (c i j k → c i k l → c i j l ∧ c j k l) ∧
      (c i j k → c j k l → c i j l ∧ c i k l) ∧ (c i j l → c i k l → c i j k ∧ c j k l) ∧
      (c i j l → c j k l → c i j k ∧ c i k l) ∧ (c i k l → c j k l → c i j k ∧ c i j l) := by
    intro i j k l hij hjk hkl
    have n1 := hij.ne; have n2 := hjk.ne; have n3 := hkl.ne
    have n4 := (hij.trans hjk).ne; have n5 := (hjk.trans hkl).ne
    have n6 := ((hij.trans hjk).trans hkl).ne
    refine ⟨fun h h' => tr _ _ _ _ n1 h h', fun h h' => ?_, fun h h' => ?_, fun h h' => ?_,
      fun h h' => ?_, fun h h' => ?_⟩
    · have := tr i k j l n4 (pm _ _ _ h).1 h'
      exact ⟨this.1, (pm _ _ _ this.2).2.1⟩
    · have := tr j k i l n2 (pm _ _ _ h).2.2.1 h'
      exact ⟨(pm _ _ _ this.1).2.1, (pm _ _ _ this.2).2.1⟩
    · have := tr i l j k n6 (pm _ _ _ h).1 (pm _ _ _ h').1
      exact ⟨this.1, (pm _ _ _ this.2).2.2.1⟩
    · have := tr j l i k n5 (pm _ _ _ h).2.2.1 (pm _ _ _ h').1
      exact ⟨(pm _ _ _ this.1).2.1, (pm _ _ _ this.2).2.2.1⟩
    · have := tr k l i j n3 (pm _ _ _ h).2.2.1 (pm _ _ _ h').2.2.1
      exact ⟨(pm _ _ _ this.1).2.2.1, (pm _ _ _ this.2).2.2.1⟩
  have e1 := ex 0 1 2 3 (by decide) (by decide) (by decide)
  have e2 := ex 0 1 2 4 (by decide) (by decide) (by decide)
  have e3 := ex 0 1 3 4 (by decide) (by decide) (by decide)
  have e4 := ex 0 2 3 4 (by decide) (by decide) (by decide)
  have e5 := ex 1 2 3 4 (by decide) (by decide) (by decide)
  change c 0 1 2 ∧ c 0 1 3 ∧ c 0 1 4
  clear ex tr pm g0 g1 g2 g3 g4 hG hinj
  generalize c 0 1 2 = p012 at *
  generalize c 0 1 3 = p013 at *
  generalize c 0 1 4 = p014 at *
  generalize c 0 2 3 = p023 at *
  generalize c 0 2 4 = p024 at *
  generalize c 0 3 4 = p034 at *
  generalize c 1 2 3 = p123 at *
  generalize c 1 2 4 = p124 at *
  generalize c 1 3 4 = p134 at *
  generalize c 2 3 4 = p234 at *
  clear c
  rcases g0' with h0 | h0 <;> rcases g1' with h1 | h1 <;> rcases g2' with h2 | h2 <;>
    rcases g3' with h3 | h3 <;> rcases g4' with h4 | h4 <;> simp_all

lemma adjacent {L : Fin 5 → Point} (hG : Good L) : ∃ i, L i = L (i + 1) := by
  by_contra hadj
  push Not at hadj
  have hskip : ∀ i, L i ≠ L (i + 2) := by
    intro i h
    refine no_skip (hG.rot i) (fun j => ?_) ?_
    · have := hadj (j + i)
      rwa [add_right_comm] at this
    · simpa [add_comm] using h
  have hinj : ∀ i j, i ≠ j → L i ≠ L j := by
    have key : ∀ i j : Fin 5, i ≠ j → j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 := by decide
    intro i j hij
    rcases key i j hij with h | h | h | h
    · rw [h]; exact hadj i
    · rw [h]; exact (hadj j).symm
    · rw [h]; exact hskip i
    · rw [h]; exact (hskip j).symm
  obtain ⟨h2, h3, h4⟩ := all_collinear hG hinj
  have h01 := hinj 0 1 (by decide)
  have ht : ∀ i, ∃ t : ℝ, L i = L 0 + t • (L 1 - L 0) := by
    intro i
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact par h01 h2
    · exact par h01 h3
    · exact par h01 h4
  choose t ht using ht
  have hd : L 1 - L 0 ≠ 0 := sub_ne_zero.2 h01.symm
  have hdiff : ∀ i j, L i - L j = (t i - t j) • (L 1 - L 0) := by
    intro i j
    rw [ht i, ht j, sub_smul]; simp
  have htne : ∀ i j, i ≠ j → t i - t j ≠ 0 := by
    intro i j hij h
    have := hdiff i j
    rw [h, zero_smul] at this
    exact hinj i j hij (sub_eq_zero.1 this)
  have hpos : ∀ v, 0 < (t (v + 4) - t v) * (t (v + 1) - t v) := by
    intro v
    have n4 : v + 4 ≠ v := by revert v; decide
    have n1 : v + 1 ≠ v := by revert v; decide
    have n2 : v + 2 ≠ v := by revert v; decide
    have hr := ray (s := (t (v + 2) - t v) / (t (v + 4) - t v)) (hinj _ _ n4) (hinj _ _ n1)
      (div_ne_zero (htne _ _ n2) (htne _ _ n4))
      (by rw [hdiff (v + 2) v, hdiff (v + 4) v, smul_smul, div_mul_cancel₀ _ (htne _ _ n4)]) (hG v).1
    rw [hdiff (v + 4) v, hdiff (v + 1) v] at hr
    obtain ⟨k, hk, e⟩ := hr.exists_pos_left (smul_ne_zero (htne _ _ n4) hd)
      (smul_ne_zero (htne _ _ n1) hd)
    rw [smul_smul] at e
    have e' : k * (t (v + 4) - t v) = t (v + 1) - t v := by
      have : (k * (t (v + 4) - t v) - (t (v + 1) - t v)) • (L 1 - L 0) = 0 := by
        rw [sub_smul, e, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hd)
    rw [← e']
    have := htne _ _ n4
    have h2 : 0 < (t (v + 4) - t v) ^ 2 := by positivity
    nlinarith
  have p0 : 0 < (t 4 - t 0) * (t 1 - t 0) := hpos 0
  have p1 : 0 < (t 0 - t 1) * (t 2 - t 1) := hpos 1
  have p2 : 0 < (t 1 - t 2) * (t 3 - t 2) := hpos 2
  have p3 : 0 < (t 2 - t 3) * (t 4 - t 3) := hpos 3
  have p4 : 0 < (t 3 - t 4) * (t 0 - t 4) := hpos 4
  have hp := mul_pos (mul_pos (mul_pos (mul_pos p0 p1) p2) p3) p4
  have hn : (t 4 - t 0) * (t 1 - t 0) * ((t 0 - t 1) * (t 2 - t 1)) * ((t 1 - t 2) * (t 3 - t 2)) *
      ((t 2 - t 3) * (t 4 - t 3)) * ((t 3 - t 4) * (t 0 - t 4)) =
      -((t 1 - t 0) * (t 2 - t 1) * (t 3 - t 2) * (t 4 - t 3) * (t 0 - t 4)) ^ 2 := by ring
  rw [hn] at hp
  linarith [sq_nonneg ((t 1 - t 0) * (t 2 - t 1) * (t 3 - t 2) * (t 4 - t 3) * (t 0 - t 4))]

lemma cr_self (a b : Point) : cr a a b = 0 ∧ cr a b a = 0 ∧ cr a b b = 0 := by
  unfold cr; refine ⟨?_, ?_, ?_⟩ <;> ring

lemma collinear0 {L : Fin 5 → Point} (hG : Good L) (h01 : L 0 = L 1) :
    Collinear ℝ (Set.range L) ∨ L 3 = L 0 := by
  by_cases h30 : L 3 = L 0
  · exact Or.inr h30
  left
  have c2 : Cnd (L 1) (L 2) (L 3) (L 0) := (hG 2).2
  have c4 : Cnd (L 3) (L 4) (L 0) (L 1) := (hG 4).1
  rw [← h01] at c2 c4
  have h2 : cr (L 0) (L 3) (L 2) = 0 := by
    by_cases e1 : L 0 = L 2
    · rw [← e1]; exact (cr_self _ _).2.1
    by_cases e2 : L 3 = L 2
    · rw [← e2]; exact (cr_self _ _).2.2
    exact (cr_perm (cr_of_sameRay (ray (s := 1) e1 e2 one_ne_zero (by simp) c2))).2.2.1
  have h4 : cr (L 0) (L 3) (L 4) = 0 := by
    by_cases e1 : L 0 = L 4
    · rw [← e1]; exact (cr_self _ _).2.1
    by_cases e2 : L 3 = L 4
    · rw [← e2]; exact (cr_self _ _).2.2
    exact (cr_perm (cr_of_sameRay (ray (s := 1) e1 e2 one_ne_zero (by simp) (cnd_symm c4)))).2.2.1
  rw [collinear_iff_of_mem (Set.mem_range_self (0 : Fin 5))]
  refine ⟨L 3 - L 0, ?_⟩
  have hne : L 0 ≠ L 3 := Ne.symm h30
  have pp : ∀ c, cr (L 0) (L 3) c = 0 → ∃ r : ℝ, c = r • (L 3 - L 0) +ᵥ L 0 := by
    intro c hc
    obtain ⟨r, hr⟩ := par hne hc
    exact ⟨r, by rw [vadd_eq_add, add_comm]; exact hr⟩
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact pp _ (cr_self _ _).2.1
  · exact pp _ (by simp only [Fin.mk_one, ← h01]; exact (cr_self _ _).2.1)
  · exact pp _ h2
  · exact pp _ (cr_self _ _).2.2
  · exact pp _ h4

end Pentagon473957

open Pentagon473957 in
theorem OMA.solution : type_of% @OMA.S_mo_473957_c2.main := by
  intro P L hP hL
  have hG := good_of_limit hP hL
  obtain ⟨i, hi⟩ := adjacent hG
  refine ⟨i, hi, ?_⟩
  have h := collinear0 (hG.rot i) (by simpa [add_comm] using hi)
  have hr : Set.range (fun j => L (j + i)) = Set.range L :=
    (Equiv.addRight i).surjective.range_comp L
  rw [hr] at h
  simpa [add_comm] using h
