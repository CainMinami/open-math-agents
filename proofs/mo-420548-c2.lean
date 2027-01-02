import OMAStatements.S_mo_420548_c2
import Mathlib

/-!
Proof of mo-420548-c2. Source of the argument: own work, for https://mathoverflow.net/questions/420548

That septic polynomials with monodromy group PSL(3,2) = PSL(2,7) exist is classical (P. Mueller, Primitive monodromy
groups of polynomials, https://ypfmde.github.io/Papers/mon.pdf); the idea of pulling back a cover of the line along a
double cover E -> P^1 appears in a comment of the thread. Nothing is quoted: all steps are proved below.

Outline.
1. Identities: branchCubic(septic(x)) = (septic'(x)/7)^2 nonic(x), and the factorization of septic(X) - conj(Y) into
   a cubic and a quartic. Over an algebraically closed field the two equations for (p, r) can be solved.
2. Galois group over k(t). The cubic factor defines an incidence between the seven roots of septic = t and the seven
   roots of its conjugate. A Galois element of order seven makes the incidence circulant; linear relations between the
   roots exclude arithmetic progressions, so it is the Fano plane and the Galois group lies in its automorphism
   group, identified with PSL(2,7) by an explicit action. It is not contained in the group of order 21 since a double
   root of septic - c forces even ramification. Passing to K = k(t,y) keeps all squares, hence the whole group.
3. Ramification: every place has an explicit local parameter on the affine charts of y^2 = q(t) and w^2 = h(x).
-/


namespace Grp
open Matrix

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)

def om : ZMod 7 → ZMod 7 := ![0,2,1,6,4,5,3]
def act (a b c d i : ZMod 7) : ZMod 7 :=
  if c = 0 then a*a*i + a*b else a*c^5 + om (c*c*(i + d*c^5))
def inc0 (m : ZMod 7) : Prop := m = 1 ∨ m = 2 ∨ m = 4
instance : DecidablePred inc0 := fun m => by unfold inc0; infer_instance
def inc (i j : ZMod 7) : Prop := inc0 (i - j)
instance (i j : ZMod 7) : Decidable (inc i j) := by unfold inc; infer_instance
def third (i j : ZMod 7) : ZMod 7 :=
  (![![0, 3, 6, 1, 5, 4, 2], ![3, 1, 4, 0, 2, 6, 5], ![6, 4, 2, 5, 1, 3, 0], ![1, 0, 5, 3, 6, 2, 4], ![5, 2, 1, 6, 4, 0, 3], ![4, 6, 3, 2, 0, 5, 1], ![2, 5, 0, 4, 3, 1, 6]] : Fin 7 → Fin 7 → Fin 7) i j
def tbl (i j : ZMod 7) : ZMod 7 × ZMod 7 × ZMod 7 × ZMod 7 :=
  (![![(1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1)], ![(1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (0, 2, 3, 0), (2, 1, 2, 5), (3, 4, 1, 4)], ![(1, 0, 0, 1), (0, 6, 1, 0), (1, 0, 0, 1), (6, 3, 3, 4), (4, 0, 0, 2), (5, 2, 2, 1), (1, 0, 0, 1)], ![(1, 0, 0, 1), (1, 0, 0, 1), (4, 6, 3, 3), (1, 0, 0, 1), (1, 1, 2, 3), (4, 1, 2, 6), (3, 2, 2, 4)], ![(1, 0, 0, 1), (5, 0, 0, 3), (0, 3, 2, 0), (1, 6, 3, 5), (1, 0, 0, 1), (1, 0, 0, 1), (4, 2, 1, 6)], ![(1, 0, 0, 1), (6, 2, 2, 2), (2, 2, 1, 5), (6, 4, 1, 2), (1, 0, 0, 1), (1, 0, 0, 1), (1, 2, 1, 3)], ![(1, 0, 0, 1), (3, 3, 3, 1), (1, 0, 0, 1), (5, 3, 3, 2), (5, 4, 1, 1), (2, 6, 3, 6), (1, 0, 0, 1)]] : Fin 7 → Fin 7 → (Fin 7 × Fin 7 × Fin 7 × Fin 7)) i j

theorem entry_cases (a b c d : ZMod 7) (h : a*d - b*c = 1) :
    (c = 0 ∧ a ≠ 0 ∧ d = a^5) ∨ (c ≠ 0 ∧ b = (a*d-1)*c^5) := by
  by_cases hc : c = 0
  · subst hc
    left
    have h' : a * d = 1 := by simpa using h
    have : ∀ a d : ZMod 7, a * d = 1 → a ≠ 0 ∧ d = a^5 := by decide
    exact ⟨rfl, this a d h'⟩
  · right
    refine ⟨hc, ?_⟩
    have h6 : ∀ c : ZMod 7, c ≠ 0 → c * c^5 = 1 := by decide
    have := h6 c hc
    linear_combination (-b) * this - c^5 * h

theorem act_u0 : ∀ a b i : ZMod 7, a ≠ 0 → act (a+0) (b+a^5) 0 (a^5) i = act a b 0 (a^5) i + 1 := by decide
theorem act_u1 : ∀ a c d i : ZMod 7, c ≠ 0 → act (a+c) 0 c d i = act a 0 c d i + 1 := by decide
theorem act_w0 : ∀ a b i : ZMod 7, a ≠ 0 → act 0 (-a^5) a b i = om (act a b 0 (a^5) i) := by decide
theorem act_w1 : ∀ a c d i : ZMod 7, c ≠ 0 → act (-c) (-d) a ((a*d-1)*c^5) i = om (act a 0 c d i) := by decide

theorem act_b (a b b' c d i : ZMod 7) (hc : c ≠ 0) : act a b c d i = act a b' c d i := by
  simp [act, hc]

theorem act_u (a b c d i : ZMod 7) (h : a*d - b*c = 1) :
    act (a+c) (b+d) c d i = act a b c d i + 1 := by
  rcases entry_cases a b c d h with ⟨rfl, ha, rfl⟩ | ⟨hc, hb⟩
  · exact act_u0 a b i ha
  · rw [act_b _ _ 0 _ _ _ hc, act_b a b 0 _ _ _ hc]; exact act_u1 a c d i hc
theorem act_w (a b c d i : ZMod 7) (h : a*d - b*c = 1) :
    act (-c) (-d) a b i = om (act a b c d i) := by
  rcases entry_cases a b c d h with ⟨rfl, ha, rfl⟩ | ⟨hc, rfl⟩
  · simpa using act_w0 a b i ha
  · rw [act_b a _ 0 _ _ _ hc]; exact act_w1 a c d i hc

def uu (x : ZMod 7) : SL := ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩
def ll (x : ZMod 7) : SL := ⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two]⟩
def ww : SL := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

theorem mul_e (g h : SL) (i j : Fin 2) : (g*h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  change (↑(g*h) : Matrix (Fin 2) (Fin 2) (ZMod 7)) i j = _
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
@[local simp] theorem uu00 (x) : uu x 0 0 = 1 := rfl
@[local simp] theorem uu01 (x) : uu x 0 1 = x := rfl
@[local simp] theorem uu10 (x) : uu x 1 0 = 0 := rfl
@[local simp] theorem uu11 (x) : uu x 1 1 = 1 := rfl
@[local simp] theorem ll00 (x) : ll x 0 0 = 1 := rfl
@[local simp] theorem ll01 (x) : ll x 0 1 = 0 := rfl
@[local simp] theorem ll10 (x) : ll x 1 0 = x := rfl
@[local simp] theorem ll11 (x) : ll x 1 1 = 1 := rfl
@[local simp] theorem ww00 : ww 0 0 = 0 := rfl
@[local simp] theorem ww01 : ww 0 1 = -1 := rfl
@[local simp] theorem ww10 : ww 1 0 = 1 := rfl
@[local simp] theorem ww11 : ww 1 1 = 0 := rfl

theorem det_eq (g : SL) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.det_coe; rwa [Matrix.det_fin_two] at this

def A (g : SL) (i : ZMod 7) : ZMod 7 := act (g 0 0) (g 0 1) (g 1 0) (g 1 1) i

theorem A_uu (g : SL) (i) : A (uu 1 * g) i = A g i + 1 := by
  have := act_u _ _ _ _ i (det_eq g)
  simpa [A, mul_e] using this
theorem A_ww (g : SL) (i) : A (ww * g) i = om (A g i) := by
  have := act_w _ _ _ _ i (det_eq g)
  simpa [A, mul_e] using this
theorem A_one (i) : A 1 i = i := by simp [A, act]

theorem sl_ext (g h : SL) (h1 : g 0 0 = h 0 0) (h2 : g 0 1 = h 0 1) (h3 : g 1 0 = h 1 0) (h4 : g 1 1 = h 1 1) : g = h := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

theorem gen2 (S : Submonoid SL) (hu : ∀ x, uu x ∈ S) (hl : ∀ x, ll x ∈ S) : S = ⊤ := by
  have key : ∀ g : SL, g 1 0 ≠ 0 → g ∈ S := by
    intro g hc
    have hd := det_eq g
    have h6 : ∀ c : ZMod 7, c ≠ 0 → c * c^5 = 1 := by decide
    have h6' := h6 _ hc
    have : g = uu ((g 0 0 - 1) * (g 1 0)^5) * ll (g 1 0) * uu ((g 1 1 - 1) * (g 1 0)^5) := by
      apply sl_ext <;> simp [mul_e]
      · linear_combination (1 - g 0 0) * h6'
      · linear_combination (- g 0 1 - (g 0 0 - 1) * (g 1 1 - 1) * (g 1 0)^5) * h6' - (g 1 0)^5 * hd
      · linear_combination (1 - g 1 1) * h6'
    rw [this]
    exact S.mul_mem (S.mul_mem (hu _) (hl _)) (hu _)
  rw [eq_top_iff]
  intro g _
  by_cases hc : g 1 0 = 0
  · have h1 : ll 1 * g ∈ S := by
      apply key
      have hd := det_eq g
      simp [mul_e, hc]
      intro h0
      rw [h0, hc] at hd; simp at hd; exact absurd hd (by decide)
    have : g = ll (-1) * (ll 1 * g) := by
      apply sl_ext <;> simp [mul_e]
    rw [this]; exact S.mul_mem (hl _) h1
  · exact key g hc

theorem uu_pow (n : ℕ) : uu 1 ^ n = uu n := by
  induction n with
  | zero => rw [pow_zero]; apply sl_ext <;> simp
  | succ n ih => rw [pow_succ, ih]; apply sl_ext <;> simp [mul_e]; ring

theorem gen1 (S : Submonoid SL) (hu : uu 1 ∈ S) (hw : ww ∈ S) : S = ⊤ := by
  have hu' : ∀ x, uu x ∈ S := by
    intro x
    have := S.pow_mem hu x.val
    rwa [uu_pow, ZMod.natCast_zmod_val] at this
  apply gen2 S hu'
  intro x
  have : ll x = ww * uu (-x) * (ww * ww * ww) := by
    apply sl_ext <;> simp [mul_e]
  rw [this]
  exact S.mul_mem (S.mul_mem hw (hu' _)) (S.mul_mem (S.mul_mem hw hw) hw)

theorem A_mul (g h : SL) (i) : A (g * h) i = A g (A h i) := by
  let S : Submonoid SL :=
    { carrier := {g | ∀ h i, A (g * h) i = A g (A h i)}
      one_mem' := by intro h i; rw [one_mul, A_one]
      mul_mem' := by
        intro a b ha hb h i
        rw [mul_assoc, ha, hb, ha] }
  have hS : S = ⊤ := by
    apply gen1
    · intro h i
      have := A_uu 1 (A h i)
      rw [mul_one, A_one] at this
      rw [A_uu, this]
    · intro h i
      have := A_ww 1 (A h i)
      rw [mul_one, A_one] at this
      rw [A_ww, this]
  have : g ∈ S := by rw [hS]; trivial
  exact this h i

theorem A_uu0 (x : ZMod 7) : A (uu x) 0 = x := by simp [A, act]

def rho : SL →* Equiv.Perm (ZMod 7) :=
  MonoidHom.toHomPerm
    { toFun := fun g => (A g : Function.End (ZMod 7))
      map_one' := by funext i; exact A_one i
      map_mul' := by intro g h; funext i; exact A_mul g h i }

theorem rho_apply (g : SL) (i) : rho g i = A g i := rfl

theorem ker_rho : rho.ker = Subgroup.center SL := by
  ext g
  rw [MonoidHom.mem_ker, Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · intro h
    have h1 : ∀ i, A g i = i := fun i => by rw [← rho_apply, h]; rfl
    have hd := det_eq g
    rcases entry_cases _ _ _ _ hd with ⟨hc, ha, hdd⟩ | ⟨hc, hb⟩
    · have k : ∀ a b : ZMod 7, a ≠ 0 → act a b 0 (a^5) 0 = 0 → act a b 0 (a^5) 1 = 1 → b = 0 ∧ a^5 = a ∧ a^2 = 1 := by decide
      have e0 := h1 0
      have e1 := h1 1
      unfold A at e0 e1
      rw [hc, hdd] at e0 e1
      obtain ⟨k1, k2, k3⟩ := k _ _ ha e0 e1
      refine ⟨g 0 0, by simpa using k3, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [k1, hc, hdd, k2]
    · exfalso
      have k : ∀ a c d : ZMod 7, c ≠ 0 → ¬ (∀ i, act a 0 c d i = i) := by decide
      apply k (g 0 0) _ (g 1 1) hc
      intro i
      rw [act_b _ 0 (g 0 1) _ _ _ hc]; exact h1 i
  · rintro ⟨r, hr, hg⟩
    have e00 : g 0 0 = r := by rw [← hg]; simp
    have e01 : g 0 1 = 0 := by rw [← hg]; simp
    have e10 : g 1 0 = 0 := by rw [← hg]; simp
    have hr' : r ^ 2 = 1 := by simpa using hr
    ext1 i
    rw [rho_apply, A, e00, e01, e10]
    simp [act]
    linear_combination i * hr'

noncomputable def pslEquiv : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7) ≃* rho.range :=
  (QuotientGroup.quotientMulEquivOfEq ker_rho.symm).trans (QuotientGroup.quotientKerEquivRange rho)

theorem third_inc : ∀ i j : ZMod 7, i ≠ j → ∃ n, inc i n ∧ inc j n ∧ inc (third i j) n ∧ third i j ≠ i ∧ third i j ≠ j := by decide
theorem third_uniq : ∀ n i j w : ZMod 7, inc i n → inc j n → inc w n → i ≠ j → w ≠ i → w ≠ j → w = third i j := by decide
theorem third_u : ∀ i j : ZMod 7, third (i+1) (j+1) = third i j + 1 := by decide
theorem third_w : ∀ i j : ZMod 7, i ≠ j → third (om i) (om j) = om (third i j) := by decide
theorem om_inj : ∀ i j : ZMod 7, om i = om j → i = j := by decide

theorem third_A (g : SL) : ∀ i j, i ≠ j → third (A g i) (A g j) = A g (third i j) := by
  let S : Submonoid SL :=
    { carrier := {g | ∀ i j, i ≠ j → third (A g i) (A g j) = A g (third i j)}
      one_mem' := by intro i j _; simp [A_one]
      mul_mem' := by
        intro a b ha hb i j hij
        rw [A_mul, A_mul, A_mul, ha (A b i) (A b j) (fun h => hij ((rho b).injective h)), hb _ _ hij] }
  have hS : S = ⊤ := by
    apply gen1
    · intro i j _
      have h (i) : A (uu 1) i = i + 1 := by have := A_uu 1 i; rwa [mul_one, A_one] at this
      rw [h, h, h, third_u]
    · intro i j hij
      have h (i) : A (ww) i = om i := by have := A_ww 1 i; rwa [mul_one, A_one] at this
      rw [h, h, h, third_w _ _ hij]
  have : g ∈ S := by rw [hS]; trivial
  exact this

theorem tbl_spec : ∀ j k : ZMod 7, j ≠ 0 → k ≠ 0 → k ≠ j → k ≠ third 0 j →
    (tbl j k).1 * (tbl j k).2.2.2 - (tbl j k).2.1 * (tbl j k).2.2.1 = 1 ∧
    act (tbl j k).1 (tbl j k).2.1 (tbl j k).2.2.1 (tbl j k).2.2.2 0 = 0 ∧
    act (tbl j k).1 (tbl j k).2.1 (tbl j k).2.2.1 (tbl j k).2.2.2 1 = j ∧
    act (tbl j k).1 (tbl j k).2.1 (tbl j k).2.2.1 (tbl j k).2.2.2 2 = k := by decide

theorem tbl_spec' (j k : ZMod 7) (h1 : j ≠ 0) (h2 : k ≠ 0) (h3 : k ≠ j) (h4 : k ≠ third 0 j) :
    ∃ m : SL, A m 0 = 0 ∧ A m 1 = j ∧ A m 2 = k := by
  obtain ⟨t1, t2, t3, t4⟩ := tbl_spec j k h1 h2 h3 h4
  generalize tbl j k = q at t1 t2 t3 t4
  obtain ⟨a, b, c, d⟩ := q
  exact ⟨⟨!![a, b; c, d], by rw [Matrix.det_fin_two]; exact t1⟩, t2, t3, t4⟩

set_option maxHeartbeats 1000000 in
theorem mem_range_of_inc (g h : Equiv.Perm (ZMod 7)) (H : ∀ i j, inc (g i) (h j) ↔ inc i j) :
    g ∈ rho.range := by
  have hT : ∀ i j, i ≠ j → third (g i) (g j) = g (third i j) := by
    intro i j hij
    obtain ⟨n, h1, h2, h3, h4, h5⟩ := third_inc i j hij
    symm
    exact third_uniq (h n) _ _ _ ((H _ _).2 h1) ((H _ _).2 h2) ((H _ _).2 h3)
      (fun e => hij (g.injective e)) (fun e => h4 (g.injective e)) (fun e => h5 (g.injective e))
  have hu (i x) : A (uu x) i = i + x := by
    simp [A, act]
  have ht : ∀ s i j : ZMod 7, third (i+s) (j+s) = third i j + s := by decide
  have e3 : third 0 1 = 3 := by decide
  have h01 : g 1 - g 0 ≠ 0 := fun e => absurd (g.injective (sub_eq_zero.1 e)) (by decide)
  have h02 : g 2 - g 0 ≠ 0 := fun e => absurd (g.injective (sub_eq_zero.1 e)) (by decide)
  have h12 : g 2 - g 0 ≠ g 1 - g 0 := fun e => absurd (g.injective (sub_left_inj.1 e)) (by decide)
  have h3 : g 2 - g 0 ≠ third 0 (g 1 - g 0) := by
    intro e
    have := ht (g 0) 0 (g 1 - g 0)
    rw [← e, zero_add, sub_add_cancel, sub_add_cancel, hT 0 1 (by decide), e3] at this
    exact absurd (g.injective this) (by decide)
  obtain ⟨m, m0, m1, m2⟩ := tbl_spec' _ _ h01 h02 h12 h3
  refine ⟨uu (g 0) * m, ?_⟩
  have n0 : A (uu (g 0) * m) 0 = g 0 := by rw [A_mul, hu, m0, zero_add]
  have n1 : A (uu (g 0) * m) 1 = g 1 := by rw [A_mul, hu, m1, sub_add_cancel]
  have n2 : A (uu (g 0) * m) 2 = g 2 := by rw [A_mul, hu, m2, sub_add_cancel]
  have n3 : A (uu (g 0) * m) 3 = g 3 := by
    have := third_A (uu (g 0) * m) 0 1 (by decide)
    rw [n0, n1, hT 0 1 (by decide), e3] at this; exact this.symm
  have n6 : A (uu (g 0) * m) 6 = g 6 := by
    have := third_A (uu (g 0) * m) 0 2 (by decide)
    rw [n0, n2, hT 0 2 (by decide), show third 0 2 = 6 by decide] at this; exact this.symm
  have n4 : A (uu (g 0) * m) 4 = g 4 := by
    have := third_A (uu (g 0) * m) 1 2 (by decide)
    rw [n1, n2, hT 1 2 (by decide), show third 1 2 = 4 by decide] at this; exact this.symm
  have n5 : A (uu (g 0) * m) 5 = g 5 := by
    have := third_A (uu (g 0) * m) 2 3 (by decide)
    rw [n2, n3, hT 2 3 (by decide), show third 2 3 = 5 by decide] at this; exact this.symm
  ext1 i
  rw [rho_apply]
  have hi : ∀ i : ZMod 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
  rcases hi i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n0
  · exact n1
  · exact n2
  · exact n3
  · exact n4
  · exact n5
  · exact n6

theorem full_of_even (G G' : Subgroup (Equiv.Perm (ZMod 7))) (hG : G ≤ rho.range)
    (h1 : Equiv.addRight (1 : ZMod 7) ∈ G) (h2 : 2 ∣ Nat.card G)
    (hle : G' ≤ G) (hsq : ∀ g ∈ G, g * g ∈ G') : G' = rho.range := by
  apply le_antisymm (hle.trans hG)
  have hu1 : rho (uu 1) = Equiv.addRight (1 : ZMod 7) := by
    ext1 i; rw [rho_apply]; simp [A, act]
  have hu : ∀ x, uu x ∈ G.comap rho := by
    intro x
    have h : uu 1 ∈ G.comap rho := by rw [Subgroup.mem_comap, hu1]; exact h1
    have := (G.comap rho).pow_mem h x.val
    rwa [uu_pow, ZMod.natCast_zmod_val] at this
  obtain ⟨⟨τ, hτ⟩, hord⟩ := exists_prime_orderOf_dvd_card' 2 h2
  obtain ⟨m, hm⟩ := hG hτ
  have hτ1 : τ ≠ 1 := by
    intro h
    have : (⟨τ, hτ⟩ : G) = 1 := Subtype.ext h
    rw [this, orderOf_one] at hord; omega
  have hτ2 : τ * τ = 1 := by
    have := pow_orderOf_eq_one (⟨τ, hτ⟩ : G)
    rw [hord, pow_two] at this
    exact congrArg Subtype.val this
  have hmG : m ∈ G.comap rho := by rw [Subgroup.mem_comap, hm]; exact hτ
  have hd := det_eq m
  have hc : m 1 0 ≠ 0 := by
    intro hc
    rcases entry_cases _ _ _ _ hd with ⟨_, ha, hdd⟩ | ⟨hc', _⟩
    swap
    · exact hc' hc
    have k : ∀ a b : ZMod 7, a ≠ 0 → (∀ i, act a b 0 (a^5) (act a b 0 (a^5) i) = i) → ∀ i, act a b 0 (a^5) i = i := by decide
    apply hτ1
    have hA : ∀ i, τ i = act (m 0 0) (m 0 1) 0 ((m 0 0)^5) i := by
      intro i; rw [← hm, rho_apply, A, hc, hdd]
    ext1 i
    rw [hA]
    apply k _ _ ha
    intro i
    rw [← hA, ← hA]
    exact congrArg (fun e : Equiv.Perm (ZMod 7) => e i) hτ2
  have hl : ∀ x, ll x ∈ G.comap rho := by
    intro y
    have hn : uu (-(m 0 0) * (m 1 0)^5) * m ∈ G.comap rho := Subgroup.mul_mem _ (hu _) hmG
    have e : ll y * (uu (-(m 0 0) * (m 1 0)^5) * m) = (uu (-(m 0 0) * (m 1 0)^5) * m) * uu (-y * (m 1 0)^4) := by
      rcases entry_cases _ _ _ _ hd with ⟨hc', _⟩ | ⟨_, hb⟩
      · exact absurd hc' hc
      have k1 : ∀ a c : ZMod 7, c ≠ 0 → a + -(a * c^5*c) = 0 := by decide
      have k2 : ∀ a c d y : ZMod 7, c ≠ 0 → y * ((a*d-1)*c^5 + -(a*c^5*d)) + d = -(c * (y*c^4)) + d := by decide
      have := k1 (m 0 0) _ hc
      have := k2 (m 0 0) _ (m 1 1) y hc
      apply sl_ext <;> simp [mul_e, hb, *]
    have : ll y = (uu (-(m 0 0) * (m 1 0)^5) * m) * uu (-y * (m 1 0)^4) * (uu (-(m 0 0) * (m 1 0)^5) * m)⁻¹ := by
      rw [← e, mul_inv_cancel_right]
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hn (hu _)) (Subgroup.inv_mem _ hn)
  have hS : (G'.comap rho).toSubmonoid = ⊤ := by
    apply gen2
    · intro x
      have : uu x = uu (4*x) * uu (4*x) := by
        have : ∀ x : ZMod 7, x = 4*x+4*x := by decide
        apply sl_ext <;> simp [mul_e]
        exact this x
      change rho (uu x) ∈ G'
      rw [this, map_mul]; exact hsq _ (hu _)
    · intro x
      have : ll x = ll (4*x) * ll (4*x) := by
        have : ∀ x : ZMod 7, x = 4*x+4*x := by decide
        apply sl_ext <;> simp [mul_e]
        exact this x
      change rho (ll x) ∈ G'
      rw [this, map_mul]; exact hsq _ (hl _)
  rintro _ ⟨g, rfl⟩
  have : g ∈ (G'.comap rho).toSubmonoid := by rw [hS]; trivial
  exact this

theorem two_dvd_psl : 2 ∣ Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) := by
  rw [Nat.card_congr pslEquiv.toEquiv]
  have hw : ∀ i, rho ww i = om i := by
    intro i; have := A_ww 1 i; rw [mul_one, A_one] at this; exact this
  have h2 : orderOf (⟨rho ww, ⟨ww, rfl⟩⟩ : rho.range) = 2 := by
    apply orderOf_eq_prime
    · rw [pow_two]
      apply Subtype.ext
      ext1 i
      change rho ww (rho ww i) = i
      rw [hw, hw]
      have : ∀ i, om (om i) = i := by decide
      exact this i
    · intro h
      have h' : rho ww = 1 := congrArg Subtype.val h
      have h1 := hw 1
      rw [h'] at h1
      exact absurd h1 (by decide)
  have h3 := orderOf_dvd_natCard (⟨rho ww, ⟨ww, rfl⟩⟩ : rho.range)
  rw [h2] at h3; exact h3

end Grp


namespace Core
open Polynomial

open Grp
section
variable {R : Type*} [CommRing R]
def fv (l p r m x : R) : R := x^7 - 7*l*p*x^5 + (4-l)*r*x^4 + (14*l-35)*p^2*x^3 - (8*l+10)*p*r*x^2 + ((3-l)*r^2+7*(3*l+2)*p^3)*x + m
def AA (l p r x y : R) : R := x^3 + l*x^2*y + (l-1)*x*y^2 - y^3 - (3*l+2)*p*x + (5-3*l)*p*y + r
def BB (l p r x y : R) : R := x^4-l*x^3*y-x^2*y^2+(2-4*l)*p*x^2+(l-1)*x*y^3-7*x*y*p+(3-l)*r*x+y^4+(4*l-2)*p*y^2-(l+2)*r*y-7*p^2
theorem fac (l p r m x y : R) (hl : l^2-l+2=0) :
    fv l p r m x - fv (1-l) p (-r) (m+7*p^2*r) y = AA l p r x y * BB l p r x y := by
  unfold fv AA BB
  linear_combination (x^5*y^2 + x^4*y^3 + x^4*y*p - x^3*y^4 + x^3*y^2*p + x^3*y*r - 12*x^3*p^2 - x^2*y^5 - x^2*y^3*p + 2*x^2*y^2*r - 12*x^2*y*p^2 - 3*x^2*p*r - x*y^4*p + x*y^3*r + 12*x*y^2*p^2 - 6*x*y*p*r + 12*y^3*p^2 - 3*y^2*p*r) * hl
end

section
variable {W : Type*} [Field W]

noncomputable def fp (l p r m : W) : W[X] := X^7 - C (7*l*p)*X^5 + C ((4-l)*r)*X^4 + C ((14*l-35)*p^2)*X^3 - C ((8*l+10)*p*r)*X^2 + C ((3-l)*r^2+7*(3*l+2)*p^3)*X + C m

theorem fp_eval (l p r m x : W) : (fp l p r m).eval x = fv l p r m x := by
  simp [fp, fv]
theorem fp_deg (l p r m : W) : (fp l p r m).natDegree = 7 := by
  unfold fp; compute_degree!
theorem fp_monic (l p r m : W) : (fp l p r m).Monic := by
  unfold fp; monicity!

theorem prodrep (P : W[X]) (hP : P.Monic) (hd : P.natDegree = 7) (x : ZMod 7 → W) (hx : Function.Injective x)
    (hr : ∀ i, P.eval (x i) = 0) : P = ∏ i, (X - C (x i)) := by
  have h1 : (∏ i, (X - C (x i))) ∣ P := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact pairwise_coprime_X_sub_C hx hij
    · intro i _
      exact dvd_iff_isRoot.2 (hr i)
  have h2 : (∏ i, (X - C (x i))).Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  apply eq_of_monic_of_dvd_of_natDegree_le h2 hP h1
  rw [hd, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp [ZMod.card]

theorem exhaust (P : W[X]) (hP : P.Monic) (hd : P.natDegree = 7) (x : ZMod 7 → W) (hx : Function.Injective x)
    (hr : ∀ i, P.eval (x i) = 0) (z : W) (hz : P.eval z = 0) : ∃ i, z = x i := by
  rw [prodrep P hP hd x hx hr, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, _, hi⟩ := hz
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

theorem cubic3 (a b c u v w : W) (hu : u^3+a*u^2+b*u+c=0) (hv : v^3+a*v^2+b*v+c=0) (hw : w^3+a*w^2+b*w+c=0)
    (h1 : u ≠ v) (h2 : u ≠ w) (h3 : v ≠ w) : u+v+w = -a := by
  have e1 : u^2+u*v+v^2+a*(u+v)+b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h1); linear_combination hu - hv
  have e2 : u^2+u*w+w^2+a*(u+w)+b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h2); linear_combination hu - hw
  have e3 : u+v+w+a=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h3); linear_combination e1 - e2
  linear_combination e3

theorem cubic_split [IsAlgClosed W] (a b c : W) : ∃ u v w : W, ∀ x, x^3+a*x^2+b*x+c = (x-u)*(x-v)*(x-w) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (X^3 + C a * X^2 + C b * X + C c : W[X]) (by
    have : (X^3 + C a * X^2 + C b * X + C c : W[X]).degree = 3 := by compute_degree!
    rw [this]; decide)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_root (X^2 + C (a+u) * X + C (b+(a+u)*u) : W[X]) (by
    have : (X^2 + C (a+u) * X + C (b+(a+u)*u) : W[X]).degree = 2 := by compute_degree!
    rw [this]; decide)
  simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hu hv
  exact ⟨u, v, -(a+u)-v, fun x => by linear_combination hu + (x-u)*hv⟩

theorem LA [CharZero W] (y : ZMod 7 → W) (h : ∀ n, y n + 2*(y (n+1)+y (n-1)) + y (n+2) + y (n-2) = 0) : y 0 = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  rw [show (0:ZMod 7)+1=1 by decide, show (0:ZMod 7)-1=6 by decide, show (0:ZMod 7)+2=2 by decide, show (0:ZMod 7)-2=5 by decide] at h0
  rw [show (1:ZMod 7)+1=2 by decide, show (1:ZMod 7)-1=0 by decide, show (1:ZMod 7)+2=3 by decide, show (1:ZMod 7)-2=6 by decide] at h1
  rw [show (2:ZMod 7)+1=3 by decide, show (2:ZMod 7)-1=1 by decide, show (2:ZMod 7)+2=4 by decide, show (2:ZMod 7)-2=0 by decide] at h2
  rw [show (3:ZMod 7)+1=4 by decide, show (3:ZMod 7)-1=2 by decide, show (3:ZMod 7)+2=5 by decide, show (3:ZMod 7)-2=1 by decide] at h3
  rw [show (4:ZMod 7)+1=5 by decide, show (4:ZMod 7)-1=3 by decide, show (4:ZMod 7)+2=6 by decide, show (4:ZMod 7)-2=2 by decide] at h4
  rw [show (5:ZMod 7)+1=6 by decide, show (5:ZMod 7)-1=4 by decide, show (5:ZMod 7)+2=0 by decide, show (5:ZMod 7)-2=3 by decide] at h5
  rw [show (6:ZMod 7)+1=0 by decide, show (6:ZMod 7)-1=5 by decide, show (6:ZMod 7)+2=1 by decide, show (6:ZMod 7)-2=4 by decide] at h6
  linear_combination (-13/49)*h0 + (15/49)*h1 + (1/49)*h2 + (-6/49)*h3 + (-6/49)*h4 + (1/49)*h5 + (15/49)*h6

theorem core [CharZero W] [IsAlgClosed W] (l p r m t : W) (hl : l^2-l+2=0) (x : ZMod 7 → W) (hx : Function.Injective x)
    (hr : ∀ i, fv l p r m (x i) = t) (htm : t ≠ m) (σ : W ≃+* W) (sl : σ l = l) (sp : σ p = p) (sr : σ r = r)
    (hσ : ∀ i, σ (x i) = x (i+1)) :
    ∃ (u : ZMod 7) (z : ZMod 7 → W), u ≠ 0 ∧ (∀ i j, AA l p r (x (u*i)) (z j) = 0 ↔ inc i j) ∧
      (∀ z', fv (1-l) p (-r) (m+7*p^2*r) z' = t → ∃ j, z' = z j) := by
  have hl0 : l ≠ 0 := by rintro rfl; norm_num at hl
  have hmon : (fp l p r (m-t)).Monic := fp_monic _ _ _ _
  have hdeg := fp_deg l p r (m-t)
  have hev : ∀ z, (fp l p r (m-t)).eval z = fv l p r m z - t := by
    intro z; rw [fp_eval]; unfold fv; ring
  have hroot : ∀ i, (fp l p r (m-t)).eval (x i) = 0 := fun i => by rw [hev, hr, sub_self]
  have hex : ∀ z, fv l p r m z = t → ∃ i, z = x i := fun z hz =>
    exhaust _ hmon hdeg x hx hroot z (by rw [hev, hz, sub_self])
  have hprod := prodrep _ hmon hdeg x hx hroot
  have hsq : Squarefree (fp l p r (m-t)) := by
    rw [hprod]; exact (separable_prod_X_sub_C_iff.2 hx).squarefree
  -- the point z0
  obtain ⟨z0, hz0⟩ : ∃ z0, AA l p r (x 0) z0 = 0 := by
    obtain ⟨u, v, w, h⟩ := cubic_split (-(l-1)*x 0) (-(l*(x 0)^2+(5-3*l)*p)) (-((x 0)^3-(3*l+2)*p*x 0+r))
    refine ⟨u, ?_⟩
    have := h u
    unfold AA
    linear_combination -this
  have hfz0 : fv (1-l) p (-r) (m+7*p^2*r) z0 = t := by
    have := fac l p r m (x 0) z0 hl
    rw [hz0, zero_mul, hr] at this
    exact (sub_eq_zero.1 this).symm
  obtain ⟨u1, u2, u3, hu⟩ := cubic_split (l*z0) ((l-1)*z0^2-(3*l+2)*p) (-z0^3+(5-3*l)*p*z0+r)
  have hu' : ∀ X, AA l p r X z0 = (X-u1)*(X-u2)*(X-u3) := fun X => by
    rw [← hu]; unfold AA; ring
  have hfull : ∀ X, fv l p r m X - t = (X-u1)*(X-u2)*(X-u3)*BB l p r X z0 := fun X => by
    rw [← hu', ← fac l p r m X z0 hl, hfz0]
  have hBpoly : ∃ Bp : W[X], ∀ X, Bp.eval X = BB l p r X z0 := by
    refine ⟨X^4-C (l*z0)*X^3-C (z0^2)*X^2+C ((2-4*l)*p)*X^2+C ((l-1)*z0^3)*X-C (7*z0*p)*X+C ((3-l)*r)*X+C (z0^4+(4*l-2)*p*z0^2-(l+2)*r*z0-7*p^2), ?_⟩
    intro X; simp [BB]; ring
  obtain ⟨Bp, hBp⟩ := hBpoly
  have hpoly : fp l p r (m-t) = (X - C u1)*(X - C u2)*(X - C u3)*Bp := by
    apply Polynomial.funext
    intro z
    rw [hev, hfull]; simp [hBp]
  have hnd : ∀ u : W, ¬ ((X - C u)*(X - C u) ∣ fp l p r (m-t)) := by
    intro u h
    exact not_isUnit_X_sub_C u (hsq _ h)
  have h12 : u1 ≠ u2 := by
    rintro rfl; exact hnd u1 ⟨(X - C u3)*Bp, by rw [hpoly]; ring⟩
  have h13 : u1 ≠ u3 := by
    rintro rfl; exact hnd u1 ⟨(X - C u2)*Bp, by rw [hpoly]; ring⟩
  have h23 : u2 ≠ u3 := by
    rintro rfl; exact hnd u2 ⟨(X - C u1)*Bp, by rw [hpoly]; ring⟩
  obtain ⟨a, rfl⟩ := hex u1 (by have := hfull u1; rw [sub_self, zero_mul, zero_mul, zero_mul] at this; exact sub_eq_zero.1 this)
  obtain ⟨b, rfl⟩ := hex u2 (by have := hfull u2; rw [sub_self, mul_zero, zero_mul, zero_mul] at this; exact sub_eq_zero.1 this)
  obtain ⟨c, rfl⟩ := hex u3 (by have := hfull u3; rw [sub_self, mul_zero, zero_mul] at this; exact sub_eq_zero.1 this)
  have hab : a ≠ b := fun h => h12 (by rw [h])
  have hac : a ≠ c := fun h => h13 (by rw [h])
  have hbc : b ≠ c := fun h => h23 (by rw [h])
  have hS : ∀ i, AA l p r (x i) z0 = 0 ↔ (i = a ∨ i = b ∨ i = c) := by
    intro i
    rw [hu', mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, hx.eq_iff, hx.eq_iff, hx.eq_iff, or_assoc]
  have hsum : x a + x b + x c = -(l*z0) := by
    have := hu 0
    have e1 := hu 1
    have e2 := hu (-1)
    linear_combination (1/2:W)*(e1 + e2) - this
  let z : ZMod 7 → W := fun j => -(x (a+j)+x (b+j)+x (c+j))/l
  have hz : ∀ j, x (a+j)+x (b+j)+x (c+j) = -l*z j := fun j => by simp only [z]; field_simp
  have z00 : z 0 = z0 := by
    apply mul_left_cancel₀ (neg_ne_zero.2 hl0)
    rw [← hz, add_zero, add_zero, add_zero, hsum]; ring
  have hσz : ∀ j, σ (z j) = z (j+1) := by
    intro j
    simp only [z, map_div₀, map_neg, map_add, hσ, sl, add_assoc]
  have hAσ : ∀ X Y, AA l p r (σ X) (σ Y) = σ (AA l p r X Y) := by
    intro X Y
    simp [AA, sl, sp, sr, map_ofNat σ 2, map_ofNat σ 3, map_ofNat σ 5]
  have hinc' : ∀ n : ℕ, ∀ i, AA l p r (x (i+n)) (z n) = 0 ↔ (i = a ∨ i = b ∨ i = c) := by
    intro n
    induction n with
    | zero => intro i; rw [Nat.cast_zero, add_zero, z00]; exact hS i
    | succ n ih =>
      intro i
      rw [← ih i, Nat.cast_succ, ← add_assoc, ← hσ, ← hσz, hAσ, map_eq_zero_iff _ σ.injective]
  have hinc : ∀ i j, AA l p r (x i) (z j) = 0 ↔ (i - j = a ∨ i - j = b ∨ i - j = c) := by
    intro i j
    have := hinc' j.val (i - j)
    rwa [ZMod.natCast_zmod_val, sub_add_cancel] at this
  have hzinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have k : ∀ u v e : ZMod 7, e ≠ 0 → ¬ ∀ m, (m = 0 ∨ m = u ∨ m = v) ↔ (m + e = 0 ∨ m + e = u ∨ m + e = v) := by decide
    apply k (b-a) (c-a) (i-j) (sub_ne_zero.2 hne)
    intro m
    have e1 := hinc (m + i + a) i
    have e2 := hinc (m + i + a) j
    rw [hij] at e1
    have := e1.symm.trans e2
    have q1 : m + i + a - i = m + a := by ring
    have q2 : m + i + a - j = m + (i - j) + a := by ring
    rw [q1, q2] at this
    have t1 : ∀ s w : ZMod 7, s + a = w ↔ s = w - a := fun s w => eq_sub_iff_add_eq.symm
    rw [t1, t1, t1, t1, t1, t1, sub_self] at this
    exact this
  have hfz : ∀ j, fv (1-l) p (-r) (m+7*p^2*r) (z j) = t := by
    intro j
    have h0 : AA l p r (x (a+j)) (z j) = 0 := (hinc _ _).2 (Or.inl (by ring))
    have := fac l p r m (x (a+j)) (z j) hl
    rw [h0, zero_mul, hr] at this
    exact (sub_eq_zero.1 this).symm
  have hzex : ∀ z', fv (1-l) p (-r) (m+7*p^2*r) z' = t → ∃ j, z' = z j := by
    have hev' : ∀ z, (fp (1-l) p (-r) (m+7*p^2*r-t)).eval z = fv (1-l) p (-r) (m+7*p^2*r) z - t := by
      intro z; rw [fp_eval]; unfold fv; ring
    intro z' hz'
    exact exhaust _ (fp_monic _ _ _ _) (fp_deg _ _ _ _) z hzinj (fun i => by rw [hev', hfz, sub_self]) z' (by rw [hev', hz', sub_self])
  have hdual : ∀ n, z (n-a) + z (n-b) + z (n-c) = (l-1) * x n := by
    intro n
    have q : ∀ j, AA l p r (x n) (z j) = 0 → (z j)^3 + (-(l-1)*x n)*(z j)^2 + (-(l*(x n)^2+(5-3*l)*p))*(z j) + (-((x n)^3-(3*l+2)*p*x n+r)) = 0 := by
      intro j hj
      unfold AA at hj
      linear_combination -hj
    have := cubic3 _ _ _ _ _ _ (q (n-a) ((hinc _ _).2 (by simp))) (q (n-b) ((hinc _ _).2 (by simp))) (q (n-c) ((hinc _ _).2 (by simp)))
      (fun h => hab (sub_right_injective (hzinj h))) (fun h => hac (sub_right_injective (hzinj h))) (fun h => hbc (sub_right_injective (hzinj h)))
    rw [this]; ring
  have hE : ∀ n, x n + (x (n+(b-a)) + x (n-(b-a))) + (x (n+(c-a)) + x (n-(c-a))) + (x (n+(b-c)) + x (n-(b-c))) = 0 := by
    intro n
    have h0 := hdual n
    have h1 := hz (n-a)
    have h2 := hz (n-b)
    have h3 := hz (n-c)
    rw [show a + (n-a) = n by ring, show b + (n-a) = n+(b-a) by ring, show c + (n-a) = n+(c-a) by ring] at h1
    rw [show a + (n-b) = n-(b-a) by ring, show b + (n-b) = n by ring, show c + (n-b) = n-(b-c) by ring] at h2
    rw [show a + (n-c) = n-(c-a) by ring, show b + (n-c) = n+(b-c) by ring, show c + (n-c) = n by ring] at h3
    linear_combination h1 + h2 + h3 - l * h0 - x n * hl
  have hx0 : x 0 ≠ 0 := by
    intro h
    have := hr 0
    rw [h] at this
    apply htm; rw [← this]; unfold fv; ring
  have hAP : ∀ e : ZMod 7, ¬ ∀ n, x n + 2*(x (n+e) + x (n-e)) + x (n+2*e) + x (n-2*e) = 0 := by
    intro e h
    apply hx0
    have := LA (fun n => x (e*n)) (fun n => by
      have := h (e*n)
      simp only [mul_add, mul_sub, mul_one]
      rw [mul_comm e 2]; linear_combination this)
    simpa using this
  have kcl : ∀ u v : ZMod 7, u ≠ 0 → v ≠ 0 → u ≠ v → v = 2*u ∨ u = 2*v ∨ v = -u ∨
      ∃ w s : ZMod 7, w ≠ 0 ∧ ∀ m, (m = 0 ∨ m = u ∨ m = v) ↔ (m = w+s ∨ m = 2*w+s ∨ m = 4*w+s) := by decide
  rcases kcl (b-a) (c-a) (sub_ne_zero.2 hab.symm) (sub_ne_zero.2 hac.symm) (fun h => hbc (sub_left_injective h)) with h | h | h | ⟨w, s, hw, h⟩
  · exfalso
    apply hAP (b-a)
    intro n
    have := hE n
    have e : b - c = -(b-a) := by linear_combination -h
    rw [e, h, ← sub_eq_add_neg, sub_neg_eq_add] at this
    linear_combination this
  · exfalso
    apply hAP (c-a)
    intro n
    have := hE n
    have e : b - c = (c-a) := by linear_combination h
    rw [e, h] at this
    linear_combination this
  · exfalso
    apply hAP (b-a)
    intro n
    have := hE n
    have e : b - c = 2*(b-a) := by linear_combination -h
    rw [e, h, ← sub_eq_add_neg, sub_neg_eq_add] at this
    linear_combination this
  · refine ⟨w, fun j => z (w*j-a-s), hw, ?_, ?_⟩
    · intro i j
      rw [hinc]
      have h' := h (w*i-(w*j-a-s)-a)
      have t1 : ∀ s w : ZMod 7, s - a = w - a ↔ s = w := fun s w => sub_left_inj
      have t2 : ∀ s : ZMod 7, s - a = 0 ↔ s = a := fun s => sub_eq_zero
      rw [t1, t1, t2] at h'
      rw [h']
      have k : ∀ w m : ZMod 7, w ≠ 0 → ((w*m = w ∨ w*m = 2*w ∨ w*m = 4*w) ↔ inc0 m) := by decide
      unfold inc
      rw [← k w (i-j) hw]
      have q : ∀ v, w*i-(w*j-a-s)-a = v + s ↔ w*(i-j) = v := by
        intro v; constructor
        · intro h; linear_combination h
        · intro h; linear_combination h
      rw [q, q, q]
    · intro z' hz'
      obtain ⟨j, hj⟩ := hzex z' hz'
      have : ∀ w : ZMod 7, w ≠ 0 → w * w^5 = 1 := by decide
      refine ⟨w^5*(j+a+s), ?_⟩
      rw [hj]; congr 1
      linear_combination (-(j+a+s)) * this w hw

/-- permutations induced by field automorphisms preserve incidence -/
theorem perms (l p r m t : W) (hl : l^2-l+2=0) (x : ZMod 7 → W) (hx : Function.Injective x)
    (hr : ∀ i, fv l p r m (x i) = t) (z : ZMod 7 → W)
    (hA : ∀ i j, AA l p r (x i) (z j) = 0 ↔ inc i j)
    (hzex : ∀ z', fv (1-l) p (-r) (m+7*p^2*r) z' = t → ∃ j, z' = z j)
    (Ψ : W ≃+* W) (sl : Ψ l = l) (sp : Ψ p = p) (sr : Ψ r = r) (sm : Ψ m = m) (st : Ψ t = t)
    (g : Equiv.Perm (ZMod 7)) (hg : ∀ i, x (g i) = Ψ (x i)) :
    ∃ h : Equiv.Perm (ZMod 7), ∀ i j, inc (g i) (h j) ↔ inc i j := by
  have hfz : ∀ j, fv (1-l) p (-r) (m+7*p^2*r) (z j) = t := by
    intro j
    have h0 : AA l p r (x (1+j)) (z j) = 0 := (hA _ _).2 (by unfold Grp.inc; rw [add_sub_cancel_right]; decide)
    have := fac l p r m (x (1+j)) (z j) hl
    rw [h0, zero_mul, hr] at this
    exact (sub_eq_zero.1 this).symm
  have hex : ∀ j, ∃ j', Ψ (z j) = z j' := by
    intro j
    apply hzex
    have := congrArg Ψ (hfz j)
    rw [st] at this
    rw [← this]
    simp [fv, sl, sp, sr, sm, map_ofNat Ψ 2, map_ofNat Ψ 3, map_ofNat Ψ 4, map_ofNat Ψ 5, map_ofNat Ψ 7, map_ofNat Ψ 8, map_ofNat Ψ 10, map_ofNat Ψ 14, map_ofNat Ψ 35]
  choose h hh using hex
  have hzinj : Function.Injective z := by
    intro i j hij
    have k : ∀ i j : ZMod 7, (∀ n, inc n i ↔ inc n j) → i = j := by decide
    apply k
    intro n
    rw [← hA, ← hA, hij]
  have hinj : Function.Injective h := by
    intro i j hij
    apply hzinj; apply Ψ.injective; rw [hh, hh, hij]
  refine ⟨Equiv.ofBijective h (Finite.injective_iff_bijective.1 hinj), ?_⟩
  intro i j
  rw [Equiv.ofBijective_apply, ← hA, ← hA, hg, ← hh]
  have : AA l p r (Ψ (x i)) (Ψ (z j)) = Ψ (AA l p r (x i) (z j)) := by simp [AA, sl, sp, sr, map_ofNat Ψ 2, map_ofNat Ψ 3, map_ofNat Ψ 5]
  rw [this, map_eq_zero_iff _ Ψ.injective]
end
end Core

namespace GalA
open Polynomial Grp Core

theorem irr0 {k : Type*} [Field k] (f : k[X]) (hf : f.Monic) (hd : 0 < f.natDegree) :
    (f.map C - C X : k[X][X]).Monic ∧ (f.map C - C X : k[X][X]).natDegree = f.natDegree ∧ Irreducible (f.map C - C X : k[X][X]) := by
  have hdm : (f.map C : k[X][X]).degree = f.degree := degree_map_eq_of_injective C_injective f
  have hlt : (C X : k[X][X]).degree < (f.map C : k[X][X]).degree := by
    rw [hdm]
    exact lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.1 hd)
  refine ⟨(hf.map C).sub_of_left hlt, ?_, ?_⟩
  · rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_map_eq_of_injective C_injective]
    rw [natDegree_C, natDegree_map_eq_of_injective C_injective]; exact hd
  · have h : Bivariate.swap (R := k) (f.map C - C X) = -(X - C f) := by
      rw [map_sub, Bivariate.swap_map_C, Bivariate.swap_X]; ring
    rw [← MulEquiv.irreducible_iff (Bivariate.swap (R := k)), h]
    exact ((Associated.refl (X - C f)).neg_right).irreducible (prime_X_sub_C f).irreducible

theorem even_card {k : Type*} [Field k] [CharZero k] (f : k[X]) (hf : f.Monic) (hfd : 0 < f.natDegree) (α : k)
    (h1 : f.derivative.eval α = 0) (h2 : f.derivative.derivative.eval α ≠ 0)
    (K0 S : Type*) [Field K0] [Algebra k[X] K0] [IsFractionRing k[X] K0] [Field S] [Algebra K0 S]
    [Algebra k[X] S] [Algebra k S] [IsScalarTower k k[X] S] [IsScalarTower k[X] K0 S] [FiniteDimensional K0 S] [IsGalois K0 S]
    (hspl0 : (f.map (algebraMap k S) - C (algebraMap k[X] S X)).Splits) :
    2 ∣ Nat.card Gal(S/K0) := by
  have : CharZero K0 := charZero_of_injective_algebraMap (IsFractionRing.injective k[X] K0)
  obtain ⟨v, hv, hva⟩ : ∃ v : k[X], f - C (f.eval α) = (X - C α)^2 * v ∧ v.eval α ≠ 0 := by
    obtain ⟨v1, hv1⟩ : (X - C α) ∣ f - C (f.eval α) := dvd_iff_isRoot.2 (by simp)
    have hd := congrArg (fun q => (derivative q).eval α) hv1
    simp [derivative_mul, h1] at hd
    obtain ⟨v, rfl⟩ : (X - C α) ∣ v1 := dvd_iff_isRoot.2 hd.symm
    refine ⟨v, by rw [hv1]; ring, ?_⟩
    have hd2 := congrArg (fun q => (derivative (derivative q)).eval α) hv1
    simp [derivative_mul] at hd2
    intro h0
    apply h2; rw [hd2, h0]; simp
  let B := integralClosure k[X] S
  have : IsIntegralClosure B k[X] S := inferInstance
  have : IsFractionRing B S := integralClosure.isFractionRing_of_finite_extension K0 S
  have : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] K0 S
  have : Module.Finite k[X] B := IsIntegralClosure.finite k[X] K0 S B
  let : MulSemiringAction Gal(S/K0) B := IsIntegralClosure.MulSemiringAction k[X] K0 S B
  have : IsGaloisGroup Gal(S/K0) k[X] B := IsGaloisGroup.of_isFractionRing _ k[X] B K0 S
    
  have hinjS : Function.Injective (algebraMap k[X] S) := by
    rw [IsScalarTower.algebraMap_eq k[X] K0 S]
    exact (algebraMap K0 S).injective.comp (IsFractionRing.injective k[X] K0)
  have hinjB : Function.Injective (algebraMap k[X] B) := fun u v h => hinjS (congrArg Subtype.val h)
  have : FaithfulSMul k[X] B := (faithfulSMul_iff_algebraMap_injective _ _).2 hinjB
  let a := f.eval α
  let pI : Ideal k[X] := Ideal.span {X - C a}
  have hpmax : pI.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C a)
  obtain ⟨P, hPmax, hPover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) pI
  have hta : algebraMap k[X] B (X - C a) ∈ P := by
    have : X - C a ∈ P.under k[X] := by rw [← hPover.over]; exact Ideal.mem_span_singleton_self _
    exact this
  -- find a root congruent to α
  have hprod : ∀ s : Multiset S, (∀ x ∈ s, IsIntegral k[X] x) → (∃ b ∈ P, (b : S) = s.prod) → ∃ x ∈ s, ∃ b ∈ P, (b : S) = x := by
    intro s
    induction s using Multiset.induction with
    | empty =>
      rintro _ ⟨b, hb, hb1⟩
      exfalso
      rw [Multiset.prod_zero] at hb1
      have : b = 1 := Subtype.ext hb1
      rw [this] at hb
      exact hPmax.ne_top ((Ideal.eq_top_iff_one _).2 hb)
    | cons x s ih =>
      rintro hs ⟨b, hb, hb1⟩
      rw [Multiset.prod_cons] at hb1
      have hxi := hs x (Multiset.mem_cons_self _ _)
      have hsi : IsIntegral k[X] s.prod := IsIntegral.multiset_prod (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
      have : b = (⟨x, hxi⟩ : B) * (⟨s.prod, hsi⟩ : B) := Subtype.ext hb1
      rw [this] at hb
      rcases hPmax.isPrime.mem_or_mem hb with h | h
      · exact ⟨x, Multiset.mem_cons_self _ _, _, h, rfl⟩
      · obtain ⟨y, hy, h'⟩ := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy)) ⟨_, h, rfl⟩
        exact ⟨y, Multiset.mem_cons_of_mem hy, h'⟩
  have hmonT : (f.map C - C X : k[X][X]).Monic := by
    exact (irr0 f hf hfd).1
  set FS := f.map (algebraMap k S) - C (algebraMap k[X] S X) with hFS
  have hc : (algebraMap k[X] S).comp C = algebraMap k S := (IsScalarTower.algebraMap_eq k k[X] S).symm
  have hFSm : FS = (f.map C - C X).map (algebraMap k[X] S) := by
    rw [Polynomial.map_sub, map_map, map_C, hc]
  have hev : ∀ z : S, FS.eval z = (f.map (algebraMap k S)).eval z - algebraMap k[X] S X := by
    intro z
    rw [hFS, eval_sub, eval_C]
  have hspl : FS = (FS.roots.map (fun x => X - C x)).prod :=
    hspl0.eq_prod_roots_of_monic (by rw [hFSm]; exact hmonT.map _)
  have hint : ∀ x ∈ FS.roots, IsIntegral k[X] x := by
    intro x hx
    refine ⟨_, hmonT, ?_⟩
    have := isRoot_of_mem_roots hx
    rw [IsRoot.def, hFSm, eval_map] at this
    exact this
  obtain ⟨x, hxr, hxP⟩ : ∃ x : S, x ∈ FS.roots ∧ ∃ b ∈ P, (b : S) = algebraMap k S α - x := by
    have hp := hprod (FS.roots.map (fun x => algebraMap k S α - x)) (by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
      refine IsIntegral.sub ?_ (hint x hx)
      rw [IsScalarTower.algebraMap_apply k k[X] S]; exact isIntegral_algebraMap) ⟨- algebraMap k[X] B (X - C a), P.neg_mem hta, by
        have h := congrArg (fun q => q.eval (algebraMap k S α)) hspl
        simp only [eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C] at h
        rw [← h, hev, eval_map_algebraMap, aeval_algebraMap_apply]
        have : ((-algebraMap k[X] B (X - C a) : B) : S) = - algebraMap k[X] S (X - C a) := rfl
        rw [this, map_sub, IsScalarTower.algebraMap_apply k k[X] S (aeval α f)]
        simp [a]⟩
    obtain ⟨z, hz, hb⟩ := hp
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨x, hx, hb⟩
  obtain ⟨b, hbP, hbx⟩ := hxP
  let xB : B := ⟨x, hint x hxr⟩
  have hroot : (f.map (algebraMap k S)).eval x = algebraMap k[X] S X := by
    have := isRoot_of_mem_roots hxr
    rw [IsRoot.def, hev] at this
    exact sub_eq_zero.1 this
  have hxα : xB - algebraMap k B α ∈ P := by
    have : xB - algebraMap k B α = -b := by
      apply Subtype.ext
      change x - algebraMap k S α = -(b : S)
      rw [hbx]; ring
    rw [this]; exact P.neg_mem hbP
  have hfac : algebraMap k[X] B (X - C a) = (xB - algebraMap k B α)^2 * aeval xB v := by
    have e1 : aeval xB (f - C a) = (xB - algebraMap k B α)^2 * aeval xB v := by
      rw [hv]; simp
    rw [← e1]
    apply Subtype.ext
    have e2 : ((aeval xB (f - C a) : B) : S) = aeval x (f - C a) := by
      have := aeval_algebraMap_apply S xB (f - C a)
      exact this.symm
    rw [e2]
    change algebraMap k[X] S (X - C a) = _
    rw [eval_map_algebraMap] at hroot
    simp only [map_sub, aeval_C, hroot]
    congr 1
    exact RingHom.congr_fun hc a
  have hvP : aeval xB v ∉ P := by
    intro h
    obtain ⟨w, hw⟩ : (X - C α) ∣ v - C (v.eval α) := dvd_iff_isRoot.2 (by simp)
    have e := congrArg (aeval xB) hw
    simp only [map_sub, map_mul, aeval_X, aeval_C] at e
    have : algebraMap k B (v.eval α) ∈ P := by
      have : algebraMap k B (v.eval α) = aeval xB v - (xB - algebraMap k B α) * aeval xB w := by rw [← e]; ring
      rw [this]; exact P.sub_mem h (P.mul_mem_right _ hxα)
    exact hPmax.ne_top (Ideal.eq_top_of_isUnit_mem _ this ((isUnit_iff_ne_zero.2 hva).map _))
  have hne : algebraMap k[X] B (X - C a) ≠ 0 := by
    intro h
    have h' : algebraMap k[X] S (X - C a) = 0 := congrArg Subtype.val h
    rw [IsScalarTower.algebraMap_eq k[X] K0 S, RingHom.comp_apply, map_eq_zero_iff _ (algebraMap K0 S).injective, map_eq_zero_iff _ (IsFractionRing.injective k[X] K0)] at h'
    exact X_sub_C_ne_zero a h'
  have hmap : pI.map (algebraMap k[X] B) = Ideal.span {xB - algebraMap k B α}^2 * Ideal.span {aeval xB v} := by
    rw [Ideal.map_span, Set.image_singleton, hfac, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
  have hmap0 : pI.map (algebraMap k[X] B) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, Ne, Ideal.span_singleton_eq_bot]; exact hne
  have := hPmax.isPrime
  have hP0 : P ≠ ⊥ := by
    rintro rfl; exact hne (by simpa using hta)
  have hPprime : Prime P := Ideal.prime_of_isPrime hP0 inferInstance
  have hram : 2 ∣ P.ramificationIdx k[X] := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity pI P hmap0, hmap]
    have hI0 : Ideal.span {xB - algebraMap k B α} ≠ ⊥ := by
      intro h; rw [Ideal.span_singleton_eq_bot] at h; rw [h] at hfac; apply hne; rw [hfac]; ring
    have hfin : FiniteMultiplicity P (Ideal.span {xB - algebraMap k B α}) := FiniteMultiplicity.of_prime_left hPprime hI0
    have hJ : emultiplicity P (Ideal.span {aeval xB v}) = 0 := by
      rw [emultiplicity_eq_zero, Ideal.dvd_span_singleton]; exact hvP
    refine ⟨multiplicity P (Ideal.span {xB - algebraMap k B α}), ?_⟩
    apply multiplicity_eq_of_emultiplicity_eq_some
    rw [emultiplicity_mul hPprime, emultiplicity_pow hPprime, hJ, hfin.emultiplicity_eq_multiplicity]
    push_cast; ring
  have hmain := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn pI B Gal(S/K0)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx pI P Gal(S/K0)] at hmain
  change 2 ∣ Nat.card Gal(S/K0)
  rw [← hmain]
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_right hram _) _

theorem cyc {K W : Type*} [Field K] [CharZero K] [Field W] [Algebra K W] [Normal K W] (F : K[X])
    (hirr : Irreducible F) (hdeg : F.natDegree = 7) [hsp : Fact (F.map (algebraMap K W)).Splits] :
    ∃ (Φ : W ≃ₐ[K] W) (x : ZMod 7 → W), Function.Injective x ∧ (∀ w, w ∈ F.rootSet W ↔ ∃ i, w = x i) ∧
      ∀ i, Φ (x i) = x (i+1) := by
  have h7 : 7 ∣ Nat.card F.Gal := by
    have := Gal.prime_degree_dvd_card hirr (by rw [hdeg]; norm_num)
    rwa [hdeg] at this
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' 7 h7
  set π := Gal.galActionHom F W σ with hπ
  have hπo : orderOf π = 7 := by
    rw [hπ, orderOf_injective _ (Gal.galActionHom_injective F W)]; exact hσ
  have hπ1 : π ≠ 1 := by
    intro h; rw [h, orderOf_one] at hπo; omega
  obtain ⟨x0, hx0⟩ : ∃ x0, π x0 ≠ x0 := by
    by_contra h; push Not at h; exact hπ1 (Equiv.Perm.ext h)
  have hper : Function.minimalPeriod π x0 = 7 := by
    have hd : Function.minimalPeriod π x0 ∣ 7 := by
      apply Function.IsPeriodicPt.minimalPeriod_dvd
      change π^[7] x0 = x0
      rw [Equiv.Perm.iterate_eq_pow, ← hπo, pow_orderOf_eq_one]; rfl
    rcases (Nat.dvd_prime (by norm_num)).1 hd with h | h
    · exact absurd (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h) hx0
    · exact h
  let x' : ZMod 7 → F.rootSet W := fun i => π^[i.val] x0
  have hinj : Function.Injective x' := by
    intro i j hij
    have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [hper]; exact ZMod.val_lt i) (by rw [hper]; exact ZMod.val_lt j)).1 hij
    exact ZMod.val_injective 7 this
  have hcard : Fintype.card (F.rootSet W) = 7 := by
    rw [card_rootSet_eq_natDegree hirr.separable hsp.out, hdeg]
  have hbij : Function.Bijective x' := (Fintype.bijective_iff_injective_and_card x').2 ⟨hinj, by rw [hcard, ZMod.card]⟩
  obtain ⟨Φ, hΦ⟩ := Gal.restrict_surjective F W σ
  refine ⟨Φ, fun i => (x' i : W), fun i j h => hinj (Subtype.ext h), ?_, ?_⟩
  · intro w; constructor
    · intro hw
      obtain ⟨i, hi⟩ := hbij.2 ⟨w, hw⟩
      exact ⟨i, (congrArg Subtype.val hi).symm⟩
    · rintro ⟨i, rfl⟩; exact (x' i).2
  · intro i
    have h1 := Gal.galActionHom_restrict F W Φ (x' i)
    rw [hΦ] at h1
    rw [← h1]
    congr 1
    change π (π^[i.val] x0) = π^[(i+1).val] x0
    have hvv : (i+1).val = (i.val+1) % 7 := by rw [ZMod.val_add]; rfl
    have hmod := Function.iterate_mod_minimalPeriod_eq (f := π) (x := x0) (n := i.val+1)
    rw [hper] at hmod
    rw [hvv, hmod, Function.iterate_succ_apply']

theorem gal_perm {K W : Type*} [Field K] [Field W] [Algebra K W] [Normal K W] (F : K[X])
    [hsp : Fact (F.map (algebraMap K W)).Splits] (x : ZMod 7 → W) (hx : Function.Injective x)
    (hr : ∀ w, w ∈ F.rootSet W ↔ ∃ i, w = x i) :
    ∃ θ : F.Gal →* Equiv.Perm (ZMod 7), Function.Injective θ ∧
      (∀ g, ∃ Φ : W ≃ₐ[K] W, ∀ i, x (θ g i) = Φ (x i)) ∧
      (∀ Φ : W ≃ₐ[K] W, ∃ g, ∀ i, x (θ g i) = Φ (x i)) := by
  let e0 : ZMod 7 → F.rootSet W := fun i => ⟨x i, (hr _).2 ⟨i, rfl⟩⟩
  have he0 : Function.Bijective e0 := ⟨fun i j h => hx (congrArg Subtype.val h), fun ⟨w, hw⟩ => by
    obtain ⟨i, rfl⟩ := (hr w).1 hw; exact ⟨i, rfl⟩⟩
  let e := Equiv.ofBijective e0 he0
  have he : ∀ i, (e i : W) = x i := fun i => rfl
  let θ : F.Gal →* Equiv.Perm (ZMod 7) := (e.symm.permCongrHom).toMonoidHom.comp (Gal.galActionHom F W)
  have hθ : ∀ g i, e (θ g i) = Gal.galActionHom F W g (e i) := by
    intro g i
    change e (e.symm (Gal.galActionHom F W g (e.symm.symm i))) = _
    rw [Equiv.apply_symm_apply, Equiv.symm_symm]
  have key : ∀ Φ : W ≃ₐ[K] W, ∀ i, x (θ (Gal.restrict F W Φ) i) = Φ (x i) := by
    intro Φ i
    rw [← he, hθ, Gal.galActionHom_restrict, he]
  refine ⟨θ, ?_, ?_, fun Φ => ⟨_, key Φ⟩⟩
  · exact (e.symm.permCongrHom.injective).comp (Gal.galActionHom_injective F W)
  · intro g
    obtain ⟨Φ, rfl⟩ := Gal.restrict_surjective F W g
    exact ⟨Φ, key Φ⟩

theorem gal_main {k K K0 W : Type*} [Field k] [CharZero k] [Field K] [Algebra k K] [Field W] [IsAlgClosed W]
    [Algebra K W] [Field K0] [Algebra k[X] K0] [IsFractionRing k[X] K0] [Algebra K0 K] [Algebra K0 W]
    [IsScalarTower K0 K W] [Algebra.IsAlgebraic K0 W] [Algebra k[X] W] [Algebra k W] [IsScalarTower k k[X] W]
    [IsScalarTower k[X] K0 W] [IsScalarTower k K W]
    (t y : K) (htX : algebraMap k[X] W X = algebraMap K W t) (q : k[X]) (hy : y^2 = aeval t q)
    (hgen : ∀ S : Subfield K, (∀ c, algebraMap k K c ∈ S) → t ∈ S → y ∈ S → S = ⊤)
    (l p r m : k) (hl : l^2-l+2 = 0) (α : k) (h1 : (fp l p r m).derivative.eval α = 0)
    (h2 : (fp l p r m).derivative.derivative.eval α ≠ 0) :
    Irreducible ((fp l p r m).map (algebraMap k K) - C t) ∧
    Nonempty (((fp l p r m).map (algebraMap k K) - C t).Gal ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) := by
  have : CharZero K0 := charZero_of_injective_algebraMap (IsFractionRing.injective k[X] K0)
  have : CharZero W := charZero_of_injective_algebraMap (algebraMap K0 W).injective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.IsAlgebraic K W := Algebra.IsAlgebraic.tower_top (K := K0) K
  have : IsAlgClosure K0 W := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure K W := ⟨inferInstance, inferInstance⟩
  have : Normal K0 W := IsAlgClosure.normal K0 W
  have : Normal K W := IsAlgClosure.normal K W
  set f := fp l p r m with hf
  have hfm : f.Monic := fp_monic _ _ _ _
  have hfd : f.natDegree = 7 := fp_deg _ _ _ _
  obtain ⟨hTm, hTd, hTi⟩ := irr0 f hfm (by rw [hfd]; norm_num)
  let F0 := (f.map C - C X : k[X][X]).map (algebraMap k[X] K0)
  let F := f.map (algebraMap k K) - C t
  have hF0m : F0.Monic := hTm.map _
  have hF0i : Irreducible F0 := (hTm.irreducible_iff_irreducible_map_fraction_map (K := K0)).1 hTi
  have hF0d : F0.natDegree = 7 := by rw [hTm.natDegree_map, hTd, hfd]
  let j := algebraMap k W
  let tW := algebraMap K W t
  have hF0W : F0.map (algebraMap K0 W) = f.map j - C tW := by
    have hc : (algebraMap k[X] W).comp C = j := (IsScalarTower.algebraMap_eq k k[X] W).symm
    change ((f.map C - C X : k[X][X]).map (algebraMap k[X] K0)).map (algebraMap K0 W) = _
    rw [map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_sub, map_map, map_C, hc, htX]
  have hFW : F.map (algebraMap K W) = f.map j - C tW := by
    change (f.map (algebraMap k K) - C t).map (algebraMap K W) = _
    rw [Polynomial.map_sub, map_map, map_C, ← IsScalarTower.algebraMap_eq]
  have hFm : F.Monic := by
    have : (F.map (algebraMap K W)).Monic := by rw [hFW, ← hF0W]; exact hF0m.map _
    exact monic_of_injective (algebraMap K W).injective this
  have hFd : F.natDegree = 7 := by
    have : (F.map (algebraMap K W)).natDegree = 7 := by rw [hFW, ← hF0W, natDegree_map, hF0d]
    rwa [natDegree_map] at this
  have hs0 : Fact (F0.map (algebraMap K0 W)).Splits := ⟨IsAlgClosed.splits _⟩
  have hs1 : Fact (F.map (algebraMap K W)).Splits := ⟨IsAlgClosed.splits _⟩
  have hroots : ∀ w, w ∈ F0.rootSet W ↔ w ∈ F.rootSet W := by
    intro w
    rw [mem_rootSet_of_ne hF0m.ne_zero, mem_rootSet_of_ne hFm.ne_zero, ← eval_map_algebraMap, ← eval_map_algebraMap, hF0W, hFW]
  have hfvW : ∀ w, (f.map j).eval w = fv (j l) (j p) (j r) (j m) w := by
    intro w
    have : f.map j = fp (j l) (j p) (j r) (j m) := by
      rw [hf]; unfold fp; simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, map_ofNat]
    rw [this, fp_eval]
  have hroots0 : ∀ w, w ∈ F0.rootSet W ↔ fv (j l) (j p) (j r) (j m) w = tW := by
    intro w
    rw [mem_rootSet_of_ne hF0m.ne_zero, ← eval_map_algebraMap, hF0W, eval_sub, eval_C, hfvW, sub_eq_zero]
  obtain ⟨Φ0, x, hxinj, hxr, hΦ0⟩ := cyc (W := W) F0 hF0i hF0d
  have hfixk : ∀ (Φ : W ≃ₐ[K0] W) (c : k), Φ (j c) = j c := by
    intro Φ c
    have : j c = algebraMap K0 W (algebraMap k[X] K0 (C c)) := by
      rw [← IsScalarTower.algebraMap_apply]; exact IsScalarTower.algebraMap_apply k k[X] W c
    rw [this, AlgEquiv.commutes]
  have hfixt : ∀ (Φ : W ≃ₐ[K0] W), Φ tW = tW := by
    intro Φ
    have : tW = algebraMap K0 W (algebraMap k[X] K0 X) := by
      rw [← IsScalarTower.algebraMap_apply, htX]
    rw [this, AlgEquiv.commutes]
  have hjl : (j l)^2 - j l + 2 = 0 := by
    have := congrArg (algebraMap k W) hl
    rw [map_add, map_sub, map_pow, map_zero, map_ofNat] at this
    exact this
  have htm : tW ≠ j m := by
    intro h
    have e1 : algebraMap k[X] W X = algebraMap k[X] W (C m) := by
      rw [htX]; exact h.trans (IsScalarTower.algebraMap_apply k k[X] W m)
    have hinj : Function.Injective (algebraMap k[X] W) := by
      rw [IsScalarTower.algebraMap_eq k[X] K0 W]
      exact (algebraMap K0 W).injective.comp (IsFractionRing.injective k[X] K0)
    exact X_ne_C m (hinj e1)
  have hxf : ∀ i, fv (j l) (j p) (j r) (j m) (x i) = tW := fun i => (hroots0 _).1 ((hxr _).2 ⟨i, rfl⟩)
  obtain ⟨u, z, hu, hAz, hzex⟩ := core (j l) (j p) (j r) (j m) tW hjl x hxinj hxf htm Φ0.toRingEquiv
    (hfixk Φ0 l) (hfixk Φ0 p) (hfixk Φ0 r) hΦ0
  have hu5 : u * u^5 = 1 := by
    have : ∀ u : ZMod 7, u ≠ 0 → u * u^5 = 1 := by decide
    exact this u hu
  let x' : ZMod 7 → W := fun i => x (u*i)
  have hx'inj : Function.Injective x' := by
    intro i i' h
    have h' := hxinj h
    have : u^5*(u*i) = u^5*(u*i') := congrArg (fun v => u^5 * v) h'
    linear_combination this + (i' - i) * hu5
  have hx'r : ∀ w, w ∈ F0.rootSet W ↔ ∃ i, w = x' i := by
    intro w; rw [hxr]; constructor
    · rintro ⟨i, rfl⟩
      refine ⟨u^5*i, ?_⟩
      change x i = x (u*(u^5*i))
      congr 1; linear_combination -i*hu5
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
  have hx'r1 : ∀ w, w ∈ F.rootSet W ↔ ∃ i, w = x' i := fun w => (hroots w).symm.trans (hx'r w)
  obtain ⟨θ0, hθ0i, hθ0a, hθ0b⟩ := gal_perm F0 x' hx'inj hx'r
  obtain ⟨θ1, hθ1i, hθ1a, hθ1b⟩ := gal_perm F x' hx'inj hx'r1
  have hG : θ0.range ≤ rho.range := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨Φ, hΦ⟩ := hθ0a g
    obtain ⟨h, hh⟩ := perms (j l) (j p) (j r) (j m) tW hjl x' hx'inj (fun i => hxf _) z hAz hzex Φ.toRingEquiv
      (hfixk Φ l) (hfixk Φ p) (hfixk Φ r) (hfixk Φ m) (hfixt Φ) (θ0 g) hΦ
    exact mem_range_of_inc _ h hh
  have hpow : ∀ (n : ℕ) i, (Φ0^n) (x i) = x (i + n) := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih => intro i; rw [pow_succ', AlgEquiv.mul_apply, ih, hΦ0]; congr 1; push_cast; ring
  have hT : Equiv.addRight (1 : ZMod 7) ∈ θ0.range := by
    obtain ⟨g, hg⟩ := hθ0b (Φ0^u.val)
    refine ⟨g, ?_⟩
    ext1 i
    apply hx'inj
    rw [hg]
    change (Φ0^u.val) (x (u*i)) = x (u*(i+1))
    rw [hpow, ZMod.natCast_zmod_val]; congr 1; ring
  have h2c : 2 ∣ Nat.card θ0.range := by
    have hc : Nat.card θ0.range = Nat.card F0.Gal := (Nat.card_congr (MonoidHom.ofInjective hθ0i).toEquiv).symm
    rw [hc]
    let S := F0.SplittingField
    let : Algebra k S := ((algebraMap k[X] S).comp C).toAlgebra
    have : IsScalarTower k k[X] S := IsScalarTower.of_algebraMap_eq (fun c => rfl)
    have : IsGalois K0 S := IsGalois.of_separable_splitting_field hF0i.separable
    refine even_card f hfm (by rw [hfd]; norm_num) α h1 h2 K0 S ?_
    have := SplittingField.splits F0
    have e : F0.map (algebraMap K0 S) = f.map (algebraMap k S) - C (algebraMap k[X] S X) := by
      have hc : (algebraMap k[X] S).comp C = algebraMap k S := rfl
      change ((f.map C - C X : k[X][X]).map (algebraMap k[X] K0)).map (algebraMap K0 S) = _
      rw [map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_sub, map_map, map_C, hc]
    rw [← e]; exact this
  have hle : θ1.range ≤ θ0.range := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨Φ, hΦ⟩ := hθ1a g
    obtain ⟨g', hg'⟩ := hθ0b (Φ.restrictScalars K0)
    refine ⟨g', ?_⟩
    ext1 i; apply hx'inj; rw [hg', hΦ]; rfl
  have hsq : ∀ g ∈ θ0.range, g * g ∈ θ1.range := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨Φ, hΦ⟩ := hθ0a g
    have hyy : Φ (Φ (algebraMap K W y)) = algebraMap K W y := by
      have e : (algebraMap K W y)^2 = aeval tW (q) := by
        rw [← map_pow, hy, ← aeval_algebraMap_apply]
      have e' : aeval tW q = algebraMap K0 W (algebraMap k[X] K0 q) := by
        rw [← IsScalarTower.algebraMap_apply, show tW = algebraMap k[X] W X from htX.symm, aeval_algebraMap_apply, aeval_X_left_apply]
      have e2 : (Φ (algebraMap K W y))^2 = (algebraMap K W y)^2 := by
        rw [← map_pow, e, e', AlgEquiv.commutes]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with h | h
      · rw [h, h]
      · rw [h, map_neg, h, neg_neg]
    have hall : ∀ z : K, Φ (Φ (algebraMap K W z)) = algebraMap K W z := by
      let E : Subfield K := RingHom.eqLocusField (((Φ : W →+* W).comp (Φ : W →+* W)).comp (algebraMap K W)) (algebraMap K W)
      have hE : E = ⊤ := by
        apply hgen
        · intro c
          change Φ (Φ (algebraMap K W (algebraMap k K c))) = algebraMap K W (algebraMap k K c)
          rw [← IsScalarTower.algebraMap_apply]
          rw [show algebraMap k W c = j c from rfl, hfixk, hfixk]
        · change Φ (Φ tW) = tW
          rw [hfixt, hfixt]
        · exact hyy
      intro z
      have : z ∈ E := by rw [hE]; trivial
      exact this
    let Ψ : W ≃ₐ[K] W := AlgEquiv.ofRingEquiv (f := (Φ.toRingEquiv.trans Φ.toRingEquiv)) hall
    obtain ⟨g', hg'⟩ := hθ1b Ψ
    refine ⟨g', ?_⟩
    ext1 i; apply hx'inj
    rw [hg', Equiv.Perm.mul_apply, hΦ, hΦ]; rfl
  have hfull := full_of_even _ _ hG hT h2c hle hsq
  refine ⟨?_, ⟨(MonoidHom.ofInjective hθ1i).trans ((MulEquiv.subgroupCongr hfull).trans pslEquiv.symm)⟩⟩
  -- irreducibility over K from transitivity
  have hint : IsIntegral K (x' 0) := (Algebra.IsAlgebraic.isAlgebraic (x' 0)).isIntegral
  have hdvd : minpoly K (x' 0) ∣ F := by
    apply minpoly.dvd
    exact (mem_rootSet_of_ne hFm.ne_zero).1 ((hx'r1 _).2 ⟨0, rfl⟩)
  have hroot : ∀ i, ((minpoly K (x' 0)).map (algebraMap K W)).eval (x' i) = 0 := by
    intro i
    have : rho (uu i) ∈ θ1.range := by rw [hfull]; exact ⟨_, rfl⟩
    obtain ⟨g, hg⟩ := this
    obtain ⟨Φ, hΦ⟩ := hθ1a g
    have h0 := hΦ 0
    rw [hg, rho_apply] at h0
    have : A (uu i) 0 = i := A_uu0 i
    rw [this] at h0
    rw [h0, eval_map_algebraMap]
    have := aeval_algHom_apply (Φ : W →ₐ[K] W) (x' 0) (minpoly K (x' 0))
    rw [minpoly.aeval, map_zero] at this
    exact this
  have hdeg : 7 ≤ (minpoly K (x' 0)).natDegree := by
    have hdv : (∏ i, (X - C (x' i))) ∣ (minpoly K (x' 0)).map (algebraMap K W) := by
      apply Finset.prod_dvd_of_coprime
      · intro i _ i' _ hij
        exact pairwise_coprime_X_sub_C hx'inj hij
      · intro i _
        exact dvd_iff_isRoot.2 (hroot i)
    have := natDegree_le_of_dvd hdv ((minpoly.monic hint).map _).ne_zero
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _), natDegree_map] at this
    simpa [ZMod.card] using this
  have : F = minpoly K (x' 0) := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hFm hdvd
    rw [hFd]; exact hdeg
  change Irreducible F
  rw [this]; exact minpoly.irreducible hint

end GalA
namespace Alg
open Polynomial
section
variable {k : Type*} [Field k] [CharZero k]
def fv (l p r m x : k) : k := x^7 - 7*l*p*x^5 + (4-l)*r*x^4 + (14*l-35)*p^2*x^3 - (8*l+10)*p*r*x^2 + ((3-l)*r^2+7*(3*l+2)*p^3)*x + m
def gv (l p r x : k) : k := x^6 - 5*l*p*x^4 + 4*(4-l)/7*r*x^3 + (6*l-15)*p^2*x^2 - (16*l+20)/7*p*r*x + ((3-l)/7*r^2+(3*l+2)*p^3)
def nv (l p r x : k) : k := x^9 - 11*l*p*x^7 + (52-13*l)/7*r*x^6 + (42*l-99)*p^2*x^5 - (244*l+242)/7*p*r*x^4
  + ((149*l+126)*p^3+(111-46*l)/7*r^2)*x^3 + (1129*l-1142)/7*p^2*r*x^2 + ((320-192*l)*p^4-(99*l+414)/7*p*r^2)*x + ((594-243*l)/49*r^3+256*p^3*r)
def qv (l p r T : k) : k := T^3 + (31*l-26)*p^2*r*T^2 + (256*p^7-(217*l+202)*p^4*r^2-144/7*p*r^4)*T
  + ((5376*l-3584)*p^9*r+(3587*l+6414)/7*p^6*r^3+(4384-1712*l)/49*p^3*r^5+(1728-3456*l)/2401*r^7)

set_option maxHeartbeats 1000000 in
theorem ident (l p r m x : k) (hl : l^2-l+2=0) : qv l p r (fv l p r m x - m) = (gv l p r x)^2 * nv l p r x := by
  unfold qv fv gv nv
  linear_combination (12*x^17*p^2 + 36*x^16*p*r/7 - 44*x^15*p^3 + 27*x^15*r^2/49 + 144*x^14*p^2*r/7 + 80*x^13*p^4 + 801*x^13*p*r^2/49 - 432*x^12*p^3*r/7 + 729*x^12*r^3/343 + 648*x^11*p^5 - 1908*x^11*p^2*r^2/49 + 6064*x^10*p^4*r/7 + 1836*x^10*p*r^3/343 - 5460*x^9*p^6 + 2686*x^9*p^3*r^2/7 + 108*x^9*r^4/49 - 44876*x^8*p^5*r/7 - 1626*x^8*p^2*r^3/343 + 8068*x^7*p^7 - 152224*x^7*p^4*r^2/49 - 3186*x^7*p*r^4/343 + 148192*x^6*p^6*r/7 - 269636*x^6*p^3*r^3/343 + 2214*x^6*r^5/2401 - 42312*x^5*p^8 + 639493*x^5*p^5*r^2/49 - 48474*x^5*p^2*r^4/343 - 264392*x^4*p^7*r/7 + 842853*x^4*p^4*r^3/343 - 39492*x^4*p*r^5/2401 + 6240*x^3*p^9 - 302817*x^3*p^6*r^2/49 + 47862*x^3*p^3*r^4/343 + 405*x^3*r^6/2401 + 42048*x^2*p^8*r/7 + 52734*x^2*p^5*r^3/49 - 103554*x^2*p^2*r^5/2401 + 1152*x*p^10 + 1938*x*p^7*r^2/7 - 14733*x*p^4*r^4/343 - 25407*x*p*r^6/2401 + l*(-68*x^15*p^3 - 264*x^14*p^2*r/7 + 348*x^13*p^4 - 333*x^13*p*r^2/49 + 108*x^12*p^3*r - 135*x^12*r^3/343 - 2168*x^11*p^5 - 837*x^11*p^2*r^2/49 - 10208*x^10*p^4*r/7 - 2664*x^10*p*r^3/343 + 4280*x^9*p^6 - 11206*x^9*p^3*r^2/49 - 27*x^9*r^4/49 + 30264*x^8*p^5*r/7 - 2754*x^8*p^2*r^3/343 - 10740*x^7*p^7 + 68942*x^7*p^4*r^2/49 - 810*x^7*p*r^4/343 - 69464*x^6*p^6*r/7 + 123220*x^6*p^3*r^3/343 - 648*x^6*r^5/2401 + 13932*x^5*p^8 - 42580*x^5*p^5*r^2/49 + 23028*x^5*p^2*r^4/343 - 12108*x^4*p^7*r/7 + 331078*x^4*p^4*r^3/343 + 8046*x^4*p*r^5/2401 + 14832*x^3*p^9 - 399699*x^3*p^6*r^2/49 + 117174*x^3*p^3*r^4/343 - 135*x^3*r^6/2401 + 67104*x^2*p^8*r/7 - 51636*x^2*p^5*r^3/49 + 130500*x^2*p^2*r^5/2401 + 1728*x*p^10 - 261*x*p^7*r^2/7 - 26142*x*p^4*r^4/343 + 8469*x*p*r^6/2401 + 2187*p^6*r^3/49 - 1458*p^3*r^5/343 + 243*r^7/2401) - 2304*p^9*r + 10509*p^6*r^3/49 + 3716*p^3*r^5/343 - 1809*r^7/2401) * hl

theorem qv_dep (l p r T : k) (hl : l^2-l+2=0) : qv l p r T = (T - (26-31*l)/3*p^2*r)^3
    + (16/21*p*(336*p^6+280*p^3*r^2-27*r^4))*(T - (26-31*l)/3*p^2*r)
    + 64/64827*(2*l-1)*r*(1382976*p^9-71344*p^6*r^2+89964*p^3*r^4-729*r^6) := by
  unfold qv
  linear_combination (-961*T*p^4*r^2/3 - 29791*l*p^6*r^3/27 + 45167*p^6*r^3/27) * hl

theorem solve [IsAlgClosed k] (l P0 R0 : k) (hl : l^2-l+2=0) : ∃ p r : k,
    16/21*p*(336*p^6+280*p^3*r^2-27*r^4) = P0 ∧ 64/64827*(2*l-1)*r*(1382976*p^9-71344*p^6*r^2+89964*p^3*r^4-729*r^6) = R0 := by
  have h7 : (2*l-1)*(2*l-1) = -7 := by linear_combination 4*hl
  have hl1 : 2*l-1 ≠ 0 := by intro h; rw [h] at h7; norm_num at h7
  by_cases hR : R0 = 0
  · obtain ⟨p, hp⟩ := IsAlgClosed.exists_pow_nat_eq (P0/256) (n := 7) (by norm_num)
    refine ⟨p, 0, ?_, by rw [hR]; ring⟩
    linear_combination 256*hp
  by_cases hP : P0 = 0
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (R0/(-64/64827*729*(2*l-1))) (n := 7) (by norm_num)
    refine ⟨0, r, by rw [hP]; ring, ?_⟩
    have : (-64/64827*729*(2*l-1)) * r^7 = R0 := by rw [hr]; field_simp
    linear_combination this
  let a : k → k := fun z => 16/21*(336+280*z-27*z^2)
  let b : k → k := fun z => 64/64827*(1382976-71344*z+89964*z^2-729*z^3)
  have bez : ∀ z, (729*z^2/469762048 - 1647*z/8388608 + 3007/4194304)*a z + (40131/67108864 - 11907*z/268435456)*b z = 1 := by
    intro z; simp only [a, b]; ring
  obtain ⟨z, hz⟩ : ∃ z, (a z)^3*R0^2 - P0^3*z*((2*l-1)*b z)^2 = 0 := by
    let pp : k[X] := (C (16/21)*(C 336+C 280*X-C 27*X^2))^3*C (R0^2) - C (P0^3)*X*(C ((2*l-1)*(64/64827))*(C 1382976-C 71344*X+C 89964*X^2-C 729*X^3))^2
    have hev : ∀ z, pp.eval z = (a z)^3*R0^2 - P0^3*z*((2*l-1)*b z)^2 := by
      intro z; simp only [pp, a, b, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; ring
    have hd : pp.degree ≠ 0 := by
      intro h
      obtain hc := eq_C_of_degree_eq_zero h
      have e : ∀ z, (a z)^3*R0^2 - P0^3*z*((2*l-1)*b z)^2 = pp.coeff 0 := by
        intro z; rw [← hev, hc, eval_C, coeff_C_zero]
      have : P0^3 = 0 := by
        have e0 := e 0
        have e1 := e 1
        have e2 := e 2
        have e3 := e 3
        have e4 := e 4
        have e5 := e 5
        have e6 := e 6
        have e7 := e 7
        simp only [a, b] at e0 e1 e2 e3 e4 e5 e6 e7
        linear_combination (1/(7*(64*729/64827)^2*5040))*(e7 - 7*e6 + 21*e5 - 35*e4 + 35*e3 - 21*e2 + 7*e1 - e0) + (P0^3/7)*h7
      exact hP (pow_eq_zero_iff (by norm_num) |>.1 this)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root pp hd
    exact ⟨z, by rw [← hev]; exact hz⟩
  have ha : a z ≠ 0 := by
    intro h
    have h1 := bez z
    rw [h] at hz h1
    have hb : b z ≠ 0 := by intro h'; rw [h'] at h1; norm_num at h1
    have h2 : P0^3*z*((2*l-1)*b z)^2 = 0 := by linear_combination -hz
    have hz0 : z = 0 := by
      have h3 : P0^3 ≠ 0 := pow_ne_zero _ hP
      have h4 : ((2*l-1)*b z)^2 ≠ 0 := pow_ne_zero _ (mul_ne_zero hl1 hb)
      rcases mul_eq_zero.1 h2 with h5 | h5
      · rcases mul_eq_zero.1 h5 with h6 | h6
        · exact absurd h6 h3
        · exact h6
      · exact absurd h5 h4
    simp only [a, hz0] at h; norm_num at h
  have hb : b z ≠ 0 := by
    intro h
    rw [h] at hz
    have : (a z)^3*R0^2 = 0 := by linear_combination hz
    exact mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hR) this
  obtain ⟨p, hp⟩ := IsAlgClosed.exists_pow_nat_eq (P0/a z) (n := 7) (by norm_num)
  have hp0 : p ≠ 0 := by
    rintro rfl
    have : P0/a z ≠ 0 := div_ne_zero hP ha
    apply this; rw [← hp]; norm_num
  have hpP : p^7*a z = P0 := by rw [hp]; field_simp
  have hbb : (2*l-1)*b z ≠ 0 := mul_ne_zero hl1 hb
  let r := R0/(p^9*((2*l-1)*b z))
  have hrR : r*(p^9*((2*l-1)*b z)) = R0 := by simp only [r]; field_simp
  have hr2 : r^2 = z*p^3 := by
    have h1 : (p^18*((2*l-1)*b z)^2*(a z)^3) * (r^2 - z*p^3) = 0 := by
      rw [← hrR, ← hpP] at hz
      linear_combination hz
    have h2 : p^18*((2*l-1)*b z)^2*(a z)^3 ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp0) (pow_ne_zero _ hbb)) (pow_ne_zero _ ha)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h2)
  refine ⟨p, r, ?_, ?_⟩
  · rw [← hpP]; simp only [a]
    linear_combination (16/21*p*(280*p^3 - 27*(r^2+z*p^3)))*hr2
  · rw [← hrR]; simp only [b]
    linear_combination (64/64827*(2*l-1)*r*(-71344*p^6+89964*p^3*(r^2+z*p^3)-729*(r^4+r^2*z*p^3+z^2*p^6)))*hr2
end
end Alg
namespace Pl
open Polynomial

open OMA.S_mo_420548_c2

section
variable {L : Type*} [Field L] (B : ValuationSubring L)

theorem nu_iff {x : L} : x ∈ B.nonunits ↔ B.valuation x < 1 := Iff.rfl
theorem mem_iff {x : L} : x ∈ B ↔ B.valuation x ≤ 1 := (B.valuation_le_one_iff x).symm
theorem one_of {x : L} (h : x ∈ B) (h' : x ∉ B.nonunits) : B.valuation x = 1 :=
  le_antisymm ((mem_iff B).1 h) (not_lt.1 h')
theorem nu_mem {x : L} (h : x ∈ B.nonunits) : x ∈ B := (mem_iff B).2 (le_of_lt h)
theorem nu_add {x y : L} (h : x ∈ B.nonunits) (h' : y ∈ B.nonunits) : x + y ∈ B.nonunits :=
  lt_of_le_of_lt (B.valuation.map_add x y) (max_lt h h')
theorem nu_neg {x : L} (h : x ∈ B.nonunits) : -x ∈ B.nonunits := by
  rw [nu_iff, Valuation.map_neg]; exact h
theorem nu_sub {x y : L} (h : x ∈ B.nonunits) (h' : y ∈ B.nonunits) : x - y ∈ B.nonunits := by
  rw [sub_eq_add_neg]; exact nu_add B h (nu_neg B h')
theorem nu_mul {x y : L} (h : x ∈ B.nonunits) (h' : y ∈ B) : x * y ∈ B.nonunits := by
  rw [nu_iff, map_mul]; exact mul_lt_one_of_lt_of_le h ((mem_iff B).1 h')
theorem nu_mul' {x y : L} (h : x ∈ B) (h' : y ∈ B.nonunits) : x * y ∈ B.nonunits := by
  rw [mul_comm]; exact nu_mul B h' h
theorem nu_or {x y : L} (hx : x ∈ B) (hy : y ∈ B) (h : x * y ∈ B.nonunits) : x ∈ B.nonunits ∨ y ∈ B.nonunits := by
  by_contra hc; push Not at hc
  have h1 := one_of B hx hc.1
  have h2 := one_of B hy hc.2
  rw [nu_iff, map_mul, h1, h2, mul_one] at h
  exact lt_irrefl _ h
theorem one_nu : (1 : L) ∉ B.nonunits := by rw [nu_iff, map_one]; exact lt_irrefl _
theorem zero_nu : (0 : L) ∈ B.nonunits := by rw [nu_iff, map_zero]; exact zero_lt_one
theorem inv_nu {x : L} (h : x ∉ B) : x⁻¹ ∈ B.nonunits := B.inv_mem_nonunits_iff.2 (Or.inr h)

/-- local structure at a point with a local parameter π -/
theorem local_form (S : Subring L) [IsNoetherianRing S] (hSB : ∀ s ∈ S, s ∈ B) (π : L) (hπS : π ∈ S)
    (hπ : π ∈ B.nonunits) (hπ0 : π ≠ 0)
    (hP : ∀ s ∈ S, s ∈ B.nonunits → ∃ a ∈ S, ∃ u ∈ S, u ∉ B.nonunits ∧ s * u = π * a) :
    ∀ s ∈ S, s ≠ 0 → ∃ n : ℕ, ∃ u ∈ S, ∃ v ∈ S, u ∉ B.nonunits ∧ v ∉ B.nonunits ∧ s * u = π^n * v := by
  have hmulP : ∀ u ∈ S, ∀ v ∈ S, u ∉ B.nonunits → v ∉ B.nonunits → u * v ∉ B.nonunits := by
    intro u hu v hv h1 h2 h
    rcases nu_or B (hSB u hu) (hSB v hv) h with h | h
    · exact h1 h
    · exact h2 h
  let J : S → Ideal S := fun a =>
    { carrier := {x | ∃ u : S, (u : L) ∉ B.nonunits ∧ ∃ c : S, x * u = a * c}
      add_mem' := by
        rintro x y ⟨u, hu, c, hc⟩ ⟨v, hv, d, hd⟩
        exact ⟨u * v, hmulP _ u.2 _ v.2 hu hv, c * v + d * u, by linear_combination v * hc + u * hd⟩
      zero_mem' := ⟨1, one_nu B, 0, by ring⟩
      smul_mem' := by
        rintro r x ⟨u, hu, c, hc⟩
        exact ⟨u, hu, r * c, by rw [smul_eq_mul]; linear_combination r * hc⟩ }
  have hwf : WellFounded ((· > ·) : Ideal S → Ideal S → Prop) := IsWellFounded.wf
  have main : ∀ I : Ideal S, ∀ s : S, J s = I → s ≠ 0 →
      ∃ n : ℕ, ∃ u ∈ S, ∃ v ∈ S, u ∉ B.nonunits ∧ v ∉ B.nonunits ∧ (s : L) * u = π^n * v := by
    intro I
    induction I using hwf.induction with
    | _ I ih =>
      intro s hs hs0
      by_cases hn : (s : L) ∈ B.nonunits
      · obtain ⟨a, ha, u, hu, hu1, he⟩ := hP s s.2 hn
        have ha0 : (⟨a, ha⟩ : S) ≠ 0 := by
          intro h
          have h' : a = 0 := congrArg Subtype.val h
          rw [h', mul_zero] at he
          rcases mul_eq_zero.1 he with h | h
          · exact hs0 (Subtype.ext h)
          · rw [h] at hu1; exact hu1 (zero_nu B)
        have hlt : J ⟨a, ha⟩ > I := by
          rw [← hs]
          refine lt_of_le_of_ne ?_ ?_
          · rintro x ⟨v, hv, c, hc⟩
            refine ⟨v * ⟨u, hu⟩, hmulP _ v.2 _ hu hv hu1, c * ⟨π, hπS⟩, ?_⟩
            apply Subtype.ext
            have hc' : (x : L) * v = s * c := congrArg Subtype.val hc
            change (x : L) * (v * u) = a * (c * π)
            linear_combination u * hc' + (c : L) * he
          · intro h
            have : (⟨a, ha⟩ : S) ∈ J s := by
              rw [h]; exact ⟨1, one_nu B, 1, rfl⟩
            obtain ⟨v, hv, c, hc⟩ := this
            have hc' : a * (v : L) = s * c := congrArg Subtype.val hc
            have ha' : a ≠ 0 := fun h => ha0 (Subtype.ext h)
            have : (v : L) * u = π * c := by
              apply mul_left_cancel₀ ha'
              linear_combination u * hc' + (c : L) * he
            apply hmulP _ v.2 _ hu hv hu1
            rw [this]; exact nu_mul B hπ (hSB _ c.2)
        obtain ⟨n, u', hu', v, hv, h1, h2, h3⟩ := ih _ hlt ⟨a, ha⟩ rfl ha0
        refine ⟨n+1, u * u', S.mul_mem hu hu', v, hv, hmulP _ hu _ hu' hu1 h1, h2, ?_⟩
        have h3' : a * u' = π^n * v := h3
        linear_combination u' * he + π * h3'
      · exact ⟨0, 1, S.one_mem, s, s.2, one_nu B, hn, by ring⟩
  intro s hs hs0
  exact main _ ⟨s, hs⟩ rfl (fun h => hs0 (congrArg Subtype.val h))

theorem local_form' (S : Subring L) [IsNoetherianRing S] (hSB : ∀ s ∈ S, s ∈ B) (π : L) (hπS : π ∈ S)
    (hπ : π ∈ B.nonunits) (hπ0 : π ≠ 0)
    (hP : ∀ s ∈ S, s ∈ B.nonunits → ∃ a ∈ S, ∃ u ∈ S, u ∉ B.nonunits ∧ s * u = π * a)
    (hfrac : ∀ z : L, ∃ a ∈ S, ∃ b ∈ S, z = a / b) :
    ∀ z : L, z ≠ 0 → ∃ n : ℤ, ∃ u ∈ S, ∃ v ∈ S, u ∉ B.nonunits ∧ v ∉ B.nonunits ∧ z = π^n * (u / v) := by
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := hfrac z
  have ha0 : a ≠ 0 := by rintro rfl; exact hz (by simp)
  have hb0 : b ≠ 0 := by rintro rfl; exact hz (by simp)
  obtain ⟨n, u, hu, v, hv, h1, h2, h3⟩ := local_form B S hSB π hπS hπ hπ0 hP a ha ha0
  obtain ⟨m, u', hu', v', hv', h1', h2', h3'⟩ := local_form B S hSB π hπS hπ hπ0 hP b hb hb0
  have nz : ∀ {x : L}, x ∉ B.nonunits → x ≠ 0 := fun h h0 => h (by rw [h0]; exact zero_nu B)
  have hmulP : ∀ u ∈ S, ∀ v ∈ S, u ∉ B.nonunits → v ∉ B.nonunits → u * v ∉ B.nonunits := by
    intro u hu v hv h1 h2 h
    rcases nu_or B (hSB u hu) (hSB v hv) h with h | h
    · exact h1 h
    · exact h2 h
  refine ⟨(n:ℤ) - m, v * u', S.mul_mem hv hu', u * v', S.mul_mem hu hv', hmulP _ hv _ hu' h2 h1', hmulP _ hu _ hv' h1 h2', ?_⟩
  have e1 : a = π^n * v / u := by rw [eq_div_iff (nz h1)]; exact h3
  have e2 : b = π^m * v' / u' := by rw [eq_div_iff (nz h1')]; exact h3'
  rw [e1, e2, zpow_sub₀ hπ0, zpow_natCast, zpow_natCast]
  have := nz h1
  have := nz h1'
  have := nz h2'
  field_simp

theorem val_form (S : Subring L) (hSB : ∀ s ∈ S, s ∈ B) (π u v : L) (hu : u ∈ S) (hv : v ∈ S) (hu' : u ∉ B.nonunits)
    (hv' : v ∉ B.nonunits) (n : ℤ) : B.valuation (π^n * (u/v)) = (B.valuation π)^n := by
  rw [map_mul, map_div₀, one_of B (hSB u hu) hu', one_of B (hSB v hv) hv', map_zpow₀]; simp

theorem uniformizer_of (S : Subring L) [IsNoetherianRing S] (hSB : ∀ s ∈ S, s ∈ B) (π : L) (hπS : π ∈ S)
    (hπ : π ∈ B.nonunits) (hπ0 : π ≠ 0)
    (hP : ∀ s ∈ S, s ∈ B.nonunits → ∃ a ∈ S, ∃ u ∈ S, u ∉ B.nonunits ∧ s * u = π * a)
    (hfrac : ∀ z : L, ∃ a ∈ S, ∃ b ∈ S, z = a / b) : IsUniformizer B π := by
  refine ⟨hπ0, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · by_cases hz0 : z = 0
    · exact ⟨0, B.zero_mem, by rw [hz0, mul_zero]⟩
    obtain ⟨n, u, hu, v, hv, h1, h2, h3⟩ := local_form' B S hSB π hπS hπ hπ0 hP hfrac z hz0
    have hv1 := val_form B S hSB π u v hu hv h1 h2
    have hn : 1 ≤ n := by
      by_contra hn
      push Not at hn
      have hn' : 0 ≤ -n := by omega
      rw [nu_iff, h3, hv1] at hz
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn'
      have : n = -(m:ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast] at hz
      have hle : (B.valuation π)^m ≤ 1 := pow_le_one₀ zero_le' (le_of_lt hπ)
      have hne : (B.valuation π)^m ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hπ0)
      have := (one_le_inv₀ (zero_lt_iff.2 hne)).2 hle
      exact absurd hz (not_lt.2 this)
    refine ⟨π^(n-1)*(u/v), ?_, ?_⟩
    · rw [mem_iff, val_form B S hSB π u v hu hv h1 h2]
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n-1 by omega)
      rw [hm, zpow_natCast]
      exact pow_le_one₀ zero_le' (le_of_lt hπ)
    · rw [h3, ← mul_assoc, ← zpow_one_add₀ hπ0]; congr 2; ring
  · rintro ⟨b, hb, rfl⟩; exact nu_mul B hπ hb

theorem unique_of (B' : ValuationSubring L) (S : Subring L) [IsNoetherianRing S] (hSB : ∀ s ∈ S, s ∈ B) (hSB' : ∀ s ∈ S, s ∈ B')
    (π : L) (hπS : π ∈ S)
    (hπ : π ∈ B.nonunits) (hπ0 : π ≠ 0)
    (hP : ∀ s ∈ S, s ∈ B.nonunits → ∃ a ∈ S, ∃ u ∈ S, u ∉ B.nonunits ∧ s * u = π * a)
    (hfrac : ∀ z : L, ∃ a ∈ S, ∃ b ∈ S, z = a / b)
    (hsame : ∀ s ∈ S, s ∈ B.nonunits ↔ s ∈ B'.nonunits) : B ≤ B' := by
  intro z hz
  by_cases hz0 : z = 0
  · rw [hz0]; exact B'.zero_mem
  obtain ⟨n, u, hu, v, hv, h1, h2, h3⟩ := local_form' B S hSB π hπS hπ hπ0 hP hfrac z hz0
  have hv1 := val_form B S hSB π u v hu hv h1 h2
  have hv2 := val_form B' S hSB' π u v hu hv (fun h => h1 ((hsame _ hu).2 h)) (fun h => h2 ((hsame _ hv).2 h)) n
  have hn : 0 ≤ n := by
    by_contra hn
    push Not at hn
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    have hnm : n = -(m:ℤ) := by omega
    have hm0 : m ≠ 0 := by rintro rfl; simp at hnm; omega
    rw [mem_iff, h3, hv1, hnm, zpow_neg, zpow_natCast] at hz
    have hlt : (B.valuation π)^m < 1 := pow_lt_one₀ zero_le' hπ hm0
    have hne : (B.valuation π)^m ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hπ0)
    have := (one_lt_inv₀ (zero_lt_iff.2 hne)).2 hlt
    exact absurd hz (not_le.2 this)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn
  rw [mem_iff, h3, hv2, hm, zpow_natCast]
  exact pow_le_one₀ zero_le' (le_of_lt ((hsame _ hπS).1 hπ))
end

section
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- B is a place, with x, w in B, L = k(x,w), w^2 = h(x) -/
structure Chart (B : ValuationSubring L) (x w : L) (h : k[X]) : Prop where
  place : IsPlace k B
  hx : x ∈ B
  hw : w ∈ B
  eq : w^2 = aeval x h
  gen : IntermediateField.adjoin k {x, w} = ⊤
  tr : Transcendental k x

variable {B : ValuationSubring L} {x w : L} {h : k[X]}

theorem poly_mem (hk : ∀ c : k, algebraMap k L c ∈ B) (hx : x ∈ B) (q : k[X]) : aeval x q ∈ B := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact B.add_mem _ _ hp hq
  | monomial n a => rw [aeval_monomial]; exact B.mul_mem _ _ (hk a) (pow_mem hx n)

theorem const_nu (hk : ∀ c : k, algebraMap k L c ∈ B) (c : k) : algebraMap k L c ∈ B.nonunits ↔ c = 0 := by
  constructor
  · intro h
    by_contra hc
    have := nu_mul B h (hk c⁻¹)
    rw [← map_mul, mul_inv_cancel₀ hc, map_one] at this
    exact one_nu B this
  · rintro rfl; rw [map_zero]; exact zero_nu B

theorem poly_center (hk : ∀ c : k, algebraMap k L c ∈ B) (hx : x ∈ B) (x0 : k) (h0 : x - algebraMap k L x0 ∈ B.nonunits) (q : k[X]) :
    aeval x q - algebraMap k L (q.eval x0) ∈ B.nonunits := by
  obtain ⟨v, hv⟩ : (X - C x0) ∣ q - C (q.eval x0) := dvd_iff_isRoot.2 (by simp)
  have := congrArg (aeval x) hv
  simp only [map_sub, map_mul, aeval_X, aeval_C] at this
  rw [this]; exact nu_mul B h0 (poly_mem hk hx v)

theorem poly_nu (hk : ∀ c : k, algebraMap k L c ∈ B) (hx : x ∈ B) (x0 : k) (h0 : x - algebraMap k L x0 ∈ B.nonunits) (q : k[X]) :
    aeval x q ∈ B.nonunits ↔ q.eval x0 = 0 := by
  have h1 := poly_center hk hx x0 h0 q
  rw [← const_nu hk]
  constructor
  · intro h2; have := nu_sub B h2 h1; rwa [sub_sub_cancel] at this
  · intro h2; have := nu_add B h1 h2; rwa [sub_add_cancel] at this

theorem adj_form (hC : Chart B x w h) (s : L) (hs : s ∈ Algebra.adjoin k {x, w}) : ∃ a b : k[X], s = aeval x a + aeval x b * w := by
  induction hs using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | rfl
    · exact ⟨X, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | algebraMap c => exact ⟨C c, 0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, b, rfl⟩ := hy; obtain ⟨c, d, rfl⟩ := hz
    exact ⟨a+c, b+d, by simp only [map_add]; ring⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, b, rfl⟩ := hy; obtain ⟨c, d, rfl⟩ := hz
    exact ⟨a*c+b*d*h, a*d+b*c, by simp only [map_add, map_mul, ← hC.eq]; ring⟩

theorem form_adj (a b : k[X]) : aeval x a + aeval x b * w ∈ Algebra.adjoin k {x, w} := by
  have h1 : x ∈ Algebra.adjoin k {x, w} := Algebra.subset_adjoin (by simp)
  have h2 : w ∈ Algebra.adjoin k {x, w} := Algebra.subset_adjoin (by simp)
  have h3 : ∀ q : k[X], aeval x q ∈ Algebra.adjoin k {x, w} := fun q =>
    (Algebra.adjoin_mono (by simp : ({x} : Set L) ⊆ {x, w})) (aeval_mem_adjoin_singleton k x)
  exact add_mem (h3 a) (mul_mem (h3 b) h2)

theorem adj_noeth (x w : L) : IsNoetherianRing (Algebra.adjoin k {x, w}).toSubring := by
  have h1 : (Algebra.adjoin k ({x, w} : Set L)).FG := Subalgebra.fg_def.2 ⟨{x, w}, by simp, rfl⟩
  have h2 : Algebra.FiniteType k (Algebra.adjoin k ({x, w} : Set L)) := (Subalgebra.fg_iff_finiteType _).1 h1
  exact Algebra.FiniteType.isNoetherianRing k (Algebra.adjoin k ({x, w} : Set L))

theorem adj_frac (hC : Chart B x w h) (z : L) : ∃ a ∈ (Algebra.adjoin k {x, w}).toSubring, ∃ b ∈ (Algebra.adjoin k {x, w}).toSubring, z = a / b := by
  have : z ∈ IntermediateField.adjoin k {x, w} := by rw [hC.gen]; trivial
  obtain ⟨a, ha, b, hb, e⟩ := IntermediateField.mem_adjoin_iff_div.1 this
  exact ⟨a, ha, b, hb, e⟩

theorem adj_mem (hC : Chart B x w h) (s : L) (hs : s ∈ (Algebra.adjoin k {x, w}).toSubring) : s ∈ B := by
  obtain ⟨a, b, rfl⟩ := adj_form hC s hs
  exact B.add_mem _ _ (poly_mem hC.place.2 hC.hx a) (B.mul_mem _ _ (poly_mem hC.place.2 hC.hx b) hC.hw)

theorem exists_root_nu [IsAlgClosed k] (hk : ∀ c : k, algebraMap k L c ∈ B) (hx : x ∈ B) :
    ∀ n : ℕ, ∀ q : k[X], q.natDegree = n → q ≠ 0 → aeval x q ∈ B.nonunits → ∃ x0 : k, x - algebraMap k L x0 ∈ B.nonunits := by
  intro n
  induction n with
  | zero =>
    intro q hq hq0 hn
    rw [eq_C_of_natDegree_eq_zero hq, aeval_C, const_nu hk] at hn
    exfalso; apply hq0; rw [eq_C_of_natDegree_eq_zero hq, hn, C_0]
  | succ n ih =>
    intro q hq hq0 hn
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (by
      intro h; rw [natDegree_eq_of_degree_eq_some h] at hq; simp at hq)
    obtain ⟨v, rfl⟩ := dvd_iff_isRoot.2 hc
    rw [map_mul] at hn
    rcases nu_or B (by simpa using B.sub_mem hx (hk c)) (poly_mem hk hx v) hn with h1 | h1
    · exact ⟨c, by simpa using h1⟩
    · have hv0 : v ≠ 0 := right_ne_zero_of_mul hq0
      refine ih v ?_ hv0 h1
      rw [natDegree_mul (X_sub_C_ne_zero c) hv0, natDegree_X_sub_C] at hq; omega

theorem center [IsAlgClosed k] (hC : Chart B x w h) : ∃ x0 w0 : k, w0^2 = h.eval x0 ∧
    x - algebraMap k L x0 ∈ B.nonunits ∧ w - algebraMap k L w0 ∈ B.nonunits := by
  have hk := hC.place.2
  have hinj : ∀ q : k[X], aeval x q = 0 → q = 0 := fun q hq => by
    by_contra hne; exact hC.tr ⟨q, hne, hq⟩
  obtain ⟨x0, hx0⟩ : ∃ x0 : k, x - algebraMap k L x0 ∈ B.nonunits := by
    obtain ⟨s, hs, hsn, hs0⟩ : ∃ s ∈ (Algebra.adjoin k {x, w}).toSubring, s ∈ B.nonunits ∧ s ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hC.place.1
      rw [eq_top_iff]
      intro z _
      obtain ⟨a, ha, b, hb, rfl⟩ := adj_frac hC z
      by_cases hb0 : b = 0
      · rw [hb0, div_zero]; exact B.zero_mem
      have hbn : b ∉ B.nonunits := fun h => hb0 (hcon b hb h)
      rw [mem_iff, map_div₀, one_of B (adj_mem hC b hb) hbn, div_one]
      exact (mem_iff B).1 (adj_mem hC a ha)
    obtain ⟨a, b, rfl⟩ := adj_form hC s hs
    by_cases hN : a^2 - b^2*h = 0
    · have e : (aeval x a + aeval x b * w) * (aeval x a - aeval x b * w) = 0 := by
        have := congrArg (aeval x) hN
        simp only [map_sub, map_mul, map_pow, map_zero, ← hC.eq] at this
        linear_combination this
      have e2 := (mul_eq_zero.1 e).resolve_left hs0
      have e3 : aeval x a + aeval x b * w = aeval x (a + a) := by rw [map_add]; linear_combination -e2
      rw [e3] at hsn hs0
      exact exists_root_nu hk hC.hx _ (a+a) rfl (by intro h; rw [h, map_zero] at hs0; exact hs0 rfl) hsn
    · apply exists_root_nu hk hC.hx _ (a^2 - b^2*h) rfl hN
      have : aeval x (a^2 - b^2*h) = (aeval x a + aeval x b * w) * (aeval x a - aeval x b * w) := by
        simp only [map_sub, map_mul, map_pow, ← hC.eq]; ring
      rw [this]
      exact nu_mul B hsn (B.sub_mem (poly_mem hk hC.hx a) (B.mul_mem _ _ (poly_mem hk hC.hx b) hC.hw))
  obtain ⟨w0, hw0⟩ := IsAlgClosed.exists_pow_nat_eq (h.eval x0) (n := 2) (by norm_num)
  have h1 : (w - algebraMap k L w0) * (w + algebraMap k L w0) ∈ B.nonunits := by
    have : (w - algebraMap k L w0) * (w + algebraMap k L w0) = aeval x h - algebraMap k L (h.eval x0) := by
      rw [← hC.eq, ← hw0, map_pow]; ring
    rw [this]; exact poly_center hk hC.hx x0 hx0 h
  rcases nu_or B (B.sub_mem hC.hw (hk w0)) (B.add_mem _ _ hC.hw (hk w0)) h1 with h2 | h2
  · exact ⟨x0, w0, hw0, hx0, h2⟩
  · exact ⟨x0, -w0, by rw [neg_sq]; exact hw0, hx0, by rw [map_neg, sub_neg_eq_add]; exact h2⟩

theorem form_nu (hC : Chart B x w h) (x0 w0 : k) (hx0 : x - algebraMap k L x0 ∈ B.nonunits)
    (hw0 : w - algebraMap k L w0 ∈ B.nonunits) (a b : k[X]) :
    aeval x a + aeval x b * w ∈ B.nonunits ↔ a.eval x0 + b.eval x0 * w0 = 0 := by
  have hk := hC.place.2
  have h1 : (aeval x a + aeval x b * w) - algebraMap k L (a.eval x0 + b.eval x0 * w0) ∈ B.nonunits := by
    have : (aeval x a + aeval x b * w) - algebraMap k L (a.eval x0 + b.eval x0 * w0) =
      (aeval x a - algebraMap k L (a.eval x0)) + (aeval x b - algebraMap k L (b.eval x0)) * w + algebraMap k L (b.eval x0) * (w - algebraMap k L w0) := by
      rw [map_add, map_mul]; ring
    rw [this]
    exact nu_add B (nu_add B (poly_center hk hC.hx x0 hx0 a) (nu_mul B (poly_center hk hC.hx x0 hx0 b) hC.hw)) (nu_mul' B (hk _) hw0)
  rw [← const_nu hk]
  constructor
  · intro h2; have := nu_sub B h2 h1; rwa [sub_sub_cancel] at this
  · intro h2; have := nu_add B h1 h2; rwa [sub_add_cancel] at this

theorem ne_const (hC : Chart B x w h) (x0 : k) : x - algebraMap k L x0 ≠ 0 := by
  intro h0
  apply hC.tr
  rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap x0

theorem hP_smooth [CharZero k] (hC : Chart B x w h) (x0 w0 : k) (he : w0^2 = h.eval x0) (hx0 : x - algebraMap k L x0 ∈ B.nonunits)
    (hw0 : w - algebraMap k L w0 ∈ B.nonunits) (hne : w0 ≠ 0) :
    ∀ s ∈ (Algebra.adjoin k {x, w}).toSubring, s ∈ B.nonunits → ∃ a ∈ (Algebra.adjoin k {x, w}).toSubring,
      ∃ u ∈ (Algebra.adjoin k {x, w}).toSubring, u ∉ B.nonunits ∧ s * u = (x - algebraMap k L x0) * a := by
  intro s hs hsn
  obtain ⟨a, b, rfl⟩ := adj_form hC s hs
  have h0 := (form_nu hC x0 w0 hx0 hw0 a b).1 hsn
  obtain ⟨a1, ha1⟩ : (X - C x0) ∣ a - C (a.eval x0) := dvd_iff_isRoot.2 (by simp)
  obtain ⟨b1, hb1⟩ : (X - C x0) ∣ b - C (b.eval x0) := dvd_iff_isRoot.2 (by simp)
  obtain ⟨h1, hh1⟩ : (X - C x0) ∣ h - C (h.eval x0) := dvd_iff_isRoot.2 (by simp)
  have ea := congrArg (aeval x) ha1
  have eb := congrArg (aeval x) hb1
  have eh := congrArg (aeval x) hh1
  simp only [map_sub, map_mul, aeval_X, aeval_C] at ea eb eh
  rw [← hC.eq, ← he, map_pow] at eh
  have h0' := congrArg (algebraMap k L) h0
  rw [map_add, map_mul, map_zero] at h0'
  have hmw : w ∈ (Algebra.adjoin k {x, w}).toSubring := Algebra.subset_adjoin (by simp)
  have hmc : ∀ c : k, algebraMap k L c ∈ (Algebra.adjoin k {x, w}).toSubring := fun c => Subalgebra.algebraMap_mem _ c
  have hmp : ∀ q : k[X], aeval x q ∈ (Algebra.adjoin k {x, w}).toSubring := fun q => by
    have := form_adj (x := x) (w := w) q 0
    simpa using this
  refine ⟨(aeval x a1 + aeval x b1 * w) * (w + algebraMap k L w0) + algebraMap k L (b.eval x0) * aeval x h1, ?_, w + algebraMap k L w0, ?_, ?_, ?_⟩
  · exact add_mem (mul_mem (add_mem (hmp _) (mul_mem (hmp _) hmw)) (add_mem hmw (hmc _))) (mul_mem (hmc _) (hmp _))
  · exact add_mem hmw (hmc _)
  · intro hcon
    have := nu_sub B hcon hw0
    have e : w + algebraMap k L w0 - (w - algebraMap k L w0) = algebraMap k L (2*w0) := by rw [map_mul, map_ofNat]; ring
    rw [e, const_nu hC.place.2] at this
    exact hne ((mul_eq_zero.1 this).resolve_left two_ne_zero)
  · linear_combination (w + algebraMap k L w0) * ea + (w + algebraMap k L w0) * w * eb + algebraMap k L (b.eval x0) * eh + (w + algebraMap k L w0) * h0'

theorem unif_smooth [CharZero k] (hC : Chart B x w h) (x0 w0 : k) (he : w0^2 = h.eval x0) (hx0 : x - algebraMap k L x0 ∈ B.nonunits)
    (hw0 : w - algebraMap k L w0 ∈ B.nonunits) (hne : w0 ≠ 0) : IsUniformizer B (x - algebraMap k L x0) := by
  have := adj_noeth (k := k) x w
  have hmx : x - algebraMap k L x0 ∈ (Algebra.adjoin k {x, w}).toSubring :=
    sub_mem (Algebra.subset_adjoin (by simp)) (Subalgebra.algebraMap_mem _ x0)
  exact uniformizer_of B _ (adj_mem hC) _ hmx hx0 (ne_const hC x0) (hP_smooth hC x0 w0 he hx0 hw0 hne) (adj_frac hC)

theorem unique_smooth [CharZero k] {B' : ValuationSubring L} (hC : Chart B x w h) (hC' : Chart B' x w h) (x0 w0 : k) (he : w0^2 = h.eval x0) (hx0 : x - algebraMap k L x0 ∈ B.nonunits)
    (hw0 : w - algebraMap k L w0 ∈ B.nonunits) (hx0' : x - algebraMap k L x0 ∈ B'.nonunits)
    (hw0' : w - algebraMap k L w0 ∈ B'.nonunits) (hne : w0 ≠ 0) : B ≤ B' := by
  have := adj_noeth (k := k) x w
  have hmx : x - algebraMap k L x0 ∈ (Algebra.adjoin k {x, w}).toSubring :=
    sub_mem (Algebra.subset_adjoin (by simp)) (Subalgebra.algebraMap_mem _ x0)
  refine unique_of B B' _ (adj_mem hC) (adj_mem hC') _ hmx hx0 (ne_const hC x0) (hP_smooth hC x0 w0 he hx0 hw0 hne) (adj_frac hC) ?_
  intro s hs
  obtain ⟨a, b, rfl⟩ := adj_form hC s hs
  rw [form_nu hC x0 w0 hx0 hw0, form_nu hC' x0 w0 hx0' hw0']

theorem unif_branch (hC : Chart B x w h) (x0 : k) (he : h.eval x0 = 0) (hd : h.derivative.eval x0 ≠ 0)
    (hx0 : x - algebraMap k L x0 ∈ B.nonunits) (hw0 : w ∈ B.nonunits) : IsUniformizer B w := by
  have := adj_noeth (k := k) x w
  have hmw : w ∈ (Algebra.adjoin k {x, w}).toSubring := Algebra.subset_adjoin (by simp)
  have hmp : ∀ q : k[X], aeval x q ∈ (Algebra.adjoin k {x, w}).toSubring := fun q => by
    have := form_adj (x := x) (w := w) q 0
    simpa using this
  obtain ⟨h1, hh1⟩ : (X - C x0) ∣ h := dvd_iff_isRoot.2 he
  have h10 : h1.eval x0 ≠ 0 := by
    rw [hh1, derivative_mul] at hd; simpa using hd
  have eh := congrArg (aeval x) hh1
  simp only [map_sub, map_mul, aeval_X, aeval_C] at eh
  rw [← hC.eq] at eh
  have hwne : w ≠ 0 := by
    rintro rfl
    have h0 : aeval x h = 0 := by rw [← hC.eq]; ring
    have : h = 0 := by by_contra hne; exact hC.tr ⟨h, hne, h0⟩
    rw [this] at hd; simp at hd
  refine uniformizer_of B _ (adj_mem hC) _ hmw hw0 hwne ?_ (adj_frac hC)
  intro s hs hsn
  obtain ⟨a, b, rfl⟩ := adj_form hC s hs
  have h0 := (form_nu hC x0 0 hx0 (by simpa using hw0) a b).1 hsn
  rw [mul_zero, add_zero] at h0
  obtain ⟨a1, ha1⟩ : (X - C x0) ∣ a := dvd_iff_isRoot.2 h0
  have ea := congrArg (aeval x) ha1
  simp only [map_sub, map_mul, aeval_X, aeval_C] at ea
  refine ⟨w * aeval x a1 + aeval x b * aeval x h1, add_mem (mul_mem hmw (hmp _)) (mul_mem (hmp _) (hmp _)), aeval x h1, hmp _, ?_, ?_⟩
  · rw [poly_nu hC.place.2 hC.hx x0 hx0]; exact h10
  · linear_combination aeval x h1 * ea - aeval x a1 * eh
end
end Pl

namespace Pl
open Polynomial OMA.S_mo_420548_c2

section
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

theorem alg_aeval {x : L} (hx : IsAlgebraic k x) (f : k[X]) : IsAlgebraic k (aeval x f) := by
  have hm : ∀ q : k[X], aeval x q ∈ algebraicClosure k L := by
    intro q
    have hx' : x ∈ algebraicClosure k L := mem_algebraicClosure_iff.2 hx
    have e := aeval_algebraMap_apply L (⟨x, hx'⟩ : algebraicClosure k L) q
    change aeval x q = _ at e
    rw [e]; exact (aeval (⟨x, hx'⟩ : algebraicClosure k L) q).2
  exact mem_algebraicClosure_iff.1 (hm f)

theorem rev_eval (x : L) (hx0 : x ≠ 0) (q : k[X]) : aeval x q = aeval x⁻¹ q.reverse * x ^ q.natDegree := by
  let : Invertible x := invertibleOfNonzero hx0
  have := eval₂_reverse_mul_pow (algebraMap k L) x q
  rw [invOf_eq_inv] at this
  exact this.symm

theorem rev_zero (q : k[X]) (hq : q.Monic) : q.reverse.eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]; exact hq

theorem rev_unit {B : ValuationSubring L} (hk : ∀ c : k, algebraMap k L c ∈ B) {x : L} (hx : x ∉ B) (q : k[X]) (hq : q.Monic) :
    aeval x⁻¹ q.reverse ∈ B ∧ aeval x⁻¹ q.reverse ∉ B.nonunits := by
  have hi := inv_nu B hx
  have h0 : x⁻¹ - algebraMap k L 0 ∈ B.nonunits := by simpa using hi
  refine ⟨poly_mem hk (nu_mem B hi) _, ?_⟩
  rw [poly_nu hk (nu_mem B hi) 0 h0, rev_zero q hq]; exact one_ne_zero

theorem sq_mem {B : ValuationSubring L} {w : L} (h : w^2 ∈ B) : w ∈ B := by
  rcases B.mem_or_inv_mem w with h' | h'
  · exact h'
  · by_cases hw : w = 0
    · rw [hw]; exact B.zero_mem
    have := B.mul_mem _ _ h h'
    have e : w^2 * w⁻¹ = w := by field_simp
    rwa [e] at this

theorem chart_fin {B : ValuationSubring L} {x w : L} {h : k[X]} (hp : IsPlace k B) (eq : w^2 = aeval x h)
    (gen : IntermediateField.adjoin k {x, w} = ⊤) (tr : Transcendental k x) (hx : x ∈ B) : Chart B x w h :=
  ⟨hp, hx, sq_mem (by rw [eq]; exact poly_mem hp.2 hx h), eq, gen, tr⟩

theorem chart_inf {B : ValuationSubring L} {x w : L} {h : k[X]} (hp : IsPlace k B) (eq : w^2 = aeval x h)
    (gen : IntermediateField.adjoin k {x, w} = ⊤) (tr : Transcendental k x) (hm : h.Monic) (n : ℕ) (hn : h.natDegree = 2*n)
    (hx : x ∉ B) : Chart B x⁻¹ (w * (x⁻¹)^n) h.reverse := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx B.zero_mem
  have e : (w * (x⁻¹)^n)^2 = aeval x⁻¹ h.reverse := by
    rw [mul_pow, eq, rev_eval x hx0 h, hn]
    have : x^(2*n) * ((x⁻¹)^n)^2 = 1 := by
      rw [← pow_mul, mul_comm n 2, ← mul_pow, mul_inv_cancel₀ hx0, one_pow]
    linear_combination aeval x⁻¹ h.reverse * this
  have hi := nu_mem B (inv_nu B hx)
  refine ⟨hp, hi, sq_mem (by rw [e]; exact poly_mem hp.2 hi _), e, ?_, ?_⟩
  · rw [eq_top_iff, ← gen, IntermediateField.adjoin_le_iff]
    have h1 : x⁻¹ ∈ IntermediateField.adjoin k {x⁻¹, w * (x⁻¹)^n} := IntermediateField.subset_adjoin _ _ (by simp)
    have h2 : w * (x⁻¹)^n ∈ IntermediateField.adjoin k {x⁻¹, w * (x⁻¹)^n} := IntermediateField.subset_adjoin _ _ (by simp)
    have h3 : x ∈ IntermediateField.adjoin k {x⁻¹, w * (x⁻¹)^n} := by
      have := inv_mem h1; rwa [inv_inv] at this
    rintro z (rfl | rfl)
    · exact h3
    · have := mul_mem h2 (pow_mem h3 n)
      have e' : z * (x⁻¹)^n * x^n = z := by rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, mul_one]
      rwa [e'] at this
  · intro h; apply tr; have := h.inv; rwa [inv_inv] at this

theorem center_inf [IsAlgClosed k] {B : ValuationSubring L} {x w : L} {h : k[X]} (n : ℕ) (hm : h.Monic)
    (hC : Chart B x⁻¹ (w * (x⁻¹)^n) h.reverse) (hx : x ∉ B) :
    ∃ ε : k, ε^2 = 1 ∧ x⁻¹ - algebraMap k L 0 ∈ B.nonunits ∧ w * (x⁻¹)^n - algebraMap k L ε ∈ B.nonunits := by
  obtain ⟨x0, w0, he, h1, h2⟩ := center hC
  have hi := inv_nu B hx
  have : x0 = 0 := by
    have := nu_sub B hi h1
    rwa [sub_sub_cancel, const_nu hC.place.2] at this
  subst this
  exact ⟨w0, by rw [he, rev_zero h hm], h1, h2⟩
end

theorem nu_comap {K L : Type*} [Field K] [Field L] [Algebra K L] {A : ValuationSubring K} {B : ValuationSubring L}
    (hAB : LiesAbove A B) (z : K) : z ∈ A.nonunits ↔ algebraMap K L z ∈ B.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, map_eq_zero]
  have : z⁻¹ ∈ A ↔ algebraMap K L z⁻¹ ∈ B := by rw [← hAB]; rfl
  rw [this]

theorem mem_comap' {K L : Type*} [Field K] [Field L] [Algebra K L] {A : ValuationSubring K} {B : ValuationSubring L}
    (hAB : LiesAbove A B) (z : K) : z ∈ A ↔ algebraMap K L z ∈ B := by rw [← hAB]; rfl

theorem place_above {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    {A : ValuationSubring K} {B : ValuationSubring L} (hAB : LiesAbove A B) (hA : IsPlace k A) : IsPlace k B := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    apply hA.1
    rw [eq_top_iff]; intro z _
    rw [mem_comap' hAB]; trivial
  · intro c
    rw [IsScalarTower.algebraMap_apply k K L, ← mem_comap' hAB]; exact hA.2 c

theorem exists_above {K L : Type*} [Field K] [Field L] [Algebra K L] (A : ValuationSubring K) :
    ∃ B : ValuationSubring L, LiesAbove A B := by
  let φ := algebraMap K L
  let R : Subring L := A.toSubring.map φ
  let e : A.toSubring →+* R := (φ.comp A.toSubring.subtype).codRestrict R (fun a => ⟨a, a.2, rfl⟩)
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      exact Subtype.ext (φ.injective (congrArg Subtype.val h))
    · rintro ⟨_, a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
  let E : A.toSubring ≃+* R := RingEquiv.ofBijective e he
  let I : Ideal R := (IsLocalRing.maximalIdeal A).comap (E.symm : R →+* A.toSubring)
  have hI : I ≠ ⊤ := Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  obtain ⟨B, hB1, hB2⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨B, ?_⟩
  ext z
  change φ z ∈ B ↔ z ∈ A
  have hin : ∀ z ∈ A, φ z ∈ B := fun z hz => hB1 ⟨z, hz, rfl⟩
  refine ⟨fun h => ?_, hin z⟩
  by_contra hz
  have hi := inv_nu A hz
  have hmem : φ z⁻¹ ∈ B.nonunits := by
    apply hB2
    refine ⟨E ⟨z⁻¹, nu_mem A hi⟩, ?_, rfl⟩
    change E.symm (E ⟨z⁻¹, nu_mem A hi⟩) ∈ IsLocalRing.maximalIdeal A
    rw [RingEquiv.symm_apply_apply]
    exact A.coe_mem_nonunits_iff.1 hi
  have hz0 : z ≠ 0 := by rintro rfl; exact hz A.zero_mem
  have := nu_mul B hmem h
  rw [← map_mul, inv_mul_cancel₀ hz0, map_one] at this
  exact one_nu B this

/-- the data of the cover -/
structure Data (k K L : Type*) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    (q f g h : k[X]) (t y : K) (x w : L) : Prop where
  comp : q.comp f = g^2 * h
  der : derivative f = C 7 * g
  q4 : q.natDegree = 4
  f7 : f.natDegree = 7
  g6 : g.natDegree = 6
  h16 : h.natDegree = 16
  qm : q.Monic
  fm : f.Monic
  gm : g.Monic
  hm : h.Monic
  sep : ∀ z, q.eval z = 0 → q.derivative.eval z ≠ 0
  ht : Transcendental k t
  hy : y^2 = aeval t q
  hK : IntermediateField.adjoin k {t, y} = ⊤
  hL : IntermediateField.adjoin k {x, w} = ⊤
  hx : algebraMap K L t = aeval x f
  hw : algebraMap K L y = aeval x g * w
  hxw : w^2 = aeval x h

section
variable {k K L : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  {q f g h : k[X]} {t y : K} {x w : L}

theorem key (hc : q.comp f = g^2 * h) (hd : derivative f = C 7 * g) (hg : g ≠ 0) :
    C 7 * (derivative q).comp f = 2 * derivative g * h + g * derivative h := by
  have := congrArg derivative hc
  rw [derivative_comp, hd, derivative_mul, derivative_pow] at this
  apply mul_left_cancel₀ hg
  simp only [Nat.cast_ofNat, map_ofNat, Nat.add_one_sub_one, pow_one] at this ⊢
  linear_combination this

theorem Data.trx (D : Data k K L q f g h t y x w) : Transcendental k x := by
  intro hx
  apply (transcendental_algebraMap_iff (algebraMap K L).injective).2 D.ht
  rw [D.hx]
  exact alg_aeval hx f

theorem Data.fin (D : Data k K L q f g h t y x w) {A : ValuationSubring K} {B : ValuationSubring L} (hA : IsPlace k A)
    (hAB : LiesAbove A B) (htA : t ∈ A) : HasRamificationIndex A B 1 := by
  have hB := place_above hAB hA
  have hk := hB.2
  have hxB : x ∈ B := by
    by_contra hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hx B.zero_mem
    have h1 := (mem_comap' hAB t).1 htA
    rw [D.hx, rev_eval x hx0 f, D.f7] at h1
    obtain ⟨u1, u2⟩ := rev_unit hk hx f D.fm
    have h2 := nu_mul B (inv_nu B hx) (pow_mem (nu_mem B (inv_nu B hx)) 6)
    have h3 := nu_mul B h2 h1
    have e : x⁻¹ * (x⁻¹)^6 * (aeval x⁻¹ f.reverse * x^7) = aeval x⁻¹ f.reverse := by
      have : (x⁻¹)^7 * x^7 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
      linear_combination aeval x⁻¹ f.reverse * this
    rw [e] at h3; exact u2 h3
  have hC := chart_fin hB D.hxw D.hL D.trx hxB
  have hCA := chart_fin hA D.hy D.hK D.ht htA
  obtain ⟨x0, w0, he, hx0, hw0⟩ := center hC
  have hg0 : g ≠ 0 := D.gm.ne_zero
  have hkey := congrArg (eval x0) (key D.comp D.der hg0)
  simp only [eval_mul, eval_add, eval_comp, eval_C, eval_ofNat] at hkey
  have hcomp := congrArg (eval x0) D.comp
  simp only [eval_mul, eval_pow, eval_comp] at hcomp
  have ht0 : t - algebraMap k K (f.eval x0) ∈ A.nonunits := by
    rw [nu_comap hAB, map_sub, D.hx, ← IsScalarTower.algebraMap_apply]
    exact poly_center hk hxB x0 hx0 f
  have hy0 : y - algebraMap k K (g.eval x0 * w0) ∈ A.nonunits := by
    rw [nu_comap hAB, map_sub, D.hw, ← IsScalarTower.algebraMap_apply, map_mul]
    have : aeval x g * w - algebraMap k L (g.eval x0) * algebraMap k L w0 =
      (aeval x g - algebraMap k L (g.eval x0)) * w + algebraMap k L (g.eval x0) * (w - algebraMap k L w0) := by ring
    rw [this]
    exact nu_add B (nu_mul B (poly_center hk hxB x0 hx0 g) hC.hw) (nu_mul' B (hk _) hw0)
  have hyq : (g.eval x0 * w0)^2 = q.eval (f.eval x0) := by rw [hcomp, ← he]; ring
  have h70 : (7:k) ≠ 0 := by norm_num
  by_cases hw00 : w0 = 0
  · subst hw00
    have hh0 : h.eval x0 = 0 := by rw [← he]; ring
    have hq0 : q.eval (f.eval x0) = 0 := by rw [← hyq]; ring
    have hq1 := D.sep _ hq0
    have hne : g.eval x0 * h.derivative.eval x0 ≠ 0 := by
      intro h0
      apply hq1
      apply mul_left_cancel₀ h70
      rw [hkey, hh0, h0]; ring
    have hu := unif_branch hC x0 hh0 (right_ne_zero_of_mul hne) hx0 (by simpa using hw0)
    have hu' := unif_branch hCA (f.eval x0) hq0 hq1 ht0 (by simpa using hy0)
    refine ⟨y, w, aeval x g, hu', hu, poly_mem hk hxB g, ?_, ?_⟩
    · rw [poly_nu hk hxB x0 hx0]; exact left_ne_zero_of_mul hne
    · rw [D.hw, pow_one]
  by_cases hgz : g.eval x0 = 0
  · have hq0 : q.eval (f.eval x0) = 0 := by rw [← hyq, hgz]; ring
    have hq1 := D.sep _ hq0
    have hne : g.derivative.eval x0 ≠ 0 := by
      intro h0
      apply hq1
      apply mul_left_cancel₀ h70
      rw [hkey, hgz, h0]; ring
    have hu := unif_smooth hC x0 w0 he hx0 hw0 hw00
    have hu' := unif_branch hCA (f.eval x0) hq0 hq1 ht0 (by rw [hgz] at hy0; simpa using hy0)
    obtain ⟨g1, hg1⟩ : (X - C x0) ∣ g := dvd_iff_isRoot.2 hgz
    have hg10 : g1.eval x0 ≠ 0 := by
      rw [hg1, derivative_mul] at hne; simpa using hne
    have eg := congrArg (aeval x) hg1
    simp only [map_sub, map_mul, aeval_X, aeval_C] at eg
    refine ⟨y, x - algebraMap k L x0, aeval x g1 * w, hu', hu, B.mul_mem _ _ (poly_mem hk hxB g1) hC.hw, ?_, ?_⟩
    · intro hcon
      rcases nu_or B (poly_mem hk hxB g1) hC.hw hcon with h1 | h1
      · rw [poly_nu hk hxB x0 hx0] at h1; exact hg10 h1
      · have := nu_sub B h1 hw0
        rw [sub_sub_cancel, const_nu hk] at this; exact hw00 this
    · rw [D.hw, pow_one, eg]; ring
  · have hu := unif_smooth hC x0 w0 he hx0 hw0 hw00
    have hu' := unif_smooth hCA (f.eval x0) (g.eval x0 * w0) hyq ht0 hy0 (mul_ne_zero hgz hw00)
    obtain ⟨f1, hf1⟩ : (X - C x0) ∣ f - C (f.eval x0) := dvd_iff_isRoot.2 (by simp)
    have hf10 : f1.eval x0 ≠ 0 := by
      have := congrArg (fun p => (derivative p).eval x0) hf1
      simp [derivative_mul, D.der] at this
      rw [← this]; exact mul_ne_zero h70 hgz
    have ef := congrArg (aeval x) hf1
    simp only [map_sub, map_mul, aeval_X, aeval_C] at ef
    refine ⟨t - algebraMap k K (f.eval x0), x - algebraMap k L x0, aeval x f1, hu', hu, poly_mem hk hxB f1, ?_, ?_⟩
    · rw [poly_nu hk hxB x0 hx0]; exact hf10
    · rw [map_sub, D.hx, ← IsScalarTower.algebraMap_apply, ef, pow_one]; ring

theorem Data.notx (D : Data k K L q f g h t y x w) {A : ValuationSubring K} {B : ValuationSubring L} (hA : IsPlace k A)
    (hAB : LiesAbove A B) (htA : t ∉ A) : x ∉ B := by
  intro hx
  apply htA
  rw [mem_comap' hAB, D.hx]
  exact poly_mem (place_above hAB hA).2 hx f

theorem Data.inf (D : Data k K L q f g h t y x w) {A : ValuationSubring K} {B : ValuationSubring L} (hA : IsPlace k A)
    (hAB : LiesAbove A B) (htA : t ∉ A) : HasRamificationIndex A B 7 := by
  have hB := place_above hAB hA
  have hxB := D.notx hA hAB htA
  have hx0 : x ≠ 0 := by rintro rfl; exact hxB B.zero_mem
  have hC := chart_inf hB D.hxw D.hL D.trx D.hm 8 D.h16 hxB
  have hCA := chart_inf hA D.hy D.hK D.ht D.qm 2 D.q4 htA
  obtain ⟨ε, hε, h1, h2⟩ := center_inf 8 D.hm hC hxB
  obtain ⟨δ, hδ, h1', h2'⟩ := center_inf 2 D.qm hCA htA
  have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε
  have hδ0 : δ ≠ 0 := by rintro rfl; norm_num at hδ
  have hu := unif_smooth hC 0 ε (by rw [hε, rev_zero _ D.hm]) h1 h2 hε0
  have hu' := unif_smooth hCA 0 δ (by rw [hδ, rev_zero _ D.qm]) h1' h2' hδ0
  rw [map_zero, sub_zero] at hu hu'
  obtain ⟨u1, u2⟩ := rev_unit hB.2 hxB f D.fm
  have hv := one_of B u1 u2
  refine ⟨t⁻¹, x⁻¹, (aeval x⁻¹ f.reverse)⁻¹, hu', hu, ?_, ?_, ?_⟩
  · rw [mem_iff, map_inv₀, hv, inv_one]
  · rw [nu_iff, map_inv₀, hv, inv_one]; exact lt_irrefl _
  · rw [map_inv₀, D.hx, rev_eval x hx0 f, D.f7, mul_inv, inv_pow]

theorem Data.cen (D : Data k K L q f g h t y x w) {A : ValuationSubring K} {B : ValuationSubring L} (hA : IsPlace k A)
    (hAB : LiesAbove A B) (htA : t ∉ A) (δ ε : k) (h2' : y * (t⁻¹)^2 - algebraMap k K δ ∈ A.nonunits)
    (h2 : w * (x⁻¹)^8 - algebraMap k L ε ∈ B.nonunits) : ε = δ := by
  have hB := place_above hAB hA
  have hk := hB.2
  have hxB := D.notx hA hAB htA
  have hx0 : x ≠ 0 := by rintro rfl; exact hxB B.zero_mem
  have hi := inv_nu B hxB
  have hi0 : x⁻¹ - algebraMap k L 0 ∈ B.nonunits := by simpa using hi
  rw [nu_comap hAB, map_sub, map_mul, map_pow, map_inv₀, D.hx, D.hw, ← IsScalarTower.algebraMap_apply, rev_eval x hx0 f, rev_eval x hx0 g, D.f7, D.g6] at h2'
  obtain ⟨u1, u2⟩ := rev_unit hk hxB f D.fm
  have hf0 : aeval x⁻¹ f.reverse ≠ 0 := by intro h; rw [h] at u2; exact u2 (zero_nu B)
  have hf := poly_center hk (nu_mem B hi) 0 hi0 f.reverse
  have hg := poly_center hk (nu_mem B hi) 0 hi0 g.reverse
  have hgB := poly_mem hk (nu_mem B hi) g.reverse
  rw [rev_zero f D.fm, map_one] at hf
  rw [rev_zero g D.gm, map_one] at hg
  set F := aeval x⁻¹ f.reverse
  set G := aeval x⁻¹ g.reverse
  have hwB : w * (x⁻¹)^8 ∈ B := by
    have := B.add_mem _ _ (nu_mem B h2) (hk ε); rwa [sub_add_cancel] at this
  set W := w * (x⁻¹)^8 with hW
  have e : (G * x^6 * w * (F * x^7)⁻¹^2 - algebraMap k L δ) * F^2 = G * W - algebraMap k L δ * F^2 := by
    rw [hW]; field_simp
  have h3 := nu_mul B h2' (pow_mem u1 2)
  rw [e] at h3
  -- G W - δ F^2 ≡ ε - δ
  have h4 : algebraMap k L (ε - δ) ∈ B.nonunits := by
    have : algebraMap k L (ε - δ) = (G * W - algebraMap k L δ * F^2) - ((G - 1) * W + (W - algebraMap k L ε) - algebraMap k L δ * ((F-1)*(F+1))) := by
      rw [map_sub]; ring
    rw [this]
    exact nu_sub B h3 (nu_sub B (nu_add B (nu_mul B hg hwB) h2) (nu_mul' B (hk _) (nu_mul B hf (B.add_mem _ _ u1 B.one_mem))))
  rw [const_nu hk] at h4
  exact sub_eq_zero.1 h4

theorem Data.uniq (D : Data k K L q f g h t y x w) {A : ValuationSubring K} {B B' : ValuationSubring L} (hA : IsPlace k A)
    (hAB : LiesAbove A B) (hAB' : LiesAbove A B') (htA : t ∉ A) : B ≤ B' := by
  have hC := chart_inf (place_above hAB hA) D.hxw D.hL D.trx D.hm 8 D.h16 (D.notx hA hAB htA)
  have hC' := chart_inf (place_above hAB' hA) D.hxw D.hL D.trx D.hm 8 D.h16 (D.notx hA hAB' htA)
  have hCA := chart_inf hA D.hy D.hK D.ht D.qm 2 D.q4 htA
  obtain ⟨ε, hε, h1, h2⟩ := center_inf 8 D.hm hC (D.notx hA hAB htA)
  obtain ⟨ε', hε', h1', h2'⟩ := center_inf 8 D.hm hC' (D.notx hA hAB' htA)
  obtain ⟨δ, hδ, h1'', h2''⟩ := center_inf 2 D.qm hCA htA
  have e1 := D.cen hA hAB htA δ ε h2'' h2
  have e2 := D.cen hA hAB' htA δ ε' h2'' h2'
  subst e1; subst e2
  exact unique_smooth hC hC' 0 ε' (by rw [hε, rev_zero _ D.hm]) h1 h2 h1' h2' (by rintro rfl; norm_num at hε)
end

/-- there are at most two places where t is infinite -/
theorem two_inf {k K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] {q : k[X]} {t y : K}
    (qm : q.Monic) (q4 : q.natDegree = 4) (ht : Transcendental k t) (hy : y^2 = aeval t q)
    (hK : IntermediateField.adjoin k {t, y} = ⊤) (A p₁ p₂ : ValuationSubring K) (hA : IsPlace k A) (h₁ : IsPlace k p₁)
    (h₂ : IsPlace k p₂) (hne : p₁ ≠ p₂) (htA : t ∉ A) (ht₁ : t ∉ p₁) (ht₂ : t ∉ p₂) : A = p₁ ∨ A = p₂ := by
  have main : ∀ P Q : ValuationSubring K, IsPlace k P → IsPlace k Q → t ∉ P → t ∉ Q → ∀ ε : k, ε^2 = 1 →
      y * (t⁻¹)^2 - algebraMap k K ε ∈ P.nonunits → y * (t⁻¹)^2 - algebraMap k K ε ∈ Q.nonunits → P = Q := by
    intro P Q hP hQ htP htQ ε hε h1 h2
    have hC := chart_inf hP hy hK ht qm 2 q4 htP
    have hC' := chart_inf hQ hy hK ht qm 2 q4 htQ
    have i1 : t⁻¹ - algebraMap k K 0 ∈ P.nonunits := by simpa using inv_nu P htP
    have i2 : t⁻¹ - algebraMap k K 0 ∈ Q.nonunits := by simpa using inv_nu Q htQ
    have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε
    exact le_antisymm (unique_smooth hC hC' 0 ε (by rw [hε, rev_zero _ qm]) i1 h1 i2 h2 hε0)
      (unique_smooth hC' hC 0 ε (by rw [hε, rev_zero _ qm]) i2 h2 i1 h1 hε0)
  obtain ⟨ε, hε, _, e1⟩ := center_inf 2 qm (chart_inf hA hy hK ht qm 2 q4 htA) htA
  obtain ⟨ε₁, hε₁, _, e2⟩ := center_inf 2 qm (chart_inf h₁ hy hK ht qm 2 q4 ht₁) ht₁
  obtain ⟨ε₂, hε₂, _, e3⟩ := center_inf 2 qm (chart_inf h₂ hy hK ht qm 2 q4 ht₂) ht₂
  have h12 : ε₁ ≠ ε₂ := by
    rintro rfl; exact hne (main _ _ h₁ h₂ ht₁ ht₂ ε₁ hε₁ e2 e3)
  have sq1 : ∀ e : k, e^2 = 1 → e = 1 ∨ e = -1 := by
    intro e he
    have h0 : (e-1)*(e+1) = 0 := by linear_combination he
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact Or.inl (sub_eq_zero.1 h0)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h0)
  rcases sq1 _ hε with r | r <;> rcases sq1 _ hε₁ with r1 | r1 <;>
    rcases sq1 _ hε₂ with r2 | r2
  all_goals first
    | exact absurd (r1.trans r2.symm) h12
    | exact Or.inl (main _ _ hA h₁ htA ht₁ ε hε e1 (by rw [r, ← r1]; exact e2))
    | exact Or.inr (main _ _ hA h₂ htA ht₂ ε hε e1 (by rw [r, ← r2]; exact e3))

end Pl

namespace Fin
open Polynomial OMA.S_mo_420548_c2

theorem gal_wrap {k K : Type*} [Field k] [CharZero k] [Field K] [Algebra k K]
    (t y : K) (ht : Transcendental k t) (q : k[X]) (hy : y^2 = aeval t q)
    (hgen : ∀ S : Subfield K, (∀ c, algebraMap k K c ∈ S) → t ∈ S → y ∈ S → S = ⊤)
    (l p r m : k) (hl : l^2-l+2 = 0) (α : k) (h1 : (septic l p r m).derivative.eval α = 0)
    (h2 : (septic l p r m).derivative.derivative.eval α ≠ 0) :
    Irreducible ((septic l p r m).map (algebraMap k K) - C t) ∧
    Nonempty (((septic l p r m).map (algebraMap k K) - C t).Gal ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) := by
  have hinj : Function.Injective (aeval t : k[X] →ₐ[k] K) := transcendental_iff_injective.1 ht
  let i1 : Algebra k[X] K := (aeval t : k[X] →ₐ[k] K).toRingHom.toAlgebra
  have a1 : ∀ q : k[X], algebraMap k[X] K q = aeval t q := fun q => rfl
  let K0 := FractionRing k[X]
  let i2 : Algebra K0 K := (IsFractionRing.lift (K := K0) (g := (aeval t : k[X] →ₐ[k] K).toRingHom) hinj).toAlgebra
  have tw1 : IsScalarTower k[X] K0 K := IsScalarTower.of_algebraMap_eq (fun q => (IsFractionRing.lift_algebraMap (K := K0) (g := (aeval t : k[X] →ₐ[k] K).toRingHom) hinj q).symm)
  let W := AlgebraicClosure K
  have tw0 : IsScalarTower k k[X] K := IsScalarTower.of_algebraMap_eq (fun c => by rw [a1]; exact (aeval_C t c).symm)
  have tw2 : IsScalarTower k k[X] W := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply k K W, IsScalarTower.algebraMap_apply k[X] K W, IsScalarTower.algebraMap_apply k k[X] K])
  have tw3 : IsScalarTower k[X] K0 W := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply K0 K W, IsScalarTower.algebraMap_apply k[X] K W, IsScalarTower.algebraMap_apply k[X] K0 K])
  have halg : Algebra.IsAlgebraic K0 K := by
    have hS : (algebraicClosure K0 K).toSubfield = ⊤ := by
      apply hgen
      · intro c
        change algebraMap k K c ∈ algebraicClosure K0 K
        have : algebraMap k K c = algebraMap K0 K (algebraMap k[X] K0 (C c)) := by
          rw [← IsScalarTower.algebraMap_apply, a1, aeval_C]
        rw [this]; exact (algebraicClosure K0 K).algebraMap_mem _
      · change t ∈ algebraicClosure K0 K
        have : t = algebraMap K0 K (algebraMap k[X] K0 X) := by
          rw [← IsScalarTower.algebraMap_apply, a1, aeval_X]
        rw [this]; exact (algebraicClosure K0 K).algebraMap_mem _
      · change y ∈ algebraicClosure K0 K
        rw [mem_algebraicClosure_iff]
        apply IsAlgebraic.of_pow (n := 2) (by norm_num)
        have : y^2 = algebraMap K0 K (algebraMap k[X] K0 q) := by
          rw [← IsScalarTower.algebraMap_apply, a1, hy]
        rw [this]; exact isAlgebraic_algebraMap _
    refine ⟨fun z => ?_⟩
    have : z ∈ (algebraicClosure K0 K).toSubfield := by rw [hS]; trivial
    exact mem_algebraicClosure_iff.1 this
  have halgW : Algebra.IsAlgebraic K0 W := Algebra.IsAlgebraic.trans K0 K W
  have htX : algebraMap k[X] W X = algebraMap K W t := by
    rw [IsScalarTower.algebraMap_apply k[X] K W, a1, aeval_X]
  exact GalA.gal_main (K0 := K0) (W := W) t y htX q hy hgen l p r m hl α h1 h2

theorem gen_sub {k K : Type*} [Field k] [Field K] [Algebra k K] {t y : K} (hK : IntermediateField.adjoin k {t, y} = ⊤)
    (S : Subfield K) (h1 : ∀ c, algebraMap k K c ∈ S) (h2 : t ∈ S) (h3 : y ∈ S) : S = ⊤ := by
  let S' : IntermediateField k K := S.toIntermediateField h1
  have : IntermediateField.adjoin k {t, y} ≤ S' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact h2
    · exact h3
  rw [hK] at this
  rw [eq_top_iff]; intro z _
  exact this (show z ∈ (⊤ : IntermediateField k K) from trivial)

noncomputable def gp {k : Type*} [Field k] (l p r : k) : k[X] :=
  X^6 - C (5*l*p)*X^4 + C (4*(4-l)/7*r)*X^3 + C ((6*l-15)*p^2)*X^2 - C ((16*l+20)/7*p*r)*X + C ((3-l)/7*r^2+(3*l+2)*p^3)

theorem gp_deg {k : Type*} [Field k] (l p r : k) : (gp l p r).natDegree = 6 := by unfold gp; compute_degree!
theorem gp_monic {k : Type*} [Field k] (l p r : k) : (gp l p r).Monic := by unfold gp; monicity!
theorem no_deg {k : Type*} [Field k] (l p r : k) : (nonic l p r).natDegree = 9 := by unfold nonic; compute_degree!
theorem no_monic {k : Type*} [Field k] (l p r : k) : (nonic l p r).Monic := by unfold nonic; monicity!
theorem se_deg {k : Type*} [Field k] (l p r m : k) : (septic l p r m).natDegree = 7 := by unfold septic; compute_degree!
theorem se_monic {k : Type*} [Field k] (l p r m : k) : (septic l p r m).Monic := by unfold septic; monicity!
theorem se_sub {k : Type*} [Field k] (l p r m d : k) : septic l p r m - C d = septic l p r (m-d) := by
  unfold septic; rw [C_sub]; ring
theorem se_eval {k : Type*} [Field k] (l p r m z : k) : (septic l p r m).eval z = Alg.fv l p r m z := by
  simp [septic, Alg.fv]
theorem gp_eval {k : Type*} [Field k] (l p r z : k) : (gp l p r).eval z = Alg.gv l p r z := by
  simp [gp, Alg.gv]
theorem no_eval {k : Type*} [Field k] (l p r z : k) : (nonic l p r).eval z = Alg.nv l p r z := by
  simp [nonic, Alg.nv]
theorem bc_eval {k : Type*} [Field k] (l p r m z : k) : (branchCubic l p r m).eval z = Alg.qv l p r (z - m) := by
  simp [branchCubic, Alg.qv]

theorem se_der {k : Type*} [Field k] [CharZero k] (l p r m : k) : derivative (septic l p r m) = C 7 * gp l p r := by
  apply Polynomial.funext; intro z
  simp only [septic, gp, derivative_add, derivative_sub, derivative_C_mul, derivative_X_pow, derivative_X, derivative_C,
    eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, eval_zero, Nat.cast_ofNat]
  norm_num
  ring

end Fin

open Polynomial OMA.S_mo_420548_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_420548_c2.main := by
  intro k _ _ _ a b c d hab hac had hbc hbd hcd K _ _ t y ht hy hK p₁ p₂ hp₁ hp₂ hp ht₁ ht₂ l hl
  refine ⟨?_, ?_⟩
  · obtain ⟨p, r, h1, h2⟩ := Alg.solve l (a*b+b*c+c*a - 3*((a+b+c)/3)^2) (((a+b+c)/3-a)*((a+b+c)/3-b)*((a+b+c)/3-c)) hl
    refine ⟨p, r, (a+b+c)/3 - (26-31*l)/3*p^2*r, ?_⟩
    apply Polynomial.funext; intro T
    rw [Fin.bc_eval, Alg.qv_dep _ _ _ _ hl, h1, h2]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    ring
  intro p r m hbr
  let q : k[X] := (X - C a) * (X - C b) * (X - C c) * (X - C d)
  let f := septic l p r m
  let g := Fin.gp l p r
  let h := nonic l p r * (septic l p r m - C d)
  have hgen := Fin.gen_sub hK
  have hder : derivative f = C 7 * g := Fin.se_der l p r m
  have hcomp : q.comp f = g^2 * h := by
    apply Polynomial.funext; intro z
    have e1 := congrArg (eval (f.eval z)) hbr
    rw [Fin.bc_eval, show f.eval z = Alg.fv l p r m z from Fin.se_eval l p r m z, Alg.ident l p r m z hl] at e1
    simp only [eval_mul, eval_sub, eval_X, eval_C] at e1
    simp only [q, g, h, f, eval_comp, eval_mul, eval_sub, eval_X, eval_C, eval_pow, Fin.se_eval, Fin.gp_eval, Fin.no_eval]
    linear_combination (-(Alg.fv l p r m z - d)) * e1
  have hqm : q.Monic := (((monic_X_sub_C a).mul (monic_X_sub_C b)).mul (monic_X_sub_C c)).mul (monic_X_sub_C d)
  have hq4 : q.natDegree = 4 := by
    change ((X - C a) * (X - C b) * (X - C c) * (X - C d) : k[X]).natDegree = 4
    compute_degree!
  have hhm : h.Monic := (Fin.no_monic l p r).mul (by rw [Fin.se_sub]; exact Fin.se_monic _ _ _ _)
  have hh16 : h.natDegree = 16 := by
    change (nonic l p r * (septic l p r m - C d)).natDegree = 16
    rw [Fin.se_sub, (Fin.no_monic l p r).natDegree_mul (Fin.se_monic _ _ _ _), Fin.no_deg, Fin.se_deg]
  have hsep : ∀ z, q.eval z = 0 → q.derivative.eval z ≠ 0 := by
    intro z hz
    have hd : q.derivative.eval z = (z-b)*(z-c)*(z-d) + (z-a)*(z-c)*(z-d) + (z-a)*(z-b)*(z-d) + (z-a)*(z-b)*(z-c) := by
      simp [q, derivative_mul]; ring
    rw [hd]
    simp only [q, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hz
    rcases hz with ((rfl | rfl) | rfl) | rfl
    · simp [sub_eq_zero, hab, hac, had]
    · simp [sub_eq_zero, hab.symm, hbc, hbd]
    · simp [sub_eq_zero, hac.symm, hbc.symm, hcd]
    · simp [sub_eq_zero, had.symm, hbd.symm, hcd.symm]
  have hg0 : g ≠ 0 := (Fin.gp_monic l p r).ne_zero
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root g (by
    rw [degree_eq_natDegree hg0, Fin.gp_deg]; norm_num)
  have hα' : g.eval α = 0 := hα
  have hgd : g.derivative.eval α ≠ 0 := by
    have hk := congrArg (eval α) (Pl.key hcomp hder hg0)
    have hc := congrArg (eval α) hcomp
    simp only [eval_mul, eval_add, eval_comp, eval_C, eval_ofNat, eval_pow] at hk hc
    rw [hα'] at hk hc
    intro h0
    apply hsep (f.eval α) (by rw [hc]; ring)
    apply mul_left_cancel₀ (show (7:k) ≠ 0 by norm_num)
    rw [hk, h0]; ring
  obtain ⟨hirr, hgal⟩ := Fin.gal_wrap t y ht q hy hgen l p r m hl α
    (by rw [show derivative (septic l p r m) = C 7 * g from hder, eval_mul, hα', mul_zero])
    (by rw [show derivative (septic l p r m) = C 7 * g from hder, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
        exact mul_ne_zero (by norm_num) hgd)
  let F := (septic l p r m).map (algebraMap k K) - C t
  have hFm : F.Monic := by
    have : F = (septic l p r m).map (algebraMap k K) + C (-t) := by rw [C_neg, ← sub_eq_add_neg]
    rw [this]
    apply ((Fin.se_monic l p r m).map _).add_of_left
    rw [degree_map, degree_eq_natDegree (Fin.se_monic l p r m).ne_zero, Fin.se_deg]
    exact lt_of_le_of_lt degree_C_le (by norm_num)
  have hFd : F.natDegree = 7 := by
    change ((septic l p r m).map (algebraMap k K) - C t).natDegree = 7
    rw [natDegree_sub_C, natDegree_map, Fin.se_deg]
  have hfact : Fact (Irreducible F) := ⟨hirr⟩
  let L := AdjoinRoot F
  let x : L := AdjoinRoot.root F
  have hxF : aeval x F = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hxt : algebraMap K L t = aeval x f := by
    change aeval x ((septic l p r m).map (algebraMap k K) - C t) = 0 at hxF
    rw [map_sub, aeval_map_algebraMap, aeval_C, sub_eq_zero] at hxF
    exact hxF.symm
  have hgx : aeval x g ≠ 0 := by
    intro h0
    have hxa : IsAlgebraic k x := ⟨g, hg0, h0⟩
    have : IsAlgebraic k (algebraMap K L t) := by
      rw [hxt]; exact Pl.alg_aeval hxa f
    exact (transcendental_algebraMap_iff (algebraMap K L).injective).2 ht this
  let w : L := algebraMap K L y / aeval x g
  have hw : algebraMap K L y = aeval x g * w := by
    change _ = aeval x g * (algebraMap K L y / aeval x g)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hgx]
  have hxw : w^2 = aeval x h := by
    have e1 : (algebraMap K L y)^2 = aeval x g ^2 * aeval x h := by
      rw [← map_pow, hy, ← aeval_algebraMap_apply, hxt, ← aeval_comp, show (X - C a) * (X - C b) * (X - C c) * (X - C d) = q from rfl, hcomp, map_mul, map_pow]
    rw [hw, mul_pow] at e1
    exact mul_left_cancel₀ (pow_ne_zero 2 hgx) e1
  have htop : Algebra.adjoin K {x} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
  have hL : IntermediateField.adjoin k {x, w} = ⊤ := by
    let E := IntermediateField.adjoin k {x, w}
    have hxE : x ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
    have hwE : w ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
    have haE : ∀ q : k[X], aeval x q ∈ E := fun q => by
      have := (aeval (⟨x, hxE⟩ : E) q).2
      have e := aeval_algebraMap_apply L (⟨x, hxE⟩ : E) q
      change aeval x q = _ at e
      rw [e]; exact this
    have hS : E.toSubfield.comap (algebraMap K L) = ⊤ := by
      apply hgen
      · intro c
        change algebraMap K L (algebraMap k K c) ∈ E
        rw [← IsScalarTower.algebraMap_apply]; exact E.algebraMap_mem c
      · change algebraMap K L t ∈ E
        rw [hxt]; exact haE f
      · change algebraMap K L y ∈ E
        rw [hw]; exact mul_mem (haE g) hwE
    have hKE : ∀ z : K, algebraMap K L z ∈ E := fun z => by
      have : z ∈ E.toSubfield.comap (algebraMap K L) := by rw [hS]; trivial
      exact this
    rw [eq_top_iff]; intro z _
    have hz : z ∈ Algebra.adjoin K {x} := by rw [htop]; trivial
    change z ∈ E
    induction hz using Algebra.adjoin_induction with
    | mem z hz => rw [Set.mem_singleton_iff.1 hz]; exact hxE
    | algebraMap c => exact hKE c
    | add u v _ _ hu hv => exact add_mem (hu trivial) (hv trivial)
    | mul u v _ _ hu hv => exact mul_mem (hu trivial) (hv trivial)
  have D : Pl.Data k K L q f g h t y x w :=
    ⟨hcomp, hder, hq4, Fin.se_deg l p r m, Fin.gp_deg l p r, hh16, hqm, Fin.se_monic l p r m, Fin.gp_monic l p r, hhm, hsep, ht, hy, hK, hL, hxt, hw, hxw⟩
  have hmin : minpoly K x = F := (minpoly.eq_of_irreducible_of_monic hirr hxF hFm).symm
  have hfin : Module.finrank K L = 7 := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank]; exact hFd
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, x, w, hxt, ?_, hxw, hL, ?_, hfin, ?_, ?_, ?_, hmin, ?_⟩
  · rw [hw, show derivative (septic l p r m) = C 7 * g from hder, map_mul, aeval_C, map_ofNat]
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
    rw [mul_div_cancel_left₀ _ (show (7:L) ≠ 0 by norm_num)]
  · rw [eq_top_iff]; intro z _
    have hz : z ∈ Algebra.adjoin K {x} := by rw [htop]; trivial
    exact IntermediateField.algebra_adjoin_le_adjoin K {x} hz
  · intro A hA h1 h2 B hAB
    have htA : t ∈ A := by
      by_contra htA
      rcases Pl.two_inf hqm hq4 ht hy hK A p₁ p₂ hA hp₁ hp₂ hp htA ht₁ ht₂ with h3 | h3
      · exact h1 h3
      · exact h2 h3
    exact D.fin hA hAB htA
  · intro A hA
    have hA' : IsPlace k A ∧ t ∉ A := by
      rcases hA with rfl | rfl
      · exact ⟨hp₁, ht₁⟩
      · exact ⟨hp₂, ht₂⟩
    obtain ⟨B, hB⟩ := Pl.exists_above (L := L) A
    refine ⟨⟨B, hB, fun B' hB' => le_antisymm (D.uniq hA'.1 hB' hB hA'.2) (D.uniq hA'.1 hB hB' hA'.2)⟩, fun B' hB' => D.inf hA'.1 hB' hA'.2⟩
  · intro hG
    have hsp : IsSplittingField K L F := by
      constructor
      · have hs := Normal.splits (inferInstance : Normal K L) x
        rw [hmin] at hs; exact hs
      · rw [eq_top_iff, ← htop]
        apply Algebra.adjoin_mono
        rw [Set.singleton_subset_iff, mem_rootSet_of_ne hirr.ne_zero]; exact hxF
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    have h7 : Nat.card F.Gal = 7 := by
      rw [Gal.card_of_separable hirr.separable, ← hfin]
      exact ((IsSplittingField.algEquiv L F).toLinearEquiv.finrank_eq).symm
    obtain ⟨e⟩ := hgal
    have h2 := Grp.two_dvd_psl
    rw [← Nat.card_congr e.toEquiv] at h2
    rw [show Nat.card ((septic l p r m).map (algebraMap k K) - C t).Gal = 7 from h7] at h2
    omega
  · rw [hmin]; exact hgal
