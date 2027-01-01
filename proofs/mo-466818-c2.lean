import OMAStatements.S_mo_466818_c2
open OMA.S_mo_466818_c2 Filter

noncomputable section
namespace Cohomology466818

variable {G : Type} [Group G] (R : ℕ → Rep G)

abbrev SumH := lp (fun n => (R n).H) 2

def diag (g : G) (x : SumH R) : SumH R :=
  ⟨fun n => (R n).act g (x n),
    (lp.memℓp x).mono' (fun n => ((R n).iso g (x n)).le)⟩

def directSum : Rep G where
  H := SumH R
  act := diag R
  ident x := lp.ext (funext fun n => (R n).ident _)
  comp g h x := lp.ext (funext fun n => (R n).comp g h _)
  add g x y := lp.ext (funext fun n => (R n).add g _ _)
  scalar g c x := lp.ext (funext fun n => (R n).scalar g c _)
  iso g x := le_antisymm
    (lp.norm_mono (by norm_num) fun n => ((R n).iso g (x n)).le)
    (lp.norm_mono (by norm_num) fun n => ((R n).iso g (x n)).ge)

lemma obstruction [Countable G] (h : ¬ PropertyT G) :
    ∃ S : Rep G, NoFixed S ∧ ¬ H1Zero S := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat G
  unfold PropertyT at h
  push Not at h
  choose P hP u hu small using fun n : ℕ =>
    h ((Finset.range n).image e) ((1 / 2 : ℝ)^n) (by positivity)
  refine ⟨directSum P, ?_, ?_⟩
  · change ∀ x : SumH P, (∀ g, diag P g x = x) → x = 0
    intro x hx
    apply lp.ext
    funext n
    exact hP n (x n) fun g => congrArg (fun z : SumH P => z n) (hx g)
  · let d (g : G) (n : ℕ) := (P n).act g (u n) - u n
    have mem (g : G) : Memℓp (d g) 2 := by
      refine Memℓp.of_exponent_ge (q := 1) (memℓp_gen ?_) (by norm_num)
      simp only [ENNReal.toReal_one, Real.rpow_one]
      apply Summable.of_norm_bounded_eventually_nat summable_geometric_two
      obtain ⟨i, rfl⟩ := he g
      filter_upwards [eventually_gt_atTop i] with n hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (small n (e i) (Finset.mem_image_of_mem e (Finset.mem_range.mpr hn))).le
    let b (g : G) : SumH P := ⟨d g, mem g⟩
    have coc (g k : G) : b (g*k) = diag P g (b k) + b g := by
      apply lp.ext
      funext n
      change (P n).act (g*k) (u n) - u n =
        (P n).act g ((P n).act k (u n) - u n) + ((P n).act g (u n) - u n)
      rw [(P n).comp, ← add_sub_assoc, ← (P n).add, sub_add_cancel]
    intro van
    obtain ⟨x, hx⟩ := van b coc
    change SumH P at x
    have eq (n : ℕ) : x n = u n := by
      apply sub_eq_zero.mp
      apply hP n
      intro g
      have t := congrArg (fun z : SumH P => z n) (hx g)
      change (P n).act g (u n) - u n = (P n).act g (x n) - x n at t
      have a := (P n).add g (x n - u n) (u n)
      rw [sub_add_cancel] at a
      apply add_right_cancel (b := (P n).act g (u n))
      rw [← a, ← sub_add_cancel ((P n).act g (x n)) (x n), ← t]
      abel
    have s := (lp.memℓp x).summable (by norm_num)
    simp only [eq, hu, Real.one_rpow] at s
    exact one_ne_zero ((summable_const_iff (1 : ℝ)).mp s)

def signAct (a : ZMod 2) (z : ℂ) := if a = 0 then z else -z

def signRep (n : ℕ) : Rep ExampleGroup where
  H := ℂ
  act g := signAct (g.toAdd n)
  ident x := by change signAct 0 x = x; simp [signAct]
  comp g h x := by
    change signAct (g.toAdd n + h.toAdd n) x = _
    generalize g.toAdd n = a
    generalize h.toAdd n = b
    have cases2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases cases2 a with rfl | rfl <;> rcases cases2 b with rfl | rfl <;>
      simp [signAct, show (1:ZMod 2) + 1 = 0 by decide]
  add g x y := by unfold signAct; split <;> simp [add_comm]
  scalar g c x := by unfold signAct; split <;> simp
  iso g x := by unfold signAct; split <;> simp

lemma noT : ¬ PropertyT ExampleGroup := by
  rintro ⟨K, ε, pos, gap⟩
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (K.biUnion fun g => g.toAdd.support)
  have free : NoFixed (signRep n) := by
    change ∀ x : ℂ, (∀ g : ExampleGroup, signAct (g.toAdd n) x = x) → x = 0
    intro x hx
    have t := hx (Multiplicative.ofAdd (Finsupp.single n 1))
    change signAct ((Finsupp.single n (1 : ZMod 2)) n) (x : ℂ) = x at t
    simp only [signAct, Finsupp.single_eq_same, one_ne_zero, if_false] at t
    change (x : ℂ) = 0
    linear_combination -t / 2
  obtain ⟨g, hg, h⟩ := gap (signRep n) free (1 : ℂ) (norm_one (α := ℂ))
  have h0 : g.toAdd n = 0 := by
    by_contra ne
    exact hn (Finset.mem_biUnion.mpr ⟨g, hg, Finsupp.mem_support_iff.mpr ne⟩)
  change ε ≤ ‖signAct (g.toAdd n) 1 - 1‖ at h
  simp [h0, signAct] at h
  exact (not_le.mpr pos) h

lemma scalarZero : TrivialH1Zero ExampleGroup := by
  intro f hf g
  have sq : g * g = 1 := by
    change g.toAdd + g.toAdd = 0
    ext n
    change g.toAdd n + g.toAdd n = 0
    exact (show ∀ a : ZMod 2, a + a = 0 by decide) _
  have h := hf g g
  rw [sq] at h
  have t := hf 1 1
  rw [one_mul] at t
  linear_combination ( -h - t ) / 2

open DihedralGroup

def flipAct : DihedralGroup 0 → ℂ → ℂ
  | r _, z => z
  | sr _, z => -z

def reflection : Rep (DihedralGroup 0) where
  H := ℂ
  act := flipAct
  ident _ := rfl
  comp g h x := by cases g <;> cases h <;> simp [flipAct]
  add g x y := by cases g <;> simp [flipAct, add_comm]
  scalar g c x := by cases g <;> simp [flipAct]
  iso g x := by cases g <;> simp [flipAct]

def indexZ (i : ZMod 0) : ℤ := i

def shift : DihedralGroup 0 → ℂ
  | r i => (indexZ i : ℂ)
  | sr i => -(indexZ i : ℂ)

lemma nonprincipal : ¬ H1Zero reflection := by
  intro h
  have coc (g k : DihedralGroup 0) : shift (g*k) = flipAct g (shift k) + shift g := by
    have plus (i j : ZMod 0) : indexZ (i+j) = indexZ i + indexZ j := rfl
    have minus (i j : ZMod 0) : indexZ (i-j) = indexZ i - indexZ j := rfl
    cases g <;> cases k <;> simp [shift, flipAct, plus, minus] <;> ring
  obtain ⟨x, hx⟩ := h shift coc
  have t := hx (r 1)
  change ((1 : ℤ) : ℂ) = (x : ℂ) - x at t
  rw [sub_self, Int.cast_one] at t
  exact one_ne_zero (α := ℂ) t

end Cohomology466818
open Cohomology466818

theorem OMA.solution : type_of% @OMA.S_mo_466818_c2.main := by
  let _ : Countable ExampleGroup := by
    change Countable (ℕ →₀ ZMod 2)
    infer_instance
  refine ⟨fun _ _ _ => obstruction, ⟨scalarZero, noT, obstruction noT⟩,
    reflection, ?_, ⟨{DihedralGroup.sr 0}, 2, by norm_num, ?_⟩, nonprincipal⟩
  · change ∀ x : ℂ, (∀ g, flipAct g x = x) → x = 0
    intro x hx
    have h := hx (DihedralGroup.sr 0)
    change -x = x at h
    linear_combination -h / 2
  · change ∀ x : ℂ, ‖x‖ = 1 → ∃ g ∈ ({DihedralGroup.sr 0} : Finset (DihedralGroup 0)),
      (2 : ℝ) ≤ ‖flipAct g x - x‖
    intro x hx
    refine ⟨DihedralGroup.sr 0, by simp, ?_⟩
    rw [flipAct, show -x - x = -(2 * x) by ring, norm_neg, norm_mul, hx]
    norm_num
