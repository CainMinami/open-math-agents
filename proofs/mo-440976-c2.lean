import OMAStatements.S_mo_440976_c2

open OMA.S_mo_440976_c2
open Polynomial
noncomputable section

/- 取 d = w(x)/x。所有不变的特征函数限制在 d 和 1 处取相同值；
对区分这两点的 p，取 p - p(d) 的轨道乘积便得到矛盾。 -/
private theorem obstruction : NoEigenGeneration := by
  intro T W _ _ _ _ R sqr sep stable moves S eig eq
  obtain ⟨w, x, hm⟩ := moves
  obtain ⟨t, ht⟩ := sqr x
  let d := (w • x) / x
  obtain ⟨p, hp, hd⟩ := sep d (div_ne_one.mpr hm)
  have same : Algebra.adjoin ℂ S ≤
      (Pi.evalAlgHom ℂ (fun _ : T => ℂ) d).equalizer
        (Pi.evalAlgHom ℂ (fun _ : T => ℂ) 1) := by
    apply Algebra.adjoin_le
    intro r hr
    change r d = r 1
    have hi : r ∈ {f | f ∈ R ∧ ∀ (v : W) (y : T), f (v • y) = f y} := by
      rw [← eq]
      exact Algebra.subset_adjoin hr
    obtain ⟨χ, e⟩ := eig r hr
    have hh := hi.2 w x
    rw [← ht, smul_pow', e, e] at hh
    have hd' : d = (w • t / t) ^ 2 := by
      rw [div_pow, ← smul_pow', ht]
    rw [hd', e, _root_.map_div, Units.val_div_eq_div_val, div_mul_eq_mul_div, hh,
      mul_div_cancel_left₀ _ (Units.ne_zero _)]
  let q : T → ℂ := ∏ v : W, ((fun y : T => p (v • y)) -
      algebraMap ℂ (T → ℂ) (p d))
  have hq : q ∈ Algebra.adjoin ℂ S := by
    change q ∈ (↑(Algebra.adjoin ℂ S) : Set (T → ℂ))
    rw [eq]
    refine ⟨R.prod_mem (fun v _ => R.sub_mem (stable v p hp) (R.algebraMap_mem _)), ?_⟩
    intro v y
    simp only [q, Finset.prod_apply, Pi.sub_apply, Algebra.algebraMap_eq_smul_one]
    apply Fintype.prod_equiv (Equiv.mulRight v)
    intro b
    simp [mul_smul]
  have bad : q d = q 1 := same hq
  have h0 : q d = 0 := by
    simp only [q, Finset.prod_apply, Pi.sub_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : W))
    change p ((1 : W) • d) - p d = 0
    simp
  have hn : q 1 ≠ 0 := by
    simp only [q, Finset.prod_apply, Pi.sub_apply]
    apply Finset.prod_ne_zero_iff.mpr
    intro b _
    change p (b • (1 : T)) - p d ≠ 0
    simpa using sub_ne_zero.mpr hd.symm
  exact hn (bad.symm.trans h0)

private theorem ss : s⁻¹ = s := Units.ext rfl

private theorem invol : Function.Involutive θ := by
  intro g
  have e : s * s = 1 := by simpa only [ss] using inv_mul_cancel s
  simp only [θ, MulAut.conj_apply, ss, ← mul_assoc, e, one_mul]
  rw [mul_assoc, e, mul_one]

private theorem aOne : a 1 = 1 := by
  apply Units.ext
  change D 1 = 1
  rw [D, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem aMul (t u : A) : a (t * u) = a t * a u := by
  apply Units.ext
  change D (t * u) = D t * D u
  rw [D, D, D, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [mul_comm]

private theorem aInj : Function.Injective a := by
  intro z u h
  have := congrArg (fun g : G => g.val 0 0) h
  apply Units.ext
  simpa [a, D] using this

private theorem aInv (t : A) : a t⁻¹ = (a t)⁻¹ := Units.ext rfl

private theorem splitA (t : A) : θ (a t) = (a t)⁻¹ := by
  apply Units.ext
  change J * D t * J = D t⁻¹
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, D, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul_diagonal]

private theorem fibers (g h : G) :
    cartan g = cartan h ↔ θ (g⁻¹ * h) = g⁻¹ * h := by
  rw [cartan, cartan, map_mul, map_inv]
  constructor
  · intro e
    calc
      _ = g⁻¹ * (g * (θ g)⁻¹) * θ h := by group
      _ = _ := by rw [e]; group
  · intro e
    calc
      _ = g * ((θ g)⁻¹ * θ h) * (θ h)⁻¹ := by group
      _ = _ := by rw [e]; group

private def twoU : A := Units.mk0 2 (by norm_num)
private def wt : Fin 3 → ℤ := ![1, -1, 0]

private theorem powInj : Function.Injective (fun n : ℤ => (twoU : ℂ) ^ n) := by
  intro m n e
  apply zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  apply Complex.ofReal_injective
  simpa [twoU] using e

private theorem diagWt (t : A) :
    D t = Matrix.diagonal (fun i => (t : ℂ) ^ wt i) := by
  unfold D
  congr 1
  funext i
  fin_cases i <;> simp [wt]

private theorem adj (t : A) (X : M) (i j : Fin 3) :
    (D t * X * D t⁻¹) i j = (t : ℂ) ^ (wt i - wt j) * X i j := by
  rw [diagWt, diagWt, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Units.val_inv_eq_inv_val, inv_zpow, zpow_sub₀ (Units.ne_zero t)]
  ring

private theorem rootDiff (i j : Fin 3) (ne : wt i - wt j ≠ 0) :
    Root (wt i - wt j) := by
  refine ⟨ne, Matrix.single i j 1, ?_, ?_⟩
  · intro h
    simpa using congrArg (fun X : M => X i j) h
  · intro t
    ext k l
    rw [adj, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    split
    · next e => obtain ⟨rfl, rfl⟩ := e; rfl
    · simp

private theorem roots (n : ℤ) : Root n ↔ n = 1 ∨ n = -1 ∨ n = 2 ∨ n = -2 := by
  constructor
  · rintro ⟨hn, X, hx, he⟩
    obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
      by_contra! h
      exact hx (Matrix.ext h)
    have e := congrArg (fun Y : M => Y i j) (he twoU)
    simp only [adj, Matrix.smul_apply, smul_eq_mul] at e
    have hd := powInj (mul_right_cancel₀ hij e)
    fin_cases i <;> fin_cases j <;> norm_num [wt] at hd <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact rootDiff 0 2 (by decide)
    · exact rootDiff 1 2 (by decide)
    · exact rootDiff 0 1 (by decide)
    · exact rootDiff 1 0 (by decide)

private theorem trD (t : A) : (D t).trace = orbitSum t + 1 := by
  simp [D, Matrix.trace_diagonal, Fin.sum_univ_succ, orbitSum, coord, recip, add_assoc]

private theorem little (z u : A) : littleOrbit z u ↔ u = z ∨ u = z⁻¹ := by
  constructor
  · rintro ⟨h, _, _, he⟩
    have e := congrArg (fun g : G => g.val.trace) he
    change (h.val * D z * (h⁻¹).val).trace = (D u).trace at e
    rw [Matrix.trace_units_conj, trD, trD, add_left_inj] at e
    change (z : ℂ) + ↑z⁻¹ = (u : ℂ) + ↑u⁻¹ at e
    have zero : ((u : ℂ) - z) * ((u : ℂ) - ↑z⁻¹) = 0 := by
      linear_combination -(u : ℂ) * e + z.mul_inv - u.mul_inv
    exact (mul_eq_zero.mp zero).imp (fun h => Units.ext (sub_eq_zero.mp h))
      (fun h => Units.ext (sub_eq_zero.mp h))
  · rintro (rfl | rfl)
    · exact ⟨1, map_one θ, fun v => ⟨v, by simp⟩, by simp⟩
    · have hc (x : A) : s * a x * s⁻¹ = a x⁻¹ := (splitA x).trans (aInv x).symm
      exact ⟨s, by simp [θ], fun v => ⟨v⁻¹, hc v⟩, hc z⟩

private theorem sqA (z : A) : ∃ t : A, t ^ 2 = z := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (by decide : 0 < 2)
  have h : v ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hv
    exact z.ne_zero hv.symm
  exact ⟨Units.mk0 v h, Units.ext (by simpa using hv)⟩

private theorem sumSurj : Function.Surjective orbitSum := by
  intro x
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 2 - 4) (by decide : 0 < 2)
  let u := (x + v) / 2
  have hu : u ^ 2 - x * u + 1 = 0 := by
    unfold u
    linear_combination hv / 4
  have hn : u ≠ 0 := by
    intro h
    rw [h] at hu
    norm_num at hu
  refine ⟨Units.mk0 u hn, ?_⟩
  change u + (↑(Units.mk0 u hn)⁻¹ : ℂ) = x
  rw [Units.val_inv_eq_inv_val, Units.val_mk0]
  field_simp
  linear_combination hu

private theorem polyInj : Function.Injective (substitute orbitSum) := by
  intro p q hp
  apply Polynomial.funext
  intro x
  obtain ⟨z, rfl⟩ := sumSurj x
  exact congrFun hp z

private theorem normal (r : A → ℂ) (hr : r ∈ laurent) :
    ∃ p q : Polynomial ℂ, ∀ z : A,
      r z = p.eval (orbitSum z) + (z : ℂ) * q.eval (orbitSum z) := by
  unfold laurent at hr
  induction hr using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with (rfl | hf)
    · exact ⟨0, 1, by simp [coord]⟩
    · obtain rfl : f = recip := hf
      refine ⟨X, -1, ?_⟩
      intro z
      simp [orbitSum, coord, recip]
  | algebraMap c =>
    refine ⟨C c, 0, ?_⟩
    intro z
    simp
  | add f g _ _ ih jh =>
    obtain ⟨p, q, hp⟩ := ih
    obtain ⟨b, c, hb⟩ := jh
    refine ⟨p+b, q+c, ?_⟩
    intro z
    simp only [Pi.add_apply, hp, hb, eval_add]
    ring
  | mul f g _ _ ih jh =>
    obtain ⟨p, q, hp⟩ := ih
    obtain ⟨b, c, hb⟩ := jh
    refine ⟨p*b-q*c, p*c+q*b+X*q*c, ?_⟩
    intro z
    have hz : (z : ℂ) * orbitSum z = (z : ℂ)^2 + 1 := by
      change (z : ℂ) * ((z : ℂ) + ↑z⁻¹) = _
      rw [mul_add, Units.mul_inv, sq]
    simp only [Pi.mul_apply, hp, hb, eval_add, eval_sub, eval_mul, eval_X]
    linear_combination -q.eval (orbitSum z) * c.eval (orbitSum z) * hz

private theorem invPoly : Set.range (substitute orbitSum) = invRing := by
  have hinv (z : A) : orbitSum z⁻¹ = orbitSum z := by
    simp [orbitSum, coord, recip, add_comm]
  have hu : orbitSum ∈ laurent :=
    laurent.add_mem (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
  ext r
  constructor
  · rintro ⟨p, rfl⟩
    constructor
    · induction p using Polynomial.induction_on' with
      | add p q ih jh =>
        convert laurent.add_mem ih jh using 1
        ext z
        simp [substitute]
      | monomial n b =>
        convert laurent.mul_mem (laurent.algebraMap_mem b) (laurent.pow_mem hu n) using 1
        ext z
        simp [substitute, eval_monomial]
    · intro z u h
      rcases (little z u).mp h with rfl | rfl <;> simp [substitute, hinv]
  · rintro ⟨hr, hi⟩
    obtain ⟨p, q, hn⟩ := normal r hr
    refine ⟨p + C (2⁻¹) * X * q, ?_⟩
    funext z
    have h := hn z⁻¹
    rw [← hi z _ ((little _ _).mpr (Or.inr rfl)), hinv] at h
    simp only [substitute, eval_add, eval_mul, eval_C, eval_X]
    have e : orbitSum z = (z : ℂ) + ↑z⁻¹ := rfl
    rw [e] at h ⊢
    have h' := hn z
    rw [e] at h'
    linear_combination -(h + h') / 2

/- a(2) 的三个特征值互异。与它交换的 θ 分裂元素是对角阵，
最后一个对角元只能为 ±1。对其平方就消掉了这个符号。 -/
private theorem diagonalCentral (g : G) (hg : g * a twoU = a twoU * g) :
    g.val = Matrix.diagonal (fun i => g.val i i) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp
  rw [Matrix.diagonal_apply_ne _ h]
  have e : g.val * D twoU = D twoU * g.val := congrArg Units.val hg
  have e' := congrArg (fun Y : M => Y i j) e
  simp only [diagWt, Matrix.mul_diagonal, Matrix.diagonal_mul] at e'
  by_contra hz
  rw [mul_comm (g.val i j)] at e'
  have neq : wt j = wt i := powInj (mul_right_cancel₀ hz e')
  have hw : ∀ i j : Fin 3, wt j = wt i → i = j := by decide
  exact h (hw i j neq)

private theorem swapDiag (d : Fin 3 → ℂ) :
    J * Matrix.diagonal d * J = Matrix.diagonal ![d 1, d 0, d 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul_diagonal]

private theorem maximal : MaxSplit := by
  refine ⟨aInj, aOne, aMul, splitA, ?_⟩
  intro B ha comm splitB sqB x hx
  obtain ⟨y, hy, rfl⟩ := sqB x hx
  let d := fun i => y.val i i
  have hd : y.val = Matrix.diagonal d := diagonalCentral y (comm y hy _ (ha twoU))
  have e : y.val * (J * y.val * J) = 1 := by
    change (y * θ y).val = 1
    rw [splitB y hy, mul_inv_cancel, Units.val_one]
  rw [hd, swapDiag, Matrix.diagonal_mul_diagonal] at e
  have h01 : d 0 * d 1 = 1 := by
    simpa using congrArg (fun Y : M => Y 0 0) e
  have h22 : d 2 * d 2 = 1 := by
    simpa using congrArg (fun Y : M => Y 2 2) e
  let t : A := ⟨d 0, d 1, h01, (mul_comm _ _).trans h01⟩
  refine ⟨t*t, ?_⟩
  apply Units.ext
  rw [sq, Units.val_mul y y, hd, Matrix.diagonal_mul_diagonal]
  change D (t*t) = _
  rw [D]
  congr 1
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact h22.symm

private theorem cartanA (t : A) : cartan (a t) = a (t ^ 2) := by
  rw [cartan, splitA, inv_inv, sq, aMul]

private theorem shift (t : A) (g : G) :
    cartan (a t * g) = a t * cartan g * a t := by
  rw [cartan, cartan, map_mul, splitA, mul_inv_rev, inv_inv]
  group

private theorem entryMem (i j : Fin 3) : entry i j ∈ regular :=
  Algebra.subset_adjoin ⟨i, j, rfl⟩

private theorem front : eigen (entry 0 0) 2 := by
  intro t g
  unfold entry
  rw [shift, Units.val_mul, Units.val_mul]
  change (D t * (cartan g).val * D t) 0 0 = _
  rw [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp
  ring

private theorem back : eigen (entry 1 1) (-2) := by
  intro t g
  unfold entry
  rw [shift, Units.val_mul, Units.val_mul]
  change (D t * (cartan g).val * D t) 1 1 = _
  rw [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [← inv_pow]
  ring

private theorem frontRest : restricts (entry 0 0) coord := by
  intro t
  rw [entry, cartanA]
  simp [a, D, coord]

private theorem traceFacts :
    traceGen ∈ regular ∧ (∀ h, θ h = h → ∀ g, traceGen (h * g) = traceGen g) ∧
      restricts traceGen orbitSum := by
  refine ⟨?_, ?_, ?_⟩
  · have e : traceGen = entry 0 0 + (entry 1 1 + entry 2 2) - 1 := by
      funext g
      simp [traceGen, Matrix.trace, Fin.sum_univ_succ, entry]
    rw [e]
    exact regular.sub_mem (regular.add_mem (entryMem _ _)
      (regular.add_mem (entryMem _ _) (entryMem _ _))) regular.one_mem
  · intro h hh g
    have e : cartan (h*g) = h * cartan g * h⁻¹ := by
      rw [cartan, cartan, map_mul, hh, mul_inv_rev]
      group
    rw [traceGen, traceGen, e, Units.val_mul, Units.val_mul, Matrix.trace_units_conj]
  · intro t
    rw [traceGen, cartanA]
    change (D (t^2)).trace - 1 = _
    rw [trD, add_sub_cancel_right]

private theorem eigPow (f : G → ℂ) (m : ℤ) (hf : f ∈ regular)
    (he : eigen f m) (h1 : f 1 = 1) (k : ℕ) :
    ∃ g ∈ regular, eigen g (m * k) ∧ g 1 ≠ 0 := by
  refine ⟨f^k, regular.pow_mem hf k, ?_, by simp [h1]⟩
  intro t g
  simp [he t g, zpow_mul, mul_pow]

private theorem regEqual (f : G → ℂ) (hf : f ∈ regular) {g h : G}
    (e : cartan g = cartan h) : f g = f h := by
  unfold regular at hf
  induction hf using Algebra.adjoin_induction with
  | mem b hb => obtain ⟨i, j, rfl⟩ := hb; simp [entry, e]
  | algebraMap => rfl
  | add _ _ _ _ ih jh => simp [ih, jh]
  | mul _ _ _ _ ih jh => simp [ih, jh]

private theorem weights (n : ℤ) : (∃ f ∈ regular, eigen f n ∧ f 1 ≠ 0) ↔ Even n := by
  constructor
  · rintro ⟨f, hf, he, hn⟩
    rcases Int.even_or_odd n with h|h
    · exact h
    have eq : cartan (a (-1)) = cartan 1 := by rw [cartanA]; simp [aOne, cartan]
    have hf' := regEqual f hf eq
    have e := he (-1) 1
    rw [mul_one, hf', Units.val_neg, Units.val_one, h.neg_one_zpow] at e
    exact (hn (by linear_combination e / 2)).elim
  · rintro ⟨k, rfl⟩
    rcases le_total 0 k with hk|hk
    · rw [show k + k = 2 * (k.toNat : ℤ) by omega]
      exact eigPow _ _ (entryMem _ _) front (by simp [entry, cartan]) _
    · rw [show k + k = -2 * ((-k).toNat : ℤ) by omega]
      exact eigPow _ _ (entryMem _ _) back (by simp [entry, cartan]) _

private theorem rigidity (f : G → ℂ) (r : A → ℂ) (n : ℤ)
    (he : eigen f n) (hr : restricts f r) (hi : r ∈ invRing) :
    (∀ z, r z = r 1) ∧ (n ≠ 0 → r = 0) := by
  have e (t : A) : r (t^2) = (t : ℂ)^n * f 1 := by
    rw [← hr, ← he, mul_one]
  by_cases h : n = 0
  · refine ⟨?_, by simp [h]⟩
    intro z
    obtain ⟨t, rfl⟩ := sqA z
    simpa [h] using (e t).trans (by simpa [h] using (e 1).symm)
  have hz : f 1 = 0 := by
    by_contra hn
    have ho := hi.2 (twoU^2) _ ((little _ _).mpr (Or.inr rfl))
    rw [← inv_pow, e, e, Units.val_inv_eq_inv_val, inv_zpow, ← zpow_neg] at ho
    have hneg := powInj (mul_right_cancel₀ hn ho)
    omega
  have rz : r = 0 := by
    funext z
    obtain ⟨t, rfl⟩ := sqA z
    simp [e, hz]
  simp [rz]

private theorem charSpan (r : A → ℂ) (h : r ∈ laurent) :
    r ∈ Submodule.span ℂ (Set.range (fun n : ℤ => fun z : A => (z : ℂ)^n)) := by
  let v := fun n : ℤ => fun z : A => (z : ℂ)^n
  let L := Submodule.span ℂ (Set.range v)
  have mon (n : ℤ) : v n ∈ L := Submodule.subset_span (Set.mem_range_self n)
  change r ∈ L
  unfold laurent at h
  induction h using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | hf
    · convert mon 1 using 1; funext z; simp [coord, v]
    · obtain rfl : f = recip := hf
      convert mon (-1) using 1; funext z; simp [recip, v]
  | algebraMap c =>
    convert L.smul_mem c (mon 0) using 1
    funext z
    simp [v]
  | add _ _ _ _ ih jh => exact L.add_mem ih jh
  | mul f g hf hg ih jh =>
    clear hf hg
    revert jh
    induction ih using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      intro jh
      induction jh using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨n, rfl⟩ := hy
        convert mon (m+n) using 1
        funext z
        exact (zpow_add₀ z.ne_zero _ _).symm
      | zero => simp
      | add _ _ _ _ ih jh => rw [mul_add]; exact L.add_mem ih jh
      | smul c _ _ ih => rw [mul_smul_comm]; exact L.smul_mem c ih
    | zero => simp
    | add _ _ _ _ ih jh =>
      intro hg
      rw [add_mul]
      exact L.add_mem (ih hg) (jh hg)
    | smul c _ _ ih =>
      intro hg
      rw [smul_mul_assoc]
      exact L.smul_mem c (ih hg)

private theorem monomials (n : ℤ) : (fun z : A => (z : ℂ)^n) ∈ laurent := by
  rcases le_total 0 n with h | h
  · have hc : coord ∈ laurent := Algebra.subset_adjoin (by simp)
    rw [← Int.toNat_of_nonneg h]
    convert laurent.pow_mem hc n.toNat using 1
    funext z
    simp only [zpow_natCast, Pi.pow_apply, coord]
  · have hr : recip ∈ laurent := Algebra.subset_adjoin (by simp)
    have e : n = -(((-n).toNat : ℕ) : ℤ) := by omega
    convert laurent.pow_mem hr (-n).toNat using 1
    funext z
    conv => lhs; rw [e]
    simp only [zpow_neg, zpow_natCast, Pi.pow_apply, recip, Units.val_inv_eq_inv_val, inv_pow]

private theorem chars (χ : A →* ℂ) (hc : (fun z => χ z) ∈ laurent) :
    ∃! n : ℤ, ∀ z : A, χ z = (z : ℂ)^n := by
  let mon (n : ℤ) : A →* ℂ :=
    { toFun := fun z => (z : ℂ)^n
      map_one' := by simp
      map_mul' := by simp [mul_zpow] }
  have h : χ ∈ Set.range mon := by
    by_contra h
    apply (linearIndependent_monoidHom A ℂ).notMem_span χ
    refine Submodule.span_mono ?_ (charSpan _ hc)
    rintro _ ⟨n, rfl⟩
    exact ⟨mon n, fun e => h ⟨n, e⟩, rfl⟩
  obtain ⟨n, rfl⟩ := h
  exact ⟨n, fun _ => rfl, fun m hm => powInj (hm twoU).symm⟩

section
variable {n : ℕ}

private def u (i : Fin n) : Torus n → ℂ := fun z => sums z i

/- 保留所有 uᵢ = zᵢ + zᵢ⁻¹，只在 s 中保留原坐标。
利用 zᵢ² = uᵢzᵢ - 1 逐个消去原坐标，最后用对称多项式基本定理。 -/
private def stage (s : Finset (Fin n)) : Subalgebra ℂ (Torus n → ℂ) :=
  Algebra.adjoin ℂ (Set.range u ∪ positive '' (↑s : Set (Fin n)))

private theorem umem (s : Finset (Fin n)) (i : Fin n) : u i ∈ stage s :=
  Algebra.subset_adjoin (Or.inl (Set.mem_range_self _))

private theorem flipSums (i : Fin n) (z : Torus n) : sums (flipAt i z) = sums z := by
  funext j
  by_cases h : j = i <;> simp [sums, flipAt, h, orbitSum, coord, recip, add_comm]

private theorem stageInv {s : Finset (Fin n)} {i : Fin n} (h : i ∉ s)
    {f : Torus n → ℂ} (hf : f ∈ stage s) (z : Torus n) : f (flipAt i z) = f z := by
  unfold stage at hf
  induction hf using Algebra.adjoin_induction with
  | mem b hb =>
    rcases hb with ⟨j, rfl⟩ | ⟨j, hj, rfl⟩
    · simp [u, flipSums]
    · have hji : j ≠ i := by rintro rfl; exact h hj
      simp [positive, flipAt, hji]
  | algebraMap => rfl
  | add _ _ _ _ ih jh => simp [ih, jh]
  | mul _ _ _ _ ih jh => simp [ih, jh]

private theorem stageStep (s : Finset (Fin n)) (i : Fin n)
    (f : Torus n → ℂ) (hf : f ∈ stage (insert i s)) :
    ∃ p ∈ stage s, ∃ q ∈ stage s, f = p + positive i * q := by
  have rel : positive i * u i = positive i ^ 2 + 1 := by
    funext z
    change (z i : ℂ) * ((z i : ℂ) + ↑(z i)⁻¹) = (z i : ℂ) ^ 2 + 1
    rw [mul_add, Units.mul_inv, sq]
  have triv (p) (h : p ∈ stage s) :
      ∃ b ∈ stage s, ∃ q ∈ stage s, p = b + positive i * q :=
    ⟨p, h, 0, (stage s).zero_mem, by simp⟩
  unfold stage at hf
  induction hf using Algebra.adjoin_induction with
  | mem b hb =>
    rcases hb with ⟨j, rfl⟩ | ⟨j, hj, rfl⟩
    · exact triv _ (umem s j)
    · rcases Finset.mem_insert.mp hj with rfl | h
      · exact ⟨0, (stage s).zero_mem, 1, (stage s).one_mem, by simp⟩
      · exact triv _ (Algebra.subset_adjoin (Or.inr ⟨j, h, rfl⟩))
  | algebraMap c => exact triv _ ((stage s).algebraMap_mem c)
  | add f g _ _ ih jh =>
    obtain ⟨p, hp, q, hq, rfl⟩ := ih
    obtain ⟨b, hb, c, hc, rfl⟩ := jh
    exact ⟨p+b, (stage s).add_mem hp hb, q+c, (stage s).add_mem hq hc, by ring⟩
  | mul f g _ _ ih jh =>
    obtain ⟨p, hp, q, hq, rfl⟩ := ih
    obtain ⟨b, hb, c, hc, rfl⟩ := jh
    let R := stage s
    refine ⟨p*b-q*c, R.sub_mem (R.mul_mem hp hb) (R.mul_mem hq hc),
      p*c+q*b+u i*q*c, R.add_mem (R.add_mem (R.mul_mem hp hc) (R.mul_mem hq hb))
        (R.mul_mem (R.mul_mem (umem s i) hq) hc), ?_⟩
    linear_combination -q*c*rel

private theorem descend (s : Finset (Fin n)) (f : Torus n → ℂ)
    (hf : f ∈ stage s) (hi : ∀ i z, f (flipAt i z) = f z) : f ∈ stage (∅ : Finset (Fin n)) := by
  induction s using Finset.induction_on with
  | empty => exact hf
  | @insert i s h ih =>
    apply ih
    obtain ⟨p, hp, q, hq, e⟩ := stageStep s i f hf
    have ef : f = p + algebraMap ℂ (Torus n → ℂ) (2⁻¹) * u i * q := by
      funext z
      have e₁ := congrFun e z
      have e₂ := congrFun e (flipAt i z)
      rw [hi, Pi.add_apply, Pi.mul_apply, stageInv h hp, stageInv h hq] at e₂
      simp only [Pi.add_apply, Pi.mul_apply] at e₁
      change f z = p z + (z i : ℂ) * q z at e₁
      simp only [positive, flipAt, if_true] at e₂
      change f z = p z + (2 : ℂ)⁻¹ * ((z i : ℂ) + ↑(z i)⁻¹) * q z
      linear_combination (e₁ + e₂) / 2
    rw [ef]
    exact (stage s).add_mem hp ((stage s).mul_mem
      ((stage s).mul_mem ((stage s).algebraMap_mem _) (umem s i)) hq)

private theorem inFull : LaurentN n ≤ stage (Finset.univ : Finset (Fin n)) := by
  apply Algebra.adjoin_le
  have pos (i : Fin n) : positive i ∈ stage Finset.univ :=
    Algebra.subset_adjoin (Or.inr ⟨i, Finset.mem_univ _, rfl⟩)
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact pos i
  · have e : negative i = u i - positive i := by
      funext z
      simp [negative, positive, u, sums, orbitSum, coord, recip]
    rw [e]
    exact (stage Finset.univ).sub_mem (umem _ _) (pos i)

private theorem inBase (f : Torus n → ℂ) (hf : f ∈ stage (∅ : Finset (Fin n))) :
    ∃ p : MvPolynomial (Fin n) ℂ, ∀ z, f z = MvPolynomial.eval (sums z) p := by
  unfold stage at hf
  induction hf using Algebra.adjoin_induction with
  | mem b hb =>
    rcases hb with ⟨j, rfl⟩ | ⟨j, hj, rfl⟩
    · exact ⟨MvPolynomial.X j, by simp [u]⟩
    · simp at hj
  | algebraMap c => exact ⟨MvPolynomial.C c, by simp⟩
  | add f g _ _ ih jh =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := jh
    exact ⟨p+q, by simp [hp, hq]⟩
  | mul f g _ _ ih jh =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := jh
    exact ⟨p*q, by simp [hp, hq]⟩

private theorem polyMem (p : MvPolynomial (Fin n) ℂ) :
    (fun z : Torus n => MvPolynomial.eval (sums z) p) ∈ LaurentN n := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact (LaurentN n).algebraMap_mem c
  | add p q ih jh =>
    convert (LaurentN n).add_mem ih jh using 1
    funext z
    simp
  | mul_X p i ih =>
    have h : u i ∈ LaurentN n := (LaurentN n).add_mem
      (show positive i ∈ LaurentN n from Algebra.subset_adjoin (Or.inl (Set.mem_range_self _)))
      (show negative i ∈ LaurentN n from Algebra.subset_adjoin (Or.inr (Set.mem_range_self _)))
    convert (LaurentN n).mul_mem ih h using 1
    funext z
    simp [u]

private theorem sumsOnto : Function.Surjective (sums (n := n)) := by
  intro x
  choose z hz using fun i => sumSurj (x i)
  exact ⟨z, funext hz⟩

private def symmEquiv (n : ℕ) :=
  MvPolynomial.esymmAlgEquiv (Fin n) ℂ (Fintype.card_fin n)

private theorem bridge (p : MvPolynomial (Fin n) ℂ) (z : Torus n) :
    evaluateN p z = MvPolynomial.eval (sums z) (symmEquiv n p).val := by
  change _ = MvPolynomial.eval (sums z) (MvPolynomial.esymmAlgHom (Fin n) ℂ n p).val
  rw [MvPolynomial.esymmAlgHom_apply]
  have h := MvPolynomial.aeval_bind₁ (sums z)
    (fun i : Fin n => MvPolynomial.esymm (Fin n) ℂ (i.val + 1)) p
  simp only [MvPolynomial.aeval_eq_eval] at h
  exact h.symm

private theorem bc (n : ℕ) : Function.Injective (evaluateN (n := n)) ∧
    Set.range (evaluateN (n := n)) = fixedN n := by
  constructor
  · intro p q h
    apply (symmEquiv n).injective
    apply Subtype.ext
    apply MvPolynomial.funext
    intro x
    obtain ⟨z, rfl⟩ := sumsOnto x
    rw [← bridge, ← bridge, h]
  ext f
  constructor
  · rintro ⟨p, rfl⟩
    have e : evaluateN p = fun z => MvPolynomial.eval (sums z) (symmEquiv n p).val :=
      funext (bridge p)
    rw [e]
    refine ⟨polyMem _, ?_, ?_⟩
    · intro i z
      simp only [flipSums]
    · intro σ z
      have hs := (MvPolynomial.mem_symmetricSubalgebra _).mp (symmEquiv n p).property
      change MvPolynomial.eval (sums z ∘ σ) _ = _
      rw [← MvPolynomial.eval_rename, hs σ]
  · rintro ⟨hf, hinv, hperm⟩
    obtain ⟨p, hp⟩ := inBase f (descend _ f (inFull hf) hinv)
    have hs : MvPolynomial.IsSymmetric p := by
      intro σ
      apply MvPolynomial.funext
      intro x
      obtain ⟨z, rfl⟩ := sumsOnto x
      rw [MvPolynomial.eval_rename]
      change MvPolynomial.eval (sums (z ∘ σ)) p = _
      rw [← hp, ← hp, hperm]
    obtain ⟨q, hq⟩ := (symmEquiv n).surjective ⟨p, hs⟩
    refine ⟨q, ?_⟩
    funext z
    rw [bridge, hq, hp]

end

private theorem borelWeight (b : G) (h01 : b.val 0 1 = 0) (h02 : b.val 0 2 = 0)
    (h21 : b.val 2 1 = 0) (g : G) :
    entry 0 0 (b*g) = b.val 0 0 / b.val 1 1 * entry 0 0 g := by
  have h11 : b.val 1 1 ≠ 0 := by
    have hh := congrArg (fun X : M => X 1 1) b.inv_mul
    intro h
    simp [Matrix.mul_apply, Fin.sum_univ_succ, h01, h21, h] at hh
  have e : cartan (b*g) * θ b = b * cartan g := by
    rw [cartan, cartan, map_mul]
    group
  have he : ((cartan (b*g)).val * (J*b.val*J)) 0 0 =
      (b.val * (cartan g).val) 0 0 := congrArg (fun x : G => x.val 0 0) e
  simp only [Matrix.mul_apply, Fin.sum_univ_succ] at he
  simp [J, h01, h21, h02] at he
  rw [div_mul_eq_mul_div, eq_div_iff h11]
  exact he

private theorem regRest (f : G → ℂ) (hf : f ∈ regular) :
    ∃ r ∈ laurent, restricts f r := by
  unfold regular at hf
  induction hf using Algebra.adjoin_induction with
  | mem b hb =>
    obtain ⟨i, j, rfl⟩ := hb
    refine ⟨fun z => D z i j, ?_, ?_⟩
    · have hc : coord ∈ laurent := Algebra.subset_adjoin (by simp)
      have hr : recip ∈ laurent := Algebra.subset_adjoin (by simp)
      by_cases h : i = j
      · subst j
        simp only [D, Matrix.diagonal_apply_eq]
        fin_cases i
        · exact hc
        · exact hr
        · exact laurent.one_mem
      · simp only [D, Matrix.diagonal_apply_ne _ h]
        exact laurent.zero_mem
    · intro t
      rw [entry, cartanA]
      rfl
  | algebraMap c => exact ⟨_, laurent.algebraMap_mem c, fun _ => rfl⟩
  | add f g _ _ ih jh =>
    obtain ⟨p, hp, ep⟩ := ih
    obtain ⟨q, hq, eq⟩ := jh
    exact ⟨p+q, laurent.add_mem hp hq, fun t => by simp [ep t, eq t]⟩
  | mul f g _ _ ih jh =>
    obtain ⟨p, hp, ep⟩ := ih
    obtain ⟨q, hq, eq⟩ := jh
    exact ⟨p*q, laurent.mul_mem hp hq, fun t => by simp [ep t, eq t]⟩

private theorem imageH (r : A → ℂ) : r ∈ invRing ↔
    ∃ f ∈ regular, (∀ h, θ h = h → ∀ g, f (h * g) = f g) ∧ restricts f r := by
  constructor
  · intro h
    rw [← invPoly] at h
    obtain ⟨p, rfl⟩ := h
    obtain ⟨hm, hi, ht⟩ := traceFacts
    refine ⟨fun g => p.eval (traceGen g), ?_, fun h e g => by simp only [hi h e], ?_⟩
    · induction p using Polynomial.induction_on' with
      | add p q ih jh =>
        convert regular.add_mem ih jh using 1
        funext g
        simp
      | monomial n c =>
        convert regular.mul_mem (regular.algebraMap_mem c) (regular.pow_mem hm n) using 1
        funext g
        simp [eval_monomial]
    · intro t
      simp [substitute, ht t]
  · rintro ⟨f, hf, hi, hr⟩
    obtain ⟨p, hp, he⟩ := regRest f hf
    have ep : p = r := by
      funext z
      obtain ⟨t, rfl⟩ := sqA z
      rw [← he, ← hr]
    refine ⟨ep ▸ hp, ?_⟩
    rintro z u ⟨h, hh, _, hu⟩
    obtain ⟨t, rfl⟩ := sqA z
    obtain ⟨v, rfl⟩ := sqA u
    rw [← hr, ← hr, ← hi h hh (a t)]
    apply regEqual f hf
    have eh : cartan (h * a t) = h * cartan (a t) * h⁻¹ := by
      rw [cartan, cartan, map_mul, hh, mul_inv_rev]
      group
    rw [eh, cartanA, cartanA, hu]

end

theorem OMA.solution : type_of% @OMA.S_mo_440976_c2.main :=
  ⟨bc, obstruction, invol, maximal, roots, fibers, cartanA, regRest, little,
   monomials, chars, weights,
   ⟨entryMem _ _, front, frontRest⟩, borelWeight, traceFacts, imageH, polyInj, invPoly, rigidity⟩
