import OMAStatements.S_mo_124897_c2

/-!
取 A = ℂ[x,y,u,v]，D = x∂u + y∂v。令 R = ker D ∩ ker ∂v，I = R ∩ im D。
以 R 为零次分量，以 I 的各次幂为正次分量。引理 mult 证明乘积甚至满足等号。
若存在提升，取 Da = x、Db = y，则 xb - ya 属于 R。对其 ∂v 导数取 x 的
系数得到 ∂v b 的常数项为零，而 Db = y 的 y 系数表明该常数项为一。
-/

open MvPolynomial OMA.S_mo_124897_c2
namespace Counterexample
noncomputable section

abbrev P := MvPolynomial (Fin 4) ℂ
abbrev x : P := X 0
abbrev y : P := X 1
def d : Derivation ℂ P P := x • pderiv 2 + y • pderiv 3

lemma formula (a : P) : d a = x * pderiv 2 a + y * pderiv 3 a := by
  simp [d, Derivation.add_apply, Derivation.smul_apply]

lemma dx : d x = 0 := by simp +decide [formula, x]
lemma dy : d y = 0 := by simp +decide [formula, y]
lemma du : d (X 2) = x := by simp +decide [formula]
lemma dv : d (X 3) = y := by simp +decide [formula]

lemma kill (i : Fin 4) : d (d (X i)) = 0 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact (congrArg d dx).trans (map_zero d)
  · exact (congrArg d dy).trans (map_zero d)
  · rw [du, dx]
  · rw [dv, dy]

abbrev L := d.toLinearMap

lemma step (n : ℕ) (a : P) : (L ^ (n+1)) a = d ((L ^ n) a) := by
  rw [pow_succ']
  rfl

lemma prod (n : ℕ) (a b : P) (hb : d (d b) = 0) :
    (L ^ (n+1)) (a*b) = (L ^ (n+1)) a * b + (n+1 : P) * (L ^ n) a * d b := by
  induction n with
  | zero =>
    simp only [pow_one, pow_zero, Module.End.one_apply, Nat.cast_zero, zero_add, one_mul]
    change d (a*b) = d a * b + a * d b
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  | succ n ih =>
    rw [step (n+1), ih, step (n+1), step n]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hb, Derivation.map_natCast,
      Derivation.map_one_eq_zero, Nat.cast_succ]
    ring

lemma nil (a : P) : ∃ n : ℕ, (L ^ n) a = 0 := by
  induction a using MvPolynomial.induction_on with
  | C c => exact ⟨1, by rw [pow_one]; exact derivation_C d c⟩
  | add p q hp hq =>
    obtain ⟨n, hn⟩ := hp
    obtain ⟨m, hm⟩ := hq
    refine ⟨n+m, ?_⟩
    rw [map_add, pow_add]
    change (L ^ n) ((L ^ m) p) + (L ^ n) ((L ^ m) q) = 0
    rw [hm, map_zero, add_zero]
    change (L ^ n * L ^ m) p = 0
    rw [← pow_add, Nat.add_comm, pow_add]
    change (L ^ m) ((L ^ n) p) = 0
    rw [hn, map_zero]
  | mul_X p i hp =>
    obtain ⟨n, hn⟩ := hp
    exact ⟨n+1, by rw [prod n p _ (kill i), step, hn]; simp⟩

def R : Submodule ℂ P :=
  LinearMap.ker L ⊓ LinearMap.ker (pderiv (R := ℂ) (σ := Fin 4) 3).toLinearMap

def I : Submodule ℂ P := R ⊓ LinearMap.range L

def pieces : ℕ → Submodule ℂ P
  | 0 => R
  | n+1 => pieces n * I

lemma rMul : R * R ≤ R := by
  refine Submodule.mul_le.mpr ?_
  intro a ha b hb
  change d a = 0 ∧ pderiv 3 a = 0 at ha
  change d b = 0 ∧ pderiv 3 b = 0 at hb
  change d (a*b) = 0 ∧ pderiv 3 (a*b) = 0
  simp [Derivation.leibniz, ha.1, ha.2, hb.1, hb.2]

lemma rOne : (1 : P) ∈ R := by
  exact ⟨d.map_one_eq_zero, (pderiv 3).map_one_eq_zero⟩

lemma decrease (n : ℕ) : pieces (n+1) ≤ pieces n := by
  induction n with
  | zero =>
    change R * I ≤ R
    exact Submodule.mul_le.mpr fun _ ha _ hb => rMul (Submodule.mul_mem_mul ha hb.1)
  | succ n ih =>
    change pieces (n+1) * I ≤ pieces n * I
    exact Submodule.mul_le.mpr fun _ ha _ hb => Submodule.mul_mem_mul (ih ha) hb

lemma closed (n : ℕ) : pieces n ≤ R := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (decrease n).trans ih

lemma mult (n m : ℕ) : pieces n * pieces m = pieces (n+m) := by
  have rr : R * R = R := by
    refine le_antisymm rMul ?_
    intro a ha
    simpa using Submodule.mul_mem_mul rOne ha
  induction m with
  | zero =>
    rw [Nat.add_zero, pieces]
    induction n with
    | zero => exact rr
    | succ n ih => rw [pieces, mul_right_comm, ih]
  | succ m ih =>
    change pieces n * (pieces m * I) = pieces (n+m) * I
    rw [← mul_assoc, ih]

lemma ambient (n : ℕ) : pieces n ≤ LinearMap.range (L ^ n) := by
  induction n with
  | zero =>
    intro a _
    exact ⟨a, by rw [pow_zero]; rfl⟩
  | succ n ih =>
    rw [pieces]
    refine Submodule.mul_le.mpr ?_
    intro a ha b hb
    have da : d a = 0 := (closed n ha).1
    have db : d b = 0 := hb.1.1
    obtain ⟨p, rfl⟩ := ih ha
    obtain ⟨q, hq⟩ := hb.2
    change d q = b at hq
    have eq : (L ^ (n+1)) (p*q) = ((n : ℂ)+1) • ((L ^ n) p * b) := by
      rw [prod n p q (by rw [hq, db]), step, da, hq, zero_mul, zero_add,
        Algebra.smul_def, map_add, map_natCast, map_one, mul_assoc]
    have hn : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact ⟨((n : ℂ)+1)⁻¹ • (p*q), by rw [map_smul, eq, inv_smul_smul₀ hn]⟩

lemma stable : StableGraded d pieces :=
  ⟨fun n _ ha => ⟨(closed n ha).1, ambient n ha⟩, rOne, decrease, fun n m => (mult n m).le⟩

lemma liftOne {B : Subalgebra ℂ P} (h : GradedImage d B 1 = pieces 1)
    {z : P} (hz : z ∈ I) : ∃ a ∈ B, d a = z := by
  have hz' : z ∈ GradedImage d B 1 := by
    rw [h]
    change z ∈ R * I
    simpa using Submodule.mul_mem_mul rOne hz
  obtain ⟨a, ha, he⟩ := hz'.2
  rw [pow_one] at he
  exact ⟨a, ha, he⟩

lemma obstruction (a b : P) (hb : d b = y)
    (h : pderiv 3 (x * b - y * a) = 0) : False := by
  have h1 := congrArg (fun p : P => constantCoeff (pderiv 1 p)) hb
  rw [formula] at h1
  simp +decide [x, y, Derivation.leibniz] at h1
  have h0 := congrArg (fun p : P => constantCoeff (pderiv 0 p)) h
  simp +decide [x, y, Derivation.leibniz] at h0
  exact zero_ne_one (h0.symm.trans h1)

end
end Counterexample

open Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124897_c2.main) := by
  intro H
  obtain ⟨B, hB, hgr⟩ := H P d nil pieces stable
  have hx : x ∈ I := ⟨⟨dx, by change pderiv 3 x = 0; simp +decide [x]⟩, X 2, du⟩
  have hy : y ∈ I := ⟨⟨dy, by change pderiv 3 y = 0; simp +decide [y]⟩, X 3, dv⟩
  obtain ⟨a, ha, da⟩ := liftOne (hgr 1) hx
  obtain ⟨b, hb, db⟩ := liftOne (hgr 1) hy
  have xb : x ∈ B := da ▸ hB a ha
  have yb : y ∈ B := db ▸ hB b hb
  have hz : x*b - y*a ∈ Counterexample.R := by
    change x*b - y*a ∈ pieces 0
    rw [← hgr]
    refine ⟨?_, x*b - y*a, B.sub_mem (B.mul_mem xb hb) (B.mul_mem yb ha), ?_⟩
    · change d (x*b - y*a) = 0
      rw [map_sub, Derivation.leibniz, Derivation.leibniz, dx, dy, da, db]
      simp [mul_comm]
    · rw [pow_zero]; rfl
  exact obstruction a b db hz.2
