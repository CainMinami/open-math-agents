import OMAStatements.S_mo_202163_c2

open OMA.S_mo_202163_c2 LinearMap Polynomial
noncomputable section
namespace WeylProof

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]
abbrev P := Polynomial (Polynomial k)
abbrev M := Matrix (Fin p) (Fin p) (P k)

/- 在截断多项式基 1,t,…,t^(p-1) 上，U 表示乘 t，D 表示求导。
给二者各加一个独立的标量变量，便可从矩阵左上角恢复标准形。 -/
def U : M k p := Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0
def D : M k p := Matrix.of fun i j => if j.val = i.val + 1 then (j.val : P k) else 0

lemma DU [CharP k p] : D k p * U k p = U k p * D k p + 1 := by
  ext i j : 1
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [D, U, Matrix.of_apply]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    have a : (∑ t : Fin p, (if t.val = i.val + 1 then (t.val : P k) else 0) *
        (if t.val = i.val + 1 then 1 else 0)) = ((i.val + 1 : ℕ) : P k) := by
      by_cases h : i.val + 1 < p
      · rw [Finset.sum_eq_single (⟨i.val + 1, h⟩ : Fin p)]
        · simp
        · intro b _ hb
          simp [show b.val ≠ i.val + 1 from fun e => hb (Fin.ext e)]
        · simp
      · rw [show i.val + 1 = p by omega, CharP.cast_eq_zero (P k) p]
        exact Finset.sum_eq_zero fun t _ => by simp [show t.val ≠ p by omega]
    have b : (∑ t : Fin p, (if i.val = t.val + 1 then (1 : P k) else 0) *
        (if i.val = t.val + 1 then (i.val : P k) else 0)) = (i.val : P k) := by
      by_cases h : i.val = 0
      · simp [h]
      rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin p)]
      · simp only [if_pos (show i.val = i.val - 1 + 1 by omega), one_mul]
      · intro t _ ht
        simp [show i.val ≠ t.val + 1 from fun e => ht (Fin.ext (by simp; omega))]
      · simp
    rw [a, b, Nat.cast_add, Nat.cast_one]
  · rw [if_neg hij, add_zero]
    have ne : i.val ≠ j.val := fun e => hij (Fin.ext e)
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> first | omega | simp

def A : M k p := Matrix.scalar _ (C X) + U k p
def B : M k p := Matrix.scalar _ X + D k p

variable [CharP k p]

lemma BA : B k p * A k p = A k p * B k p + 1 := by
  have h (r : P k) (m : M k p) := (Matrix.scalar_commute r (fun _ => mul_comm _ _) m).eq
  unfold A B
  simp only [add_mul, mul_add, DU]
  rw [h X (Matrix.scalar _ (C X)), h X (U k p), h (C X) (D k p)]
  abel

def ev : FreeAlgebra k Bool →ₐ[k] M k p :=
  FreeAlgebra.lift k (fun b => if b then B k p else A k p)

def rep : Weyl k →ₐ[k] M k p :=
  RingQuot.liftAlgHom k ⟨ev k p, by
    rintro a b ⟨rfl, rfl⟩
    simp [ev, BA]⟩

lemma rep_x : rep k p (x k) = A k p := by
  rw [rep, x, RingQuot.liftAlgHom_mkAlgHom_apply]
  simp [ev]

lemma rep_y : rep k p (y k) = B k p := by
  rw [rep, y, RingQuot.liftAlgHom_mkAlgHom_apply]
  simp [ev]

abbrev F := FractionRing (P k)
abbrev Mat := Matrix (Fin p) (Fin p) (F k)

lemma entry (i j : ℕ) :
    rep k p (x k ^ i * y k ^ j) 0 0 = C (X ^ i) * X ^ j := by
  have a (n : ℕ) (t : Fin p) :
      (A k p ^ n) 0 t = if 0 = t then C (X ^ n) else 0 := by
    induction n generalizing t with
    | zero => simp [Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin p)]
      · rw [ih, if_pos rfl]
        simp [A, Matrix.scalar_apply, Matrix.diagonal_apply, U, pow_succ, mul_ite]
      · intro b _ hb
        rw [ih, if_neg (Ne.symm hb), zero_mul]
      · simp
  have b (n : ℕ) (t : Fin p) :
      (B k p ^ n) t 0 = if t = 0 then X ^ n else 0 := by
    induction n generalizing t with
    | zero => simp [Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single (0 : Fin p)]
      · rw [ih, if_pos rfl]
        simp [B, Matrix.scalar_apply, Matrix.diagonal_apply, D, pow_succ', ite_mul]
      · intro b _ hb
        rw [ih, if_neg hb, mul_zero]
      · simp
  rw [map_mul, map_pow, map_pow, rep_x, rep_y, Matrix.mul_apply,
    Finset.sum_eq_single (0 : Fin p)]
  · simp [a, b]
  · intro t _ ht
    rw [a, if_neg (Ne.symm ht), zero_mul]
  · simp

lemma lmono {R V : Type} [Semiring R] [Module k R] [AddCommMonoid V] [Module k V]
    (f : ℕ → R →ₗ[k] V) (a : R) (n : ℕ) :
    Polynomial.lsum f (monomial n a) = f n a :=
  sum_monomial_index a (fun i b => f i b) (by simp)

def decode : P k →ₗ[k] Weyl k :=
  Polynomial.lsum fun j => Polynomial.lsum fun i =>
    LinearMap.toSpanSingleton k _ (x k ^ i * y k ^ j)

lemma decode_entry (i j : ℕ) :
    decode k (rep k p (x k ^ i * y k ^ j) 0 0) = x k ^ i * y k ^ j := by
  rw [entry, C_mul_X_pow_eq_monomial]
  unfold decode
  rw [lmono, X_pow_eq_monomial, lmono]
  simp

lemma yx : y k * x k = x k * y k + 1 := by
  have h := RingQuot.mkAlgHom_rel k (s := rel k)
    (x := FreeAlgebra.ι k true * FreeAlgebra.ι k false)
    (y := FreeAlgebra.ι k false * FreeAlgebra.ι k true + 1) ⟨rfl, rfl⟩
  simpa only [map_mul, map_add, map_one, x, y] using h

/-- 利用 yx = xy + 1 证明有序单项式张成整个商代数。 -/
lemma normal (S : Submodule k (Weyl k))
    (base : ∀ i j : ℕ, x k ^ i * y k ^ j ∈ S) (z : Weyl k) : z ∈ S := by
  let T := Submodule.span k (Set.range fun ij : ℕ × ℕ => x k ^ ij.1 * y k ^ ij.2)
  have mon (i j : ℕ) : x k ^ i * y k ^ j ∈ T :=
    Submodule.subset_span ⟨(i,j), rfl⟩
  have stable (a : Weyl k) (h : ∀ i j : ℕ, a * (x k ^ i * y k ^ j) ∈ T) :
      ∀ b ∈ T, a * b ∈ T := by
    change T ≤ T.comap (mulLeft k a)
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩, rfl⟩
    exact h i j
  have sx := stable (x k) (fun i j => by rw [← mul_assoc, ← pow_succ']; exact mon _ _)
  have sy : ∀ b ∈ T, y k * b ∈ T := by
    apply stable
    intro i j
    induction i with
    | zero => simpa [pow_succ'] using mon 0 (j+1)
    | succ i ih =>
      rw [pow_succ', mul_assoc, ← mul_assoc (y k), yx, add_mul, one_mul, mul_assoc]
      exact T.add_mem (sx _ ih) (mon i j)
  have all (a : FreeAlgebra k Bool) : ∀ b ∈ T, RingQuot.mkAlgHom k (rel k) a * b ∈ T := by
    induction a with
    | grade0 r =>
      intro b hb
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact T.smul_mem r hb
    | grade1 u => cases u; exact sx; exact sy
    | mul a b ha hb =>
      intro c hc
      rw [map_mul, mul_assoc]
      exact ha _ (hb _ hc)
    | add a b ha hb =>
      intro c hc
      rw [map_add, add_mul]
      exact T.add_mem (ha c hc) (hb c hc)
  have le : T ≤ S := Submodule.span_le.mpr (by
    rintro _ ⟨⟨i,j⟩, rfl⟩
    exact base i j)
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (rel k) z
  apply le
  simpa using all a 1 (by simpa using mon 0 0)

def embed : Weyl k →+* Mat k p :=
  (algebraMap (P k) (F k)).mapMatrix.comp (rep k p).toRingHom

lemma faithful : Function.Injective (embed k p) := by
  let S : Submodule k (Weyl k) :=
    { carrier := {a | decode k (rep k p a 0 0) = a}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, map_add, Matrix.add_apply] at *
        rw [ha, hb]
      smul_mem' := by
        intro c a ha
        simp only [Set.mem_ofPred_eq, map_smul, Matrix.smul_apply] at *
        rw [ha] }
  have left (a : Weyl k) : decode k (rep k p a 0 0) = a :=
    normal k S (decode_entry k p) a
  intro a b h
  have e : rep k p a = rep k p b :=
    Matrix.map_injective (IsFractionRing.injective (P k) (F k)) h
  exact (left a).symm.trans (by rw [e, left])

lemma central (a : Weyl k) (hx : Commute a (x k)) (hy : Commute a (y k))
    (z : Weyl k) : Commute a z := by
  let S := LinearMap.ker (mulLeft k a - mulRight k a)
  have iff (b : Weyl k) : b ∈ S ↔ Commute a b := by
    unfold S
    rw [mem_ker, LinearMap.sub_apply, mulLeft_apply, mulRight_apply, sub_eq_zero]
    rfl
  exact (iff z).mp (normal k S (fun i j =>
    (iff _).mpr ((hx.pow_right i).mul_right (hy.pow_right j))) z)

section
variable {L R : Type} [Field L] [Ring R] [Algebra L R] [Nontrivial R]

lemma frob [CharP L p] (a b : R) :
    ((mulLeft L a - mulRight L a : Module.End L R) ^ (p ^ 2)) b =
      a ^ (p ^ 2) * b - b * a ^ (p ^ 2) := by
  let : CharP (Module.End L R) p :=
    charP_of_injective_algebraMap (algebraMap L (Module.End L R)).injective p
  have h : Commute (mulLeft L a : Module.End L R) (mulRight L a) := by
    show (mulLeft L a : Module.End L R) * mulRight L a = mulRight L a * mulLeft L a
    ext c
    simp [Module.End.mul_apply, mul_assoc]
  have l (n : ℕ) : ((mulLeft L a : Module.End L R) ^ n) b = a ^ n * b := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, mulLeft_apply, pow_succ', mul_assoc]
  have r (n : ℕ) : ((mulRight L a : Module.End L R) ^ n) b = b * a ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, mulRight_apply, pow_succ, mul_assoc]
  rw [sub_pow_char_pow_of_commute p 2 h, LinearMap.sub_apply, l, r]
end

lemma transport (q z : Weyl k) (n : ℕ) :
    embed k p (((mulLeft k q - mulRight k q : Module.End k (Weyl k)) ^ n) z) =
    ((mulLeft (F k) (embed k p q) - mulRight (F k) (embed k p q) :
      Module.End (F k) (Mat k p)) ^ n) (embed k p z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, mulLeft_apply, mulRight_apply,
      map_sub, map_mul, map_mul, ih, pow_succ', Module.End.mul_apply,
      LinearMap.sub_apply, mulLeft_apply, mulRight_apply]

lemma test (q z : Weyl k) :
    ((mulLeft k q - mulRight k q : Module.End k (Weyl k)) ^ (p ^ 2)) z = 0 ↔
    Commute (q ^ (p ^ 2)) z := by
  rw [← (faithful k p).eq_iff, transport, map_zero, frob p, sub_eq_zero]
  change _ ↔ q ^ (p ^ 2) * z = z * q ^ (p ^ 2)
  conv_rhs => rw [← (faithful k p).eq_iff, map_mul, map_mul, map_pow]

/-- 每个像向量都在某次迭代的核中，而矩阵空间的维数给出统一上界。 -/
lemma bound (q : Weyl k)
    (h : IsNilpotent (mulLeft k q - mulRight k q : Module.End k (Weyl k)))
    (z : Weyl k) : Commute (q ^ (p ^ 2)) z := by
  obtain ⟨n, hn⟩ := h
  let f : Module.End (F k) (Mat k p) :=
    mulLeft (F k) (embed k p q) - mulRight (F k) (embed k p q)
  have hz : embed k p z ∈ ker (f ^ n) := by
    rw [mem_ker]
    unfold f
    rw [← transport, hn, LinearMap.zero_apply, map_zero]
  have hz' := Module.End.ker_pow_le_ker_pow_finrank f n hz
  have dim : Module.finrank (F k) (Mat k p) = p ^ 2 := by
    rw [Module.finrank_matrix]
    simp [pow_two]
  rw [dim, mem_ker] at hz'
  apply (test k p q z).mp
  apply faithful k p
  rw [transport, map_zero]
  exact hz'

end WeylProof

theorem OMA.solution : type_of% @OMA.S_mo_202163_c2.main := by
  intro p hp _ k hk hc q
  constructor
  · intro h
    exact ⟨WeylProof.bound k p q h (x k), WeylProof.bound k p q h (y k)⟩
  · rintro ⟨hx, hy⟩
    refine ⟨p ^ 2, ?_⟩
    ext z
    exact (WeylProof.test k p q z).mpr (WeylProof.central k _ hx hy z)

end
