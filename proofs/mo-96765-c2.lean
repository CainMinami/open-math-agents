import OMAStatements.S_mo_96765_c2
open OMA.S_mo_96765_c2
namespace PolynomialAction
noncomputable section
variable {n : ℕ}

theorem swap (u v : List (Letter n)) (a b : Letter n) :
    word (u ++ a :: b :: v) = sign a.1 b.1 • word (u ++ b :: a :: v) := by
  have h : atom (u ++ a :: b :: v) - sign a.1 b.1 • atom (u ++ b :: a :: v) ∈ relations n :=
    Submodule.subset_span ⟨u,v,a,b,rfl⟩
  apply sub_eq_zero.mp
  unfold word
  rw [← map_smul, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr h

theorem descend (F : List (Letter n) → Forms n)
    (h : ∀ u v (a b : Letter n), F (u ++ a :: b :: v) =
      sign a.1 b.1 • F (u ++ b :: a :: v)) :
    ∃ T : Op n, ∀ w, T (word w) = F w := by
  let L := Finsupp.linearCombination ℂ F
  have sub : relations n ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,v,a,b,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul]
    simp [L, atom, h u v a b]
  refine ⟨(relations n).liftQ L sub, fun w => ?_⟩
  change L (atom w) = _
  simp [L, atom]

theorem mulExists (a : Letter n) : ∃ T : Op n, ∀ w, T (word w) = word (a :: w) :=
  descend (fun w => word (a :: w)) (fun u v => swap (a :: u) v)

def M (a : Letter n) := (mulExists a).choose
theorem M_word (a : Letter n) (w) : M a (word w) = word (a :: w) :=
  (mulExists a).choose_spec w

theorem onWords {S T : Op n} (h : ∀ w, S (word w) = T (word w)) : S = T := by
  apply LinearMap.ext
  intro f
  induction f using Submodule.Quotient.induction_on with
  | _ x =>
    change S ((relations n).mkQ x) = T ((relations n).mkQ x)
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single w z =>
      have e : Finsupp.single w z = z • atom w := by simp [atom, Finsupp.smul_single]
      rw [e, map_smul, map_smul, map_smul]
      exact congrArg (z • ·) (h w)

theorem MM (a b : Letter n) (f : Forms n) :
    M a (M b f) = sign a.1 b.1 • M b (M a f) := by
  have h : M a * M b = sign a.1 b.1 • (M b * M a) := by
    apply onWords
    intro w
    simp only [Module.End.mul_apply, LinearMap.smul_apply, M_word]
    exact swap [] w a b
  exact DFunLike.congr_fun h f

def diff (i : Letter n) : List (Letter n) → Forms n
  | [] => 0
  | a :: w => delta i a • word w + sign i.1 a.1 • M a (diff i w)

theorem sym (a b : Bool) : sign a b = sign b a := by cases a <;> cases b <;> rfl
theorem sq (a b : Bool) : sign a b * sign a b = 1 := by cases a <;> cases b <;> simp [sign]

theorem diffSwap (i : Letter n) (u v : List (Letter n)) (a b : Letter n) :
    diff i (u ++ a :: b :: v) = sign a.1 b.1 • diff i (u ++ b :: a :: v) := by
  induction u with
  | nil =>
    simp only [List.nil_append, diff, map_add, map_smul, M_word]
    rw [MM a b]
    by_cases ha : i = a
    · subst a
      by_cases hb : i = b
      · subst b
        cases hi : i.1 <;> simp [delta, sign]
      · simp [delta, hb, smul_smul, ← mul_assoc, sq]
    · by_cases hb : i = b
      · subst b
        simp [delta, ha, sym a.1 i.1]
      · simp [delta, ha, hb]; module
  | cons c u ih =>
    simp only [List.cons_append, diff, ih, map_smul]
    rw [swap u v a b]
    module

def P (i : Letter n) := (descend (diff i) (diffSwap i)).choose
theorem P_word (i : Letter n) (w) : P i (word w) = diff i w :=
  (descend (diff i) (diffSwap i)).choose_spec w

theorem PM (i a : Letter n) (f : Forms n) :
    P i (M a f) = delta i a • f + sign i.1 a.1 • M a (P i f) := by
  have h : P i * M a = delta i a • (1 : Op n) + sign i.1 a.1 • (M a * P i) := by
    apply onWords
    intro w
    simp [M_word, P_word, diff]
  exact DFunLike.congr_fun h f

theorem PP (i j : Letter n) (f : Forms n) :
    P i (P j f) = sign i.1 j.1 • P j (P i f) := by
  have h : P i * P j = sign i.1 j.1 • (P j * P i) := by
    apply onWords
    intro w
    simp only [Module.End.mul_apply, LinearMap.smul_apply]
    induction w with
    | nil => simp [P_word, diff]
    | cons a w ih =>
      rw [← M_word]
      simp only [PM, map_add, map_smul, ih]
      by_cases ha : i = a
      · subst a
        by_cases hb : j = i
        · subst j
          cases hi : i.1 <;> simp [delta, sign]
        · rw [sym j.1 i.1]
          simp only [delta, if_neg hb, zero_smul, zero_add, smul_add,
            smul_smul, ← mul_assoc]
      · by_cases hb : j = a
        · subst a
          simp [delta, ha, smul_add, smul_smul, ← mul_assoc, sq]
        · simp [delta, ha, hb]; module
  exact DFunLike.congr_fun h f

def R (a b : Letter n) : Op n := M a * P b

theorem act (a b c : Letter n) (f : Forms n) :
    R a b (M c f) = delta b c • M a f + sign (parity a b) c.1 • M c (R a b f) := by
  have e : sign (parity a b) c.1 = sign b.1 c.1 * sign a.1 c.1 := by
    unfold parity
    cases a.1 <;> cases b.1 <;> cases c.1 <;> simp [sign]
  simp only [R, Module.End.mul_apply, PM, map_add, map_smul]
  rw [MM a c, smul_smul, e]

theorem bracket (a b c e : Letter n) :
    R a b * R c e - sign (parity a b) (parity c e) • (R c e * R a b) =
      delta b c • R a e - (sign (parity a b) (parity c e) * delta e a) • R c b := by
  have coeff : sign b.1 c.1 * sign b.1 e.1 * sign a.1 c.1 =
      sign (parity a b) (parity c e) * sign e.1 a.1 := by
    unfold parity
    cases a.1 <;> cases b.1 <;> cases c.1 <;> cases e.1 <;> simp [sign]
  apply LinearMap.ext
  intro f
  simp only [R, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    PM, map_add, map_smul]
  rw [PP b e, map_smul, map_smul, MM a c, smul_smul, smul_smul, coeff]
  module

abbrev B (n : ℕ) (p : Bool) := block (R (n := n)) p

theorem Bnil (p : Bool) : B n p (word []) = 0 := by
  simp [B, block, LinearMap.sum_apply, R, P_word, diff]

theorem BM (p q : Bool) (j : Fin n) (f : Forms n) :
    B n p (M (q,j) f) = (if (!p) = q then M (p,j) f else 0) +
      sign true q • M (q,j) (B n p f) := by
  have e : ∀ i : Fin n, parity (p,i) (!p,i) = true := by
    intro i
    cases p <;> rfl
  simp only [B, block, LinearMap.sum_apply, act, e, Finset.sum_add_distrib,
    map_sum, Finset.smul_sum]
  congr 1
  by_cases h : (!p) = q
  · simp [delta, h, ite_smul]
  · simp [delta, h]

theorem Mdeg (a : Letter n) (k : ℕ) (f : Forms n) (hf : f ∈ degree n k) :
    M a f ∈ degree n (k+1) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact Submodule.subset_span ⟨a :: w, by simp [hw], M_word _ _⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul z x _ hx => rw [map_smul]; exact Submodule.smul_mem _ z hx

theorem Bdeg (p : Bool) (w : List (Letter n)) :
    B n p (word w) ∈ degree n w.length := by
  induction w with
  | nil => rw [Bnil]; exact Submodule.zero_mem _
  | cons a w ih =>
    obtain ⟨q,j⟩ := a
    rw [← M_word, BM, List.length_cons]
    apply Submodule.add_mem
    · split
      · exact Mdeg _ _ _ (Submodule.subset_span ⟨w,rfl,rfl⟩)
      · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Mdeg _ _ _ ih)

theorem square (n : ℕ) : B n true * B n true = 0 := by
  apply onWords
  intro w
  simp only [Module.End.mul_apply, LinearMap.zero_apply]
  induction w with
  | nil => simp [Bnil]
  | cons a w ih =>
    obtain ⟨q,j⟩ := a
    rw [← M_word]
    cases q <;> simp [BM, sign, ih]

theorem cartan (w : List (Letter n)) :
    B n true (B n false (word w)) + B n false (B n true (word w)) =
      (w.length : ℂ) • word w := by
  induction w with
  | nil => simp [Bnil]
  | cons a w ih =>
    obtain ⟨q,j⟩ := a
    rw [← M_word, List.length_cons, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
      ← map_smul, ← ih, map_add]
    cases q <;> simp [BM, sign] <;> module

theorem homogeneous (k : ℕ) (f : Forms n) (hf : f ∈ degree n k) :
    B n true (B n false f) + B n false (B n true f) = (k : ℂ) • f ∧
    B n false f ∈ degree n k := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl,rfl⟩ := hx
    exact ⟨cartan w, Bdeg false w⟩
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add]
    refine ⟨?_, Submodule.add_mem _ hx.2 hy.2⟩
    rw [smul_add, ← hx.1, ← hy.1]
    abel
  | smul z x _ hx =>
    simp only [map_smul]
    refine ⟨?_, Submodule.smul_mem _ z hx.2⟩
    rw [← smul_add, hx.1, smul_comm]

end
end PolynomialAction

open PolynomialAction in
theorem OMA.solution : type_of% @OMA.S_mo_96765_c2.main := by
  intro n
  refine ⟨M, R, M_word, ?_, act, bracket, square n, ?_⟩
  · intro a b
    simp [R, P_word, diff]
  intro k f hf
  obtain ⟨eq, mem⟩ := homogeneous k f hf
  refine ⟨eq, ?_⟩
  intro hk closed
  change B n true f = 0 at closed
  rw [closed, map_zero, add_zero] at eq
  refine ⟨(k : ℂ)⁻¹ • B n false f, Submodule.smul_mem _ _ mem, ?_⟩
  change B n true _ = _
  rw [map_smul, eq, inv_smul_smul₀ (by exact_mod_cast hk.ne' : (k : ℂ) ≠ 0)]
