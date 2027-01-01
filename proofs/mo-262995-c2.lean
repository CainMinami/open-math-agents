import OMAStatements.S_mo_262995_c2
/-!
取 U₀ = 2e₀ + e₁，V₀ = e₁ - e₀，B 右移一格。A 的主对角线为 1，
第 n+1 条上对角线由 n 步有界模拟给出。首次检测到停机之前，
外力逐步把单位向量向右移动，保留 2e₀。首次检测到停机时，
新触及的上对角线贡献 -2e₀，恰好得到单位向量。否则范数恒为 3，
对 p = 2 同时排除两种目标。
-/


open Nat.Partrec Encodable OMA.S_mo_262995_c2

namespace Reduction

def diag (c : Code) (n : ℕ) : ℤ :=
  Option.casesOn (Code.evaln n c 0) 0 (fun _ => -2)

lemma compileDiag : ∃ f : Code → Code, Computable f ∧
    ∀ c n, (f c).eval n = Part.some (encode (diag c n)) := by
  have hc : Computable (fun x : Code × ℕ => encode (diag x.1 x.2)) := by
    have he : Computable (fun x : Code × ℕ => Code.evaln x.2 x.1 0) :=
      Code.primrec_evaln.to_comp.comp ((Computable.snd.pair Computable.fst).pair
        (Computable.const 0))
    refine (he.option_casesOn (Computable.const (encode (0 : ℤ)))
      (g := fun _ _ => encode (-2 : ℤ)) (Computable.const (encode (-2 : ℤ))).to₂).of_eq ?_
    intro x
    unfold diag
    cases Code.evaln x.2 x.1 0 <;> rfl
  obtain ⟨d, hd⟩ := Code.exists_code.mp hc
  refine ⟨fun c => Code.curry d (encode c),
    (Code.primrec₂_curry.comp (Primrec.const d) Primrec.encode).to_comp, ?_⟩
  intro c n
  simp [hd]

def L := [encode (1 : ℤ)]
def U := [encode (2 : ℤ), encode (1 : ℤ)]
def V := [encode (-1 : ℤ), encode (1 : ℤ)]

noncomputable def T (c : Code) := orbit (diag c) L 0 (unpack U) (unpack V)

def state (z : ℤ) (k : ℕ) : Vec :=
  fun i => if i = 0 then z else if i = k + 1 then 1 else 0

lemma lower (n : ℕ) : unpack L n = if n = 0 then 1 else 0 := by
  cases n <;> simp [unpack, L]; rfl

lemma init (c : Code) : T c 0 = state 2 0 := by
  funext i
  rw [T, orbit]
  match i with
  | 0 | 1 | _ + 2 => simp [state, unpack, U] <;> rfl

lemma force (k i : ℕ) : shift (k+1) (unpack V) i =
    if i = k+1 then -1 else if i = k+2 then 1 else 0 := by
  unfold shift
  split
  · generalize h : i - (k+1) = n
    match n with
    | 0 => simp [show i = k+1 by omega, unpack, V]; rfl
    | 1 => simp [show i = k+2 by omega, unpack, V]; rfl
    | n + 2 => simp [show i ≠ k+1 by omega, show i ≠ k+2 by omega, unpack, V]
  · simp [show i ≠ k+1 by omega, show i ≠ k+2 by omega]

lemma step (c : Code) (k : ℕ) (hk : T c k = state 2 k)
    (hz : ∀ n < k, diag c n = 0) :
    T c (k+1) = state (2 + diag c k) (k+1) := by
  funext i
  unfold T at hk ⊢
  simp only [orbit, hk, Nat.zero_add, Nat.mul_one]
  rw [force, tsum_eq_sum (s := {0,k+1})]
  · rw [Finset.sum_pair (by omega : 0 ≠ k+1)]
    by_cases hi : i = 0
    · subst i
      simp [entry, lower, state, add_comm]
    have ha : entry (diag c) L i (k+1) = if i = k+1 then 1 else 0 := by
      unfold entry
      split
      · rw [hz _ (by omega), if_neg (by omega)]
      · rw [lower]
        split_ifs <;> first | rfl | omega
    rw [ha]
    simp [state, hi, entry, lower]
    split_ifs <;> omega
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [state, hj.1, hj.2]

lemma normState (z : ℤ) (k : ℕ) : HasNorm (state z k) (z.natAbs + 1) := by
  refine ⟨k+2, fun n hn => ?_⟩
  have hsub : ({0,k+1} : Finset ℕ) ⊆ Finset.range n := by
    intro j hj
    simp at hj ⊢
    omega
  rw [← Finset.sum_subset hsub, Finset.sum_pair (by omega : 0 ≠ k+1)]
  · simp [state]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [state, hj.1, hj.2]

lemma before (c : Code) (k : ℕ) (hz : ∀ n < k, diag c n = 0) :
    T c k = state 2 k := by
  induction k with
  | zero => exact init c
  | succ k ih =>
    have h : ∀ n < k, diag c n = 0 := fun n hn => hz n (by omega)
    rw [step c k (ih h) h, hz k (by omega), add_zero]

lemma hits (c : Code) (h : (c.eval 0).Dom) : ∃ k, HasNorm (T c k) 1 := by
  classical
  have ex : ∃ k, diag c k ≠ 0 := by
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp (Part.get_mem h)
    rw [Option.mem_def] at hk
    exact ⟨k, by simp [diag, hk]⟩
  let k := Nat.find ex
  have hz : ∀ n < k, diag c n = 0 := fun n hn => not_not.mp (Nat.find_min ex hn)
  have hd : diag c k = -2 := by
    have hn : diag c k ≠ 0 := Nat.find_spec ex
    unfold diag at *
    cases e : Code.evaln k c 0 <;> simp [e] at hn ⊢
  refine ⟨k+1, ?_⟩
  rw [step c k (before c k hz) hz, hd]
  exact normState 0 (k+1)

lemma misses (c : Code) (h : ¬(c.eval 0).Dom) (k s : ℕ) (hs : HasNorm (T c k) s) :
    s = 3 := by
  have hz : ∀ n < k, diag c n = 0 := by
    intro n _
    unfold diag
    cases e : Code.evaln n c 0 with
    | none => rfl
    | some x => exact (h (Code.evaln_complete.mpr ⟨n, show x ∈ _ from e⟩).1).elim
  rw [before c k hz] at hs
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := normState 2 k
  exact (ha (max a b) (le_max_left ..)).symm.trans (hb _ (le_max_right ..))

end Reduction

open Reduction

private theorem impossible (test : ℕ → (ℕ → Vec) → Prop)
    (yes : ∀ c, (∃ k, HasNorm (T c k) 1) → test 2 (T c))
    (no : ∀ c, (∀ k s, HasNorm (T c k) s → s = 3) → ¬ test 2 (T c)) :
    ¬ Decides test := by
  rintro ⟨P,hP,h⟩
  obtain ⟨f,hf,he⟩ := compileDiag
  let g : Code → Input := fun c => (f c,L,0,U,V,2)
  have hg : Computable g := hf.pair (Computable.const (L,0,U,V,2))
  choose r hr hr' using fun c => h (f c) L 0 U V 2 (diag c) (he c) Nat.prime_two
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨r, (hP.comp hg).of_eq_tot hr, ?_⟩
  funext c
  apply propext
  rw [hr' c]
  exact ⟨fun hc => yes c (hits c hc), fun ht => by
    by_contra hc
    exact no c (misses c hc) ht⟩

theorem OMA.solution : type_of% @OMA.S_mo_262995_c2.main := by
  constructor
  · apply impossible
    · rintro c ⟨k,hk⟩
      exact ⟨k,0,by simpa using hk⟩
    · rintro c h ⟨k,t,ht⟩
      have e := h k _ ht
      cases t with
      | zero => simp at e
      | succ t => rw [pow_succ] at e; omega
  · apply impossible
    · exact fun _ h => h
    · rintro c h ⟨k,hk⟩
      have := h k _ hk
      omega
