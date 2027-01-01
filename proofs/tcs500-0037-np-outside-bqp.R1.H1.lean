import OMAReductions.R_tcs500_0037_np_outside_bqp_R1
import Mathlib

open OMA.S_tcs500_0037_np_outside_bqp

private theorem poly_le_add_two_pow (B k : ℕ) :
    ∃ m : ℕ, ∀ n : ℕ, polyBound B k n ≤ (n + 2) ^ m := by
  refine ⟨B + k, fun n => ?_⟩
  unfold polyBound
  rw [pow_add]
  have hB : B ≤ (n + 2) ^ B :=
    (Nat.lt_two_pow_self (n := B)).le.trans (Nat.pow_le_pow_left (by omega) B)
  have hk : (n + 1) ^ k ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  exact Nat.mul_le_mul hB hk

private theorem atBit_setBit_same {n : ℕ} (x : Cube n) {i : ℕ} (hi : i < n) (b : Bool) :
    atBit (setBit x i b) i = b := by
  simp [atBit, setBit, hi]

private theorem atBit_setBit_ne {n : ℕ} (x : Cube n) {i j : ℕ} (hne : i ≠ j) (b : Bool) :
    atBit (setBit x i b) j = atBit x j := by
  by_cases hj : j < n
  · simp [atBit, setBit, hj, hne.symm]
  · simp [atBit, hj]

private theorem setBit_setBit {n : ℕ} (x : Cube n) (i : ℕ) (b₁ b₂ : Bool) :
    setBit (setBit x i b₁) i b₂ = setBit x i b₂ := by
  funext j
  by_cases hj : j.val = i <;> simp [setBit, hj]

private theorem setBit_self {n : ℕ} (x : Cube n) {i : ℕ} (hi : i < n) :
    setBit x i (atBit x i) = x := by
  funext j
  by_cases hj : j.val = i
  · subst hj
    simp [setBit, atBit, hi]
  · simp [setBit, hj]

private theorem hadamard_normSq_pair (a b : ℂ) :
    Complex.normSq ((a + b) / (Real.sqrt 2 : ℝ)) +
      Complex.normSq ((a - b) / (Real.sqrt 2 : ℝ)) =
    Complex.normSq a + Complex.normSq b := by
  have hs : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : Complex.normSq ((a + b) / (Real.sqrt 2 : ℝ)) = Complex.normSq (a + b) / 2 := by
    rw [Complex.normSq_div, Complex.normSq_ofReal, hs]
  have h2 : Complex.normSq ((a - b) / (Real.sqrt 2 : ℝ)) = Complex.normSq (a - b) / 2 := by
    rw [Complex.normSq_div, Complex.normSq_ofReal, hs]
  rw [h1, h2]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

private theorem qgate_normSq_sum {n : ℕ} (v : QState n) (g : QGate) (hg : g.valid n) :
    ∑ x : Cube n, Complex.normSq (qgate v g x) = ∑ x : Cube n, Complex.normSq (v x) := by
  cases g with
  | t i =>
    apply Finset.sum_congr rfl
    intro x _
    simp only [qgate]
    by_cases hb : atBit x i
    · simp only [hb, ↓reduceIte, Complex.normSq_mul]
      have hphase : Complex.normSq (Complex.exp ((Real.pi : ℂ) * Complex.I / 4)) = 1 := by
        have : (Real.pi : ℂ) * Complex.I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
        norm_num
      rw [hphase, one_mul]
    · simp [hb]
  | cx i j =>
    obtain ⟨_, hj, hne⟩ := hg
    let f : Cube n → Cube n := fun x =>
      if atBit x i then setBit x j (!(atBit x j)) else x
    have hinv : Function.Involutive f := by
      intro x
      simp only [f]
      by_cases hbi : atBit x i
      · have hbi' : atBit (setBit x j (!(atBit x j))) i = true := by
          rw [atBit_setBit_ne x hne.symm, hbi]
        simp only [hbi, ↓reduceIte, hbi', atBit_setBit_same x hj, Bool.not_not, setBit_setBit,
          setBit_self x hj]
      · simp [hbi]
    let e : Equiv.Perm (Cube n) := hinv.toPerm f
    have heq : ∀ x : Cube n, qgate v (.cx i j) x = v (e x) := fun x => by
      by_cases h : atBit x i <;> simp [qgate, e, f, Function.Involutive.toPerm, h]
    calc
      ∑ x : Cube n, Complex.normSq (qgate v (.cx i j) x)
        = ∑ x : Cube n, Complex.normSq (v (e x)) := by
          apply Finset.sum_congr rfl; intro x _; rw [heq]
      _ = ∑ x : Cube n, Complex.normSq (v x) :=
          Equiv.sum_comp e (fun x => Complex.normSq (v x))
  | h i =>
    have hi : i < n := hg
    let S0 := Finset.univ.filter fun x : Cube n => atBit x i = false
    let S1 := Finset.univ.filter fun x : Cube n => atBit x i = true
    have hpart : ∀ F : Cube n → ℝ,
        ∑ x : Cube n, F x = ∑ x ∈ S0, F x + ∑ x ∈ S1, F x := by
      intro F
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Cube n => atBit x i = false)]
      congr 1
      apply Finset.sum_congr
      · ext x; simp [S1]
      · intros; rfl
    have hbij : ∀ F : Cube n → ℝ,
        ∑ x ∈ S1, F x = ∑ x ∈ S0, F (setBit x i true) := by
      intro F
      refine (Finset.sum_nbij (fun x => setBit x i true) ?_ ?_ ?_ ?_).symm
      · intro x hx
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact atBit_setBit_same x hi true
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : atBit x₁ i = false := (Finset.mem_filter.mp hx₁).2
        have h2 : atBit x₂ i = false := (Finset.mem_filter.mp hx₂).2
        have h1eq : setBit x₁ i false = x₁ := by rw [← h1, setBit_self x₁ hi]
        have h2eq : setBit x₂ i false = x₂ := by rw [← h2, setBit_self x₂ hi]
        have hstep := congrArg (fun z => setBit z i false) heq
        dsimp only at hstep
        rw [setBit_setBit, setBit_setBit, h1eq, h2eq] at hstep
        exact hstep
      · intro y hy
        have hyt : atBit y i = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        refine ⟨setBit y i false, ?_, ?_⟩
        · simp only [S0, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact atBit_setBit_same y hi false
        · dsimp only
          rw [setBit_setBit, ← hyt, setBit_self y hi]
      · intros; rfl
    rw [hpart (fun x => Complex.normSq (qgate v (.h i) x)),
        hpart (fun x => Complex.normSq (v x)),
        hbij (fun x => Complex.normSq (qgate v (.h i) x)),
        hbij (fun x => Complex.normSq (v x)),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have hxf : atBit x i = false := (Finset.mem_filter.mp hx).2
    let x' := setBit x i true
    have hx't : atBit x' i = true := atBit_setBit_same x hi true
    have h0_eq : setBit x i false = x := by rw [← hxf, setBit_self x hi]
    have h1_eq : setBit x' i false = x := by simp [x', setBit_setBit, ← hxf, setBit_self x hi]
    have h1_eq' : setBit x' i true = x' := by simp [x', setBit_setBit]
    have hq0 : qgate v (.h i) x = (v x + v x') / (Real.sqrt 2 : ℝ) := by
      simp [qgate, hxf, h0_eq, x']
    have hq1 : qgate v (.h i) x' = (v x - v x') / (Real.sqrt 2 : ℝ) := by
      simp [qgate, hx't, h1_eq, h1_eq']
      ring
    rw [hq0, hq1]
    exact hadamard_normSq_pair (v x) (v x')

private theorem foldl_qgate_normSq_sum {n : ℕ} (gs : List QGate) (start : QState n)
    (hvalid : ∀ g ∈ gs, g.valid n) :
    ∑ x : Cube n, Complex.normSq ((gs.foldl qgate start) x) =
    ∑ x : Cube n, Complex.normSq (start x) := by
  induction gs generalizing start with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have hg : g.valid n := hvalid g (by simp)
    have hrest : ∀ g' ∈ rest, g'.valid n := fun g' hg' => hvalid g' (by simp [hg'])
    rw [ih (qgate start g) hrest, qgate_normSq_sum start g hg]

private theorem qcAccept_bounds (c : QC) (hv : c.valid) (n : ℕ) (hn : n ≤ c.wires) (x : Cube n) :
    0 ≤ qcAccept c (basis x) vzero ∧ qcAccept c (basis x) vzero ≤ 1 := by
  unfold qcAccept
  let start : QState c.wires := fun y =>
    if ∀ j : Fin c.wires, n + 0 ≤ j.val → y j = false then
      basis x (fun i => atBit y i.val) * vzero (fun i => atBit y (n + i.val)) else 0
  let v := c.gates.foldl qgate start
  change 0 ≤ ∑ y, (if atBit y c.out then Complex.normSq (v y) else 0) ∧
         ∑ y, (if atBit y c.out then Complex.normSq (v y) else 0) ≤ 1
  constructor
  · apply Finset.sum_nonneg
    intro y _
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  · let x0 : Cube c.wires := fun j => if h : j.val < n then x ⟨j.val, h⟩ else false
    have hstart : ∀ y : Cube c.wires, start y = if y = x0 then 1 else 0 := by
      intro y
      by_cases hy : y = x0
      · subst hy
        have hzero : ∀ j : Fin c.wires, n + 0 ≤ j.val → x0 j = false := by
          intro j hj
          simp [x0, show ¬ j.val < n by omega]
        have heq : (fun i : Fin n => atBit x0 i.val) = x := by
          funext i
          simp [atBit, x0, i.isLt, show i.val < c.wires by omega]
        simp only [start, ↓reduceIte]
        rw [if_pos hzero, heq]
        simp [basis, vzero]
      · simp only [start, hy, ↓reduceIte]
        by_cases hzero : ∀ j : Fin c.wires, n + 0 ≤ j.val → y j = false
        · rw [if_pos hzero]
          have hne : (fun i : Fin n => atBit y i.val) ≠ x := by
            intro h
            apply hy
            funext j
            by_cases hj : j.val < n
            · have := congrFun h ⟨j.val, hj⟩
              simp only [atBit, show j.val < c.wires from j.isLt, ↓reduceDIte] at this
              simpa [x0, hj] using this
            · simp only [x0, hj, ↓reduceDIte]
              exact hzero j (by omega)
          simp [basis, hne, vzero]
        · rw [if_neg hzero]
    have hsum_start : ∑ y : Cube c.wires, Complex.normSq (start y) = 1 := by
      have : ∀ y : Cube c.wires, Complex.normSq (start y) = if y = x0 then 1 else 0 := by
        intro y; rw [hstart y]; split_ifs <;> simp
      simp [this]
    calc
      ∑ y : Cube c.wires, (if atBit y c.out then Complex.normSq (v y) else 0)
        ≤ ∑ y : Cube c.wires, Complex.normSq (v y) := by
          apply Finset.sum_le_sum; intro y _; split_ifs <;> simp [Complex.normSq_nonneg]
      _ = ∑ y : Cube c.wires, Complex.normSq (start y) :=
          foldl_qgate_normSq_sum c.gates start hv.2
      _ = 1 := hsum_start

/-! ### Encoding injectivity for `QC.code` -/

private theorem frame_append_inj :
    ∀ (x y r₁ r₂ : Word), frame x ++ r₁ = frame y ++ r₂ → x = y ∧ r₁ = r₂ := by
  have hrep : ∀ (a b : ℕ) (t₁ t₂ : Word),
      List.replicate a true ++ false :: t₁ = List.replicate b true ++ false :: t₂ →
      a = b ∧ t₁ = t₂ := by
    intro a
    induction a with
    | zero =>
      intro b t₁ t₂ h
      cases b with
      | zero => simpa using h
      | succ b => simp [List.replicate_succ] at h
    | succ a ih =>
      intro b t₁ t₂ h
      cases b with
      | zero => simp [List.replicate_succ] at h
      | succ b =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
        obtain ⟨hab, ht⟩ := ih b t₁ t₂ h
        exact ⟨congrArg Nat.succ hab, ht⟩
  intro x y r₁ r₂ h
  simp only [frame, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hlen, htail⟩ := hrep x.length y.length (x ++ r₁) (y ++ r₂) h
  exact List.append_inj htail hlen

private theorem natBits_inj {m n : ℕ} (h : natBits m = natBits n) : m = n := by
  have hlen : (m + 1).log2 = (n + 1).log2 := by
    have := congrArg List.length h
    simp only [natBits, List.length_map, List.length_reverse, List.length_range] at this
    omega
  have hsucc : m + 1 = n + 1 := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k ≤ (m + 1).log2
    · let idx := (m + 1).log2 - k
      have hidx : idx < (natBits m).length := by
        simp [natBits, idx]
      have hidx2 : idx < (natBits n).length := by
        simp [natBits, hlen, idx]
      have heq : (natBits m)[idx]'hidx = (natBits n)[idx]'hidx2 := by
        simp [h]
      simp only [natBits, List.getElem_map, List.getElem_reverse, List.getElem_range,
        List.length_range, hlen] at heq
      have hsub : (n + 1).log2 + 1 - 1 - idx = k := by omega
      rw [hsub] at heq
      exact heq
    · have hm_lt : m + 1 < 2 ^ k := (Nat.log2_lt (by omega)).mp (by omega)
      have hn_lt : n + 1 < 2 ^ k := (Nat.log2_lt (by omega)).mp (by omega)
      rw [Nat.testBit_eq_false_of_lt hm_lt, Nat.testBit_eq_false_of_lt hn_lt]
  omega

private theorem encNat_append_inj {m n : ℕ} {r₁ r₂ : Word}
    (h : encNat m ++ r₁ = encNat n ++ r₂) : m = n ∧ r₁ = r₂ := by
  obtain ⟨hb, hr⟩ := frame_append_inj (natBits m) (natBits n) r₁ r₂ h
  exact ⟨natBits_inj hb, hr⟩

private theorem qgate_code_append_inj {g₁ g₂ : QGate} {r₁ r₂ : Word}
    (h : g₁.code ++ r₁ = g₂.code ++ r₂) : g₁ = g₂ ∧ r₁ = r₂ := by
  cases g₁ <;> cases g₂ <;> simp only [QGate.code, List.append_assoc, List.cons_append,
    List.nil_append, List.cons.injEq] at h
  · obtain ⟨_, _, h'⟩ := h
    obtain ⟨hi, hr⟩ := encNat_append_inj h'
    exact ⟨congrArg QGate.h hi, hr⟩
  · simp at h
  · simp at h
  · simp at h
  · obtain ⟨_, _, h'⟩ := h
    obtain ⟨hi, hr⟩ := encNat_append_inj h'
    exact ⟨congrArg QGate.t hi, hr⟩
  · simp at h
  · simp at h
  · simp at h
  · obtain ⟨_, h'⟩ := h
    obtain ⟨hi, h''⟩ := encNat_append_inj h'
    obtain ⟨hj, hr⟩ := encNat_append_inj h''
    exact ⟨by rw [hi, hj], hr⟩

private theorem flatMap_qgate_code_inj :
    ∀ (l₁ l₂ : List QGate), l₁.length = l₂.length →
      l₁.flatMap QGate.code = l₂.flatMap QGate.code → l₁ = l₂
  | [], [], _, _ => rfl
  | g₁ :: l₁, g₂ :: l₂, hlen, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨hg, hr⟩ := qgate_code_append_inj h
    have hl := flatMap_qgate_code_inj l₁ l₂ (by simpa using hlen) hr
    rw [hg, hl]

private theorem qc_code_inj {c₁ c₂ : QC} (h : c₁.code = c₂.code) : c₁ = c₂ := by
  cases c₁ with | mk w₁ g₁ o₁ =>
  cases c₂ with | mk w₂ g₂ o₂ =>
  simp only [QC.code, List.append_assoc] at h
  obtain ⟨hw, h1⟩ := encNat_append_inj h
  obtain ⟨ho, h2⟩ := encNat_append_inj h1
  obtain ⟨hl, h3⟩ := encNat_append_inj h2
  have hg := flatMap_qgate_code_inj g₁ g₂ hl h3
  rw [hw, ho, hg]

/-! ### Countability of `TM` and Cantor diagonalization against `lengthBQP` -/

private theorem countable_move : Countable Move := by
  let f : Move → Fin 3
    | .left => 0
    | .stay => 1
    | .right => 2
  have hf : Function.Injective f := by
    intro a b h; cases a <;> cases b <;> simp [f] at h ⊢
  exact hf.countable

private theorem countable_action (s c t : ℕ) :
    Countable (Action (Fin (s + 1)) (Fin (c + 3)) (Fin (t + 1))) := by
  letI : Countable Move := countable_move
  let f : Action (Fin (s + 1)) (Fin (c + 3)) (Fin (t + 1)) →
      Option (Fin (s + 1) × (Fin (t + 1) → Fin (c + 3)) × (Fin (t + 1) → Move) × Option Bool)
    | .halt => none
    | .step q w m o => some (q, w, m, o)
  have hf : Function.Injective f := by
    intro a b h; cases a <;> cases b <;> simp [f] at h ⊢; exact h
  exact hf.countable

private theorem countable_tm : Countable TM := by
  let f : TM → Σ p : ℕ × ℕ × ℕ,
      (Fin (p.1 + 1) → (Fin (p.2.2 + 1) → Fin (p.2.1 + 3)) → Bool →
        Action (Fin (p.1 + 1)) (Fin (p.2.1 + 3)) (Fin (p.2.2 + 1))) :=
    fun M => ⟨(M.states, M.symbols, M.tapes), M.table⟩
  have hf : Function.Injective f := by
    intro M₁ M₂ h
    cases M₁; cases M₂
    simp only [f, Sigma.mk.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl, rfl⟩, ht⟩
    simp only [heq_eq_eq] at ht
    rw [ht]
  haveI : ∀ p : ℕ × ℕ × ℕ, Countable
      (Fin (p.1 + 1) → (Fin (p.2.2 + 1) → Fin (p.2.1 + 3)) → Bool →
        Action (Fin (p.1 + 1)) (Fin (p.2.1 + 3)) (Fin (p.2.2 + 1))) := fun p => by
    haveI := countable_action p.1 p.2.1 p.2.2
    infer_instance
  exact hf.countable

private theorem exists_not_lengthBQP : ∃ L : Language, ¬ lengthBQP L := by
  letI : Countable TM := countable_tm
  letI : Nonempty (TM × ℕ × ℕ) :=
    ⟨(⟨0, 0, 0, fun _ _ _ => .halt⟩, 0, 0)⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (TM × ℕ × ℕ)
  let canAccept : TM × ℕ × ℕ → Word → Prop := fun p w =>
    ∃ c : QC,
      det p.1 (unary w.length) (polyBound p.2.1 p.2.2 w.length) = some c.code ∧
      2 / 3 ≤ qcAccept c (basis (fun i : Fin w.length => w[i.val])) vzero
  let diag : Language := fun w => ¬ canAccept (e w.length) w
  refine ⟨diag, ?_⟩
  rintro ⟨F, B₁, k₁, ⟨G, ⟨M, B₂, k₂, hdet⟩, hG⟩, hF⟩
  obtain ⟨n, hn⟩ := he (M, B₂, k₂)
  let w : Word := List.replicate n false
  have hlen : w.length = n := by simp [w]
  have hspec := (hF n).2.2.2.2 (fun i : Fin n => w[i.val]'(by omega))
  have hofFn : List.ofFn (fun i : Fin n => w[i.val]'(by omega)) = w := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2; simp
  rw [hofFn] at hspec
  have hrun : det M (unary n) (polyBound B₂ k₂ n) = some (F n).code := by
    have := hdet (unary n)
    rw [show (unary n).length = n by simp [unary], hG n] at this
    exact this
  have hcan : canAccept (M, B₂, k₂) w ↔
      2 / 3 ≤ qcAccept (F n) (basis (fun i : Fin n => w[i.val]'(by omega))) vzero := by
    have hacc_eq : ∀ (ys : Word) (hL : ys.length = n),
        qcAccept (F n) (basis (fun i : Fin ys.length => ys[i.val])) vzero =
        qcAccept (F n) (basis (fun i : Fin n => ys[i.val]'(by omega))) vzero := by
      intro ys hL
      subst hL
      rfl
    constructor
    · rintro ⟨c, hc, hp⟩
      rw [hlen] at hc
      rw [hrun] at hc
      have hce : c = F n := qc_code_inj (Option.some.inj hc.symm)
      subst hce
      rwa [hacc_eq w hlen] at hp
    · intro hp
      refine ⟨F n, ?_, ?_⟩
      · rw [hlen]; exact hrun
      · rwa [hacc_eq w hlen]
  have hdiag_iff : diag w ↔ ¬ canAccept (M, B₂, k₂) w := by
    simp [diag, hlen, hn]
  by_cases hd : diag w
  · have hge := hspec.1 hd
    have hnot := hdiag_iff.mp hd
    exact hnot (hcan.mpr hge)
  · have hle := hspec.2 hd
    have hacc : canAccept (M, B₂, k₂) w := not_not.mp (mt hdiag_iff.mpr hd)
    have hge := hcan.mp hacc
    linarith

theorem OMA.solution : OMA.R_tcs500_0037_np_outside_bqp_R1.H1 :=
  ⟨qcAccept_bounds, exists_not_lengthBQP, poly_le_add_two_pow⟩
