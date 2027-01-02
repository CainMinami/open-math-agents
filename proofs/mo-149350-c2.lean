import OMAStatements.S_mo_149350_c2

namespace Reduction
open OMA.S_mo_149350_c2

variable {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]

lemma col {M : Matrix I I ℝ} (h : orth M) (j : I) :
    ∑ i, (M i j)^2 = 1 := by
  simpa [Matrix.mul_apply, sq] using congrArg (fun N : Matrix I I ℝ => N j j) h

lemma bound {M : Matrix I I ℝ} (h : orth M) (i j : I) : |M i j| ≤ 1 := by
  have h1 : (M i j)^2 ≤ 1 := by
    rw [← col h j]
    exact Finset.single_le_sum (f := fun k => (M k j)^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma exists_opt (A B : R → I → ℝ) : ∃ M, Minimizes A B M := by
  have hc : IsCompact {M : Matrix I I ℝ | orth M} := by
    have hcl : IsClosed {M : Matrix I I ℝ | orth M} := by
      unfold orth
      exact isClosed_eq (by fun_prop) continuous_const
    apply IsCompact.of_isClosed_subset
      (isCompact_Icc (a := fun _ : I => fun _ : I => (-1 : ℝ))
        (b := fun _ : I => fun _ : I => (1 : ℝ))) hcl
    intro M h
    exact ⟨fun i j => (abs_le.mp (bound h i j)).1, fun i j => (abs_le.mp (bound h i j)).2⟩
  obtain ⟨M,hM,hm⟩ := hc.exists_isMinOn ⟨1, by simp [orth]⟩
    (show Continuous (cost A B) by unfold cost; fun_prop).continuousOn
  exact ⟨M,hM,fun N hN => hm hN⟩

/- A linear equation on signs has five positive slots and one negative slot.
   The empty slot contributes zero. -/
abbrev Eqn (I : Type) := Fin 6 → Option I
abbrev Rows (I R : Type) := (I × I) ⊕ R

def hit (a : Option I) (i : I) : Bool := decide (a = some i)

def entry {T : Type} [Zero T] (s : I → T) : Option I → T
  | none => 0
  | some i => s i

def lin {T : Type} [AddCommGroup T] (e : Eqn I) (s : I → T) : T :=
  entry s (e 0) + entry s (e 1) + entry s (e 2) + entry s (e 3) +
    entry s (e 4) - entry s (e 5)

def sign (a : Bool) : ℤ := if a then 1 else -1

def data (E : R → Eqn I) : Port (Rows I R) I → Bool
  | (false, .inl (i,_), k, l) => decide (l = 0 ∧ i = k)
  | (true, .inl (i,j), k, l) => decide (l = 0 ∧ i ≠ j ∧ j = k)
  | (false, .inr _, _, l) => decide (l = 0)
  | (true, .inr r, k, l) => hit (E r l) k

def measure (u : Port (Rows I R) I → Bool) (M : Matrix I I ℝ) (r : Rows I R) : ℝ :=
  ∑ j, (∑ i, decode u false r i * M i j) * decode u true r j

omit [Fintype R] in
lemma off (E : R → Eqn I) (M : Matrix I I ℝ) (i j : I) :
    measure (data E) M (.inl (i,j)) = if i = j then 0 else M i j := by
  by_cases h : i = j <;>
    simp [measure, decode, data, bit, h, ite_mul, mul_ite]

lemma sel (v : I → ℝ) (a : Option I) :
    ∑ j, v j * bit (hit a j) = entry v a := by
  cases a <;> simp [hit, bit, entry, mul_ite]

omit [Fintype R] in
lemma reading (E : R → Eqn I) (M : Matrix I I ℝ) (r : R) :
    measure (data E) M (.inr r) = lin (E r) (fun j => ∑ i, M i j) := by
  have ha (i : I) : decode (data E) false (.inr r) i = 1 := by
    simp [decode, data, bit]
  simp only [measure, ha, one_mul]
  simp only [decode, data, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sel, lin]

lemma realize (E : R → Eqn I) (s : I → Bool)
    (hs : ∀ r, lin (E r) (sign ∘ s) = 0) :
    ∃ M, orth M ∧ cost (decode (data E) false) (decode (data E) true) M = 0 := by
  let v : I → ℝ := fun i => (sign (s i) : ℝ)
  refine ⟨Matrix.diagonal v, ?_, ?_⟩
  · unfold orth
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    have hv : (fun i => v i * v i) = (fun _ => (1 : ℝ)) := by
      funext i
      simp [v, sign]; split <;> norm_num
    rw [hv, Matrix.diagonal_one]
  · apply Finset.sum_eq_zero
    intro r _
    change (measure (data E) (Matrix.diagonal v) r)^2 = 0
    rcases r with ⟨i,j⟩ | r
    · rw [off]
      split
      · norm_num
      · rename_i h
        simp [Matrix.diagonal_apply_ne _ h]
    · have hsum : (fun j => ∑ i, Matrix.diagonal v i j) = v := by
        funext j
        simp [Matrix.diagonal_apply]
      have he (a : Option I) : entry v a = (entry (sign ∘ s) a : ℤ) := by
        cases a <;> simp [entry, v]
      rw [reading, hsum]
      have hz := congrArg (Int.cast : ℤ → ℝ) (hs r)
      simp only [lin, Int.cast_add, Int.cast_sub, Int.cast_zero] at hz
      simp only [lin, he, hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

lemma small {E : R → Eqn I} {M : Matrix I I ℝ} {δ : ℝ}
    (h : cost (decode (data E) false) (decode (data E) true) M < δ^2)
    (r : Rows I R) : |measure (data E) M r| < |δ| := by
  have h' : (measure (data E) M r)^2 < δ^2 :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun t => (measure (data E) M t)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ r)) h
  exact sq_lt_sq.mp h'

lemma rounding {M : Matrix I I ℝ} (ho : orth M) {δ : ℝ}
    (hd : 0 < δ) (hδ : (Fintype.card I : ℝ) * δ < 1 / 100)
    (hh : ∀ i j, i ≠ j → |M i j| < δ) :
    ∃ s : I → Bool, ∀ j, |(∑ i, M i j) - (sign (s j) : ℝ)| < 1 / 10 := by
  classical
  refine ⟨fun j => decide (0 ≤ M j j), fun j => ?_⟩
  let S := Finset.univ.erase j
  have he : (S.card : ℝ) * δ < 1 / 100 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hd.le) hδ
    exact_mod_cast Finset.card_le_univ S
  have hs : ∑ i ∈ S, |M i j| < 1 / 100 := by
    refine lt_of_le_of_lt (Finset.sum_le_card_nsmul S (fun i => |M i j|) δ ?_) ?_
    · intro i hi
      exact (hh i j (Finset.mem_erase.mp hi).1).le
    · simpa using he
  have hs' := lt_of_le_of_lt (Finset.abs_sum_le_sum_abs (fun i => M i j) S) hs
  have hsq : ∑ i ∈ S, (M i j)^2 < 1 / 100 := by
    refine lt_of_le_of_lt (Finset.sum_le_sum ?_) hs
    intro i _
    nlinarith [bound ho i j, sq_abs (M i j), abs_nonneg (M i j)]
  have hc := col ho j
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at hc ⊢
  change (∑ i ∈ S, (M i j)^2) + (M j j)^2 = 1 at hc
  have hb := abs_le.mp (bound ho j j)
  have ht := abs_lt.mp hs'
  change |(∑ i ∈ S, M i j) + M j j - (sign (decide (0 ≤ M j j)) : ℝ)| < _
  by_cases h : 0 ≤ M j j <;> simp [h, sign, abs_lt] <;> constructor <;> nlinarith

omit [Fintype I] [DecidableEq I] in
lemma exact_eqn (e : Eqn I) (v : I → ℝ) (s : I → Bool)
    (h : ∀ j, |v j - (sign (s j) : ℝ)| < 1 / 10)
    (hm : |lin e v| < 1 / 10) : lin e (sign ∘ s) = 0 := by
  have he (a : Option I) :
      |entry v a - (entry (sign ∘ s) a : ℤ)| < (1 : ℝ) / 10 := by
    cases a with
    | none => norm_num [entry]
    | some j => exact h j
  have hk : |((lin e (sign ∘ s) : ℤ) : ℝ)| < 1 := by
    have ha := abs_lt.mp (he (e 0))
    have hb := abs_lt.mp (he (e 1))
    have hc := abs_lt.mp (he (e 2))
    have hd := abs_lt.mp (he (e 3))
    have hf := abs_lt.mp (he (e 4))
    have hg := abs_lt.mp (he (e 5))
    simp only [lin, Int.cast_add, Int.cast_sub, abs_lt] at hm ⊢
    constructor <;> linarith
  have hk' : |lin e (sign ∘ s)| < 1 := by exact_mod_cast hk
  rw [abs_lt] at hk'
  omega

lemma extract (E : R → Eqn I) (M : Matrix I I ℝ) (ho : orth M)
    (h : cost (decode (data E) false) (decode (data E) true) M < gap (Fintype.card I)) :
    ∃ s : I → Bool, ∀ r, lin (E r) (sign ∘ s) = 0 := by
  let δ : ℝ := 1 / (100 * ((Fintype.card I : ℝ) + 1))
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : (Fintype.card I : ℝ) * δ < 1 / 100 := by
    unfold δ
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  have hδ' : δ < 1 / 10 := by
    unfold δ
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  have hr (r : Rows I R) : |measure (data E) M r| < δ := by
    simpa only [abs_of_pos hd] using (small (δ := δ) h r)
  obtain ⟨s,hs⟩ := rounding ho hd hδ (fun i j hij => by
    simpa only [off, if_neg hij] using hr (.inl (i,j)))
  refine ⟨s, fun r => exact_eqn (E r) _ s hs ?_⟩
  rw [← reading]
  exact lt_trans (hr _) hδ'

/- The sign of the true constant fixes the otherwise free global orientation.
   A NAND with inputs a,b and output c needs one slack bit d.
   In 0/1 coordinates the equation reads a+b+2c+d=3. -/

variable {n w g : ℕ}

abbrev V (n w g : ℕ) := Wire (Fin n ⊕ Fin w) g
abbrev Dim (n w g : ℕ) := V n w g ⊕ Fin g
abbrev Tests (n g : ℕ) := Bool ⊕ Fin n ⊕ Fin g

def gate (j : Fin g) : V n w g := .inr (.inr j)
def inp (j : Fin n) : V n w g := .inr (.inl (.inl j))
def cert (j : Fin w) : V n w g := .inr (.inl (.inr j))

def equations (C : Circuit (Fin n ⊕ Fin w) g) (x : Fin n → Bool) :
    Tests n g → Eqn (Dim n w g)
  | .inl false =>
    ![some (.inl (.inl false)), some (.inl (.inl true)), none, none, none, none]
  | .inl true =>
    ![some (.inl C.out), none, none, none, none, some (.inl (.inl true))]
  | .inr (.inl i) =>
    let a := some (Sum.inl (Sum.inl false) : Dim n w g)
    let b := if x i then a else none
    ![some (.inl (inp i)), b, b, none, none, a]
  | .inr (.inr i) =>
    ![some (.inl (C.src i false)), some (.inl (C.src i true)),
      some (.inl (gate i)), some (.inl (gate i)), some (.inr i), some (.inl (.inl true))]

def readBit (t a : Bool) : Bool := decide (a = t)

lemma nandRule : ∀ a b c d t : Bool,
    sign a + sign b + sign c + sign c + sign d - sign t = 0 →
      readBit t c = !(readBit t a && readBit t b) := by decide

lemma slackRule : ∀ a b : Bool,
    sign a + sign b + sign (!(a && b)) + sign (!(a && b)) +
      sign (decide (a = b)) - sign true = 0 := by decide

lemma inputRule : ∀ a f t x : Bool, sign f + sign t = 0 →
    sign a + (if x then sign f else 0) + (if x then sign f else 0) - sign f = 0 →
    readBit t a = x := by decide

lemma encode (C : Circuit (Fin n ⊕ Fin w) g) (x : Fin n → Bool)
    (hy : ∃ y : Fin w → Bool, accepts C (Sum.elim x y)) :
    ∃ s : Dim n w g → Bool, ∀ r, lin (equations C x r) (sign ∘ s) = 0 := by
  obtain ⟨y,z,hout,hz⟩ := hy
  let v := value (Sum.elim x y) z
  let d := fun i => decide (v (C.src i false) = v (C.src i true))
  refine ⟨Sum.elim v d, ?_⟩
  rintro (b | i | i)
  · cases b
    · simp [lin, equations, entry, v, value, sign]
    · change v C.out = true at hout
      simp [lin, equations, entry, hout, show v (.inl true) = true from rfl]
  · have hv : v (inp i) = x i := rfl
    cases h : x i <;>
      simp [lin, equations, entry, hv, h, show v (.inl false) = false from rfl, sign]
  · have hg : v (gate i) = !(v (C.src i false) && v (C.src i true)) := hz i
    simpa [lin, equations, entry, hg, d, show v (.inl true) = true from rfl]
      using slackRule (v (C.src i false)) (v (C.src i true))

lemma recover (C : Circuit (Fin n ⊕ Fin w) g) (x : Fin n → Bool)
    (s : Dim n w g → Bool) (hs : ∀ r, lin (equations C x r) (sign ∘ s) = 0) :
    ∃ y : Fin w → Bool, accepts C (Sum.elim x y) := by
  let t := s (.inl (.inl true))
  let f := s (.inl (.inl false))
  let a := fun j : V n w g => s (.inl j)
  let y := fun i : Fin w => readBit t (a (cert i))
  let z := fun i : Fin g => readBit t (a (gate i))
  have hf : sign f + sign t = 0 := by
    simpa [lin, equations, entry, f, t] using hs (.inl false)
  have hv (j : V n w g) : value (Sum.elim x y) z j = readBit t (a j) := by
    rcases j with b | ((i | i) | i)
    · cases b
      · exact (show ∀ f t : Bool, sign f + sign t = 0 → false = readBit t f
          from by decide) f t hf
      · exact (show ∀ t : Bool, true = readBit t t from by decide) t
    · change x i = readBit t (a (inp i))
      symm
      apply inputRule _ f _ _ hf
      have hi := hs (.inr (.inl i))
      cases h : x i <;> simpa [lin, equations, entry, h, f, a] using hi
    · rfl
    · rfl
  refine ⟨y,z,?_,fun i => ?_⟩
  · rw [hv]
    apply (show ∀ a t : Bool, sign a - sign t = 0 → readBit t a = true from by decide)
    simpa [lin, equations, entry, a, t] using hs (.inl true)
  · rw [hv, hv]
    change readBit t (a (gate i)) = _
    apply nandRule _ _ _ (s (.inr i))
    simpa [lin, equations, entry, a, t] using hs (.inr (.inr i))

/- Project input wires to constants or input wires, preserving the gate order. -/
variable {X Y : Type}

def plug (p : Y → Bool ⊕ X) : Wire Y g → Wire X g
  | .inl b => .inl b
  | .inr (.inl i) => Sum.elim Sum.inl (fun j => .inr (.inl j)) (p i)
  | .inr (.inr j) => .inr (.inr j)

lemma plug_gate (p : Y → Bool ⊕ X) (j : Fin g) (u : Wire Y g)
    (h : plug p u = .inr (.inr j)) : u = .inr (.inr j) := by
  rcases u with b | i | k
  · contradiction
  · cases he : p i <;> simp [plug, he] at h
  · simpa [plug] using h

def rewire (D : Circuit Y g) (p : Y → Bool ⊕ X) : Circuit X g where
  src i b := plug p (D.src i b)
  out := plug p D.out
  earlier i b j h := D.earlier i b j (plug_gate p j _ h)

lemma rewire_ok (D : Circuit Y g) (p : Y → Bool ⊕ X) (x : X → Bool) (u : Y → Bool)
    (h : ∀ i, Sum.elim id x (p i) = u i) :
    accepts (rewire D p) x ↔ accepts D u := by
  have hv (z : Fin g → Bool) (j : Wire Y g) : value x z (plug p j) = value u z j := by
    rcases j with b | i | k
    · rfl
    · specialize h i
      cases he : p i <;> rw [he] at h <;> simpa [plug, value, he] using h
    · rfl
  simp only [accepts, rewire, hv]

abbrev Ports (n w g : ℕ) := Port (Rows (Dim n w g) (Tests n g)) (Dim n w g)

lemma wiring (C : Circuit (Fin n ⊕ Fin w) g) (q : Ports n w g) :
    ∃ p : Bool ⊕ Fin n, ∀ x, Sum.elim id x p = data (equations C x) q := by
  rcases q with ⟨b, r, j, l⟩
  cases b
  · cases r <;> exact ⟨.inl _, fun _ => rfl⟩
  rcases r with ij | b | (i | i)
  · exact ⟨.inl _, fun _ => rfl⟩
  · refine ⟨.inl (hit (equations C (fun _ => false) (.inl b) l) j), fun x => ?_⟩
    cases b <;> rfl
  · have h : ∃ p : Bool ⊕ Fin n, ∀ x : Fin n → Bool, Sum.elim id x p =
        hit (if x i then some (Sum.inl (.inl false) : Dim n w g) else none) j := by
      by_cases hj : (Sum.inl (.inl false) : Dim n w g) = j
      · refine ⟨.inr i, fun x => ?_⟩
        cases he : x i <;> simp [hit, he, hj]
      · refine ⟨.inl false, fun x => ?_⟩
        cases he : x i <;> simp [hit, hj]
    fin_cases l
    · exact ⟨.inl (hit (some (.inl (inp i) : Dim n w g)) j), fun _ => rfl⟩
    · exact h
    · exact h
    · exact ⟨.inl _, fun _ => rfl⟩
    · exact ⟨.inl _, fun _ => rfl⟩
    · exact ⟨.inl (hit (some (.inl (.inl false) : Dim n w g)) j), fun _ => rfl⟩
  · exact ⟨.inl (hit (equations C (fun _ => false) (.inr (.inr i)) l) j), fun _ => rfl⟩

lemma size_bound (k : ℕ) (h : w + g ≤ (n + 2)^k) :
    Fintype.card (Rows (Dim n w g) (Tests n g)) + Fintype.card (Dim n w g) + 2 ≤
      (n + 2)^((k + 1) * 2 + 4) := by
  let b := (n + 2)^(k+1)
  have hb : n + 2 ≤ b := by
    simpa using Nat.pow_le_pow_right (show 0 < n + 2 by omega) (show 1 ≤ k+1 by omega)
  have hg : w + g ≤ b := h.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hd : 2 + (n + w + g) + g ≤ 3 * b := by omega
  have h2 := Nat.mul_le_mul hd hd
  have h4 : 16 ≤ (n+2)^4 := by
    exact Nat.pow_le_pow_left (show 2 ≤ n+2 by omega) 4
  rw [pow_add, pow_mul]
  refine le_trans ?_ (Nat.mul_le_mul_left (b^2) h4)
  simp only [Rows, Dim, V, Wire, Tests, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]
  nlinarith

lemma reduction : PolyGapDecision → NPpoly ⊆ Ppoly := by
  rintro ⟨k,solver⟩ L ⟨a,verifier⟩
  refine ⟨((a + 1) * 2 + 4) * k, fun n => ?_⟩
  obtain ⟨w,g,hg,C,hC⟩ := verifier n
  obtain ⟨m,hm,D,hD⟩ := solver (Rows (Dim n w g) (Tests n g)) (Dim n w g)
  choose p hp using wiring C
  refine ⟨m,?_,rewire D p,fun x => ?_⟩
  · rw [pow_mul]
    exact hm.trans (Nat.pow_le_pow_left (size_bound a hg) k)
  let E := equations C x
  let u := data E
  rw [hC x, rewire_ok D p x u (fun q => hp q x)]
  obtain ⟨M,hM⟩ := exists_opt (decode u false) (decode u true)
  obtain ⟨yes,no⟩ := hD u M hM
  constructor
  · intro h
    obtain ⟨s,hs⟩ := encode C x h
    obtain ⟨N,hN,hzero⟩ := realize E s hs
    apply yes
    refine le_antisymm ((hM.2 N hN).trans_eq hzero) ?_
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro h
    obtain ⟨s,hs⟩ := extract E M hM.1 (lt_of_not_ge (fun hge => no hge h))
    exact recover C x s hs

end Reduction

theorem OMA.solution : type_of% @OMA.S_mo_149350_c2.main := by
  exact ⟨fun _ _ _ _ _ => Reduction.exists_opt, Reduction.reduction⟩
