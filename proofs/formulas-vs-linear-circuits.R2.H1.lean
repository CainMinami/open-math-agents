import OMAReductions.R_formulas_vs_linear_circuits_R2
import Mathlib

namespace OMA.P_formulas_vs_linear_circuits_R2
open OMA.S_formulas_vs_linear_circuits

def run (v : List Bool) (gs : List Gate) : List Bool :=
  gs.foldl (fun w g => w ++ [Gate.eval w g]) v

@[simp] lemma run_length (v : List Bool) (gs : List Gate) :
    (run v gs).length = v.length + gs.length := by
  induction gs generalizing v with
  | nil => simp [run]
  | cons g gs ih =>
    change (run (v ++ [Gate.eval v g]) gs).length = _
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

lemma run_append (v : List Bool) (gs hs : List Gate) :
    run v (gs ++ hs) = run (run v gs) hs := by
  simp [run, List.foldl_append]

lemma getD_append_left (v w : List Bool) (i : ℕ) (hi : i < v.length) :
    (v ++ w).getD i false = v.getD i false := by
  simp [List.getD, List.getElem?_append, hi]

lemma getD_snoc (v : List Bool) (b : Bool) :
    (v ++ [b]).getD v.length false = b := by
  simp [List.getD, List.getElem?_append]

lemma run_old (v : List Bool) (gs : List Gate) (i : ℕ) (hi : i < v.length) :
    (run v gs).getD i false = v.getD i false := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    change (run (v ++ [Gate.eval v g]) gs).getD i false = _
    rw [ih _ (by simp; omega), getD_append_left _ _ _ hi]

def Good (n : ℕ) (gs : List Gate) : Prop :=
  ∀ k : Fin gs.length, ∀ w ∈ gs[k].wires, w < n + 2 + k.val

lemma good_snoc {n : ℕ} {gs : List Gate} (h : Good n gs) (g : Gate)
    (hg : ∀ w ∈ g.wires, w < n + 2 + gs.length) : Good n (gs ++ [g]) := by
  intro k w hw
  change w ∈ ((gs ++ [g])[k.val]'k.isLt).wires at hw
  by_cases hk : k.val < gs.length
  · rw [List.getElem_append_left hk] at hw
    exact h ⟨k.val, hk⟩ w hw
  · have he : k.val = gs.length := by
      have := k.isLt
      simp at this
      omega
    rw [List.getElem_append_right (Nat.le_of_not_gt hk)] at hw
    simp [he] at hw
    rw [he]
    exact hg w hw

variable {D : Type} {n : ℕ} (input : D → Fin n → Bool)

def vals (gs : List Gate) (d : D) : List Bool :=
  run (List.ofFn (input d) ++ [false, true]) gs

def Has (gs : List Gate) (f : D → Bool) : Prop :=
  ∃ i : ℕ, i < n + 2 + gs.length ∧ ∀ d, (vals input gs d).getD i false = f d

lemma vals_length (gs : List Gate) (d : D) :
    (vals input gs d).length = n + 2 + gs.length := by
  simp [vals]

lemma Has.extend {gs hs : List Gate} {f : D → Bool} (h : Has input gs f)
    (hp : gs <+: hs) : Has input hs f := by
  obtain ⟨ts, rfl⟩ := hp
  obtain ⟨i, hi, he⟩ := h
  refine ⟨i, by simp; omega, fun d => ?_⟩
  unfold vals
  rw [run_append, run_old]
  · exact he d
  · simpa using hi

lemma has_input (gs : List Gate) (i : Fin n) :
    Has input gs (fun d => input d i) := by
  refine ⟨i.val, by omega, fun d => ?_⟩
  unfold vals
  rw [run_old, getD_append_left]
  · simp [List.getD, List.getElem?_eq_getElem, i.isLt]
  · simpa using i.isLt
  · simp; omega

lemma has_false (gs : List Gate) : Has input gs (fun _ => false) := by
  refine ⟨n, by omega, fun d => ?_⟩
  unfold vals
  rw [run_old]
  · simp [List.getD, List.getElem?_append]
  · simp

lemma has_gate (gs : List Gate) (g : Gate) :
    Has input (gs ++ [g]) (fun d => Gate.eval (vals input gs d) g) := by
  refine ⟨n + 2 + gs.length, by simp, fun d => ?_⟩
  unfold vals
  rw [run_append]
  change (vals input gs d ++ [Gate.eval (vals input gs d) g]).getD _ false = _
  rw [← vals_length input gs d, getD_snoc]
  rfl

def Build (n : ℕ) (gs : List Gate) (cost : ℕ) (P : List Gate → Prop) : Prop :=
  Good n gs → ∃ hs : List Gate, gs <+: hs ∧ Good n hs ∧
    hs.length ≤ gs.length + cost ∧ P hs

lemma Build.bind {gs : List Gate} {a b : ℕ} {P Q : List Gate → Prop}
    (h : Build n gs a P)
    (k : ∀ hs, gs <+: hs → P hs → Build n hs b Q) :
    Build n gs (a + b) Q := by
  intro hg
  obtain ⟨hs, hp, hh, ha, hP⟩ := h hg
  obtain ⟨ts, ht, hts, hb, hQ⟩ := k hs hp hP hh
  exact ⟨ts, hp.trans ht, hts, by omega, hQ⟩

lemma build_and {gs : List Gate} {f g : D → Bool}
    (hf : Has input gs f) (hg : Has input gs g) :
    Build n gs 1 (fun hs => Has input hs (fun d => f d && g d)) := by
  obtain ⟨i, hi, ei⟩ := hf
  obtain ⟨j, hj, ej⟩ := hg
  intro h
  refine ⟨gs ++ [.and i j], ⟨_, rfl⟩, good_snoc h _ ?_, by simp, ?_⟩
  · simp [Gate.wires] <;> grind
  · simpa only [Gate.eval, ei, ej] using has_gate input gs (.and i j)

lemma build_or {gs : List Gate} {f g : D → Bool}
    (hf : Has input gs f) (hg : Has input gs g) :
    Build n gs 1 (fun hs => Has input hs (fun d => f d || g d)) := by
  obtain ⟨i, hi, ei⟩ := hf
  obtain ⟨j, hj, ej⟩ := hg
  intro h
  refine ⟨gs ++ [.or i j], ⟨_, rfl⟩, good_snoc h _ ?_, by simp, ?_⟩
  · simp [Gate.wires] <;> grind
  · simpa only [Gate.eval, ei, ej] using has_gate input gs (.or i j)

lemma build_not {gs : List Gate} {f : D → Bool} (hf : Has input gs f) :
    Build n gs 1 (fun hs => Has input hs (fun d => !f d)) := by
  obtain ⟨i, hi, ei⟩ := hf
  intro h
  refine ⟨gs ++ [.not i], ⟨_, rfl⟩, good_snoc h _ ?_, by simp, ?_⟩
  · simp [Gate.wires] <;> grind
  · simpa only [Gate.eval, ei] using has_gate input gs (.not i)

lemma build_select {gs : List Gate} (r : D → ℕ) (v : ℕ → D → Bool) (l : ℕ)
    (hv : ∀ i, i < l → Has input gs (v i))
    (hr : ∀ i, i < l → Has input gs (fun d => decide (r d = i))) :
    Build n gs (2 * l) (fun hs => Has input hs
      (fun d => if r d < l then v (r d) d else false)) := by
  induction l with
  | zero =>
    intro h
    refine ⟨gs, ⟨[], by simp⟩, h, by simp, ?_⟩
    simpa using has_false input gs
  | succ l ih =>
    rw [show 2 * (l + 1) = 2 * l + (1 + 1) by omega]
    apply Build.bind (ih (fun i hi => hv i (by omega)) (fun i hi => hr i (by omega)))
    intro hs hp hprev
    apply Build.bind (build_and input (Has.extend input (hr l (by omega)) hp)
      (Has.extend input (hv l (by omega)) hp))
    intro ts ht hnew
    have he : (fun d => if r d < l + 1 then v (r d) d else false) =
        (fun d => (if r d < l then v (r d) d else false) ||
          (decide (r d = l) && v l d)) := by
      funext d
      by_cases e : r d = l
      · simp [e]
      · simp [e, show r d < l + 1 ↔ r d < l by omega]
    rw [he]
    exact build_or input (Has.extend input hprev ht) hnew

def leftWire : Option Gate → ℕ
  | some (.and i _) | some (.or i _) | some (.not i) => i
  | none => 0

def rightWire : Option Gate → ℕ
  | some (.and _ j) | some (.or _ j) => j
  | _ => 0

def isAnd : Option Gate → Bool
  | some (.and _ _) => true
  | _ => false

def isOr : Option Gate → Bool
  | some (.or _ _) => true
  | _ => false

def isNot : Option Gate → Bool
  | some (.not _) => true
  | _ => false

def simulate (g : Option Gate) (a b : Bool) : Bool :=
  ((isAnd g && (a && b)) || (isOr g && (a || b))) || (isNot g && !a)

lemma simulate_some (g : Gate) (v : List Bool) :
    simulate (some g) (v.getD (leftWire (some g)) false)
      (v.getD (rightWire (some g)) false) = Gate.eval v g := by
  cases g <;> simp [simulate, isAnd, isOr, isNot, leftWire, rightWire, Gate.eval]

lemma build_simulate {gs : List Gate} (g : D → Option Gate) (a b : D → Bool)
    (ha : Has input gs a) (hb : Has input gs b)
    (hc : Has input gs (fun d => isAnd (g d)))
    (hd : Has input gs (fun d => isOr (g d)))
    (he : Has input gs (fun d => isNot (g d))) :
    Build n gs 8 (fun hs => Has input hs (fun d => simulate (g d) (a d) (b d))) := by
  change Build n gs (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))) _
  apply Build.bind (build_and input ha hb)
  intro s₁ p₁ h₁
  apply Build.bind (build_and input (Has.extend input hc p₁) h₁)
  intro s₂ p₂ h₂
  have q₂ := p₁.trans p₂
  apply Build.bind (build_or input (Has.extend input ha q₂) (Has.extend input hb q₂))
  intro s₃ p₃ h₃
  have q₃ := q₂.trans p₃
  apply Build.bind (build_and input (Has.extend input hd q₃) h₃)
  intro s₄ p₄ h₄
  apply Build.bind (build_or input (Has.extend input h₂ (p₃.trans p₄)) h₄)
  intro s₅ p₅ h₅
  have q₅ := (q₃.trans p₄).trans p₅
  apply Build.bind (build_not input (Has.extend input ha q₅))
  intro s₆ p₆ h₆
  apply Build.bind (build_and input (Has.extend input he (q₅.trans p₆)) h₆)
  intro s₇ p₇ h₇
  exact build_or input (Has.extend input h₅ (p₆.trans p₇)) h₇

lemma getD_out (v : List Bool) (i : ℕ) (hi : v.length ≤ i) :
    v.getD i false = false := by
  simp [List.getD, List.getElem?_eq_none hi]

lemma run_take_next (v : List Bool) (gs : List Gate) (t : ℕ) :
    (run v (gs.take (t+1))).getD (v.length + t) false =
      simulate gs[t]? ((run v (gs.take t)).getD (leftWire gs[t]?) false)
        ((run v (gs.take t)).getD (rightWire gs[t]?) false) := by
  by_cases ht : t < gs.length
  · rw [List.getElem?_eq_getElem ht, simulate_some, List.take_succ_eq_append_getElem ht,
      run_append]
    have hl : (run v (gs.take t)).length = v.length + t := by
      simp [Nat.min_eq_left ht.le]
    rw [← hl]
    exact getD_snoc _ _
  · rw [List.getElem?_eq_none (by omega), getD_out]
    · rfl
    · simp only [run_length, List.length_take]
      omega

lemma run_take_old (v : List Bool) (gs : List Gate) (t i : ℕ) (hi : i < v.length + t) :
    (run v (gs.take (t+1))).getD i false = (run v (gs.take t)).getD i false := by
  by_cases ht : t < gs.length
  · rw [List.take_succ_eq_append_getElem ht, run_append, run_old]
    simpa [Nat.min_eq_left ht.le] using hi
  · rw [List.take_of_length_le (by omega : gs.length ≤ t+1),
      List.take_of_length_le (by omega : gs.length ≤ t)]

lemma has_true (gs : List Gate) : Has input gs (fun _ => true) := by
  refine ⟨n+1, by omega, fun d => ?_⟩
  unfold vals
  rw [run_old]
  · simp [List.getD, List.getElem?_append]
  · simp

lemma build_read {gs : List Gate} (r : D → ℕ) (v : D → List Bool) (l : ℕ)
    (hl : ∀ d, (v d).length ≤ l)
    (hv : ∀ i, i < l → Has input gs (fun d => (v d).getD i false))
    (hr : ∀ i, i < l → Has input gs (fun d => decide (r d = i))) :
    Build n gs (2*l) (fun hs => Has input hs (fun d => (v d).getD (r d) false)) := by
  have h := build_select input r (fun i d => (v d).getD i false) l hv hr
  have e : (fun d => if r d < l then (v d).getD (r d) false else false) =
      (fun d => (v d).getD (r d) false) := by
    funext d
    split
    · rfl
    · exact (getD_out _ _ (le_trans (hl d) (by omega))).symm
  rw [e] at h
  exact h

abbrev Data (m : ℕ) := Circuit × (Fin m → Bool)

variable {m : ℕ}

def state (t : ℕ) (d : Data m) : List Bool :=
  run (List.ofFn d.2 ++ [false, true]) (d.1.gates.take t)

lemma state_length (t : ℕ) (d : Data m) : (state t d).length ≤ m + 2 + t := by
  simp [state]

lemma state_next (t : ℕ) (d : Data m) :
    (state (t+1) d).getD (m+2+t) false =
      simulate d.1.gates[t]? ((state t d).getD (leftWire d.1.gates[t]?) false)
        ((state t d).getD (rightWire d.1.gates[t]?) false) := by
  simpa only [state, List.length_append, List.length_ofFn, List.length_cons,
    List.length_nil] using run_take_next (List.ofFn d.2 ++ [false, true]) d.1.gates t

lemma state_old (t i : ℕ) (hi : i < m + 2 + t) (d : Data m) :
    (state (t+1) d).getD i false = (state t d).getD i false := by
  apply run_take_old
  simpa using hi

def Ready (u : Data m → Fin n → Bool) : Prop :=
  (∀ i : Fin m, Has u [] (fun d => d.2 i)) ∧
  (∀ t, t < m → ∀ i, i < m+2+m →
    Has u [] (fun d => decide (leftWire d.1.gates[t]? = i))) ∧
  (∀ t, t < m → ∀ i, i < m+2+m →
    Has u [] (fun d => decide (rightWire d.1.gates[t]? = i))) ∧
  (∀ t, t < m → Has u [] (fun d => isAnd d.1.gates[t]?)) ∧
  (∀ t, t < m → Has u [] (fun d => isOr d.1.gates[t]?)) ∧
  (∀ t, t < m → Has u [] (fun d => isNot d.1.gates[t]?)) ∧
  (∀ i, i < m+2+m → Has u [] (fun d => decide (d.1.out = i)))

lemma build_states (u : Data m → Fin n → Bool) (hu : Ready u) (t : ℕ) (ht : t ≤ m) :
    Build n [] (t * (4 * (m+2+m) + 8)) (fun gs =>
      ∀ i, i < m+2+t → Has u gs (fun d => (state t d).getD i false)) := by
  induction t with
  | zero =>
    intro h
    refine ⟨[], ⟨[], rfl⟩, h, by simp, ?_⟩
    intro i hi
    by_cases e : i < m
    · have he : (fun d : Data m => (state 0 d).getD i false) =
          (fun d => d.2 ⟨i, e⟩) := by
        funext d
        simp [state, run, List.getD, List.getElem?_append, e, List.getElem?_eq_getElem]
      rw [he]
      exact hu.1 _
    · have he : i = m ∨ i = m+1 := by omega
      rcases he with rfl | rfl
      · simpa [state, run, List.getD, List.getElem?_append] using has_false u []
      · simpa [state, run, List.getD, List.getElem?_append] using has_true u []
  | succ t ih =>
    have htm : t < m := by omega
    rw [Nat.succ_mul]
    apply Build.bind (ih (by omega))
    intro gs hp hv
    obtain ⟨_, hl, hr, ha, ho, hn, _⟩ := hu
    have hlen := state_length (m := m) t
    rw [show 4 * (m+2+m) + 8 = 2 * (m+2+t) + (2 * (m+2+t) + (8 + 4*(m-t))) by omega]
    apply Build.bind (build_read u (fun d => leftWire d.1.gates[t]?) (state t) (m+2+t)
      hlen hv (fun i hi => Has.extend u (hl t htm i (by omega)) hp))
    intro hs ph hx
    apply Build.bind (build_read u (fun d => rightWire d.1.gates[t]?) (state t) (m+2+t)
      hlen (fun i hi => Has.extend u (hv i hi) ph)
      (fun i hi => Has.extend u (hr t htm i (by omega)) (hp.trans ph)))
    intro ts pt hy
    have q := (hp.trans ph).trans pt
    apply Build.bind (build_simulate u (fun d => d.1.gates[t]?) _ _
      (Has.extend u hx pt) hy (Has.extend u (ha t htm) q)
      (Has.extend u (ho t htm) q) (Has.extend u (hn t htm) q))
    intro ws pw hz hw
    refine ⟨ws, ⟨[], by simp⟩, hw, by omega, ?_⟩
    intro i hi
    by_cases e : i < m+2+t
    · simp only [state_old t i e]
      exact Has.extend u (hv i e) ((ph.trans pt).trans pw)
    · have he : i = m+2+t := by omega
      subst i
      simp only [state_next]
      exact hz

lemma build_output (u : Data m → Fin n → Bool) (hu : Ready u) :
    Build n [] (m * (4 * (m+2+m) + 8) + 2 * (m+2+m)) (fun gs =>
      Has u gs (fun d => (state m d).getD d.1.out false)) := by
  apply Build.bind (build_states u hu m le_rfl)
  intro gs hp hv
  exact build_read u (fun d => d.1.out) (state m) (m+2+m) (state_length m) hv
    (fun i hi => Has.extend u (hu.2.2.2.2.2.2 i hi) hp)

abbrev Slot (m : ℕ) := Fin m ⊕ (Fin m × Fin (m+2+m)) ⊕
  (Fin m × Fin (m+2+m)) ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin (m+2+m)

def bit (d : Data m) : Slot m → Bool
  | .inl i => d.2 i
  | .inr (.inl (t,i)) => decide (leftWire d.1.gates[t.val]? = i.val)
  | .inr (.inr (.inl (t,i))) => decide (rightWire d.1.gates[t.val]? = i.val)
  | .inr (.inr (.inr (.inl t))) => isAnd d.1.gates[t.val]?
  | .inr (.inr (.inr (.inr (.inl t)))) => isOr d.1.gates[t.val]?
  | .inr (.inr (.inr (.inr (.inr (.inl t))))) => isNot d.1.gates[t.val]?
  | .inr (.inr (.inr (.inr (.inr (.inr i))))) => decide (d.1.out = i.val)

lemma slot_bound (m : ℕ) : Fintype.card (Slot m) ≤ (m+2)^4 := by
  simp only [Slot, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.zero_le (m^4), Nat.zero_le (m^3), Nat.zero_le (m^2)]

noncomputable def pack (e : Slot m ↪ Fin n) (d : Data m) (i : Fin n) : Bool := by
  classical
  exact if h : ∃ s, e s = i then bit d h.choose else false

lemma pack_at (e : Slot m ↪ Fin n) (d : Data m) (s : Slot m) :
    pack e d (e s) = bit d s := by
  classical
  have h : ∃ a, e a = e s := ⟨s, rfl⟩
  unfold pack
  rw [dif_pos h, e.injective h.choose_spec]

lemma pack_ready (e : Slot m ↪ Fin n) : Ready (pack e) := by
  have h (s : Slot m) : Has (pack e) [] (fun d => bit d s) := by
    simpa only [pack_at] using has_input (pack e) [] (e s)
  refine ⟨fun i => h (.inl i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht i hi
    exact h (.inr (.inl (⟨t,ht⟩, ⟨i,hi⟩)))
  · intro t ht i hi
    exact h (.inr (.inr (.inl (⟨t,ht⟩, ⟨i,hi⟩))))
  · intro t ht
    exact h (.inr (.inr (.inr (.inl ⟨t,ht⟩))))
  · intro t ht
    exact h (.inr (.inr (.inr (.inr (.inl ⟨t,ht⟩)))))
  · intro t ht
    exact h (.inr (.inr (.inr (.inr (.inr (.inl ⟨t,ht⟩))))))
  · intro i hi
    exact h (.inr (.inr (.inr (.inr (.inr (.inr ⟨i,hi⟩))))))

lemma pack_projection (e : Slot m ↪ Fin n) (hm : 1 ≤ m) (K : Circuit) (i : Fin n) :
    ∃ j : Fin m, ∀ x y : Fin m → Bool, x j = y j → pack e (K,x) i = pack e (K,y) i := by
  classical
  by_cases h : ∃ s, e s = i
  · obtain ⟨s, rfl⟩ := h
    simp only [pack_at]
    rcases s with j | ⟨t,k⟩ | ⟨t,k⟩ | t | t | t | k
    · exact ⟨j, fun _ _ he => he⟩
    all_goals exact ⟨⟨0,hm⟩, fun _ _ _ => rfl⟩
  · exact ⟨⟨0,hm⟩, fun _ _ _ => by simp [pack, h]⟩

def Universal (m n : ℕ) (U : Circuit) : Prop :=
  ∀ K : Circuit, K.Valid m → K.gates.length ≤ m →
    ∃ g : (Fin m → Bool) → Fin n → Bool,
      (∀ i, ∃ j : Fin m, ∀ x y : Fin m → Bool, x j = y j → g x i = g y i) ∧
      ∀ x, U.eval (List.ofFn (g x)) = K.eval (List.ofFn x)

lemma universal_exists (m : ℕ) (hm : 1 ≤ m) :
    ∃ U : Circuit, U.Valid ((m+2)^4) ∧ U.gates.length ≤ 8 * (m+2)^4 ∧
      Universal m ((m+2)^4) U := by
  classical
  obtain ⟨e⟩ : Nonempty (Slot m ↪ Fin ((m+2)^4)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using slot_bound m)
  obtain ⟨gs, _, hg, hsize, i, hi, he⟩ :=
    build_output (pack e) (pack_ready e) (by intro k; exact Fin.elim0 k)
  refine ⟨⟨gs,i⟩, ⟨hg,hi⟩, ?_, ?_⟩
  · change gs.length ≤ 8 * (m+2)^4
    simp only [List.length_nil, zero_add] at hsize
    nlinarith [Nat.zero_le (m^4), Nat.zero_le (m^3), Nat.zero_le (m^2)]
  · intro K _ hk
    refine ⟨fun x => pack e (K,x), pack_projection e hm K, fun x => ?_⟩
    have h := he (K,x)
    simp only [state, List.take_of_length_le hk] at h
    exact h

lemma padded_injective {a b : ℕ} (h : (a+2)^4 = (b+2)^4) : a = b := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hab | hba
  · have hlt : (a+2)^4 < (b+2)^4 :=
      Nat.pow_lt_pow_left (by omega) (by decide)
    omega
  · have hlt : (b+2)^4 < (a+2)^4 :=
      Nat.pow_lt_pow_left (by omega) (by decide)
    omega

lemma family_exists (n : ℕ) :
    ∃ U : Circuit, U.Valid n ∧ U.gates.length ≤ 8 * n ∧
      ∀ m : ℕ, 1 ≤ m → (m+2)^4 = n → Universal m n U := by
  by_cases h : ∃ m : ℕ, 1 ≤ m ∧ (m+2)^4 = n
  · obtain ⟨m, hm, rfl⟩ := h
    obtain ⟨U, hv, hs, hu⟩ := universal_exists m hm
    refine ⟨U, hv, hs, ?_⟩
    intro k _ he
    have hk := padded_injective he
    subst k
    exact hu
  · refine ⟨⟨[], 0⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro k
      exact Fin.elim0 k
    · change 0 < n + 2 + 0
      omega
    · exact Nat.zero_le _
    · intro m hm he
      exact (h ⟨m, hm, he⟩).elim

end OMA.P_formulas_vs_linear_circuits_R2

open OMA.P_formulas_vs_linear_circuits_R2 in
theorem OMA.solution : OMA.R_formulas_vs_linear_circuits_R2.H1 := by
  unfold OMA.R_formulas_vs_linear_circuits_R2.H1
  choose U hU using family_exists
  refine ⟨fun n x => (U n).eval (List.ofFn x), ⟨8, ?_⟩, ?_⟩
  · intro n
    exact ⟨U n, (hU n).1, (hU n).2.1, fun _ => rfl⟩
  · intro m hm K hv hs
    exact (hU ((m+2)^4)).2.2 m hm rfl K hv hs
