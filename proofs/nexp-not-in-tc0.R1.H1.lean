import OMAReductions.R_nexp_not_in_tc0_R1
import Mathlib

open OMA.S_nexp_not_in_tc0

private theorem poly_le_add_two_pow (c k : ℕ) :
    ∃ m : ℕ, ∀ n : ℕ, (c + 1) * (n + 1) ^ (k + 1) ≤ (n + 2) ^ m := by
  refine ⟨(c + 1) + (k + 1), fun n => ?_⟩
  have hc : c + 1 ≤ (n + 2) ^ (c + 1) :=
    (Nat.lt_two_pow_self (n := c + 1)).le.trans (Nat.pow_le_pow_left (by omega) (c + 1))
  have hk : (n + 1) ^ (k + 1) ≤ (n + 2) ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
  exact (Nat.mul_le_mul hc hk).trans_eq (Nat.pow_add (n + 2) (c + 1) (k + 1)).symm

private def kindToFin : Kind → Fin 4
  | .and => 0
  | .or => 1
  | .neg => 2
  | .majority => 3

private def finToKind : Fin 4 → Kind
  | ⟨0, _⟩ => .and
  | ⟨1, _⟩ => .or
  | ⟨2, _⟩ => .neg
  | _ => .majority

private theorem finToKind_kindToFin (k : Kind) : finToKind (kindToFin k) = k := by
  cases k <;> rfl

private abbrev Tok (n s : ℕ) : Type := Option (Fin 4 ⊕ Fin (n + 2 + s))

private abbrev TCCode (n s : ℕ) : Type := (Fin s → Tok n s) × Fin (n + 2 + s)

private def decodeAux {n s : ℕ} : List (Tok n s) → List ℕ → List Gate
  | [], _ => []
  | none :: ts, ws => decodeAux ts ws
  | some (Sum.inr w) :: ts, ws => decodeAux ts (w.val :: ws)
  | some (Sum.inl k) :: ts, ws => ⟨finToKind k, ws⟩ :: decodeAux ts []

private def decodeCircuit {n s : ℕ} (code : TCCode n s) : Circuit :=
  ⟨(decodeAux (List.ofFn code.1).reverse []).reverse, code.2.val⟩

private def encodeWire {n s : ℕ} (w : ℕ) : Tok n s :=
  if h : w < n + 2 + s then some (Sum.inr ⟨w, h⟩) else none

private theorem decodeAux_encodeWires_rev {n s : ℕ} (ws cur : List ℕ) (rest : List (Tok n s))
    (hw : ∀ w ∈ ws, w < n + 2 + s) :
    decodeAux ((ws.map (@encodeWire n s)).reverse ++ rest) cur =
      decodeAux rest (ws ++ cur) := by
  induction ws generalizing cur rest with
  | nil => simp
  | cons w ws ih =>
    have hw_w : w < n + 2 + s := hw w (by simp)
    have hw_ws : ∀ u ∈ ws, u < n + 2 + s := fun u hu => hw u (by simp [hu])
    rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [ih cur (encodeWire w :: rest) hw_ws]
    simp [encodeWire, hw_w, decodeAux]

private def encodeGate {n s : ℕ} (g : Gate) : List (Tok n s) :=
  some (Sum.inl (kindToFin g.kind)) :: g.wires.map (@encodeWire n s)

private theorem encodeGate_length {n s : ℕ} (g : Gate) :
    (encodeGate (n := n) (s := s) g).length = 1 + g.wires.length := by
  simp [encodeGate]
  omega

private def encodeGates {n s : ℕ} (gs : List Gate) : List (Tok n s) :=
  gs.flatMap (@encodeGate n s)

private theorem encodeGates_length {n s : ℕ} (gs : List Gate) :
    (encodeGates (n := n) (s := s) gs).length = gs.length + (gs.map fun g => g.wires.length).sum := by
  induction gs with
  | nil => simp [encodeGates]
  | cons g rest ih =>
    simp only [encodeGates, List.flatMap_cons, List.length_append, encodeGate_length,
      List.length_cons, List.map_cons, List.sum_cons]
    change 1 + g.wires.length + (encodeGates (n := n) (s := s) rest).length = _
    rw [ih]
    omega

private theorem decodeAux_append_none_left {n s : ℕ} (k : ℕ) (ts : List (Tok n s)) :
    decodeAux (List.replicate k none ++ ts) [] = decodeAux ts [] := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, decodeAux, ih]

private theorem decodeAux_encodeGates_rev_acc {n s : ℕ} (gs : List Gate) (acc : List (Tok n s))
    (hw : ∀ g ∈ gs, ∀ w ∈ g.wires, w < n + 2 + s) :
    decodeAux ((encodeGates (n := n) (s := s) gs).reverse ++ acc) [] =
      gs.reverse ++ decodeAux acc [] := by
  induction gs generalizing acc with
  | nil => simp [encodeGates]
  | cons g rest ih =>
    have hg_w : ∀ w ∈ g.wires, w < n + 2 + s := hw g (by simp)
    have hrest_w : ∀ g' ∈ rest, ∀ w ∈ g'.wires, w < n + 2 + s := fun g' hg' => hw g' (by simp [hg'])
    change decodeAux ((encodeGate (n := n) (s := s) g ++ encodeGates (n := n) (s := s) rest).reverse ++ acc) [] = _
    rw [List.reverse_append, List.append_assoc]
    rw [ih ((encodeGate (n := n) (s := s) g).reverse ++ acc) hrest_w]
    rw [List.reverse_cons, List.append_assoc]
    congr 1
    unfold encodeGate
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hstep := decodeAux_encodeWires_rev (n := n) (s := s) g.wires [] (some (Sum.inl (kindToFin g.kind)) :: acc) hg_w
    simpa [decodeAux, finToKind_kindToFin] using hstep

private theorem exists_code_of_valid {n s : ℕ} (C : Circuit)
    (hv : C.valid n) (hsz : C.size ≤ s) :
    ∃ code : TCCode n s, decodeCircuit code = C := by
  have hw : ∀ g ∈ C.gates, ∀ w ∈ g.wires, w < n + 2 + s := by
    intro g hg w hwg
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hlt := (hv.1 i hi).2 w hwg
    have : C.gates.length ≤ C.size := by simp [Circuit.size]
    omega
  let toks : List (Tok n s) := encodeGates (n := n) (s := s) C.gates
  have hlen : toks.length ≤ s := by
    have : toks.length = C.size := by
      simpa [toks, Circuit.size] using encodeGates_length (n := n) (s := s) C.gates
    omega
  let padded : List (Tok n s) := toks ++ List.replicate (s - toks.length) none
  have hplen : padded.length = s := by
    simp only [padded, List.length_append, List.length_replicate]
    omega
  have hout : C.out < n + 2 + s := by
    have : C.gates.length ≤ C.size := by simp [Circuit.size]
    have := hv.2
    omega
  refine ⟨(fun i => padded[i.val]'(by omega), ⟨C.out, hout⟩), ?_⟩
  cases C with
  | mk gates out =>
    simp only [decodeCircuit, Circuit.mk.injEq, and_true]
    have hfn : List.ofFn (fun i : Fin s => padded[i.val]'(by omega)) = padded := by
      apply List.ext_getElem
      · simp [hplen]
      · intro i h1 h2
        simp
    rw [hfn]
    simp only [padded, toks, List.reverse_append, List.reverse_replicate]
    rw [decodeAux_append_none_left]
    have hdec := decodeAux_encodeGates_rev_acc (n := n) (s := s) gates [] hw
    simpa [decodeAux] using congrArg List.reverse hdec

private theorem linear_le_two_pow (m : ℕ) (hm : 8 ≤ m) :
    4 * m + 10 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

private theorem card_tcCode_lt (n : ℕ) (hn : 32 ≤ n) :
    Fintype.card (TCCode n (2 ^ (n / 4))) < 2 ^ (2 ^ n) := by
  set m := n / 4 with hm_def
  have hm : 8 ≤ m := by omega
  have h4m : 4 * m ≤ n := by omega
  have hn_le : n ≤ 4 * m + 3 := by omega
  have hlin : 4 * m + 10 ≤ 2 ^ m := linear_le_two_pow m hm
  have hs_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have htok : n + 2 + 2 ^ m + 5 ≤ 2 ^ (m + 1) := by
    rw [pow_succ]
    omega
  have hcard : Fintype.card (TCCode n (2 ^ m)) ≤
      2 ^ ((m + 1) * 2 ^ m + (m + 1)) := by
    simp only [TCCode, Tok, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
      Fintype.card_sum, Fintype.card_fin]
    have h1 : 4 + (n + 2 + 2 ^ m) + 1 ≤ 2 ^ (m + 1) := by omega
    have h2 : n + 2 + 2 ^ m ≤ 2 ^ (m + 1) := by omega
    calc
      (4 + (n + 2 + 2 ^ m) + 1) ^ 2 ^ m * (n + 2 + 2 ^ m)
        ≤ (2 ^ (m + 1)) ^ 2 ^ m * 2 ^ (m + 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) h2
      _ = 2 ^ ((m + 1) * 2 ^ m + (m + 1)) := by rw [← pow_mul, ← pow_add]
  have hexp : (m + 1) * 2 ^ m + (m + 1) < 2 ^ (4 * m) := by
    have hsplit : 2 ^ (4 * m) = 2 ^ (3 * m) * 2 ^ m := by rw [← pow_add]; ring_nf
    rw [hsplit]
    have hm_lt : m + 2 < 2 ^ (3 * m) := by
      calc
        m + 2 < 4 * m + 10 := by omega
        _ ≤ 2 ^ m := hlin
        _ ≤ 2 ^ (3 * m) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      (m + 1) * 2 ^ m + (m + 1) ≤ (m + 1) * 2 ^ m + 2 ^ m := by omega
      _ = (m + 2) * 2 ^ m := by ring
      _ < 2 ^ (3 * m) * 2 ^ m := Nat.mul_lt_mul_of_pos_right hm_lt hs_pos
  calc
    Fintype.card (TCCode n (2 ^ m))
      ≤ 2 ^ ((m + 1) * 2 ^ m + (m + 1)) := hcard
    _ < 2 ^ (2 ^ (4 * m)) := Nat.pow_lt_pow_right (by decide) hexp
    _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h4m)

private theorem exists_hard_fn (n : ℕ) (hn : 32 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool,
      ∀ C : Circuit, C.valid n → C.size ≤ 2 ^ (n / 4) →
        ∃ x : Fin n → Bool, C.eval (List.ofFn x) ≠ f x := by
  let evalCode : TCCode n (2 ^ (n / 4)) → ((Fin n → Bool) → Bool) :=
    fun code x => (decodeCircuit code).eval (List.ofFn x)
  have hlt : (Finset.univ.image evalCode).card < (Finset.univ : Finset ((Fin n → Bool) → Bool)).card := by
    calc
      (Finset.univ.image evalCode).card ≤ (Finset.univ : Finset (TCCode n (2 ^ (n / 4)))).card :=
        Finset.card_image_le
      _ = Fintype.card (TCCode n (2 ^ (n / 4))) := Finset.card_univ
      _ < 2 ^ (2 ^ n) := card_tcCode_lt n hn
      _ = Fintype.card ((Fin n → Bool) → Bool) := by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      _ = (Finset.univ : Finset ((Fin n → Bool) → Bool)).card := Finset.card_univ.symm
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨f, fun C hv hsz => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨code, hcode⟩ := exists_code_of_valid C hv hsz
  apply hf
  refine Finset.mem_image.mpr ⟨code, Finset.mem_univ _, ?_⟩
  funext x
  change (decodeCircuit code).eval (List.ofFn x) = f x
  rw [hcode]
  exact hcon x

private noncomputable def hardFn (n : ℕ) (hn : 32 ≤ n) : (Fin n → Bool) → Bool :=
  Classical.choose (exists_hard_fn n hn)

private theorem hardFn_spec (n : ℕ) (hn : 32 ≤ n) (C : Circuit)
    (hv : C.valid n) (hsz : C.size ≤ 2 ^ (n / 4)) :
    ∃ x : Fin n → Bool, C.eval (List.ofFn x) ≠ hardFn n hn x :=
  Classical.choose_spec (exists_hard_fn n hn) C hv hsz

private def hardLang (x : Bits) : Prop :=
  if h : 32 ≤ x.length then hardFn x.length h (fun i => x[i.val]) = true else False

private theorem hardLang_ofFn {n : ℕ} (hn : 32 ≤ n) (x : Fin n → Bool) :
    hardLang (List.ofFn x) ↔ hardFn n hn x = true := by
  have hgen : ∀ (ys : List Bool) (hL : ys.length = n),
      (∀ i : Fin ys.length, ys[i.val] = x ⟨i.val, hL ▸ i.isLt⟩) →
      (hardLang ys ↔ hardFn n hn x = true) := by
    intro ys hL hf
    subst hL
    have hx : (fun i : Fin ys.length => ys[i.val]) = x := funext hf
    simp [hardLang, hn, hx]
  exact hgen (List.ofFn x) (by simp) (fun i => by simp)

private theorem poly_le_exp_pow (t : ℕ) (ht : 10 ≤ t) :
    t + t * (t + 3) < 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    have hmul : k * k ≥ 10 * k := Nat.mul_le_mul_right k hk
    nlinarith

private theorem exists_not_in_tc0 : ∃ L : Lang, ¬ InTC0 L := by
  refine ⟨hardLang, ?_⟩
  rintro ⟨c, k, d, hC⟩
  let t := c + k + 10
  let m := 2 ^ t
  let n := 4 * m
  have ht : 10 ≤ t := by omega
  have hm_ge : t ≤ m := (Nat.lt_two_pow_self (n := t)).le
  have hn_ge_32 : 32 ≤ n := by omega
  have hdiv : n / 4 = m := by omega
  have hbound : (c + 1) * (n + 1) ^ (k + 1) ≤ 2 ^ m := by
    have hc : c + 1 ≤ 2 ^ t := by omega
    have hnp1 : n + 1 ≤ 2 ^ (t + 3) := by
      calc
        n + 1 ≤ 8 * m := by omega
        _ = 2 ^ 3 * 2 ^ t := by norm_num [m]
        _ = 2 ^ (t + 3) := by rw [← pow_add]; ring_nf
    calc
      (c + 1) * (n + 1) ^ (k + 1) ≤ 2 ^ t * (2 ^ (t + 3)) ^ (k + 1) :=
        Nat.mul_le_mul hc (Nat.pow_le_pow_left hnp1 (k + 1))
      _ = 2 ^ (t + (k + 1) * (t + 3)) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ (t + t * (t + 3)) := Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_left (Nat.mul_le_mul_right (t + 3) (by omega)) t)
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (poly_le_exp_pow t ht).le
  obtain ⟨C, hv, hsz, _, hdec⟩ := hC n
  have hsz' : C.size ≤ 2 ^ (n / 4) := by rw [hdiv]; exact hsz.trans hbound
  obtain ⟨x, hx⟩ := hardFn_spec n hn_ge_32 C hv hsz'
  have hiff := hdec (List.ofFn x) (by simp)
  rw [hardLang_ofFn hn_ge_32 x] at hiff
  exact hx (Bool.eq_iff_iff.mpr hiff)

theorem OMA.solution : OMA.R_nexp_not_in_tc0_R1.H1 :=
  ⟨exists_not_in_tc0, poly_le_add_two_pow⟩
