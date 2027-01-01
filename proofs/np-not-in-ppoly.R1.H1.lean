import OMAReductions.R_np_not_in_ppoly_R1
import Mathlib

open OMA.S_np_not_in_ppoly

private theorem poly_le_add_two_pow (c k : ℕ) :
    ∃ m : ℕ, ∀ n : ℕ, c * (n + 1) ^ k ≤ (n + 2) ^ m := by
  refine ⟨c + k, fun n => ?_⟩
  rw [pow_add]
  have hc : c ≤ (n + 2) ^ c :=
    (Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left (by omega) c)
  have hk : (n + 1) ^ k ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  exact Nat.mul_le_mul hc hk

private abbrev GateCode (n s : ℕ) : Type :=
  Fin 3 × Fin (n + 2 + s) × Fin (n + 2 + s)

private abbrev CircuitCode (n s : ℕ) : Type :=
  Fin (s + 1) × (Fin s → GateCode n s) × Fin (n + 2 + s)

private def decodeGate {n s : ℕ} (gc : GateCode n s) : Gate :=
  match gc.1.val with
  | 0 => .and gc.2.1.val gc.2.2.val
  | 1 => .or gc.2.1.val gc.2.2.val
  | _ => .not gc.2.1.val

private def decodeCircuit {n s : ℕ} (code : CircuitCode n s) : Circuit :=
  ⟨(List.finRange s).take code.1.val |>.map (fun i => decodeGate (code.2.1 i)), code.2.2.val⟩

private theorem encode_gate_exists {n s : ℕ} (g : Gate)
    (hw : ∀ w ∈ g.wires, w < n + 2 + s) :
    ∃ gc : GateCode n s, decodeGate gc = g := by
  cases g with
  | and i j =>
    have hi : i < n + 2 + s := hw i (by simp [Gate.wires])
    have hj : j < n + 2 + s := hw j (by simp [Gate.wires])
    exact ⟨(0, ⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
  | or i j =>
    have hi : i < n + 2 + s := hw i (by simp [Gate.wires])
    have hj : j < n + 2 + s := hw j (by simp [Gate.wires])
    exact ⟨(1, ⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
  | not i =>
    have hi : i < n + 2 + s := hw i (by simp [Gate.wires])
    exact ⟨(2, ⟨i, hi⟩, ⟨0, by omega⟩), rfl⟩

private theorem exists_code_of_valid {n s : ℕ} (C : Circuit)
    (hv : C.Valid n) (hlen : C.gates.length ≤ s) :
    ∃ code : CircuitCode n s, decodeCircuit code = C := by
  have hfn : ∀ i : Fin s, ∃ gc : GateCode n s,
      ∀ h : i.val < C.gates.length, decodeGate gc = C.gates[i.val] := by
    intro i
    by_cases h : i.val < C.gates.length
    · have hw : ∀ w ∈ C.gates[i.val].wires, w < n + 2 + s := fun w hw' =>
        lt_of_lt_of_le (hv.1 ⟨i.val, h⟩ w hw') (by omega)
      obtain ⟨gc, hgc⟩ := encode_gate_exists C.gates[i.val] hw
      exact ⟨gc, fun _ => hgc⟩
    · exact ⟨(0, ⟨0, by omega⟩, ⟨0, by omega⟩), fun h' => absurd h' h⟩
  choose fn hfn using hfn
  have hout : C.out < n + 2 + s := lt_of_lt_of_le hv.2 (by omega)
  refine ⟨(⟨C.gates.length, by omega⟩, fn, ⟨C.out, hout⟩), ?_⟩
  cases C with
  | mk gates out =>
    simp only at hlen
    simp only [decodeCircuit, Circuit.mk.injEq, and_true]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take, List.length_finRange]; omega
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_take, List.getElem_finRange]
      exact hfn ⟨i, lt_of_lt_of_le h2 hlen⟩ h2

private theorem linear_le_two_pow (m : ℕ) (hm : 8 ≤ m) :
    4 * m + 5 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

private theorem card_circuitCode_lt (n : ℕ) (hn : 32 ≤ n) :
    Fintype.card (CircuitCode n (2 ^ (n / 4))) < 2 ^ (2 ^ n) := by
  set m := n / 4 with hm_def
  have hm : 8 ≤ m := by omega
  have h4m : 4 * m ≤ n := by omega
  have hn_le : n ≤ 4 * m + 3 := by omega
  have hlin : 4 * m + 5 ≤ 2 ^ m := linear_le_two_pow m hm
  have hs_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h1 : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
  have h2 : n + 2 + 2 ^ m ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
  have hgate : 3 * (n + 2 + 2 ^ m) ^ 2 ≤ 2 ^ (2 * m + 4) := by
    calc
      3 * (n + 2 + 2 ^ m) ^ 2 ≤ 4 * (2 ^ (m + 1)) ^ 2 :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left h2 2)
      _ = 2 ^ 2 * 2 ^ (2 * m + 2) := by
        rw [← pow_mul]; ring_nf
      _ = 2 ^ (2 * m + 4) := by rw [← pow_add]; ring_nf
  have hcard : Fintype.card (CircuitCode n (2 ^ m)) ≤
      2 ^ ((2 * m + 4) * 2 ^ m + (2 * m + 2)) := by
    simp only [CircuitCode, GateCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    calc
      (2 ^ m + 1) * ((3 * ((n + 2 + 2 ^ m) * (n + 2 + 2 ^ m))) ^ 2 ^ m * (n + 2 + 2 ^ m))
        = (3 * (n + 2 + 2 ^ m) ^ 2) ^ 2 ^ m * ((2 ^ m + 1) * (n + 2 + 2 ^ m)) := by ring
      _ ≤ (2 ^ (2 * m + 4)) ^ 2 ^ m * (2 ^ (m + 1) * 2 ^ (m + 1)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hgate _) (Nat.mul_le_mul h1 h2)
      _ = 2 ^ ((2 * m + 4) * 2 ^ m + (2 * m + 2)) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
  have hexp : (2 * m + 4) * 2 ^ m + (2 * m + 2) < 2 ^ (4 * m) := by
    have hsplit : 2 ^ (4 * m) = 2 ^ (3 * m) * 2 ^ m := by rw [← pow_add]; ring_nf
    rw [hsplit]
    have h2m_lt : 2 * m + 6 < 2 ^ (3 * m) := by
      calc
        2 * m + 6 < 4 * m + 5 := by omega
        _ ≤ 2 ^ m := hlin
        _ ≤ 2 ^ (3 * m) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      (2 * m + 4) * 2 ^ m + (2 * m + 2) ≤ (2 * m + 4) * 2 ^ m + 2 ^ m := by omega
      _ = (2 * m + 5) * 2 ^ m := by ring
      _ < 2 ^ (3 * m) * 2 ^ m := Nat.mul_lt_mul_of_pos_right (by omega) hs_pos
  calc
    Fintype.card (CircuitCode n (2 ^ m))
      ≤ 2 ^ ((2 * m + 4) * 2 ^ m + (2 * m + 2)) := hcard
    _ < 2 ^ (2 ^ (4 * m)) := Nat.pow_lt_pow_right (by decide) hexp
    _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h4m)

private theorem exists_hard_fn (n : ℕ) (hn : 32 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool,
      ∀ C : Circuit, C.Valid n → C.gates.length ≤ 2 ^ (n / 4) →
        ∃ x : Fin n → Bool, C.eval (List.ofFn x) ≠ f x := by
  let evalCode : CircuitCode n (2 ^ (n / 4)) → ((Fin n → Bool) → Bool) :=
    fun code x => (decodeCircuit code).eval (List.ofFn x)
  have hlt : (Finset.univ.image evalCode).card < (Finset.univ : Finset ((Fin n → Bool) → Bool)).card := by
    calc
      (Finset.univ.image evalCode).card ≤ (Finset.univ : Finset (CircuitCode n (2 ^ (n / 4)))).card :=
        Finset.card_image_le
      _ = Fintype.card (CircuitCode n (2 ^ (n / 4))) := Finset.card_univ
      _ < 2 ^ (2 ^ n) := card_circuitCode_lt n hn
      _ = Fintype.card ((Fin n → Bool) → Bool) := by
        simp [Fintype.card_bool, Fintype.card_fin]
      _ = (Finset.univ : Finset ((Fin n → Bool) → Bool)).card := Finset.card_univ.symm
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨f, fun C hv hlen => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨code, hcode⟩ := exists_code_of_valid C hv hlen
  apply hf
  refine Finset.mem_image.mpr ⟨code, Finset.mem_univ _, ?_⟩
  funext x
  change (decodeCircuit code).eval (List.ofFn x) = f x
  rw [hcode]
  exact hcon x

private noncomputable def hardFn (n : ℕ) (hn : 32 ≤ n) : (Fin n → Bool) → Bool :=
  Classical.choose (exists_hard_fn n hn)

private theorem hardFn_spec (n : ℕ) (hn : 32 ≤ n) (C : Circuit)
    (hv : C.Valid n) (hlen : C.gates.length ≤ 2 ^ (n / 4)) :
    ∃ x : Fin n → Bool, C.eval (List.ofFn x) ≠ hardFn n hn x :=
  Classical.choose_spec (exists_hard_fn n hn) C hv hlen

private def hardLang (x : List Bool) : Prop :=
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

private theorem poly_le_exp_pow (t : ℕ) (ht : 8 ≤ t) :
    t + t * (t + 3) < 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    have hmul : k * k ≥ 8 * k := Nat.mul_le_mul_right k hk
    nlinarith

private theorem exists_hard_lang :
    ∃ L : List Bool → Prop,
      ∀ c k N : ℕ, ∃ n ≥ N, ∀ C : Circuit, C.Decides L n → c * (n + 1) ^ k < C.gates.length := by
  refine ⟨hardLang, fun c k N => ?_⟩
  let t := c + k + N + 8
  let m := 2 ^ t
  let n := 4 * m
  have ht : 8 ≤ t := by omega
  have hm_ge : t ≤ m := (Nat.lt_two_pow_self (n := t)).le
  have hn_ge_N : N ≤ n := by omega
  have hn_ge_32 : 32 ≤ n := by omega
  have hdiv : n / 4 = m := by omega
  have hbound : c * (n + 1) ^ k ≤ 2 ^ m := by
    have hc : c ≤ 2 ^ t := by omega
    have hnp1 : n + 1 ≤ 2 ^ (t + 3) := by
      have : 4 * m + 1 ≤ 8 * m := by omega
      calc
        n + 1 ≤ 8 * m := this
        _ = 2 ^ 3 * 2 ^ t := by norm_num [m]
        _ = 2 ^ (t + 3) := by rw [← pow_add]; ring_nf
    calc
      c * (n + 1) ^ k ≤ 2 ^ t * (2 ^ (t + 3)) ^ k :=
        Nat.mul_le_mul hc (Nat.pow_le_pow_left hnp1 k)
      _ = 2 ^ (t + k * (t + 3)) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ (t + t * (t + 3)) := Nat.pow_le_pow_right (by decide) (by
        exact Nat.add_le_add_left (Nat.mul_le_mul_right (t + 3) (by omega)) t)
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (poly_le_exp_pow t ht).le
  refine ⟨n, hn_ge_N, fun C hdec => ?_⟩
  by_contra hcon
  have hlen : C.gates.length ≤ 2 ^ (n / 4) := by
    rw [hdiv]
    exact (Nat.le_of_not_lt hcon).trans hbound
  obtain ⟨x, hx⟩ := hardFn_spec n hn_ge_32 C hdec.1 hlen
  have hiff := hdec.2 (List.ofFn x) (by simp)
  rw [hardLang_ofFn hn_ge_32 x] at hiff
  apply hx
  exact Bool.eq_iff_iff.mpr hiff

theorem OMA.solution : OMA.R_np_not_in_ppoly_R1.H1 :=
  ⟨exists_hard_lang, poly_le_add_two_pow⟩
