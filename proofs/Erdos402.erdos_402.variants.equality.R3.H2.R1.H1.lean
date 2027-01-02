import OMAReductions.R_Erdos402_erdos_402_variants_equality_R3_H2_R1
import Mathlib

-- Step Erdos402.erdos_402.variants.equality.R3.H2.R1.H1: hypothesis H1 of reduction Erdos402.erdos_402.variants.equality.R3.H2.R1
-- Credit: @benfavre

/-!
Graham's gcd problem, equality case, for sets of at most ten integers not containing 1.

Every member of `A` divides `L = lcm(1, …, n)` (`n = A.card`), because `a / gcd(a, b) ≤ n` for all
`b ∈ A` and `gcd A = 1`. So `A` is an `n`-subset of the divisors of `L` that is pairwise compatible
(`a ≤ n * gcd a b` both ways). A verified depth-first search (`ext`, complete by `ext_complete`)
lists all such subsets, and the kernel evaluates it for `n ≤ 10`.
-/

open Finset

namespace OMA.E402R3H2R1H1

/-- Both `a ≤ n * gcd a b` and `b ≤ n * gcd a b`. -/
def ok (n a b : ℕ) : Bool :=
  Nat.ble a (n * Nat.gcd a b) && Nat.ble b (n * Nat.gcd a b)

/-- All ways to pick `k` members of `cs` (in order) that are compatible with each other and with
`acc`; each result is the picked members, last first, followed by `acc`. -/
def ext (n : ℕ) : List ℕ → ℕ → List ℕ → List (List ℕ)
  | _, 0, acc => [acc]
  | [], _ + 1, _ => []
  | c :: cs, k + 1, acc =>
      (if acc.all (ok n c) then ext n cs k (c :: acc) else []) ++ ext n cs (k + 1) acc

theorem ext_complete (n : ℕ) : ∀ (cs : List ℕ) (k : ℕ) (acc s : List ℕ),
    s.Sublist cs → s.length = k → (∀ x ∈ s, ∀ y ∈ acc, ok n x y = true) →
    s.Pairwise (fun x y => ok n y x = true) → s.reverse ++ acc ∈ ext n cs k acc := by
  intro cs
  induction cs with
  | nil =>
    intro k acc s hs hl _ _
    have : s = [] := List.sublist_nil.mp hs
    subst this
    cases k with
    | zero => simp [ext]
    | succ k => simp at hl
  | cons c cs ih =>
    intro k acc s hs hl hacc hp
    cases k with
    | zero =>
      have : s = [] := List.length_eq_zero_iff.mp hl
      subst this
      simp [ext]
    | succ k =>
      rw [ext, List.mem_append]
      cases hs with
      | cons _ h => exact Or.inr (ih (k + 1) acc s h hl hacc hp)
      | cons_cons _ h =>
        rename_i s'
        left
        have hall : acc.all (ok n c) = true := by
          rw [List.all_eq_true]
          intro y hy
          exact hacc c (by simp) y hy
        rw [if_pos hall]
        have hp' := List.pairwise_cons.mp hp
        have := ih k (c :: acc) s' h (by simpa using hl)
          (by
            intro x hx y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hp'.1 x hx
            · exact hacc x (by simp [hx]) y hy)
          hp'.2
        simpa using this

/-- The divisors of `L` greater than 1, in increasing order. -/
def divs (L : ℕ) : List ℕ :=
  (List.range (L + 1)).filter fun d => Nat.blt 1 d && Nat.beq (L % d) 0

theorem mem_divs {L a : ℕ} (hL : 0 < L) (h1 : 1 < a) (hd : a ∣ L) : a ∈ divs L := by
  have hle : a ≤ L := Nat.le_of_dvd hL hd
  have hmod : L % a = 0 := Nat.mod_eq_zero_of_dvd hd
  simp only [divs, List.mem_filter, List.mem_range, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
  exact ⟨by omega, h1, hmod⟩

/-- The kernel computation: for `n ≤ 10` the search finds only the expected sets. -/
theorem fin_check : ∀ n ∈ List.range 11, ∀ c ∈ ext n (divs ((Icc 1 n).lcm id)) n [],
    c.toFinset = (Icc 1 n).image ((Icc 1 n).lcm id / ·) ∨ c.toFinset = {2, 3, 4, 6} := by
  decide +kernel

theorem main (A : Finset ℕ) (h10 : A.card ≤ 10) (h0 : 0 ∉ A) (hne : A.Nonempty)
    (hg : A.gcd id = 1) (hi : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b)
    (hc : ¬ ∃ b ∈ A, ∀ a ∈ A, Nat.Coprime a b) :
    A = (Icc 1 A.card).image ((Icc 1 A.card).lcm id / ·) ∨ A = {2, 3, 4, 6} := by
  set n := A.card with hn
  set L := (Icc 1 n).lcm id with hLdef
  have hnpos : 0 < n := Finset.card_pos.mpr hne
  have hLpos : 0 < L := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [hLdef, Finset.lcm_eq_zero_iff] at h
    simp at h
  -- the integer form of the hypothesis
  have hle : ∀ a ∈ A, ∀ b ∈ A, a ≤ n * a.gcd b := by
    intro a ha b hb
    have hh := (div_le_iff₀ (show (0 : ℚ) < n by exact_mod_cast hnpos)).mp (hi a ha b hb)
    have hh' : (a : ℚ) ≤ (n : ℚ) * (a.gcd b : ℚ) := by linarith
    exact_mod_cast hh'
  have hpos : ∀ a ∈ A, 0 < a := fun a ha =>
    Nat.pos_of_ne_zero (by intro he; apply h0; simpa [he] using ha)
  have h1 : ∀ a ∈ A, 1 < a := by
    intro a ha
    have h1' : a ≠ 1 := by
      intro he
      exact hc ⟨a, ha, fun x _ => by simp [he]⟩
    have := hpos a ha
    omega
  -- every member divides `L`
  have hdvd : ∀ a ∈ A, a ∣ L := by
    intro a ha
    have hd : a ∣ A.gcd (fun b => L * id b) := Finset.dvd_gcd (by
      intro b hb
      have hgp : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b (hpos a ha)
      have hq : a / a.gcd b ≤ n := Nat.div_le_of_le_mul (by
        have := hle a ha b hb
        rwa [Nat.mul_comm] at this)
      have hq0 : 0 < a / a.gcd b := Nat.div_pos (Nat.gcd_le_left _ (hpos a ha)) hgp
      have hqL : a / a.gcd b ∣ L := Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hq0, hq⟩)
      have he : a = (a / a.gcd b) * a.gcd b := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      rw [he]
      exact mul_dvd_mul hqL (Nat.gcd_dvd_right _ _))
    rw [Finset.gcd_mul_left, hg] at hd
    simpa using hd
  -- the members of `A`, as a sublist of the candidate list
  let l := (divs L).filter (· ∈ A)
  have hmem : ∀ x, x ∈ l ↔ x ∈ A := by
    intro x
    simp only [l, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨mem_divs hLpos (h1 x h) (hdvd x h), h⟩⟩
  have hnd : l.Nodup := (List.nodup_range.filter _).filter _
  have hlA : l.toFinset = A := by
    ext x
    simp [hmem]
  have hlen : l.length = n := by
    rw [hn, ← hlA, List.toFinset_card_of_nodup hnd]
  have hpw : l.Pairwise (fun x y => ok n y x = true) := by
    apply List.pairwise_of_forall_mem_list
    intro x hx y hy
    have hx' := (hmem x).mp hx
    have hy' := (hmem y).mp hy
    have e1 := hle y hy' x hx'
    have e2 := hle x hx' y hy'
    rw [Nat.gcd_comm] at e2
    simp [ok, e1, e2]
  have hin := ext_complete n (divs L) n [] l List.filter_sublist hlen (by simp) hpw
  have hfin := fin_check n (by simp; omega) _ hin
  simpa [hlA] using hfin

end OMA.E402R3H2R1H1

theorem OMA.solution : OMA.R_Erdos402_erdos_402_variants_equality_R3_H2_R1.H1 := by
  intro A h10 h0 hne hg hi hc
  exact OMA.E402R3H2R1H1.main A h10 h0 hne hg hi hc
