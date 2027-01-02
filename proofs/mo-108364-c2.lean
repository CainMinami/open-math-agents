import OMAStatements.S_mo_108364_c2
import Mathlib

namespace X4_108364
open OMA.S_mo_108364_c2
open Classical

variable {d n : ℕ}

theorem pos_zero (s : Fin n → Step d) : pos s 0 = 0 := by simp [pos]

theorem pos_succ (s : Fin n → Step d) (k : ℕ) (hk : k < n) : pos s (k + 1) = pos s k + vec (s ⟨k, hk⟩) := by
  have : (Finset.univ.filter fun i : Fin n => i.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n => i.val < k) := by
    ext i; simp [Fin.ext_iff]; omega
  rw [pos, this, Finset.sum_insert (by simp), add_comm]; rfl

theorem sum_vec (e : Step d) : ∑ i, vec e i = if e.2 then 1 else -1 := by simp [vec]

theorem abs_vec (e : Step d) : ∑ i, |vec e i| = 1 := by
  rw [Finset.sum_eq_single e.1]
  · cases h : e.2 <;> simp [vec, h]
  · intro b _ hb; simp [vec, hb]
  · simp

theorem pos_abs (s : Fin n → Step d) : ∀ k ≤ n, ∑ i, |pos s k i| ≤ k := by
  intro k
  induction k with
  | zero => intro _; simp [pos_zero]
  | succ k ih =>
    intro hk
    rw [pos_succ s k hk]
    have h1 : ∑ i, |(pos s k + vec (s ⟨k, hk⟩)) i| ≤ ∑ i, |pos s k i| + ∑ i, |vec (s ⟨k, hk⟩) i| := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ => abs_add_le _ _
    rw [abs_vec] at h1
    have := ih (by omega)
    push_cast; omega

theorem pos_par (s : Fin n → Step d) : ∀ k ≤ n, ∑ i, pos s k i ≡ k [ZMOD 2] := by
  intro k
  induction k with
  | zero => intro _; simp [pos_zero]
  | succ k ih =>
    intro hk
    have h := ih (by omega)
    simp only [pos_succ s k hk, Pi.add_apply, Finset.sum_add_distrib, sum_vec]
    unfold Int.ModEq at *
    push_cast
    split_ifs <;> omega

theorem pos_up (s : Fin n → Fin d) : ∀ k ≤ n, ∑ i, pos (fun j => (s j, true)) k i = k := by
  intro k
  induction k with
  | zero => intro _; simp [pos_zero]
  | succ k ih =>
    intro hk
    simp only [pos_succ _ k hk, Pi.add_apply, Finset.sum_add_distrib, sum_vec, ih (by omega)]
    simp

/-- all self-avoiding paths of length `n` -/
noncomputable def A (d n : ℕ) : Finset (Fin n → Step d) := Finset.univ.filter SelfAvoiding

theorem low (d n : ℕ) : d ^ n ≤ (A d n).card := by
  have h : (Finset.univ.image fun (s : Fin n → Fin d) (j : Fin n) => ((s j, true) : Step d)) ⊆ A d n := by
    intro t ht
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j k hj hk hjk => ?_⟩
    have h1 := pos_up s j hj
    have h2 := pos_up s k hk
    rw [hjk, h2] at h1
    exact_mod_cast h1.symm
  have h2 := Finset.card_le_card h
  rw [Finset.card_image_of_injective] at h2
  · simpa using h2
  · intro s t hst
    funext j
    exact congrArg Prod.fst (congrFun hst j)

theorem pos_init (s : Fin (n + 1) → Step d) : ∀ k ≤ n, pos (Fin.init s) k = pos s k := by
  intro k
  induction k with
  | zero => intro _; simp [pos_zero]
  | succ k ih => intro hk; rw [pos_succ _ k hk, pos_succ s k (by omega), ih (by omega)]; rfl

theorem init_mem {s : Fin (n + 1) → Step d} (hs : s ∈ A d (n + 1)) : Fin.init s ∈ A d n := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j k hj hk h => ?_⟩
  rw [pos_init s j hj, pos_init s k hk] at h
  exact (Finset.mem_filter.1 hs).2 j k (by omega) (by omega) h

theorem no_rev {s : Fin (n + 2) → Step d} (hs : s ∈ A d (n + 2)) :
    s (Fin.last _) ≠ ((Fin.init s (Fin.last n)).1, !(Fin.init s (Fin.last n)).2) := by
  intro h
  have h1 := pos_succ s n (by omega)
  have h2 := pos_succ s (n + 1) (by omega)
  have h3 : s ⟨n + 1, by omega⟩ = ((s ⟨n, by omega⟩).1, !(s ⟨n, by omega⟩).2) := h
  have h4 : pos s (n + 1 + 1) = pos s n := by
    rw [h2, h1, h3, add_assoc]
    have : vec (s ⟨n, by omega⟩) + vec ((s ⟨n, by omega⟩).1, !(s ⟨n, by omega⟩).2) = 0 := by
      cases h5 : (s ⟨n, by omega⟩).2 <;> simp [vec, h5, ← Pi.single_add]
    rw [this, add_zero]
  have := (Finset.mem_filter.1 hs).2 _ _ (by omega) (by omega) h4
  omega

theorem up (d : ℕ) : ∀ n, (A d (n + 1)).card ≤ 2 * d * (2 * d - 1) ^ n := by
  intro n
  induction n with
  | zero =>
    refine (Finset.card_le_univ _).trans ?_
    simp [mul_comm]
  | succ n ih =>
    have h := Finset.card_le_mul_card_image (f := Fin.init (α := fun _ => Step d)) (A d (n + 2)) (2 * d - 1) ?_
    · have h2 : (A d (n + 2)).image (Fin.init (α := fun _ => Step d)) ⊆ A d (n + 1) := by
        intro t ht
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
        exact init_mem hs
      calc (A d (n + 2)).card ≤ (2 * d - 1) * _ := h
        _ ≤ (2 * d - 1) * (2 * d * (2 * d - 1) ^ n) := by gcongr; exact (Finset.card_le_card h2).trans ih
        _ = _ := by ring
    · intro t _
      have h3 : ((Finset.univ : Finset (Step d)).erase ((t (Fin.last n)).1, !(t (Fin.last n)).2)).card = 2 * d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp [mul_comm]
      rw [← h3]
      refine Finset.card_le_card_of_injOn (fun s => s (Fin.last _)) ?_ ?_
      · intro s hs
        obtain ⟨hs1, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hs)
        exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨no_rev hs1, Finset.mem_univ _⟩)
      · intro s hs s' hs' hss
        have e1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2
        have e2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hs')).2
        rw [← Fin.snoc_init_self s, ← Fin.snoc_init_self s', e1, e2]
        exact congrArg _ hss

end X4_108364

open X4_108364 OMA.S_mo_108364_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_108364_c2.main := by
  classical
  intro d n
  have hP : ∀ x : Fin d → ℤ, P d x n = ((A d n).filter fun s => pos s n = x).card := by
    intro x; rw [P, A, Finset.filter_filter]
  refine ⟨fun x hx => ?_, fun hn x => ?_, ?_⟩
  · rw [hP] at hx
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hx)
    obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hs
    exact ⟨pos_abs s n le_rfl, pos_par s n le_rfl⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [hP]
    exact (Finset.card_filter_le _ _).trans (up d m)
  · let box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n
    have hbox : box.card = (2 * n + 1) ^ d := by
      simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; omega
    have hmem : ∀ s ∈ A d n, pos s n ∈ box := by
      intro s _
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_)
      exact (Finset.single_le_sum (f := fun i => |pos s n i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
        (pos_abs s n le_rfl)
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun s => pos s n) (s := A d n) (t := box) hmem
    have hne : box.Nonempty := Finset.card_pos.1 (by rw [hbox]; positivity)
    obtain ⟨x, -, hx⟩ := Finset.exists_max_image box (fun x => P d x n) hne
    refine ⟨x, ?_⟩
    have h1 : d ^ n ≤ (2 * n + 1) ^ d * P d x n := by
      refine (low d n).trans ?_
      rw [hsum, ← hbox, ← smul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun y hy => ?_
      rw [← hP]; exact hx y hy
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast h1
