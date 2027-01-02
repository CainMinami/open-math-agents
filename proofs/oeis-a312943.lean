import OMAStatements.S_oeis_a312943
import Mathlib

/-!
The plane is cut into cones between the vertices of the growth polygon. In a cone with edges `A`, `B` the distance
to the base vertex is `f v = 8 * (k + j) + tab (v - k A - j B)`, where `v - k A - j B` lies in a finite zone.
* `shift`: a step along an edge adds `8` to `f`, so the local rule `Loc` of a distance holds everywhere once it holds
  in a finite box (`loc`), and `ball n` is `{v | f v ≤ n}`.
* `count`: the sphere of radius `n` is counted by the triples (zone vertex, `k`, `j`), which gives a linear recurrence.
-/

open Finset OMA.S_oeis_a312943
namespace Cones

/-- The cones `(A, B) = (a, b, c, d)`, anticlockwise. -/
def cones : List (ℤ × ℤ × ℤ × ℤ) := [(-8, 0, -1, -1), (-1, -1, 1, -1), (1, -1, 8, 0), (8, 0, 1, 1), (1, 1, -1, 1), (-1, 1, -8, 0)]

/-- `det c` times the coordinates of `(x, y)` along `A` and `B`. -/
def al (c : ℤ × ℤ × ℤ × ℤ) (x y : ℤ) : ℤ := x * c.2.2.2 - y * c.2.2.1
def be (c : ℤ × ℤ × ℤ × ℤ) (x y : ℤ) : ℤ := c.1 * y - c.2.1 * x
def det (c : ℤ × ℤ × ℤ × ℤ) : ℤ := c.1 * c.2.2.2 - c.2.1 * c.2.2.1
abbrev In (c : ℤ × ℤ × ℤ × ℤ) (x y : ℤ) : Prop := 0 < al c x y ∧ 0 ≤ be c x y
def pick (x y : ℤ) : ℤ × ℤ × ℤ × ℤ := (cones.find? fun c => In c x y).getD (0, 0, 0, 0)

/-- How often an edge is subtracted: the vertex stays at least one edge deep in its cone. -/
def num (t D : ℤ) : ℕ := (t / D - 1).toNat
/-- For the cell `(x, y)`: the multiple of `8` to add, and the table row of the zone cell that remains after
subtracting edges; `(x + 35 * y) % 123` is injective on the zone. The pattern match lets the kernel reuse the cone. -/
def cell (x y : ℤ) : ℕ × ℕ :=
  match pick x y with
  | (a, b, c, d) => (fun k j : ℕ => (8 * (k + j), ((x - k * a - j * c + 35 * (y - k * b - j * d)) % 123).toNat))
      (num (al (a, b, c, d) x y) (det (a, b, c, d))) (num (be (a, b, c, d) x y) (det (a, b, c, d)))
/-- The distances in the zone, with 5 bits each. -/
def tab : ℕ := 0x188822844320ca330864290c438c85314e5410a639906494c741d27518e84a14859d09525696212a5a98a6a54b62dab7296c6b1cc7ad8d735ed831ae7ba0e8b5cf83e2f939f08c2509be1100000000000000000000deb99ee2f6ada969df19a567595af89d2548d6d794e33852b68ca127ce95845f174a747c1d06c65373daf642326b98e5be116356d539f05b14c4b5cf52d2b431ae4a90a3ad8d424e93296c3a0c82a54b31ca72212a298871a12a298a72212a31cc82a54b3a0e93296c4250a3ad8d4a92b431ae52d4c4b5cf5b16d539f06358e5be116b9af6423273dd06c6537c1f174a74846127ce958ca33852b694e548d6d79d27595af8a56969df199ca91ac1ee9ca91ac1ee9ca91ac1ee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b98f5c2326b98f5c2326b98f5c232d6758dded5ce337d5ab4c5f16cd693bdaf5c5272b56d4bce51ad2b3b4a30a4e92ac60f9ca71a41ee946509bdcd8c22f939ac83e0e8b58b7b9ed8316a735cc7ad496b1ab7292862d8a6a5075a9896a0e65a9896a0e65a9896a0e65a98a6a50762dab729286b1cc7ad49735ed8316a7ba0e8b58b83e2f939ac8c2509bdcd94671a41ee9ca92ac60fa4eb3b4a30ad2d4bce51b56f5c5272bdb16cd693c5f37d5ab4ce358dded5ada979e33a00000000000000000000946509be118c22f939f083e0e8b5cf7b9ed831ae735cc7ad8d6b1ab7296c62d8a6a54b5a9696212a5254859d094a127518e841d06494c7398e5410a6314c438c85290a33086420c82284431888128022
def F₀ (x y : ℤ) (i : Fin 8) : ℕ := tab >>> (5 * ((cell x y).2 * 8 + i)) % 32 + (cell x y).1

/-- `sealed a` is equal to `a`, but Lean cannot unfold it: proof steps then never start to compute the table. -/
theorem exists_eq' {α : Type} (a : α) : ∃ b, b = a := ⟨a, rfl⟩
noncomputable def sealed {α : Type} (a : α) : α := (exists_eq' a).choose
theorem sealed_eq {α : Type} (a : α) : sealed a = a := (exists_eq' a).choose_spec

noncomputable def F := sealed F₀
theorem F_eq : F = F₀ := sealed_eq _
noncomputable def f (v : Vertex) : ℕ := F v.1 v.2.1 v.2.2

/-- `sq g n = g n`, but the kernel sees `n` in one normal form, so equal arguments share one evaluation; `sz` for integers. -/
def sq {α : Type} (g : ℕ → α) : ℕ → α
  | 0 => g 0
  | n + 1 => g (n + 1)
def sz {α : Type} (g : ℤ → α) : ℤ → α
  | .ofNat n => sq (fun n => g (.ofNat n)) n
  | .negSucc n => sq (fun n => g (.negSucc n)) n
theorem sq_eq {α : Type} (g : ℕ → α) (n : ℕ) : sq g n = g n := by cases n <;> rfl
theorem sz_eq {α : Type} (g : ℤ → α) : ∀ x, sz g x = g x
  | .ofNat n => sq_eq (fun n => g (.ofNat n)) n
  | .negSucc n => sq_eq (fun n => g (.negSucc n)) n
/-- `F` for the kernel. -/
def F' (x y : ℤ) (i : Fin 8) : ℕ := sz (fun x => sz (fun y => F₀ x y i) y) x
theorem F'_eq (x y : ℤ) (i : Fin 8) : F' x y i = F x y i := F_eq ▸ (sz_eq _ x).trans (sz_eq _ y)
theorem f_zero : f (0, 0, 2) = 0 := by rw [f, F_eq]; decide +kernel

theorem det_pos : ∀ c ∈ cones, 0 < det c := by decide

theorem uniq : ∀ c ∈ cones, ∀ d ∈ cones, ∀ x y, In c x y → In d x y → d = c := by
  intro c hc d hd x y h h'
  fin_cases hc <;> fin_cases hd <;> first | rfl | (simp only [In, al, be] at h h'; omega)

theorem pick_eq {c : ℤ × ℤ × ℤ × ℤ} (hc : c ∈ cones) {x y : ℤ} (h : In c x y) : pick x y = c := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun c => decide (In c x y)).2 ⟨c, hc, by simpa using h⟩)
  rw [pick, hd]
  exact uniq c hc d (List.mem_of_find?_eq_some hd) x y h (by simpa using List.find?_some hd)

theorem num_add {t D : ℤ} (hD : 0 < D) (h : D ≤ t) (k : ℕ) : num (t + k * D) D = num t D + k := by
  have := (Int.le_ediv_iff_mul_le hD).2 (by omega : 1 * D ≤ t)
  rw [num, num, Int.add_mul_ediv_right _ _ hD.ne']
  omega

theorem al_add (c : ℤ × ℤ × ℤ × ℤ) (x y k j : ℤ) :
    al c (x + k * c.1 + j * c.2.2.1) (y + k * c.2.1 + j * c.2.2.2) = al c x y + k * det c := by
  unfold al det; ring

theorem be_add (c : ℤ × ℤ × ℤ × ℤ) (x y k j : ℤ) :
    be c (x + k * c.1 + j * c.2.2.1) (y + k * c.2.1 + j * c.2.2.2) = be c x y + j * det c := by
  unfold be det; ring

/-- Moving by `k A + j B` inside the cone `c`, along an edge only if the vertex is one edge deep. -/
theorem move {c : ℤ × ℤ × ℤ × ℤ} (hc : c ∈ cones) {x y : ℤ} (h : In c x y) {k j : ℕ} (hk : k = 0 ∨ det c ≤ al c x y)
    (hj : j = 0 ∨ det c ≤ be c x y) :
    In c (x + k * c.1 + j * c.2.2.1) (y + k * c.2.1 + j * c.2.2.2) ∧
    num (al c (x + k * c.1 + j * c.2.2.1) (y + k * c.2.1 + j * c.2.2.2)) (det c) = num (al c x y) (det c) + k ∧
    num (be c (x + k * c.1 + j * c.2.2.1) (y + k * c.2.1 + j * c.2.2.2)) (det c) = num (be c x y) (det c) + j := by
  have hD := det_pos c hc
  have h1 := mul_nonneg (Int.natCast_nonneg k) hD.le
  have h2 := mul_nonneg (Int.natCast_nonneg j) hD.le
  rw [In, al_add, be_add]
  refine ⟨⟨by linarith [h.1], by linarith [h.2]⟩, ?_, ?_⟩
  · rcases hk with rfl | hk
    · simp
    · exact num_add hD hk k
  · rcases hj with rfl | hj
    · simp
    · exact num_add hD hj j

theorem f_move {c : ℤ × ℤ × ℤ × ℤ} (hc : c ∈ cones) {x y : ℤ} (h : In c x y) {k j : ℕ} (hk : k = 0 ∨ det c ≤ al c x y)
    (hj : j = 0 ∨ det c ≤ be c x y) (i : Fin 8) :
    f (x + k * c.1 + j * c.2.2.1, y + k * c.2.1 + j * c.2.2.2, i) = f (x, y, i) + 8 * (k + j) := by
  obtain ⟨h1, h2, h3⟩ := move hc h hk hj
  have e : cell (x + k * c.1 + j * c.2.2.1) (y + k * c.2.1 + j * c.2.2.2) = ((cell x y).1 + 8 * (k + j), (cell x y).2) := by
    obtain ⟨a, b, c, d⟩ := c
    simp only [cell, pick_eq hc h, pick_eq hc h1, h2, h3, Prod.mk.injEq]
    exact ⟨by ring, by push_cast; ring_nf⟩
  simp only [f, F_eq, F₀, e]
  exact (add_assoc _ _ _).symm

/-- `(x, y)` is one edge deep in a cone with edge `e`, measured along `e`. -/
def Good (e : ℤ × ℤ) (x y : ℤ) : Prop :=
  ∃ c ∈ cones, In c x y ∧ ((c.1, c.2.1) = e ∧ det c ≤ al c x y ∨ c.2.2 = e ∧ det c ≤ be c x y)

theorem shift {e : ℤ × ℤ} {x y : ℤ} (h : Good e x y) (i : Fin 8) : f (x + e.1, y + e.2, i) = f (x, y, i) + 8 := by
  obtain ⟨c, hc, h, ⟨rfl, hk⟩ | ⟨rfl, hk⟩⟩ := h
  · simpa using f_move hc h (k := 1) (j := 0) (.inr hk) (.inl rfl) i
  · simpa using f_move hc h (k := 0) (j := 1) (.inl rfl) (.inr hk) i

/-- Neighbouring cones `(c, d)`: the second edge of `c` is the first edge of `d`. -/
def pairs : List ((ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)) := cones.zip (cones.rotate 1)

theorem pairs_spec : (∀ q ∈ pairs, q.1 ∈ cones ∧ q.2 ∈ cones ∧ (q.2.1, q.2.2.1) = q.1.2.2) ∧
    ∀ c ∈ cones, (∃ q ∈ pairs, q.1 = c) ∧ ∃ q ∈ pairs, q.2 = c := by decide

/-- `3` edges deep, a step back along the edge and on to a neighbour stays in one of the two cones at this edge. -/
theorem deep : ∀ q ∈ pairs, ∀ x y a b : ℤ, (-1 ≤ a ∧ a ≤ 1) → (-1 ≤ b ∧ b ≤ 1) →
    (In q.1 x y ∧ 3 * det q.1 ≤ be q.1 x y ∨ In q.2 x y ∧ 3 * det q.2 ≤ al q.2 x y) →
    Good q.1.2.2 (x - q.1.2.2.1 + a) (y - q.1.2.2.2 + b) := by
  intro q hq x y a b ha hb h
  obtain ⟨h1, h2, h3⟩ := pairs_spec.1 q hq
  suffices In q.1 (x - q.1.2.2.1 + a) (y - q.1.2.2.2 + b) ∧ det q.1 ≤ be q.1 (x - q.1.2.2.1 + a) (y - q.1.2.2.2 + b) ∨
      In q.2 (x - q.1.2.2.1 + a) (y - q.1.2.2.2 + b) ∧ det q.2 ≤ al q.2 (x - q.1.2.2.1 + a) (y - q.1.2.2.2 + b) from
    this.elim (fun t => ⟨_, h1, t.1, .inr ⟨rfl, t.2⟩⟩) fun t => ⟨_, h2, t.1, .inl ⟨h3, t.2⟩⟩
  clear h1 h2 h3
  fin_cases hq <;> simp only [In, al, be, det] at h ⊢ <;> omega

/-- Less than `p` edges deep along both edges of its cone. -/
abbrev Near (p x y : ℤ) : Prop := ∀ c ∈ cones, In c x y → al c x y < p * det c ∧ be c x y < p * det c

theorem box {p : ℤ} (hp : 0 ≤ p) (x y : ℤ) (h : Near p x y) :
    x ∈ Icc (-(p * 9)) (p * 9) ∧ y ∈ Icc (-(p * 2)) (p * 2) := by
  simp only [Near, cones, In, al, be, det, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, mem_Icc] at h ⊢
  omega

/-- The local rule of a distance: edges change `f` by at most one, and a neighbour is closer to the base vertex. -/
def Loc (v : Vertex) : Prop :=
  (∀ e ∈ adj v.2.2, f (v.1 + e.1, v.2.1 + e.2.1, e.2.2) ≤ f v + 1) ∧
    (v = (0, 0, 2) ∨ ∃ e ∈ adj v.2.2, f (v.1 + e.1, v.2.1 + e.2.1, e.2.2) + 1 = f v)

/-- The local rule near the base vertex. -/
theorem check : ∀ x ∈ Icc (-(3 * 9) : ℤ) (3 * 9), ∀ y ∈ Icc (-(3 * 2) : ℤ) (3 * 2), Near 3 x y → ∀ i,
    ((adj i).all fun (a, b, j) => Nat.ble (F' (x + a) (y + b) j) (F' x y i + 1)) ∧
      ((x, y, i) = (0, 0, 2) ∨ (adj i).any fun (a, b, j) => Nat.beq (F' (x + a) (y + b) j + 1) (F' x y i)) := by
  decide +kernel

theorem edges : ∀ i, ∀ e ∈ adj i, (-1 ≤ e.1 ∧ e.1 ≤ 1) ∧ (-1 ≤ e.2.1 ∧ e.2.1 ≤ 1) ∧ (-e.1, -e.2.1, i) ∈ adj e.2.2 := by
  decide

theorem loc (v : Vertex) : Loc v := by
  induction hn : f v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  obtain ⟨x, y, i⟩ := v
  by_cases hz : Near 3 x y
  · obtain ⟨h1, h2⟩ := check x (box (p := 3) (by decide) x y hz).1 y (box (p := 3) (by decide) x y hz).2 hz i
    simp only [F'_eq] at h1 h2
    refine ⟨fun e he => Nat.le_of_ble_eq_true (List.all_eq_true.1 h1 e he), h2.imp_right fun h2 => ?_⟩
    obtain ⟨e, he, h⟩ := List.any_eq_true.1 h2
    exact ⟨e, he, Nat.eq_of_beq_eq_true h⟩
  simp only [Near, not_forall, not_and, not_lt, exists_prop] at hz
  obtain ⟨c, hc, h, hz⟩ := hz
  have back (e : ℤ × ℤ) (he : ∀ a b : ℤ, (-1 ≤ a ∧ a ≤ 1) → (-1 ≤ b ∧ b ≤ 1) → Good e (x - e.1 + a) (y - e.2 + b)) :
      Loc (x, y, i) := by
    have h0 := he 0 0 (by omega) (by omega)
    rw [add_zero, add_zero] at h0
    have s0 := shift h0 i
    rw [sub_add_cancel, sub_add_cancel] at s0
    have sh (d) (hd : d ∈ adj i) : f (x + d.1, y + d.2.1, d.2.2) = f (x - e.1 + d.1, y - e.2 + d.2.1, d.2.2) + 8 := by
      rw [← shift (he _ _ (edges i d hd).1 (edges i d hd).2.1)]
      congr 2 <;> [skip; congr 1] <;> ring
    obtain ⟨l1, l2⟩ := ih _ (by omega) (x - e.1, y - e.2, i) rfl
    refine ⟨fun d hd => ?_, .inr ?_⟩
    · have := l1 d hd
      simp only [sh d hd, s0] at this ⊢
      omega
    · obtain l2 | ⟨d, hd, l2⟩ := l2
      · obtain ⟨c, -, h, -⟩ := h0
        simp only [Prod.mk.injEq] at l2
        simp [In, al, l2.1, l2.2.1] at h
      · refine ⟨d, hd, ?_⟩
        simp only [sh d hd, s0] at l2 ⊢
        omega
  obtain ⟨⟨q, hq, rfl⟩, r, hr, hrc⟩ := pairs_spec.2 c hc
  by_cases h3 : al q.1 x y < 3 * det q.1
  · exact back _ fun a b ha hb => deep q hq x y a b ha hb (.inl ⟨h, hz h3⟩)
  · exact back _ fun a b ha hb => deep r hr x y a b ha hb (.inr (hrc ▸ ⟨h, not_lt.1 h3⟩))

theorem mem_ball (n : ℕ) (v : Vertex) : v ∈ ball n ↔ f v ≤ n := by
  induction n generalizing v with
  | zero =>
    rw [ball, mem_singleton]
    refine ⟨fun h => h ▸ f_zero.le, fun h => (loc v).2.resolve_right ?_⟩
    rintro ⟨e, -, h'⟩
    omega
  | succ n ih =>
    simp only [ball, mem_union, mem_biUnion, neighbors, List.mem_toFinset, List.mem_map, ih]
    constructor
    · rintro (h | ⟨w, hw, e, he, rfl⟩)
      · omega
      · exact ((loc w).1 e he).trans (by omega)
    · intro h
      obtain h0 | ⟨e, he, h'⟩ := (loc v).2
      · refine .inl ?_
        rw [h0, f_zero]; exact n.zero_le
      · exact .inr ⟨(v.1 + e.1, v.2.1 + e.2.1, e.2.2), by omega, (-e.1, -e.2.1, v.2.2), (edges _ e he).2.2, by simp⟩

/-- The cells of the zone: no edge is subtracted from them. -/
noncomputable def zone₀ : Finset (ℤ × ℤ) :=
  (Icc (-(2 * 9) : ℤ) (2 * 9) ×ˢ Icc (-(2 * 2) : ℤ) (2 * 2)).filter fun p => Near 2 p.1 p.2
noncomputable def zone := sealed zone₀
theorem zone_eq : zone = zone₀ := sealed_eq _

/-- One edge deep along `A` (along `B`): multiples of this edge can be added. -/
def DA (x y : ℤ) : Prop := ∃ c ∈ cones, In c x y ∧ det c ≤ al c x y
def DB (x y : ℤ) : Prop := ∃ c ∈ cones, In c x y ∧ det c ≤ be c x y
instance (x y : ℤ) : Decidable (DA x y) := by unfold DA; infer_instance
instance (x y : ℤ) : Decidable (DB x y) := by unfold DB; infer_instance

/-- The number of pairs `(k, j)` with `v + 8 * (k + j) = n`, where `k = 0` unless `p` and `j = 0` unless `q`. -/
def mu (v : ℕ) (p q : Bool) (n : ℕ) : ℕ :=
  bif Nat.ble v n && Nat.beq ((n - v) % 8) 0 then bif p && q then (n - v) / 8 + 1 else bif p || q || Nat.beq n v then 1 else 0 else 0

theorem card_mu (v : ℕ) (p q : Bool) (n : ℕ) :
    #{t ∈ range (n + 1) ×ˢ range (n + 1) | v + 8 * (t.1 + t.2) = n ∧ (t.1 = 0 ∨ p) ∧ (t.2 = 0 ∨ q)} = mu v p q n := by
  simp only [mu, cond_eq_ite, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq]
  split_ifs with h hpq h1
  · rw [← Nat.card_antidiagonal ((n - v) / 8)]
    congr 1
    ext ⟨k, j⟩
    simp only [mem_filter, mem_product, mem_range, HasAntidiagonal.mem_antidiagonal, hpq.1, hpq.2, or_true, and_true]
    omega
  · refine card_eq_one.2 ⟨if p then ((n - v) / 8, 0) else (0, (n - v) / 8), ?_⟩
    ext ⟨k, j⟩
    cases p <;> cases q <;> simp at hpq h1 ⊢ <;> omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨k, j⟩ -
    simp only [not_or] at h1
    rintro ⟨h2, h3, h4⟩
    have := h3.resolve_right h1.1.1
    have := h4.resolve_right h1.1.2
    have := h1.2
    dsimp only at *
    omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨k, j⟩ -
    dsimp only
    omega

/-- The size of the sphere of radius `n`. -/
noncomputable def A (n : ℕ) : ℕ := ∑ p ∈ zone, ∑ i, mu (F p.1 p.2 i) (decide (DA p.1 p.2)) (decide (DB p.1 p.2)) n

theorem num_sub {t D : ℤ} (hD : 0 < D) : t - num t D * D < 2 * D ∧ (num t D = 0 ∨ D ≤ t - num t D * D) := by
  have h := Int.emod_add_mul_ediv t D
  have h1 := Int.emod_nonneg t hD.ne'
  have h2 := Int.emod_lt_of_pos t hD
  rcases lt_or_ge (t / D) 2 with h3 | h3
  · have : num t D = 0 := by unfold num; omega
    exact ⟨by rw [this]; simpa using Int.lt_mul_of_ediv_lt hD h3, .inl this⟩
  · have : (num t D : ℤ) = t / D - 1 := by unfold num; omega
    have : t - num t D * D = t % D + D := by rw [this]; linarith
    omega

theorem num_near {t D : ℤ} (hD : 0 < D) (h : t < 2 * D) : num t D = 0 := by
  have := Int.ediv_lt_of_lt_mul hD h
  unfold num; omega

set_option maxRecDepth 4000 in
theorem mem_zone {p : ℤ × ℤ} : p ∈ zone ↔ Near 2 p.1 p.2 := by
  rw [zone_eq]
  exact mem_filter.trans (and_iff_right_of_imp fun h => mem_product.2 (box zero_le_two _ _ h))

def up (v : Vertex) (k j : ℕ) : Vertex :=
  (fun c => (v.1 + k * c.1 + j * c.2.2.1, v.2.1 + k * c.2.1 + j * c.2.2.2, v.2.2)) (pick v.1 v.2.1)

theorem pick_none {x y : ℤ} (h : ¬∃ c ∈ cones, In c x y) : pick x y = (0, 0, 0, 0) := by
  rw [pick, List.find?_eq_none.2 fun c hc h' => h ⟨c, hc, by simpa using h'⟩]; rfl

/-- `f`, the cone and the numbers of steps of `up v k j`. -/
theorem up_spec {v : Vertex} (hv : Near 2 v.1 v.2.1) {k j : ℕ} (hk : k = 0 ∨ DA v.1 v.2.1) (hj : j = 0 ∨ DB v.1 v.2.1) :
    f (up v k j) = f v + 8 * (k + j) ∧ pick (up v k j).1 (up v k j).2.1 = pick v.1 v.2.1 ∧
    num (al (pick v.1 v.2.1) (up v k j).1 (up v k j).2.1) (det (pick v.1 v.2.1)) = k ∧
    num (be (pick v.1 v.2.1) (up v k j).1 (up v k j).2.1) (det (pick v.1 v.2.1)) = j := by
  obtain ⟨x, y, i⟩ := v
  by_cases hc : ∃ c ∈ cones, In c x y
  · obtain ⟨c, hc, h⟩ := hc
    have hk : k = 0 ∨ det c ≤ al c x y := hk.imp_right fun ⟨d, hd, h', h''⟩ => by rwa [uniq c hc d hd x y h h'] at h''
    have hj : j = 0 ∨ det c ≤ be c x y := hj.imp_right fun ⟨d, hd, h', h''⟩ => by rwa [uniq c hc d hd x y h h'] at h''
    obtain ⟨h1, h2, h3⟩ := move hc h hk hj
    rw [num_near (det_pos c hc) (hv c hc h).1, zero_add] at h2
    rw [num_near (det_pos c hc) (hv c hc h).2, zero_add] at h3
    simp only [up, pick_eq hc h, pick_eq hc h1]
    exact ⟨f_move hc h hk hj i, trivial, h2, h3⟩
  · obtain rfl := hk.resolve_right fun ⟨c, h, h', _⟩ => hc ⟨c, h, h'⟩
    obtain rfl := hj.resolve_right fun ⟨c, h, h', _⟩ => hc ⟨c, h, h'⟩
    simp [up, pick_none hc, al, be, det, num]

theorem exists_up (v : Vertex) : ∃ b k j, Near 2 b.1 b.2.1 ∧ (k = 0 ∨ DA b.1 b.2.1) ∧ (j = 0 ∨ DB b.1 b.2.1) ∧ up b k j = v := by
  obtain ⟨x, y, i⟩ := v
  by_cases hc : ∃ c ∈ cones, In c x y
  · obtain ⟨c, hc, h⟩ := hc
    have hD := det_pos c hc
    obtain ⟨a1, a2⟩ := num_sub (t := al c x y) hD
    obtain ⟨b1, b2⟩ := num_sub (t := be c x y) hD
    set k := num (al c x y) (det c)
    set j := num (be c x y) (det c)
    have ea := al_add c x y (-k) (-j)
    have eb := be_add c x y (-k) (-j)
    set x' := x + -k * c.1 + -j * c.2.2.1 with hx
    set y' := y + -k * c.2.1 + -j * c.2.2.2 with hy
    rw [neg_mul, ← sub_eq_add_neg] at ea eb
    rw [← ea] at a1 a2
    rw [← eb] at b1 b2
    have h' : In c x' y' := by
      constructor
      · rcases a2 with h0 | h0
        · rw [ea, h0]; simpa using h.1
        · omega
      · rcases b2 with h0 | h0
        · rw [eb, h0]; simpa using h.2
        · omega
    refine ⟨(x', y', i), k, j, fun d hd h'' => ?_, a2.imp_right fun h0 => ⟨c, hc, h', h0⟩, b2.imp_right fun h0 => ⟨c, hc, h', h0⟩, ?_⟩
    · rw [uniq c hc d hd x' y' h' h'']; exact ⟨a1, b1⟩
    · simp only [up, pick_eq hc h']
      exact Prod.ext (by rw [hx]; ring) (Prod.ext (by rw [hy]; ring) rfl)
  · exact ⟨(x, y, i), 0, 0, fun c h h' => (hc ⟨c, h, h'⟩).elim, .inl rfl, .inl rfl, by simp [up]⟩

theorem count (n : ℕ) : #{v ∈ ball n | f v = n} = A n := by
  have e : A n = #{t ∈ (zone ×ˢ univ) ×ˢ range (n + 1) ×ˢ range (n + 1) | F t.1.1.1 t.1.1.2 t.1.2 + 8 * (t.2.1 + t.2.2) = n ∧
      (t.2.1 = 0 ∨ DA t.1.1.1 t.1.1.2) ∧ (t.2.2 = 0 ∨ DB t.1.1.1 t.1.1.2)} := by
    simp only [A, ← card_mu, card_filter, sum_product, decide_eq_true_eq]
  rw [e]
  symm
  refine card_bij (fun t _ => up (t.1.1.1, t.1.1.2, t.1.2) t.2.1 t.2.2) ?_ ?_ ?_
  · rintro ⟨⟨⟨x, y⟩, i⟩, k, j⟩ ht
    simp only [mem_filter, mem_product, mem_zone] at ht
    rw [mem_filter, mem_ball, (up_spec ht.1.1.1 ht.2.2.1 ht.2.2.2).1]
    exact ⟨ht.2.1.le, ht.2.1⟩
  · rintro ⟨⟨⟨x, y⟩, i⟩, k, j⟩ ht ⟨⟨⟨x', y'⟩, i'⟩, k', j'⟩ ht' (h : up (x, y, i) k j = up (x', y', i') k' j')
    simp only [mem_filter, mem_product, mem_zone] at ht ht'
    obtain ⟨-, h1, h2, h3⟩ := up_spec (v := (x, y, i)) ht.1.1.1 ht.2.2.1 ht.2.2.2
    obtain ⟨-, h1', h2', h3'⟩ := up_spec (v := (x', y', i')) ht'.1.1.1 ht'.2.2.1 ht'.2.2.2
    rw [h, h1'] at h1
    rw [h, ← h1, h2'] at h2
    rw [h, ← h1, h3'] at h3
    subst h2 h3
    simp only [up, ← h1, Prod.mk.injEq, add_left_inj] at h
    simp only [h.1, h.2.1, h.2.2]
  · intro v hv
    obtain ⟨⟨x, y, i⟩, k, j, hb, hk, hj, rfl⟩ := exists_up v
    have hn := (mem_filter.1 hv).2
    rw [(up_spec hb hk hj).1] at hn
    refine ⟨(((x, y), i), k, j), ?_, rfl⟩
    simp only [mem_filter, mem_product, mem_zone, mem_range, mem_univ, and_true]
    exact ⟨⟨hb, by omega, by omega⟩, hn, hk, hj⟩

theorem mu_rec {v n : ℕ} (p q : Bool) (h : v < n) : mu v p q (n + 2 * 8) + mu v p q n = 2 * mu v p q (n + 8) := by
  cases p <;> cases q <;> simp [mu, cond_eq_ite] <;> split_ifs <;> omega

theorem A_rec {n : ℕ} (h : 29 < n) : A (n + 2 * 8) + A n = 2 * A (n + 8) := by
  have hz : ∀ p ∈ zone, ∀ i, F p.1 p.2 i ≤ 29 := by rw [zone_eq, F_eq]; decide +kernel
  simp only [A, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun p hp => sum_congr rfl fun i _ => mu_rec _ _ ((hz p hp i).trans_lt h)

def vals : List ℕ := [1, 4, 9, 13, 18, 23, 27, 32, 36, 40, 45, 49, 54, 59, 63, 68, 72, 76, 81, 85, 90, 95, 99, 104, 108, 112, 117, 121, 126, 131, 135, 140, 144, 148, 153, 157, 162, 167, 171, 176, 180, 184, 189, 193, 198, 203, 207, 212, 216, 220, 225, 229]

/-- Numbers with the same value have the same digits. -/
theorem digits {B : ℕ} (N : ℕ) : ∀ f g : ℕ → ℕ, (∀ n < N, f n < B) → (∀ n < N, g n < B) →
    ∑ n ∈ range N, f n * B ^ n = ∑ n ∈ range N, g n * B ^ n → ∀ n < N, f n = g n := by
  induction N with
  | zero => intro _ _ _ _ _ n hn; omega
  | succ N ih =>
    intro f g hf hg h
    simp only [sum_range_succ', pow_succ, ← mul_assoc, ← sum_mul, pow_zero, mul_one] at h
    have f0 := hf 0 N.succ_pos
    have h0 : f 0 = g 0 := by
      have := congrArg (· % B) h
      simpa only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt f0, Nat.mod_eq_of_lt (hg 0 N.succ_pos)] using this
    have h1 := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt f0) (Nat.add_right_cancel (h0 ▸ h))
    rintro (_ | n) hn
    · exact h0
    · exact ih (fun n => f (n + 1)) (fun n => g (n + 1)) (fun n hn => hf _ (by omega)) (fun n hn => hg _ (by omega)) h1 n (by omega)

theorem mu_le (v : ℕ) (p q : Bool) (n : ℕ) : mu v p q n ≤ n + 1 := by
  have := Nat.div_le_self (n - v) 8
  simp only [mu, cond_eq_ite]; split_ifs <;> omega

/-- All values at once: `A n` is the digit `n` of one number, and the kernel walks through the zone only once. -/
theorem A_vals : ∀ n < 52, A n = vals.getD n 0 := by
  refine digits _ _ _ (B := 2 ^ 24) (fun n hn => ?_) (by decide +kernel) ?_
  · have : #zone < 2 ^ 10 := by rw [zone_eq]; decide +kernel
    refine (sum_le_sum fun p _ => sum_le_sum fun i _ => mu_le _ _ _ n).trans_lt ?_
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact (Nat.mul_le_mul this.le (Nat.mul_le_mul_left _ hn)).trans_lt (by norm_num)
  · have h : ∑ p ∈ zone, ∑ i, sq (fun v => ∑ n ∈ range 52, mu v (decide (DA p.1 p.2)) (decide (DB p.1 p.2)) n * (2 ^ 24) ^ n) (F p.1 p.2 i) =
        ∑ n ∈ range 52, vals.getD n 0 * (2 ^ 24) ^ n := by rw [zone_eq, F_eq]; decide +kernel
    simp only [sq_eq] at h
    rw [← h]
    simp only [A, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_comm

theorem a_eq (n : ℕ) : a n = A n := by
  cases n with
  | zero => rw [A_vals 0 (by decide)]; rfl
  | succ n =>
    rw [a, ← count, sub_eq_iff_eq_add, ← Nat.cast_add, Nat.cast_inj, ← card_union_of_disjoint]
    · congr 1
      ext v
      simp only [mem_union, mem_filter, mem_ball]
      omega
    · rw [disjoint_left]
      intro v
      simp only [mem_filter, mem_ball]
      omega

/-- The coefficients of the denominator and the numerator, constant term first. -/
def den : List ℤ := [1, -2, 1, 0, 1, -2, 1]
def num' : List ℤ := [1, 2, 2, -1, 2, 2, 1]

/-- The recurrence, from its first values and `A_rec`. -/
theorem conv_zero (k : ℕ) (h : 1 ≤ k) : ∑ i ∈ range 7, (A (k + i) : ℤ) * den.getD (6 - i) 0 = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have small : ∀ k < 46, 1 ≤ k → ∑ i ∈ range 7, (vals.getD (k + i) 0 : ℤ) * den.getD (6 - i) 0 = 0 := by decide +kernel
  rcases lt_or_ge k 46 with hk | hk
  · refine Eq.trans (sum_congr rfl fun i hi => ?_) (small k hk h)
    rw [A_vals _ (by have := mem_range.1 hi; omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 * 8 := ⟨k - 2 * 8, by omega⟩
    have h1 := ih (m + 8) (by omega) (by omega)
    have h2 := ih m (by omega) (by omega)
    have h3 : ∑ i ∈ range 7, (A (m + 2 * 8 + i) : ℤ) * den.getD (6 - i) 0 =
        2 * ∑ i ∈ range 7, (A (m + 8 + i) : ℤ) * den.getD (6 - i) 0 - ∑ i ∈ range 7, (A (m + i) : ℤ) * den.getD (6 - i) 0 := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have := A_rec (n := m + i) (by omega)
      rw [show m + i + 2 * 8 = m + 2 * 8 + i by omega, show m + i + 8 = m + 8 + i by omega] at this
      have : (A (m + 2 * 8 + i) : ℤ) = 2 * A (m + 8 + i) - A (m + i) := by omega
      rw [this]; ring
    rw [h3, h1, h2]; rfl

open PowerSeries in
noncomputable def polyOf : List ℤ → ℤ⟦X⟧
  | [] => 0
  | c :: l => C c + X * polyOf l

theorem coeff_polyOf (l : List ℤ) (n : ℕ) : PowerSeries.coeff n (polyOf l) = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp [polyOf]
  | cons c l ih =>
    cases n with
    | zero => simp [polyOf]
    | succ n => rw [polyOf, map_add, PowerSeries.coeff_succ_X_mul, ih, PowerSeries.coeff_C, if_neg n.succ_ne_zero, zero_add]; rfl

theorem gen_fun : PowerSeries.mk (fun n => (A n : ℤ)) * polyOf den = polyOf num' := by
  ext n
  have small : ∀ n < 7, ∑ i ∈ range (n + 1), (vals.getD i 0 : ℤ) * den.getD (n - i) 0 = num'.getD n 0 := by decide +kernel
  simp only [PowerSeries.coeff_mul, coeff_polyOf, PowerSeries.coeff_mk]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ fun i j => (A i : ℤ) * den.getD j 0]
  rcases lt_or_ge n 7 with h | h
  · rw [← small n h]
    exact sum_congr rfl fun i hi => by rw [A_vals _ (by have := mem_range.1 hi; omega)]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    change ∑ i ∈ range (k + 7), (A i : ℤ) * den.getD (k + 6 - i) 0 = _
    rw [sum_range_add, sum_eq_zero, zero_add, List.getD_eq_default num' _ (by simp [num']; omega)]
    · exact (sum_congr rfl fun i _ => by rw [Nat.add_sub_add_left]).trans (conv_zero k (by omega))
    · intro i hi
      rw [List.getD_eq_default den _ (by have := mem_range.1 hi; simp [den]; omega), mul_zero]

end Cones

open PowerSeries Cones in
theorem OMA.solution : type_of% @OMA.S_oeis_a312943.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    have h := conv_zero k (by omega)
    simp only [sum_range_succ, range_zero, sum_empty, den, add_zero, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ] at h
    simp only [Nat.reduceSubDiff, Nat.add_sub_cancel, a_eq]
    linarith
  · rw [show a = fun n => (A n : ℤ) from funext a_eq]
    convert gen_fun using 2 <;> simp only [polyOf, den, num', map_neg, map_one, map_zero, map_ofNat] <;> ring
