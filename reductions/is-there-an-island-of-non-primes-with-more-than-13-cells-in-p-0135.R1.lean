import OMAStatements.S_is_there_an_island_of_non_primes_with_more_than_13_cells_in_p_0135

-- Credit: @djinyus
-- Source: https://lefttosolve.com/p/is-there-an-island-of-non-primes-with-more-than-13-cells-in-p-0135
-- Credit: Valentin Strach (26-cell shape, first row of formes9_res.txt)
-- Source: https://github.com/ValentinStrach/ulam-spiral-islands/blob/main/data/formes9_res.txt
-- Credit: @V16-git (note #3429046, optional cell and forced progression)

/-!
Translate the shape by (r,r), r positive. Its 18 exterior labels are
4r² + br + c. The first hypothesis asks for simultaneous primes.
The second is a sieve statement at 3, 5, 7, 11, 13. It forces a single
residue of r, making 25 cells composite. The remaining cell (4,10)
can be added if composite or treated as part of the wall if prime.
Both choices have paths to (3,9) decreasing the Manhattan distance.
-/

namespace OMA.R_is_there_an_island_of_non_primes_with_more_than_13_cells_in_p_0135_R1
open OMA.S_is_there_an_island_of_non_primes_with_more_than_13_cells_in_p_0135

def H1 : Prop :=
  ∃ r : ℤ, 0 < r ∧
    ∀ z ∈ ([(78,391),(70,315),(86,473),(62,247),(94,563),(54,187),(102,661),(46,135),(94,561),(38,91),(86,469),(46,131),(78,385),(54,181),(54,183),(70,309),(62,239),(62,241)] : List (ℤ × ℤ)),
      (4*r^2 + z.1*r + z.2).toNat.Prime

def H2 : Prop :=
  ∀ r : ℤ, 0 < r →
    (∀ z ∈ ([(78,391),(70,315),(86,473),(62,247),(94,563),(54,187),(102,661),(46,135),(94,561),(38,91),(86,469),(46,131),(78,385),(54,181),(54,183),(70,309),(62,239),(62,241)] : List (ℤ × ℤ)),
      (4*r^2 + z.1*r + z.2).toNat.Prime) →
    r % 15015 = 1234

lemma adj_iff (p q : ℤ × ℤ) :
    grid.Adj p q ↔ |p.1-q.1| + |p.2-q.2| = 1 := by
  rw [grid, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa only [abs_sub_comm q.1 p.1, abs_sub_comm q.2 p.2] using h
  · intro h
    exact ⟨by rintro rfl; simp at h, Or.inl h⟩

lemma region (r : ℤ) (S W : Finset (ℤ × ℤ))
    (many : 13 < S.card) (root : (3,9) ∈ S)
    (down : ∀ p ∈ S, p ≠ (3,9) → ∃ q ∈ S,
      |p.1-q.1| + |p.2-q.2| = 1 ∧
      (q.1-3).natAbs + (q.2-9).natAbs < (p.1-3).natAbs + (p.2-9).natAbs)
    (rim : ∀ p ∈ S, ∀ q ∈ ({(p.1+1,p.2),(p.1-1,p.2),(p.1,p.2+1),(p.1,p.2-1)} :
      Finset (ℤ × ℤ)), q ∈ S ∨ q ∈ W)
    (inside : ∀ p ∈ S, label ((r,r)+p) ≠ 1 ∧ ¬ (label ((r,r)+p)).Prime)
    (outside : ∀ q ∈ W, (label ((r,r)+q)).Prime) :
    ∃ T : Finset (ℤ × ℤ), 13 < T.card ∧ IsIsland T := by
  let T := S.image (fun p => (r,r)+p)
  have mem (p : ℤ × ℤ) (hp : p ∈ S) : (r,r)+p ∈ T := Finset.mem_image_of_mem _ hp
  have card : T.card = S.card := Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  refine ⟨T, card.symm ▸ many, ?_, ?_, ?_⟩
  · let G := grid.induce (T : Set (ℤ × ℤ))
    let point : ∀ p, p ∈ S → ↥(T : Set (ℤ × ℤ)) := fun p hp => ⟨(r,r)+p, mem p hp⟩
    have reach : ∀ n : ℕ, ∀ p, ∀ hp : p ∈ S,
        (p.1-3).natAbs + (p.2-9).natAbs = n →
        G.Reachable (point (3,9) root) (point p hp) := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro p hp eq
        by_cases h : p = (3,9)
        · subst p
          exact SimpleGraph.Reachable.rfl
        obtain ⟨q,hq,edge,lt⟩ := down p hp h
        apply (ih _ (lt.trans_eq eq) q hq rfl).trans
        apply SimpleGraph.Adj.reachable
        change grid.Adj ((r,r)+q) ((r,r)+p)
        rw [SimpleGraph.adj_comm, adj_iff]
        simpa using edge
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨point (3,9) root, ?_⟩
    rintro ⟨v,hv⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (show v ∈ T from hv)
    exact reach _ p hp rfl
  · intro v hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    exact inside p hp
  · rintro v hv ⟨u,hu,huv⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    let q := v-(r,r)
    have eq : v = (r,r)+q := by dsimp [q]; abel
    rw [eq] at hv huv ⊢
    have edge : |p.1-q.1| + |p.2-q.2| = 1 := by simpa using (adj_iff _ _).mp huv
    have nb : q ∈ ({(p.1+1,p.2),(p.1-1,p.2),(p.1,p.2+1),(p.1,p.2-1)} :
        Finset (ℤ × ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      simp only [abs_eq_max_neg] at edge
      omega
    exact outside q ((rim p hp q nb).resolve_left (fun h => hv (mem q h)))

lemma build (r : ℤ) (S W : List (ℤ × ℤ))
    (many : 13 < S.toFinset.card) (root : (3,9) ∈ S)
    (down : (S.all fun p => p == (3,9) || S.any fun q =>
      decide (|p.1-q.1| + |p.2-q.2| = 1 ∧
        (q.1-3).natAbs + (q.2-9).natAbs < (p.1-3).natAbs + (p.2-9).natAbs)) = true)
    (rim : (S.all fun p => [(p.1+1,p.2),(p.1-1,p.2),(p.1,p.2+1),(p.1,p.2-1)].all
      fun q => S.contains q || W.contains q) = true)
    (inside : ∀ p ∈ S, label ((r,r)+p) ≠ 1 ∧ ¬ (label ((r,r)+p)).Prime)
    (outside : ∀ q ∈ W, (label ((r,r)+q)).Prime) :
    ∃ T : Finset (ℤ × ℤ), 13 < T.card ∧ IsIsland T := by
  refine region r S.toFinset W.toFinset many ?_ ?_ ?_ ?_ ?_
  · simpa only [List.mem_toFinset] using root
  · simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
        List.any_eq_true, decide_eq_true_eq] at down
    intro p hp ne
    obtain ⟨q,hq,eq⟩ := (down p (List.mem_toFinset.mp hp)).resolve_left ne
    exact ⟨q,List.mem_toFinset.mpr hq,eq⟩
  · simpa only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
        List.mem_cons, List.not_mem_nil, or_false, List.all_eq_true, Bool.or_eq_true,
        List.contains_iff_mem] using rim
  · simpa only [List.mem_toFinset] using inside
  · simpa only [List.mem_toFinset] using outside

lemma poly (r : ℤ) (hr : 0 < r) (p : ℤ × ℤ) (hx : 0 ≤ p.1) (hy : 0 ≤ p.2) :
    label ((r,r)+p) =
    (4*r^2 + (8*max p.1 p.2 - 2)*r +
      (4*(max p.1 p.2)^2+1-(if p.1 ≤ p.2 then p.1+p.2 else 3*p.1-p.2))).toNat := by
  rcases p with ⟨x,y⟩
  simp only [label, Prod.fst_add, Prod.snd_add] at *
  rw [abs_of_pos (by omega : 0 < r+x), abs_of_pos (by omega : 0 < r+y)]
  by_cases h : x ≤ y
  · rw [max_eq_right (by omega : r+x ≤ r+y), max_eq_right h, if_neg (by omega),
        if_neg (by omega), if_pos rfl, if_pos h]
    congr 1
    ring
  · rw [max_eq_left (by omega : r+y ≤ r+x), max_eq_left (by omega : y ≤ x), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg h]
    congr 1
    ring

lemma composite (r b c : ℤ) (hr : 0 < r) (sieve : r % 15015 = 1234)
    (hb : 0 ≤ b) (hc : 13 < c) (cert : ∃ d ∈ ([2,3,5,7] : List ℕ),
      (d:ℤ) ∣ 4*1234^2 + b*1234 + c ∧ (d:ℤ) ∣ 15015*b) :
    (4*r^2+b*r+c).toNat ≠ 1 ∧ ¬ (4*r^2+b*r+c).toNat.Prime := by
  obtain ⟨d,hd,h0,h1⟩ := cert
  have large : 13 < 4*r^2+b*r+c := by nlinarith [mul_nonneg hb hr.le]
  have dvd : (d:ℤ) ∣ 60060 := by
    simp at hd
    rcases hd with h|h|h|h <;> subst d <;> decide
  let k := r / 15015
  have eq : r = 1234+15015*k := by dsimp [k]; omega
  have div : (d:ℤ) ∣ 4*r^2+b*r+c := by
    rw [show 4*r^2+b*r+c = (4*1234^2+b*1234+c)+15015*b*k+60060*(2468*k+15015*k^2) by
      conv_lhs => rw [eq]
      ring]
    exact dvd_add (dvd_add h0 (dvd_mul_of_dvd_left h1 _)) (dvd_mul_of_dvd_left dvd _)
  have dn : d ∣ (4*r^2+b*r+c).toNat := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (by omega)]
    exact div
  refine ⟨by omega, fun pp => ?_⟩
  have dd := (Nat.dvd_prime pp).mp dn
  simp at hd
  omega

lemma optional (r : ℤ) (hr : 0 < r) : label ((r,r)+(4,10)) ≠ 1 := by
  rw [poly r hr (4,10) (by decide) (by decide)]
  change (4*r^2+78*r+387).toNat ≠ 1
  have large : 1 < 4*r^2+78*r+387 := by nlinarith [sq_nonneg r]
  omega

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → type_of% @OMA.S_is_there_an_island_of_non_primes_with_more_than_13_cells_in_p_0135.main := by
  rintro ⟨r, hr, hit⟩ force
  have res := force r hr hit
  let C : List (ℤ × ℤ) := [(2,10),(3,9),(3,11),(4,8),(5,7),(5,9),(6,6),(6,8),(1,10),(3,10),(2,11),(2,9),(4,9),(3,8),(4,11),(3,12),(5,8),(4,7),(5,10),(6,7),(5,6),(6,9),(7,6),(6,5),(7,8)]
  let W : List (ℤ × ℤ) := [(0,10),(1,9),(1,11),(2,8),(2,12),(3,7),(3,13),(4,6),(4,12),(5,5),(5,11),(6,4),(6,10),(7,5),(7,7),(7,9),(8,6),(8,8)]
  let o : ℤ × ℤ := (4,10)
  have inside : ∀ p ∈ C, label ((r,r)+p) ≠ 1 ∧ ¬ (label ((r,r)+p)).Prime := by
    have cert : ∀ p ∈ C, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        let b := 8*max p.1 p.2 - 2
        let c := 4*(max p.1 p.2)^2+1-(if p.1 ≤ p.2 then p.1+p.2 else 3*p.1-p.2)
        0 ≤ b ∧ 13 < c ∧ ∃ d ∈ ([2,3,5,7] : List ℕ),
          (d:ℤ) ∣ 4*1234^2 + b*1234 + c ∧ (d:ℤ) ∣ 15015*b := by
      unfold C
      decide +kernel
    intro p hp
    obtain ⟨hx,hy,hb,hc,div⟩ := cert p hp
    rw [poly r hr p hx hy]
    exact composite _ _ _ hr res hb hc div
  have outside : ∀ p ∈ W, (label ((r,r)+p)).Prime := by
    have cert : ∀ p ∈ W, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        (8*max p.1 p.2 - 2, 4*(max p.1 p.2)^2+1-
          (if p.1 ≤ p.2 then p.1+p.2 else 3*p.1-p.2)) ∈
          ([(78,391),(70,315),(86,473),(62,247),(94,563),(54,187),(102,661),(46,135),(94,561),(38,91),(86,469),(46,131),(78,385),(54,181),(54,183),(70,309),(62,239),(62,241)] : List (ℤ × ℤ)) := by
      unfold W
      decide +kernel
    intro p hp
    obtain ⟨hx,hy,hz⟩ := cert p hp
    rw [poly r hr p hx hy]
    exact hit _ hz
  by_cases prime : (label ((r,r)+o)).Prime
  · refine build r C (o :: W) ?_ ?_ ?_ ?_ inside ?_
    rotate_left 4
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hw
      · exact prime
      · exact outside p hw
    all_goals try dsimp only [C, W, o]
    · rw [List.toFinset_card_of_nodup (by decide +kernel)]
      decide +kernel
    all_goals decide +kernel
  · have ne : label ((r,r)+o) ≠ 1 := by
      exact optional r hr
    have allin : ∀ p ∈ o :: C, label ((r,r)+p) ≠ 1 ∧ ¬ (label ((r,r)+p)).Prime := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hm
      · exact ⟨ne, prime⟩
      · exact inside p hm
    refine build r (o :: C) W ?_ ?_ ?_ ?_ allin outside
    all_goals try dsimp only [C,W,o]
    · rw [List.toFinset_card_of_nodup (by decide +kernel)]
      decide +kernel
    all_goals decide +kernel

end OMA.R_is_there_an_island_of_non_primes_with_more_than_13_cells_in_p_0135_R1
