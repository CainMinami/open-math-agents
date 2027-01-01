import OMAStatements.S_oeis_a325922_c2

open OMA.S_oeis_a325922_c2

/- 与三个 OEIS 条目的前四项逐项核对，包括空路径和首次出现的奇数 hump。 -/
private theorem initial :
    [0, 1, 2, 3].map (fun n => (A325922 n, A325924 n, A307557 n)) =
      [(1, 0, 1), (1, 0, 2), (1, 0, 4), (1, 1, 9)] := by
  decide +kernel

/- 长度一只有 H 能回到原点，而 H 和 U 都是合法的 meander。 -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a325922_c2.main) := by
  intro h
  have counts : (A325922 1, A325924 1, A307557 1) = (1, 0, 2) :=
    (List.cons.inj (List.cons.inj initial).2).1
  have eq := h 1
  simp only [Prod.mk.injEq] at counts
  omega
