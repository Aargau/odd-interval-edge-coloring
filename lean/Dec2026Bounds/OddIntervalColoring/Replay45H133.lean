import Dec2026Bounds.OddIntervalColoring.Replay45H133Block00
import Dec2026Bounds.OddIntervalColoring.FiniteInitial


namespace OddIntervalColoring

/-- Replay of all 1 branch-and-bound nodes at order 45 and endpoint 133. -/
theorem replay45H133 (E : EventPathData 45 4 (V 45)) (h : E.C 45 = 133) : False := by
  let R := E.replayFacts
  have hend : E.C 44 = 127 := by have hd : E.C 45 - E.C 44 = 6 := E.total_deficit; omega
  have h1 : E.C 0 ≤ 0 := E.C_zero.le
  have h4 : 0 ≤ E.C 1 := E.C_one.ge
  have h5 : E.C 1 ≤ 0 := E.C_one.le
  have h6 : 1 ≤ E.b 1 := (R.range 1 (by decide) (by decide)).1
  have h7 : E.b 1 ≤ 1 := (R.range 1 (by decide) (by decide)).2.1
  have h9 : E.C 2 ≤ 1 := by
    have hu := (finite_bounds45 E 2 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h10 : 1 ≤ E.b 2 := (R.range 2 (by decide) (by decide)).1
  have h11 : E.b 2 ≤ 2 := (R.range 2 (by decide) (by decide)).2.1
  have h13 : E.C 3 ≤ 2 := by
    have hu := (finite_bounds45 E 3 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h17 : E.C 4 ≤ 4 := by
    have hu := (finite_bounds45 E 4 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h18 : 1 ≤ E.b 4 := (R.range 4 (by decide) (by decide)).1
  have h19 : E.b 4 ≤ 4 := (R.range 4 (by decide) (by decide)).2.1
  have h21 : E.C 5 ≤ 6 := by
    have hu := (finite_bounds45 E 5 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h25 : E.C 6 ≤ 8 := by
    have hu := (finite_bounds45 E 6 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h29 : E.C 7 ≤ 10 := by
    have hu := (finite_bounds45 E 7 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h33 : E.C 8 ≤ 12 := by
    have hu := (finite_bounds45 E 8 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h34 : 1 ≤ E.b 8 := (R.range 8 (by decide) (by decide)).1
  have h35 : E.b 8 ≤ 8 := (R.range 8 (by decide) (by decide)).2.1
  have h37 : E.C 9 ≤ 14 := by
    have hu := (finite_bounds45 E 9 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h41 : E.C 10 ≤ 17 := by
    have hu := (finite_bounds45 E 10 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h45 : E.C 11 ≤ 20 := by
    have hu := (finite_bounds45 E 11 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h49 : E.C 12 ≤ 22 := by
    have hu := (finite_bounds45 E 12 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h53 : E.C 13 ≤ 24 := by
    have hu := (finite_bounds45 E 13 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h57 : E.C 14 ≤ 27 := by
    have hu := (finite_bounds45 E 14 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h61 : E.C 15 ≤ 29 := by
    have hu := (finite_bounds45 E 15 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h63 : E.b 15 ≤ 15 := (R.range 15 (by decide) (by decide)).2.1
  have h66 : 1 ≤ E.b 16 := (R.range 16 (by decide) (by decide)).1
  have h67 : E.b 16 ≤ 16 := (R.range 16 (by decide) (by decide)).2.1
  have h69 : E.C 17 ≤ 35 := by
    have hu := (finite_bounds45 E 17 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h73 : E.C 18 ≤ 38 := by
    have hu := (finite_bounds45 E 18 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h77 : E.C 19 ≤ 41 := by
    have hu := (finite_bounds45 E 19 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h81 : E.C 20 ≤ 44 := by
    have hu := (finite_bounds45 E 20 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h85 : E.C 21 ≤ 48 := by
    have hu := (finite_bounds45 E 21 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h89 : E.C 22 ≤ 52 := by
    have hu := (finite_bounds45 E 22 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h93 : E.C 23 ≤ 55 := by
    have hu := (finite_bounds45 E 23 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h97 : E.C 24 ≤ 57 := by
    have hu := (finite_bounds45 E 24 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h101 : E.C 25 ≤ 59 := by
    have hu := (finite_bounds45 E 25 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h105 : E.C 26 ≤ 62 := by
    have hu := (finite_bounds45 E 26 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h109 : E.C 27 ≤ 64 := by
    have hu := (finite_bounds45 E 27 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h113 : E.C 28 ≤ 68 := by
    have hu := (finite_bounds45 E 28 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h117 : E.C 29 ≤ 70 := by
    have hu := (finite_bounds45 E 29 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h121 : E.C 30 ≤ 73 := by
    have hu := (finite_bounds45 E 30 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h125 : E.C 31 ≤ 77 := by
    have hu := (finite_bounds45 E 31 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h130 : 1 ≤ E.b 32 := (R.range 32 (by decide) (by decide)).1
  have h133 : E.C 33 ≤ 84 := by
    have hu := (finite_bounds45 E 33 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h137 : E.C 34 ≤ 88 := by
    have hu := (finite_bounds45 E 34 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h141 : E.C 35 ≤ 91 := by
    have hu := (finite_bounds45 E 35 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h145 : E.C 36 ≤ 94 := by
    have hu := (finite_bounds45 E 36 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h149 : E.C 37 ≤ 97 := by
    have hu := (finite_bounds45 E 37 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h151 : E.b 37 ≤ 8 := (R.range 37 (by decide) (by decide)).2.2
  have h153 : E.C 38 ≤ 101 := by
    have hu := (finite_bounds45 E 38 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h155 : E.b 38 ≤ 7 := (R.range 38 (by decide) (by decide)).2.2
  have h157 : E.C 39 ≤ 105 := by
    have hu := (finite_bounds45 E 39 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h161 : E.C 40 ≤ 109 := by
    have hu := (finite_bounds45 E 40 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h165 : E.C 41 ≤ 113 := by
    have hu := (finite_bounds45 E 41 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h167 : E.b 41 ≤ 4 := (R.range 41 (by decide) (by decide)).2.2
  have h169 : E.C 42 ≤ 117 := by
    have hu := (finite_bounds45 E 42 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h173 : E.C 43 ≤ 122 := by
    have hu := (finite_bounds45 E 43 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h174 : 1 ≤ E.b 43 := (R.range 43 (by decide) (by decide)).1
  have h175 : E.b 43 ≤ 2 := (R.range 43 (by decide) (by decide)).2.2
  have h176 : 127 ≤ E.C 44 := hend.ge
  have h177 : E.C 44 ≤ 127 := hend.le
  have h178 : 1 ≤ E.b 44 := (R.range 44 (by decide) (by decide)).1
  have h179 : E.b 44 ≤ 1 := (R.range 44 (by decide) (by decide)).2.2
  have h181 : E.C 45 ≤ 133 := h.le
  exact Replay45H133.N0 (R:=R) h1 h4 h5 h6 h7 h9 h10 h11 h13 h17 h18 h19 h21 h25 h29 h33 h34 h35 h37 h41 h45 h49 h53 h57 h61 h63 h66 h67 h69 h73 h77 h81 h85 h89 h93 h97 h101 h105 h109 h113 h117 h121 h125 h130 h133 h137 h141 h145 h149 h151 h153 h155 h157 h161 h165 h167 h169 h173 h174 h175 h176 h177 h178 h179 h181

end OddIntervalColoring
