import Dec2026Bounds.OddIntervalColoring.Replay45H135Block00
import Dec2026Bounds.OddIntervalColoring.FiniteInitial


namespace OddIntervalColoring

/-- Replay of all 404 branch-and-bound nodes at order 45 and endpoint 135. -/
theorem replay45H135 (E : EventPathData 45 4 (V 45)) (h : E.C 45 = 135) : False := by
  let R := E.replayFacts
  have hend : E.C 44 = 129 := by have hd : E.C 45 - E.C 44 = 6 := E.total_deficit; omega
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
  have h15 : E.b 3 ≤ 3 := (R.range 3 (by decide) (by decide)).2.1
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
  have h23 : E.b 5 ≤ 5 := (R.range 5 (by decide) (by decide)).2.1
  have h25 : E.C 6 ≤ 8 := by
    have hu := (finite_bounds45 E 6 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h27 : E.b 6 ≤ 6 := (R.range 6 (by decide) (by decide)).2.1
  have h29 : E.C 7 ≤ 10 := by
    have hu := (finite_bounds45 E 7 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h31 : E.b 7 ≤ 7 := (R.range 7 (by decide) (by decide)).2.1
  have h33 : E.C 8 ≤ 12 := by
    have hu := (finite_bounds45 E 8 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h34 : 1 ≤ E.b 8 := (R.range 8 (by decide) (by decide)).1
  have h35 : E.b 8 ≤ 8 := (R.range 8 (by decide) (by decide)).2.1
  have h37 : E.C 9 ≤ 15 := by
    have hu := (finite_bounds45 E 9 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h39 : E.b 9 ≤ 9 := (R.range 9 (by decide) (by decide)).2.1
  have h41 : E.C 10 ≤ 17 := by
    have hu := (finite_bounds45 E 10 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h43 : E.b 10 ≤ 10 := (R.range 10 (by decide) (by decide)).2.1
  have h45 : E.C 11 ≤ 21 := by
    have hu := (finite_bounds45 E 11 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h47 : E.b 11 ≤ 11 := (R.range 11 (by decide) (by decide)).2.1
  have h49 : E.C 12 ≤ 23 := by
    have hu := (finite_bounds45 E 12 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h51 : E.b 12 ≤ 12 := (R.range 12 (by decide) (by decide)).2.1
  have h53 : E.C 13 ≤ 25 := by
    have hu := (finite_bounds45 E 13 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h55 : E.b 13 ≤ 13 := (R.range 13 (by decide) (by decide)).2.1
  have h57 : E.C 14 ≤ 27 := by
    have hu := (finite_bounds45 E 14 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h59 : E.b 14 ≤ 14 := (R.range 14 (by decide) (by decide)).2.1
  have h61 : E.C 15 ≤ 30 := by
    have hu := (finite_bounds45 E 15 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h63 : E.b 15 ≤ 15 := (R.range 15 (by decide) (by decide)).2.1
  have h65 : E.C 16 ≤ 33 := by
    have hu := (finite_bounds45 E 16 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h66 : 1 ≤ E.b 16 := (R.range 16 (by decide) (by decide)).1
  have h67 : E.b 16 ≤ 16 := (R.range 16 (by decide) (by decide)).2.1
  have h69 : E.C 17 ≤ 36 := by
    have hu := (finite_bounds45 E 17 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h70 : 1 ≤ E.b 17 := (R.range 17 (by decide) (by decide)).1
  have h71 : E.b 17 ≤ 17 := (R.range 17 (by decide) (by decide)).2.1
  have h73 : E.C 18 ≤ 39 := by
    have hu := (finite_bounds45 E 18 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h74 : 1 ≤ E.b 18 := (R.range 18 (by decide) (by decide)).1
  have h75 : E.b 18 ≤ 18 := (R.range 18 (by decide) (by decide)).2.1
  have h77 : E.C 19 ≤ 42 := by
    have hu := (finite_bounds45 E 19 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h78 : 1 ≤ E.b 19 := (R.range 19 (by decide) (by decide)).1
  have h79 : E.b 19 ≤ 19 := (R.range 19 (by decide) (by decide)).2.1
  have h81 : E.C 20 ≤ 45 := by
    have hu := (finite_bounds45 E 20 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h82 : 1 ≤ E.b 20 := (R.range 20 (by decide) (by decide)).1
  have h83 : E.b 20 ≤ 20 := (R.range 20 (by decide) (by decide)).2.1
  have h85 : E.C 21 ≤ 49 := by
    have hu := (finite_bounds45 E 21 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h86 : 1 ≤ E.b 21 := (R.range 21 (by decide) (by decide)).1
  have h87 : E.b 21 ≤ 21 := (R.range 21 (by decide) (by decide)).2.1
  have h89 : E.C 22 ≤ 53 := by
    have hu := (finite_bounds45 E 22 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h90 : 1 ≤ E.b 22 := (R.range 22 (by decide) (by decide)).1
  have h93 : E.C 23 ≤ 56 := by
    have hu := (finite_bounds45 E 23 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h94 : 1 ≤ E.b 23 := (R.range 23 (by decide) (by decide)).1
  have h97 : E.C 24 ≤ 58 := by
    have hu := (finite_bounds45 E 24 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h98 : 1 ≤ E.b 24 := (R.range 24 (by decide) (by decide)).1
  have h99 : E.b 24 ≤ 21 := (R.range 24 (by decide) (by decide)).2.2
  have h101 : E.C 25 ≤ 60 := by
    have hu := (finite_bounds45 E 25 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h102 : 1 ≤ E.b 25 := (R.range 25 (by decide) (by decide)).1
  have h103 : E.b 25 ≤ 20 := (R.range 25 (by decide) (by decide)).2.2
  have h105 : E.C 26 ≤ 63 := by
    have hu := (finite_bounds45 E 26 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h106 : 1 ≤ E.b 26 := (R.range 26 (by decide) (by decide)).1
  have h107 : E.b 26 ≤ 19 := (R.range 26 (by decide) (by decide)).2.2
  have h109 : E.C 27 ≤ 66 := by
    have hu := (finite_bounds45 E 27 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h111 : E.b 27 ≤ 18 := (R.range 27 (by decide) (by decide)).2.2
  have h113 : E.C 28 ≤ 69 := by
    have hu := (finite_bounds45 E 28 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h115 : E.b 28 ≤ 17 := (R.range 28 (by decide) (by decide)).2.2
  have h117 : E.C 29 ≤ 72 := by
    have hu := (finite_bounds45 E 29 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h118 : 1 ≤ E.b 29 := (R.range 29 (by decide) (by decide)).1
  have h119 : E.b 29 ≤ 16 := (R.range 29 (by decide) (by decide)).2.2
  have h121 : E.C 30 ≤ 75 := by
    have hu := (finite_bounds45 E 30 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h123 : E.b 30 ≤ 15 := (R.range 30 (by decide) (by decide)).2.2
  have h125 : E.C 31 ≤ 78 := by
    have hu := (finite_bounds45 E 31 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h129 : E.C 32 ≤ 82 := by
    have hu := (finite_bounds45 E 32 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h130 : 1 ≤ E.b 32 := (R.range 32 (by decide) (by decide)).1
  have h131 : E.b 32 ≤ 13 := (R.range 32 (by decide) (by decide)).2.2
  have h133 : E.C 33 ≤ 86 := by
    have hu := (finite_bounds45 E 33 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h135 : E.b 33 ≤ 12 := (R.range 33 (by decide) (by decide)).2.2
  have h137 : E.C 34 ≤ 90 := by
    have hu := (finite_bounds45 E 34 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h138 : 1 ≤ E.b 34 := (R.range 34 (by decide) (by decide)).1
  have h139 : E.b 34 ≤ 11 := (R.range 34 (by decide) (by decide)).2.2
  have h141 : E.C 35 ≤ 92 := by
    have hu := (finite_bounds45 E 35 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h143 : E.b 35 ≤ 10 := (R.range 35 (by decide) (by decide)).2.2
  have h145 : E.C 36 ≤ 96 := by
    have hu := (finite_bounds45 E 36 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h147 : E.b 36 ≤ 9 := (R.range 36 (by decide) (by decide)).2.2
  have h149 : E.C 37 ≤ 99 := by
    have hu := (finite_bounds45 E 37 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h150 : 1 ≤ E.b 37 := (R.range 37 (by decide) (by decide)).1
  have h151 : E.b 37 ≤ 8 := (R.range 37 (by decide) (by decide)).2.2
  have h153 : E.C 38 ≤ 103 := by
    have hu := (finite_bounds45 E 38 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h155 : E.b 38 ≤ 7 := (R.range 38 (by decide) (by decide)).2.2
  have h157 : E.C 39 ≤ 107 := by
    have hu := (finite_bounds45 E 39 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h159 : E.b 39 ≤ 6 := (R.range 39 (by decide) (by decide)).2.2
  have h161 : E.C 40 ≤ 111 := by
    have hu := (finite_bounds45 E 40 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h163 : E.b 40 ≤ 5 := (R.range 40 (by decide) (by decide)).2.2
  have h165 : E.C 41 ≤ 115 := by
    have hu := (finite_bounds45 E 41 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h166 : 1 ≤ E.b 41 := (R.range 41 (by decide) (by decide)).1
  have h167 : E.b 41 ≤ 4 := (R.range 41 (by decide) (by decide)).2.2
  have h169 : E.C 42 ≤ 119 := by
    have hu := (finite_bounds45 E 42 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h171 : E.b 42 ≤ 3 := (R.range 42 (by decide) (by decide)).2.2
  have h173 : E.C 43 ≤ 124 := by
    have hu := (finite_bounds45 E 43 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h174 : 1 ≤ E.b 43 := (R.range 43 (by decide) (by decide)).1
  have h175 : E.b 43 ≤ 2 := (R.range 43 (by decide) (by decide)).2.2
  have h176 : 129 ≤ E.C 44 := hend.ge
  have h177 : E.C 44 ≤ 129 := hend.le
  have h178 : 1 ≤ E.b 44 := (R.range 44 (by decide) (by decide)).1
  have h179 : E.b 44 ≤ 1 := (R.range 44 (by decide) (by decide)).2.2
  have h181 : E.C 45 ≤ 135 := h.le
  exact Replay45H135.N0 (R:=R) h1 h4 h5 h6 h7 h9 h10 h11 h13 h15 h17 h18 h19 h21 h23 h25 h27 h29 h31 h33 h34 h35 h37 h39 h41 h43 h45 h47 h49 h51 h53 h55 h57 h59 h61 h63 h65 h66 h67 h69 h70 h71 h73 h74 h75 h77 h78 h79 h81 h82 h83 h85 h86 h87 h89 h90 h93 h94 h97 h98 h99 h101 h102 h103 h105 h106 h107 h109 h111 h113 h115 h117 h118 h119 h121 h123 h125 h129 h130 h131 h133 h135 h137 h138 h139 h141 h143 h145 h147 h149 h150 h151 h153 h155 h157 h159 h161 h163 h165 h166 h167 h169 h171 h173 h174 h175 h176 h177 h178 h179 h181

end OddIntervalColoring
