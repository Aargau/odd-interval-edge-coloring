import Dec2026Bounds.OddIntervalColoring.Replay21H52Block00
import Dec2026Bounds.OddIntervalColoring.FiniteInitial


namespace OddIntervalColoring

/-- Replay of all 15 branch-and-bound nodes at order 21 and endpoint 52. -/
theorem replay21H52 (E : EventPathData 21 3 (V 21)) (h : E.C 21 = 52) : False := by
  let R := E.replayFacts
  have hend : E.C 20 = 47 := by have hd : E.C 21 - E.C 20 = 5 := E.total_deficit; omega
  have h1 : E.C 0 ≤ 0 := E.C_zero.le
  have h4 : 0 ≤ E.C 1 := E.C_one.ge
  have h5 : E.C 1 ≤ 0 := E.C_one.le
  have h6 : 1 ≤ E.b 1 := (R.range 1 (by decide) (by decide)).1
  have h7 : E.b 1 ≤ 1 := (R.range 1 (by decide) (by decide)).2.1
  have h9 : E.C 2 ≤ 1 := by
    have hu := (finite_bounds21 E 2 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h10 : 1 ≤ E.b 2 := (R.range 2 (by decide) (by decide)).1
  have h11 : E.b 2 ≤ 2 := (R.range 2 (by decide) (by decide)).2.1
  have h13 : E.C 3 ≤ 2 := by
    have hu := (finite_bounds21 E 3 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h15 : E.b 3 ≤ 3 := (R.range 3 (by decide) (by decide)).2.1
  have h17 : E.C 4 ≤ 4 := by
    have hu := (finite_bounds21 E 4 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h18 : 1 ≤ E.b 4 := (R.range 4 (by decide) (by decide)).1
  have h19 : E.b 4 ≤ 4 := (R.range 4 (by decide) (by decide)).2.1
  have h21 : E.C 5 ≤ 6 := by
    have hu := (finite_bounds21 E 5 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h23 : E.b 5 ≤ 5 := (R.range 5 (by decide) (by decide)).2.1
  have h25 : E.C 6 ≤ 8 := by
    have hu := (finite_bounds21 E 6 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h27 : E.b 6 ≤ 6 := (R.range 6 (by decide) (by decide)).2.1
  have h29 : E.C 7 ≤ 10 := by
    have hu := (finite_bounds21 E 7 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h31 : E.b 7 ≤ 7 := (R.range 7 (by decide) (by decide)).2.1
  have h33 : E.C 8 ≤ 13 := by
    have hu := (finite_bounds21 E 8 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h34 : 1 ≤ E.b 8 := (R.range 8 (by decide) (by decide)).1
  have h35 : E.b 8 ≤ 8 := (R.range 8 (by decide) (by decide)).2.1
  have h37 : E.C 9 ≤ 15 := by
    have hu := (finite_bounds21 E 9 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h41 : E.C 10 ≤ 18 := by
    have hu := (finite_bounds21 E 10 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h42 : 1 ≤ E.b 10 := (R.range 10 (by decide) (by decide)).1
  have h45 : E.C 11 ≤ 21 := by
    have hu := (finite_bounds21 E 11 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h46 : 1 ≤ E.b 11 := (R.range 11 (by decide) (by decide)).1
  have h47 : E.b 11 ≤ 10 := (R.range 11 (by decide) (by decide)).2.2
  have h49 : E.C 12 ≤ 22 := by
    have hu := (finite_bounds21 E 12 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h51 : E.b 12 ≤ 9 := (R.range 12 (by decide) (by decide)).2.2
  have h53 : E.C 13 ≤ 25 := by
    have hu := (finite_bounds21 E 13 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h55 : E.b 13 ≤ 8 := (R.range 13 (by decide) (by decide)).2.2
  have h57 : E.C 14 ≤ 27 := by
    have hu := (finite_bounds21 E 14 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h58 : 1 ≤ E.b 14 := (R.range 14 (by decide) (by decide)).1
  have h61 : E.C 15 ≤ 30 := by
    have hu := (finite_bounds21 E 15 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h65 : E.C 16 ≤ 34 := by
    have hu := (finite_bounds21 E 16 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h66 : 1 ≤ E.b 16 := (R.range 16 (by decide) (by decide)).1
  have h67 : E.b 16 ≤ 5 := (R.range 16 (by decide) (by decide)).2.2
  have h69 : E.C 17 ≤ 36 := by
    have hu := (finite_bounds21 E 17 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h70 : 1 ≤ E.b 17 := (R.range 17 (by decide) (by decide)).1
  have h71 : E.b 17 ≤ 4 := (R.range 17 (by decide) (by decide)).2.2
  have h73 : E.C 18 ≤ 39 := by
    have hu := (finite_bounds21 E 18 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h77 : E.C 19 ≤ 43 := by
    have hu := (finite_bounds21 E 19 (by decide)).2
    rw [h] at hu
    exact hu.trans (by decide +kernel)
  have h78 : 1 ≤ E.b 19 := (R.range 19 (by decide) (by decide)).1
  have h79 : E.b 19 ≤ 2 := (R.range 19 (by decide) (by decide)).2.2
  have h80 : 47 ≤ E.C 20 := hend.ge
  have h81 : E.C 20 ≤ 47 := hend.le
  have h82 : 1 ≤ E.b 20 := (R.range 20 (by decide) (by decide)).1
  have h83 : E.b 20 ≤ 1 := (R.range 20 (by decide) (by decide)).2.2
  have h85 : E.C 21 ≤ 52 := h.le
  exact Replay21H52.N0 (R:=R) h1 h4 h5 h6 h7 h9 h10 h11 h13 h15 h17 h18 h19 h21 h23 h25 h27 h29 h31 h33 h34 h35 h37 h41 h42 h45 h46 h47 h49 h51 h53 h55 h57 h58 h61 h65 h66 h67 h69 h70 h71 h73 h77 h78 h79 h80 h81 h82 h83 h85

end OddIntervalColoring
