import Dec2026Bounds.OddIntervalColoring.Replay21H50Bounds


namespace OddIntervalColoring.Replay21H50

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N0 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h10 : 1 ≤ b 2) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h18 : 1 ≤ b 4) (h19 : b 4 ≤ 4)
    (h21 : C 5 ≤ 6) (h25 : C 6 ≤ 7) (h29 : C 7 ≤ 9) (h34 : 1 ≤ b 8) (h35 : b 8 ≤ 8) (h37 : C 9 ≤ 14)
    (h41 : C 10 ≤ 17) (h45 : C 11 ≤ 20) (h49 : C 12 ≤ 21) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 26) (h61 : C 15 ≤ 29)
    (h66 : 1 ≤ b 16) (h69 : C 17 ≤ 35) (h73 : C 18 ≤ 38) (h75 : b 18 ≤ 3) (h77 : C 19 ≤ 41) (h78 : 1 ≤ b 19)
    (h79 : b 19 ≤ 2) (h80 : 45 ≤ C 20) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h83 : b 20 ≤ 1) (h85 : C 21 ≤ 50) : False := by
  have h97 : b 1 = 1 := le_antisymm h7 h6
  have h98 : 1 ≤ C 2 := R.capLoRight (x:=1) (v:=1) h97 h4 h1
  have h99 : b 2 ≠ 1 := R.capNe (x:=2) (v:=1) h5 h13 h98
  have h100 : 2 ≤ b 2 := a0 (b 2) h10 h99
  have h101 : b 2 = 2 := le_antisymm h11 h100
  have h102 : 4 ≤ C 4 := R.capLoRight (x:=2) (v:=2) h101 h98 h1
  have h103 : b 4 ≠ 1 := R.capNe (x:=4) (v:=1) h13 h21 h102
  have h104 : b 4 ≠ 2 := R.capNe (x:=4) (v:=2) h9 h25 h102
  have h105 : b 4 ≠ 3 := R.capNe (x:=4) (v:=3) h5 h29 h102
  have h106 : 4 ≤ b 4 := a1 (b 4) h18 h103 h104 h105
  have h107 : b 4 = 4 := le_antisymm h19 h106
  have h108 : 12 ≤ C 8 := R.capLoRight (x:=4) (v:=4) h107 h102 h1
  have h109 : b 8 ≠ 1 := R.capNe (x:=8) (v:=1) h29 h37 h108
  have h110 : b 8 ≠ 2 := R.capNe (x:=8) (v:=2) h25 h41 h108
  have h111 : b 8 ≠ 3 := R.capNe (x:=8) (v:=3) h21 h45 h108
  have h112 : b 8 ≠ 4 := R.capNe (x:=8) (v:=4) h17 h49 h108
  have h113 : b 8 ≠ 5 := R.capNe (x:=8) (v:=5) h13 h53 h108
  have h114 : b 8 ≠ 6 := R.capNe (x:=8) (v:=6) h9 h57 h108
  have h115 : b 8 ≠ 7 := R.capNe (x:=8) (v:=7) h5 h61 h108
  have h116 : 8 ≤ b 8 := a2 (b 8) h34 h109 h110 h111 h112 h113 h114 h115
  have h117 : b 8 = 8 := le_antisymm h35 h116
  have h118 : 32 ≤ C 16 := R.capLoRight (x:=8) (v:=8) h117 h108 h1
  have h119 : b 16 ≠ 1 := R.capNe (x:=16) (v:=1) h61 h69 h118
  have h120 : b 16 ≠ 2 := R.capNe (x:=16) (v:=2) h57 h73 h118
  have h121 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h53 h77 h118
  have h122 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h49 h81 h118
  have h123 : 5 ≤ b 16 := a3 (b 16) h66 h119 h120 h121 h122
  have h126 : b 20 = 1 := le_antisymm h83 h82
  have h127 : 41 ≤ C 19 := R.capLoLeft (x:=20) (v:=1) h126 h80 h85
  have h152 : 37 ≤ C 18 := R.winLoPrev (x:=19) (y:=20) h78 h79 h82 h83 h85 h80 h127
  have h206 : 4 ≤ b 17 := R.lipLoForward (x:=16) h123
  have h210 : 3 ≤ b 18 := R.lipLoForward (x:=17) h206
  have h233 : False := R.winFalse (x:=8) (y:=18) h116 h35 h210 h75 h77 h152 h108 h29
  exact h233

end OddIntervalColoring.Replay21H50
