import Dec2026Bounds.OddIntervalColoring.Replay45H133Bounds


namespace OddIntervalColoring.Replay45H133

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N0 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h10 : 1 ≤ b 2) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h18 : 1 ≤ b 4) (h19 : b 4 ≤ 4)
    (h21 : C 5 ≤ 6) (h25 : C 6 ≤ 8) (h29 : C 7 ≤ 10) (h33 : C 8 ≤ 12) (h34 : 1 ≤ b 8) (h35 : b 8 ≤ 8)
    (h37 : C 9 ≤ 14) (h41 : C 10 ≤ 17) (h45 : C 11 ≤ 20) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27)
    (h61 : C 15 ≤ 29) (h63 : b 15 ≤ 15) (h66 : 1 ≤ b 16) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 35) (h73 : C 18 ≤ 38)
    (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 44) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 52) (h93 : C 23 ≤ 55) (h97 : C 24 ≤ 57)
    (h101 : C 25 ≤ 59) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 64) (h113 : C 28 ≤ 68) (h117 : C 29 ≤ 70) (h121 : C 30 ≤ 73)
    (h125 : C 31 ≤ 77) (h130 : 1 ≤ b 32) (h133 : C 33 ≤ 84) (h137 : C 34 ≤ 88) (h141 : C 35 ≤ 91) (h145 : C 36 ≤ 94)
    (h149 : C 37 ≤ 97) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 101) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 105) (h161 : C 40 ≤ 109)
    (h165 : C 41 ≤ 113) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 117) (h173 : C 43 ≤ 122) (h174 : 1 ≤ b 43) (h175 : b 43 ≤ 2)
    (h176 : 127 ≤ C 44) (h177 : C 44 ≤ 127) (h178 : 1 ≤ b 44) (h179 : b 44 ≤ 1) (h181 : C 45 ≤ 133) : False := by
  have h195 : b 1 = 1 := le_antisymm h7 h6
  have h196 : 1 ≤ C 2 := R.capLoRight (x:=1) (v:=1) h195 h4 h1
  have h197 : b 2 ≠ 1 := R.capNe (x:=2) (v:=1) h5 h13 h196
  have h198 : 2 ≤ b 2 := a0 (b 2) h10 h197
  have h199 : b 2 = 2 := le_antisymm h11 h198
  have h200 : 4 ≤ C 4 := R.capLoRight (x:=2) (v:=2) h199 h196 h1
  have h201 : b 4 ≠ 1 := R.capNe (x:=4) (v:=1) h13 h21 h200
  have h202 : b 4 ≠ 2 := R.capNe (x:=4) (v:=2) h9 h25 h200
  have h203 : b 4 ≠ 3 := R.capNe (x:=4) (v:=3) h5 h29 h200
  have h204 : 4 ≤ b 4 := a1 (b 4) h18 h201 h202 h203
  have h205 : b 4 = 4 := le_antisymm h19 h204
  have h206 : 12 ≤ C 8 := R.capLoRight (x:=4) (v:=4) h205 h200 h1
  have h207 : b 8 ≠ 1 := R.capNe (x:=8) (v:=1) h29 h37 h206
  have h208 : b 8 ≠ 2 := R.capNe (x:=8) (v:=2) h25 h41 h206
  have h209 : b 8 ≠ 3 := R.capNe (x:=8) (v:=3) h21 h45 h206
  have h210 : b 8 ≠ 4 := R.capNe (x:=8) (v:=4) h17 h49 h206
  have h211 : b 8 ≠ 5 := R.capNe (x:=8) (v:=5) h13 h53 h206
  have h212 : b 8 ≠ 6 := R.capNe (x:=8) (v:=6) h9 h57 h206
  have h213 : b 8 ≠ 7 := R.capNe (x:=8) (v:=7) h5 h61 h206
  have h214 : 8 ≤ b 8 := a2 (b 8) h34 h207 h208 h209 h210 h211 h212 h213
  have h215 : b 8 = 8 := le_antisymm h35 h214
  have h216 : 32 ≤ C 16 := R.capLoRight (x:=8) (v:=8) h215 h206 h1
  have h217 : b 16 ≠ 1 := R.capNe (x:=16) (v:=1) h61 h69 h216
  have h218 : b 16 ≠ 2 := R.capNe (x:=16) (v:=2) h57 h73 h216
  have h219 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h53 h77 h216
  have h220 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h49 h81 h216
  have h221 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h45 h85 h216
  have h222 : b 16 ≠ 6 := R.capNe (x:=16) (v:=6) h41 h89 h216
  have h223 : b 16 ≠ 7 := R.capNe (x:=16) (v:=7) h37 h93 h216
  have h224 : b 16 ≠ 8 := R.capNe (x:=16) (v:=8) h33 h97 h216
  have h225 : b 16 ≠ 9 := R.capNe (x:=16) (v:=9) h29 h101 h216
  have h226 : b 16 ≠ 10 := R.capNe (x:=16) (v:=10) h25 h105 h216
  have h227 : b 16 ≠ 11 := R.capNe (x:=16) (v:=11) h21 h109 h216
  have h228 : b 16 ≠ 12 := R.capNe (x:=16) (v:=12) h17 h113 h216
  have h229 : b 16 ≠ 13 := R.capNe (x:=16) (v:=13) h13 h117 h216
  have h230 : b 16 ≠ 14 := R.capNe (x:=16) (v:=14) h9 h121 h216
  have h231 : b 16 ≠ 15 := R.capNe (x:=16) (v:=15) h5 h125 h216
  have h232 : 16 ≤ b 16 := a3 (b 16) h66 h217 h218 h219 h220 h221 h222 h223 h224 h225 h226 h227 h228 h229 h230 h231
  have h233 : b 16 = 16 := le_antisymm h67 h232
  have h234 : 80 ≤ C 32 := R.capLoRight (x:=16) (v:=16) h233 h216 h1
  have h235 : b 32 ≠ 2 := R.capNe (x:=32) (v:=2) h121 h137 h234
  have h236 : b 32 ≠ 3 := R.capNe (x:=32) (v:=3) h117 h141 h234
  have h237 : b 32 ≠ 4 := R.capNe (x:=32) (v:=4) h113 h145 h234
  have h238 : b 32 ≠ 5 := R.capNe (x:=32) (v:=5) h109 h149 h234
  have h239 : b 32 ≠ 6 := R.capNe (x:=32) (v:=6) h105 h153 h234
  have h240 : b 32 ≠ 7 := R.capNe (x:=32) (v:=7) h101 h157 h234
  have h241 : b 32 ≠ 8 := R.capNe (x:=32) (v:=8) h97 h161 h234
  have h242 : b 32 ≠ 9 := R.capNe (x:=32) (v:=9) h93 h165 h234
  have h243 : b 32 ≠ 10 := R.capNe (x:=32) (v:=10) h89 h169 h234
  have h244 : b 32 ≠ 11 := R.capNe (x:=32) (v:=11) h85 h173 h234
  have h245 : b 32 ≠ 12 := R.capNe (x:=32) (v:=12) h81 h177 h234
  have h246 : b 44 = 1 := le_antisymm h179 h178
  have h247 : 122 ≤ C 43 := R.capLoLeft (x:=44) (v:=1) h246 h176 h181
  have h277 : b 32 ≠ 1 := R.winNeY (x:=16) (y:=32) (v:=1) h232 h67 h133 h234 h216 h61
  have h278 : 13 ≤ b 32 := a4 (b 32) h130 h277 h235 h236 h237 h238 h239 h240 h241 h242 h243 h244 h245
  have h293 : b 43 ≠ 1 := R.winNeX (x:=43) (y:=44) (v:=1) h178 h179 h181 h176 h247 h169
  have h294 : 2 ≤ b 43 := a0 (b 43) h174 h293
  have h341 : 15 ≤ b 15 := R.lipLoBack (x:=15) h232
  have h487 : 12 ≤ b 33 := R.lipLoForward (x:=32) h278
  have h499 : 11 ≤ b 34 := R.lipLoForward (x:=33) h487
  have h510 : 10 ≤ b 35 := R.lipLoForward (x:=34) h499
  have h520 : 9 ≤ b 36 := R.lipLoForward (x:=35) h510
  have h529 : 8 ≤ b 37 := R.lipLoForward (x:=36) h520
  have h537 : 7 ≤ b 38 := R.lipLoForward (x:=37) h529
  have h544 : 6 ≤ b 39 := R.lipLoForward (x:=38) h537
  have h550 : 5 ≤ b 40 := R.lipLoForward (x:=39) h544
  have h555 : 4 ≤ b 41 := R.lipLoForward (x:=40) h550
  have h584 : b 41 = 4 := le_antisymm h167 h555
  have h587 : b 43 = 2 := le_antisymm h175 h294
  have h588 : 113 ≤ C 41 := R.capLoLeft (x:=43) (v:=2) h587 h247 h181
  have h619 : C 38 ≤ 100 := R.winHiY (x:=16) (y:=38) h232 h67 h537 h155 h157 h216 h61
  have h695 : 97 ≤ C 37 := R.capLoLeft (x:=41) (v:=4) h584 h588 h181
  have h708 : C 15 ≤ 28 := R.winHiX (x:=15) (y:=37) h341 h63 h529 h151 h619 h695 h57
  have h709 : False := R.winFalse (x:=16) (y:=37) h232 h67 h529 h151 h619 h695 h216 h708
  exact h709

end OddIntervalColoring.Replay45H133
