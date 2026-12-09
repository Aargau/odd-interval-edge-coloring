import Dec2026Bounds.OddIntervalColoring.Replay45H134Bounds
import Dec2026Bounds.OddIntervalColoring.Replay45H134Block07


namespace OddIntervalColoring.Replay45H134

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N125 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h33 : C 8 ≤ 12) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h12755 : b 20 ≠ 4) (h12756 : b 20 ≠ 5)
    (h12862 : b 17 ≠ 7) (h12871 : b 19 ≠ 5) (h12872 : b 19 ≠ 6) (h12873 : b 19 ≠ 7) (h12874 : b 19 ≠ 8) (h15024 : b 22 ≠ 4)
    (h15025 : b 22 ≠ 5) (h16144 : 29 ≤ C 15) (branchEq : b 15 = 7) : False := by
  have h16461 : 7 ≤ b 15 := branchEq.ge
  have h16462 : b 15 ≤ 7 := branchEq.le
  have h16467 : b 16 ≤ 8 := R.lipHiForward (x:=15) h16462
  have h16469 : b 16 ≤ 6 := a88 (b 16) h16467 h337 h338
  have h16470 : b 17 ≤ 7 := R.lipHiForward (x:=16) h16469
  have h16473 : b 17 ≤ 6 := a11 (b 17) h16470 h12862
  have h16474 : b 18 ≤ 7 := R.lipHiForward (x:=17) h16473
  have h16478 : b 19 ≤ 8 := R.lipHiForward (x:=18) h16474
  have h16481 : b 19 ≤ 4 := a125 (b 19) h16478 h12871 h12872 h12873 h12874
  have h16482 : b 20 ≤ 5 := R.lipHiForward (x:=19) h16481
  have h16484 : b 20 ≤ 3 := a6 (b 20) h16482 h12755 h12756
  have h16485 : b 21 ≤ 4 := R.lipHiForward (x:=20) h16484
  have h16489 : b 22 ≤ 5 := R.lipHiForward (x:=21) h16485
  have h16493 : b 22 ≤ 3 := a6 (b 22) h16489 h15024 h15025
  have h16606 : b 15 = 7 := le_antisymm h16462 h16461
  have h16607 : 53 ≤ C 22 := R.capLoRight (x:=15) (v:=7) h16606 h16144 h33
  have h16609 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h16607
  have h16610 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h81 h97 h16607
  have h16611 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h16607
  have h16612 : False := a5 (b 22) h90 h16493 h16609 h16610 h16611
  exact h16612

theorem N124 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37) (h404 : b 37 ≠ 5)
    (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h12768 : b 20 ≠ 17) (h12769 : b 20 ≠ 18) (h12770 : b 20 ≠ 19) (h12846 : b 18 ≠ 15)
    (h12870 : b 17 ≠ 15) (h12881 : b 19 ≠ 15) (h12882 : b 19 ≠ 16) (h12883 : b 19 ≠ 17) (h15038 : b 22 ≠ 18) (h15039 : b 22 ≠ 19)
    (h16144 : 29 ≤ C 15) (h16171 : C 14 ≤ 26) (branchEq : b 15 = 15) : False := by
  have h16188 : 15 ≤ b 15 := branchEq.ge
  have h16189 : b 15 ≤ 15 := branchEq.le
  have h16194 : 14 ≤ b 16 := R.lipLoForward (x:=15) h16188
  have h16196 : 16 ≤ b 16 := a87 (b 16) h16194 h344 h345
  have h16197 : 15 ≤ b 17 := R.lipLoForward (x:=16) h16196
  have h16200 : 16 ≤ b 17 := a69 (b 17) h16197 h12870
  have h16201 : 15 ≤ b 18 := R.lipLoForward (x:=17) h16200
  have h16205 : 16 ≤ b 18 := a69 (b 18) h16201 h12846
  have h16206 : 15 ≤ b 19 := R.lipLoForward (x:=18) h16205
  have h16209 : 18 ≤ b 19 := a122 (b 19) h16206 h12881 h12882 h12883
  have h16210 : 17 ≤ b 20 := R.lipLoForward (x:=19) h16209
  have h16213 : 20 ≤ b 20 := a121 (b 20) h16210 h12768 h12769 h12770
  have h16214 : 19 ≤ b 21 := R.lipLoForward (x:=20) h16213
  have h16219 : 18 ≤ b 22 := R.lipLoForward (x:=21) h16214
  have h16223 : 20 ≤ b 22 := a128 (b 22) h16219 h15038 h15039
  have h16224 : 19 ≤ b 23 := R.lipLoForward (x:=22) h16223
  have h16243 : 18 ≤ b 24 := R.lipLoForward (x:=23) h16224
  have h16261 : 17 ≤ b 25 := R.lipLoForward (x:=24) h16243
  have h16278 : 16 ≤ b 26 := R.lipLoForward (x:=25) h16261
  have h16294 : 15 ≤ b 27 := R.lipLoForward (x:=26) h16278
  have h16309 : 14 ≤ b 28 := R.lipLoForward (x:=27) h16294
  have h16323 : 13 ≤ b 29 := R.lipLoForward (x:=28) h16309
  have h16336 : 12 ≤ b 30 := R.lipLoForward (x:=29) h16323
  have h16348 : 11 ≤ b 31 := R.lipLoForward (x:=30) h16336
  have h16359 : 10 ≤ b 32 := R.lipLoForward (x:=31) h16348
  have h16369 : 9 ≤ b 33 := R.lipLoForward (x:=32) h16359
  have h16378 : 8 ≤ b 34 := R.lipLoForward (x:=33) h16369
  have h16386 : 7 ≤ b 35 := R.lipLoForward (x:=34) h16378
  have h16393 : 6 ≤ b 36 := R.lipLoForward (x:=35) h16386
  have h16399 : 5 ≤ b 37 := R.lipLoForward (x:=36) h16393
  have h16402 : 8 ≤ b 37 := a129 (b 37) h16399 h404 h405 h406
  have h16460 : False := R.winFalse (x:=15) (y:=37) h16188 h16189 h16402 h151 h153 h350 h16144 h16171
  exact h16460

theorem N123 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h33 : C 8 ≤ 12) (h63 : b 15 ≤ 15) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h337 : b 16 ≠ 7)
    (h338 : b 16 ≠ 8) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37) (h401 : b 15 ≠ 11) (h402 : b 15 ≠ 12)
    (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h12755 : b 20 ≠ 4) (h12756 : b 20 ≠ 5) (h12768 : b 20 ≠ 17)
    (h12769 : b 20 ≠ 18) (h12770 : b 20 ≠ 19) (h12846 : b 18 ≠ 15) (h12862 : b 17 ≠ 7) (h12870 : b 17 ≠ 15) (h12871 : b 19 ≠ 5)
    (h12872 : b 19 ≠ 6) (h12873 : b 19 ≠ 7) (h12874 : b 19 ≠ 8) (h12881 : b 19 ≠ 15) (h12882 : b 19 ≠ 16) (h12883 : b 19 ≠ 17)
    (h14981 : 7 ≤ b 15) (h15024 : b 22 ≠ 4) (h15025 : b 22 ≠ 5) (h15038 : b 22 ≠ 18) (h15039 : b 22 ≠ 19) (h16144 : 29 ≤ C 15)
    (h16161 : b 15 ≠ 8) (h16162 : b 15 ≠ 9) (h16163 : b 15 ≠ 10) (h16164 : b 15 ≠ 13) (h16165 : b 15 ≠ 14) (branchEq : C 14 = 26) : False := by
  have h16171 : C 14 ≤ 26 := branchEq.le
  rcases a89 (b 15) h14981 h63 h16161 h16162 h16163 h401 h402 h16164 h16165 with hcase | hcase
  · exact N124 (R:=R) h151 h153 h344 h345 h350 h404 h405 h406 h12768 h12769 h12770 h12846 h12870 h12881 h12882 h12883 h15038 h15039 h16144 h16171 hcase
  · exact N125 (R:=R) h33 h77 h81 h85 h90 h93 h97 h101 h337 h338 h12755 h12756 h12862 h12871 h12872 h12873 h12874 h15024 h15025 h16144 hcase

theorem N122 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h27 : b 6 ≤ 6)
    (h33 : C 8 ≤ 12) (h49 : C 12 ≤ 22) (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 14) (h63 : b 15 ≤ 15) (h65 : C 16 ≤ 32)
    (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53)
    (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65)
    (h113 : C 28 ≤ 69) (h115 : b 28 ≤ 17) (h117 : C 29 ≤ 71) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98)
    (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118)
    (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15)
    (h350 : 98 ≤ C 37) (h389 : 6 ≤ b 6) (h401 : b 15 ≠ 11) (h402 : b 15 ≠ 12) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6)
    (h406 : b 37 ≠ 7) (h12738 : C 5 ≤ 6) (h12755 : b 20 ≠ 4) (h12756 : b 20 ≠ 5) (h12768 : b 20 ≠ 17) (h12769 : b 20 ≠ 18)
    (h12770 : b 20 ≠ 19) (h12846 : b 18 ≠ 15) (h12862 : b 17 ≠ 7) (h12870 : b 17 ≠ 15) (h12871 : b 19 ≠ 5) (h12872 : b 19 ≠ 6)
    (h12873 : b 19 ≠ 7) (h12874 : b 19 ≠ 8) (h12881 : b 19 ≠ 15) (h12882 : b 19 ≠ 16) (h12883 : b 19 ≠ 17) (h14953 : 8 ≤ C 6)
    (h14954 : C 6 ≤ 8) (h14978 : 8 ≤ b 14) (h14981 : 7 ≤ b 15) (h14995 : C 7 ≤ 9) (h15024 : b 22 ≠ 4) (h15025 : b 22 ≠ 5)
    (h15038 : b 22 ≠ 18) (h15039 : b 22 ≠ 19) (h15540 : 24 ≤ C 13) (h15541 : C 13 ≤ 24) (branchEq : C 15 = 29) : False := by
  have h16144 : 29 ≤ C 15 := branchEq.ge
  have h16145 : C 15 ≤ 29 := branchEq.le
  have h16146 : 26 ≤ C 14 := R.curvLo (x:=14) h15540 h16144
  have h16158 : b 14 ≠ 10 := R.capNe (x:=14) (v:=10) h17 h97 h16146
  have h16159 : b 14 ≠ 11 := R.capNe (x:=14) (v:=11) h13 h101 h16146
  have h16160 : b 14 ≠ 12 := R.capNe (x:=14) (v:=12) h9 h105 h16146
  have h16161 : b 15 ≠ 8 := R.capNe (x:=15) (v:=8) h14995 h93 h16144
  have h16162 : b 15 ≠ 9 := R.capNe (x:=15) (v:=9) h14954 h97 h16144
  have h16163 : b 15 ≠ 10 := R.capNe (x:=15) (v:=10) h12738 h101 h16144
  have h16164 : b 15 ≠ 13 := R.capNe (x:=15) (v:=13) h9 h113 h16144
  have h16165 : b 15 ≠ 14 := R.capNe (x:=15) (v:=14) h5 h117 h16144
  rcases a112 (C 14) h16146 h57 with hcase | hcase
  · exact N123 (R:=R) h33 h63 h77 h81 h85 h90 h93 h97 h101 h151 h153 h337 h338 h344 h345 h350 h401 h402 h404 h405 h406 h12755 h12756 h12768 h12769 h12770 h12846 h12862 h12870 h12871 h12872 h12873 h12874 h12881 h12882 h12883 h14981 h15024 h15025 h15038 h15039 h16144 h16161 h16162 h16163 h16164 h16165 hcase
  · exact N126 (R:=R) h1 h5 h27 h49 h59 h65 h69 h73 h77 h81 h85 h89 h93 h109 h115 h117 h141 h145 h149 h153 h157 h161 h165 h169 h173 h177 h344 h345 h389 h12738 h12768 h12769 h12770 h12846 h12870 h12881 h12882 h12883 h14953 h14954 h14978 h15038 h15039 h15541 h16145 h16158 h16159 h16160 h16164 h16165 hcase

theorem N121 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h67 : b 16 ≤ 16)
    (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h151 : b 37 ≤ 8) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106)
    (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h333 : 32 ≤ C 16) (h342 : b 16 ≠ 12)
    (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37) (h402 : b 15 ≠ 12) (h404 : b 37 ≠ 5)
    (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h12768 : b 20 ≠ 17) (h12769 : b 20 ≠ 18) (h12770 : b 20 ≠ 19) (h12846 : b 18 ≠ 15)
    (h12870 : b 17 ≠ 15) (h12881 : b 19 ≠ 15) (h12882 : b 19 ≠ 16) (h12883 : b 19 ≠ 17) (h14978 : 8 ≤ b 14) (h15038 : b 22 ≠ 18)
    (h15039 : b 22 ≠ 19) (h15559 : C 15 ≤ 28) (branchEq : C 14 = 26) : False := by
  have h15867 : 26 ≤ C 14 := branchEq.ge
  have h15880 : b 14 ≠ 10 := R.capNe (x:=14) (v:=10) h17 h97 h15867
  have h15881 : b 14 ≠ 11 := R.capNe (x:=14) (v:=11) h13 h101 h15867
  have h15882 : b 14 ≠ 12 := R.capNe (x:=14) (v:=12) h9 h105 h15867
  have h15887 : b 14 ≠ 9 := R.winNeY (x:=3) (y:=14) (v:=9) h247 h15 h15559 h15867 h216 h9
  have h15888 : b 14 ≠ 8 := R.winNeY (x:=4) (y:=14) (v:=8) h204 h19 h15559 h15867 h200 h13
  have h15889 : 13 ≤ b 14 := a35 (b 14) h14978 h15888 h15887 h15880 h15881 h15882
  have h15892 : 12 ≤ b 15 := R.lipLoForward (x:=14) h15889
  have h15897 : 13 ≤ b 15 := a36 (b 15) h15892 h402
  have h15898 : 12 ≤ b 16 := R.lipLoForward (x:=15) h15897
  have h15900 : 16 ≤ b 16 := a37 (b 16) h15898 h342 h343 h344 h345
  have h15901 : 15 ≤ b 17 := R.lipLoForward (x:=16) h15900
  have h15904 : 16 ≤ b 17 := a69 (b 17) h15901 h12870
  have h15905 : 15 ≤ b 18 := R.lipLoForward (x:=17) h15904
  have h15909 : 16 ≤ b 18 := a69 (b 18) h15905 h12846
  have h15910 : 15 ≤ b 19 := R.lipLoForward (x:=18) h15909
  have h15913 : 18 ≤ b 19 := a122 (b 19) h15910 h12881 h12882 h12883
  have h15914 : 17 ≤ b 20 := R.lipLoForward (x:=19) h15913
  have h15917 : 20 ≤ b 20 := a121 (b 20) h15914 h12768 h12769 h12770
  have h15918 : 19 ≤ b 21 := R.lipLoForward (x:=20) h15917
  have h15923 : 18 ≤ b 22 := R.lipLoForward (x:=21) h15918
  have h15927 : 20 ≤ b 22 := a128 (b 22) h15923 h15038 h15039
  have h15928 : 19 ≤ b 23 := R.lipLoForward (x:=22) h15927
  have h15947 : 18 ≤ b 24 := R.lipLoForward (x:=23) h15928
  have h15965 : 17 ≤ b 25 := R.lipLoForward (x:=24) h15947
  have h15982 : 16 ≤ b 26 := R.lipLoForward (x:=25) h15965
  have h15998 : 15 ≤ b 27 := R.lipLoForward (x:=26) h15982
  have h16013 : 14 ≤ b 28 := R.lipLoForward (x:=27) h15998
  have h16027 : 13 ≤ b 29 := R.lipLoForward (x:=28) h16013
  have h16040 : 12 ≤ b 30 := R.lipLoForward (x:=29) h16027
  have h16052 : 11 ≤ b 31 := R.lipLoForward (x:=30) h16040
  have h16063 : 10 ≤ b 32 := R.lipLoForward (x:=31) h16052
  have h16073 : 9 ≤ b 33 := R.lipLoForward (x:=32) h16063
  have h16082 : 8 ≤ b 34 := R.lipLoForward (x:=33) h16073
  have h16090 : 7 ≤ b 35 := R.lipLoForward (x:=34) h16082
  have h16097 : 6 ≤ b 36 := R.lipLoForward (x:=35) h16090
  have h16103 : 5 ≤ b 37 := R.lipLoForward (x:=36) h16097
  have h16106 : 8 ≤ b 37 := a129 (b 37) h16103 h404 h405 h406
  have h16107 : 7 ≤ b 38 := R.lipLoForward (x:=37) h16106
  have h16142 : 102 ≤ C 38 := R.winLoNext (x:=16) (y:=37) h15900 h67 h16106 h151 h350 h333 h15559
  have h16143 : False := R.winFalse (x:=16) (y:=38) h15900 h67 h16107 h155 h157 h16142 h333 h15559
  exact h16143

theorem N120 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1) (h15 : b 3 ≤ 3)
    (h67 : b 16 ≤ 16) (h151 : b 37 ≤ 8) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3)
    (h333 : 32 ≤ C 16) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37)
    (h401 : b 15 ≠ 11) (h402 : b 15 ≠ 12) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h12768 : b 20 ≠ 17)
    (h12769 : b 20 ≠ 18) (h12770 : b 20 ≠ 19) (h12846 : b 18 ≠ 15) (h12870 : b 17 ≠ 15) (h12881 : b 19 ≠ 15) (h12882 : b 19 ≠ 16)
    (h12883 : b 19 ≠ 17) (h14975 : 9 ≤ b 13) (h15038 : b 22 ≠ 18) (h15039 : b 22 ≠ 19) (h15540 : 24 ≤ C 13) (h15553 : b 13 ≠ 11)
    (h15559 : C 15 ≤ 28) (h15576 : b 13 ≠ 10) (branchEq : C 14 = 25) : False := by
  have h15578 : C 14 ≤ 25 := branchEq.le
  have h15594 : b 13 ≠ 12 := R.winNeY (x:=1) (y:=13) (v:=12) h6 h7 h15578 h15540 h4 h1
  have h15595 : b 13 ≠ 9 := R.winNeY (x:=3) (y:=13) (v:=9) h247 h15 h15578 h15540 h216 h9
  have h15596 : 13 ≤ b 13 := a104 (b 13) h14975 h15595 h15576 h15553 h15594
  have h15600 : 12 ≤ b 14 := R.lipLoForward (x:=13) h15596
  have h15605 : 11 ≤ b 15 := R.lipLoForward (x:=14) h15600
  have h15610 : 13 ≤ b 15 := a105 (b 15) h15605 h401 h402
  have h15611 : 12 ≤ b 16 := R.lipLoForward (x:=15) h15610
  have h15613 : 16 ≤ b 16 := a37 (b 16) h15611 h342 h343 h344 h345
  have h15614 : 15 ≤ b 17 := R.lipLoForward (x:=16) h15613
  have h15617 : 16 ≤ b 17 := a69 (b 17) h15614 h12870
  have h15618 : 15 ≤ b 18 := R.lipLoForward (x:=17) h15617
  have h15622 : 16 ≤ b 18 := a69 (b 18) h15618 h12846
  have h15623 : 15 ≤ b 19 := R.lipLoForward (x:=18) h15622
  have h15626 : 18 ≤ b 19 := a122 (b 19) h15623 h12881 h12882 h12883
  have h15627 : 17 ≤ b 20 := R.lipLoForward (x:=19) h15626
  have h15630 : 20 ≤ b 20 := a121 (b 20) h15627 h12768 h12769 h12770
  have h15631 : 19 ≤ b 21 := R.lipLoForward (x:=20) h15630
  have h15636 : 18 ≤ b 22 := R.lipLoForward (x:=21) h15631
  have h15640 : 20 ≤ b 22 := a128 (b 22) h15636 h15038 h15039
  have h15641 : 19 ≤ b 23 := R.lipLoForward (x:=22) h15640
  have h15660 : 18 ≤ b 24 := R.lipLoForward (x:=23) h15641
  have h15678 : 17 ≤ b 25 := R.lipLoForward (x:=24) h15660
  have h15695 : 16 ≤ b 26 := R.lipLoForward (x:=25) h15678
  have h15711 : 15 ≤ b 27 := R.lipLoForward (x:=26) h15695
  have h15726 : 14 ≤ b 28 := R.lipLoForward (x:=27) h15711
  have h15740 : 13 ≤ b 29 := R.lipLoForward (x:=28) h15726
  have h15753 : 12 ≤ b 30 := R.lipLoForward (x:=29) h15740
  have h15765 : 11 ≤ b 31 := R.lipLoForward (x:=30) h15753
  have h15776 : 10 ≤ b 32 := R.lipLoForward (x:=31) h15765
  have h15786 : 9 ≤ b 33 := R.lipLoForward (x:=32) h15776
  have h15795 : 8 ≤ b 34 := R.lipLoForward (x:=33) h15786
  have h15803 : 7 ≤ b 35 := R.lipLoForward (x:=34) h15795
  have h15810 : 6 ≤ b 36 := R.lipLoForward (x:=35) h15803
  have h15816 : 5 ≤ b 37 := R.lipLoForward (x:=36) h15810
  have h15819 : 8 ≤ b 37 := a129 (b 37) h15816 h404 h405 h406
  have h15820 : 7 ≤ b 38 := R.lipLoForward (x:=37) h15819
  have h15865 : 102 ≤ C 38 := R.winLoNext (x:=16) (y:=37) h15613 h67 h15819 h151 h350 h333 h15559
  have h15866 : False := R.winFalse (x:=16) (y:=38) h15613 h67 h15820 h155 h157 h15865 h333 h15559
  exact h15866

theorem N119 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h67 : b 16 ≤ 16)
    (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h151 : b 37 ≤ 8) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106)
    (h196 : 1 ≤ C 2) (h198 : 2 ≤ b 2) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3)
    (h331 : 25 ≤ C 14) (h333 : 32 ≤ C 16) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15)
    (h350 : 98 ≤ C 37) (h401 : b 15 ≠ 11) (h402 : b 15 ≠ 12) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7)
    (h12768 : b 20 ≠ 17) (h12769 : b 20 ≠ 18) (h12770 : b 20 ≠ 19) (h12846 : b 18 ≠ 15) (h12870 : b 17 ≠ 15) (h12881 : b 19 ≠ 15)
    (h12882 : b 19 ≠ 16) (h12883 : b 19 ≠ 17) (h14975 : 9 ≤ b 13) (h14978 : 8 ≤ b 14) (h15038 : b 22 ≠ 18) (h15039 : b 22 ≠ 19)
    (h15540 : 24 ≤ C 13) (h15553 : b 13 ≠ 11) (branchEq : C 15 = 28) : False := by
  have h15559 : C 15 ≤ 28 := branchEq.le
  have h15560 : C 14 ≤ 26 := R.curvHiLeft (x:=15) h15559 h333
  have h15576 : b 13 ≠ 10 := R.winNeY (x:=2) (y:=13) (v:=10) h198 h11 h15560 h15540 h196 h5
  rcases a14 (C 14) h331 h15560 with hcase | hcase
  · exact N120 (R:=R) h1 h4 h6 h7 h9 h15 h67 h151 h155 h157 h216 h247 h333 h342 h343 h344 h345 h350 h401 h402 h404 h405 h406 h12768 h12769 h12770 h12846 h12870 h12881 h12882 h12883 h14975 h15038 h15039 h15540 h15553 h15559 h15576 hcase
  · exact N121 (R:=R) h9 h13 h15 h17 h19 h67 h97 h101 h105 h151 h155 h157 h200 h204 h216 h247 h333 h342 h343 h344 h345 h350 h402 h404 h405 h406 h12768 h12769 h12770 h12846 h12870 h12881 h12882 h12883 h14978 h15038 h15039 h15559 hcase

theorem N118 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h27 : b 6 ≤ 6)
    (h33 : C 8 ≤ 12) (h49 : C 12 ≤ 22) (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 14) (h61 : C 15 ≤ 29) (h63 : b 15 ≤ 15)
    (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45)
    (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60)
    (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h115 : b 28 ≤ 17) (h117 : C 29 ≤ 71) (h141 : C 35 ≤ 92)
    (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106)
    (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h196 : 1 ≤ C 2)
    (h198 : 2 ≤ b 2) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h331 : 25 ≤ C 14)
    (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14)
    (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37) (h376 : 28 ≤ C 15) (h389 : 6 ≤ b 6) (h401 : b 15 ≠ 11) (h402 : b 15 ≠ 12)
    (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h12738 : C 5 ≤ 6) (h12755 : b 20 ≠ 4) (h12756 : b 20 ≠ 5)
    (h12768 : b 20 ≠ 17) (h12769 : b 20 ≠ 18) (h12770 : b 20 ≠ 19) (h12846 : b 18 ≠ 15) (h12862 : b 17 ≠ 7) (h12870 : b 17 ≠ 15)
    (h12871 : b 19 ≠ 5) (h12872 : b 19 ≠ 6) (h12873 : b 19 ≠ 7) (h12874 : b 19 ≠ 8) (h12881 : b 19 ≠ 15) (h12882 : b 19 ≠ 16)
    (h12883 : b 19 ≠ 17) (h14953 : 8 ≤ C 6) (h14954 : C 6 ≤ 8) (h14975 : 9 ≤ b 13) (h14978 : 8 ≤ b 14) (h14981 : 7 ≤ b 15)
    (h14995 : C 7 ≤ 9) (h15024 : b 22 ≠ 4) (h15025 : b 22 ≠ 5) (h15038 : b 22 ≠ 18) (h15039 : b 22 ≠ 19) (branchEq : C 13 = 24) : False := by
  have h15540 : 24 ≤ C 13 := branchEq.ge
  have h15541 : C 13 ≤ 24 := branchEq.le
  have h15553 : b 13 ≠ 11 := R.capNe (x:=13) (v:=11) h9 h97 h15540
  rcases a25 (C 15) h376 h61 with hcase | hcase
  · exact N119 (R:=R) h1 h4 h5 h6 h7 h9 h11 h13 h15 h17 h19 h67 h97 h101 h105 h151 h155 h157 h196 h198 h200 h204 h216 h247 h331 h333 h342 h343 h344 h345 h350 h401 h402 h404 h405 h406 h12768 h12769 h12770 h12846 h12870 h12881 h12882 h12883 h14975 h14978 h15038 h15039 h15540 h15553 hcase
  · exact N122 (R:=R) h1 h5 h9 h13 h17 h27 h33 h49 h57 h59 h63 h65 h69 h73 h77 h81 h85 h89 h90 h93 h97 h101 h105 h109 h113 h115 h117 h141 h145 h149 h151 h153 h157 h161 h165 h169 h173 h177 h337 h338 h344 h345 h350 h389 h401 h402 h404 h405 h406 h12738 h12755 h12756 h12768 h12769 h12770 h12846 h12862 h12870 h12871 h12872 h12873 h12874 h12881 h12882 h12883 h14953 h14954 h14978 h14981 h14995 h15024 h15025 h15038 h15039 h15540 h15541 hcase

theorem N117 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h11 : b 2 ≤ 2)
    (h61 : C 15 ≤ 29) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h151 : b 37 ≤ 8) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106)
    (h196 : 1 ≤ C 2) (h198 : 2 ≤ b 2) (h333 : 32 ≤ C 16) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10)
    (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37)
    (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h12768 : b 20 ≠ 17) (h12769 : b 20 ≠ 18)
    (h12770 : b 20 ≠ 19) (h12846 : b 18 ≠ 15) (h12870 : b 17 ≠ 15) (h12881 : b 19 ≠ 15) (h12882 : b 19 ≠ 16) (h12883 : b 19 ≠ 17)
    (h14961 : 22 ≤ C 12) (h14968 : 10 ≤ b 12) (h15038 : b 22 ≠ 18) (h15039 : b 22 ≠ 19) (branchEq : C 13 = 23) : False := by
  have h15184 : C 13 ≤ 23 := branchEq.le
  have h15185 : C 14 ≤ 26 := R.curvHiRight (x:=13) h15184 h14961
  have h15201 : b 12 ≠ 11 := R.winNeY (x:=1) (y:=12) (v:=11) h6 h7 h15184 h14961 h4 h1
  have h15202 : b 12 ≠ 10 := R.winNeY (x:=2) (y:=12) (v:=10) h198 h11 h15184 h14961 h196 h5
  have h15203 : 12 ≤ b 12 := a101 (b 12) h14968 h15202 h15201
  have h15204 : 11 ≤ b 13 := R.lipLoForward (x:=12) h15203
  have h15207 : 10 ≤ b 14 := R.lipLoForward (x:=13) h15204
  have h15210 : 9 ≤ b 15 := R.lipLoForward (x:=14) h15207
  have h15213 : 8 ≤ b 16 := R.lipLoForward (x:=15) h15210
  have h15215 : 16 ≤ b 16 := a102 (b 16) h15213 h338 h339 h340 h341 h342 h343 h344 h345
  have h15216 : 15 ≤ b 17 := R.lipLoForward (x:=16) h15215
  have h15219 : 16 ≤ b 17 := a69 (b 17) h15216 h12870
  have h15220 : 15 ≤ b 18 := R.lipLoForward (x:=17) h15219
  have h15224 : 16 ≤ b 18 := a69 (b 18) h15220 h12846
  have h15225 : 15 ≤ b 19 := R.lipLoForward (x:=18) h15224
  have h15228 : 18 ≤ b 19 := a122 (b 19) h15225 h12881 h12882 h12883
  have h15229 : 17 ≤ b 20 := R.lipLoForward (x:=19) h15228
  have h15232 : 20 ≤ b 20 := a121 (b 20) h15229 h12768 h12769 h12770
  have h15233 : 19 ≤ b 21 := R.lipLoForward (x:=20) h15232
  have h15238 : 18 ≤ b 22 := R.lipLoForward (x:=21) h15233
  have h15242 : 20 ≤ b 22 := a128 (b 22) h15238 h15038 h15039
  have h15243 : 19 ≤ b 23 := R.lipLoForward (x:=22) h15242
  have h15262 : 18 ≤ b 24 := R.lipLoForward (x:=23) h15243
  have h15280 : 17 ≤ b 25 := R.lipLoForward (x:=24) h15262
  have h15297 : 16 ≤ b 26 := R.lipLoForward (x:=25) h15280
  have h15313 : 15 ≤ b 27 := R.lipLoForward (x:=26) h15297
  have h15328 : 14 ≤ b 28 := R.lipLoForward (x:=27) h15313
  have h15342 : 13 ≤ b 29 := R.lipLoForward (x:=28) h15328
  have h15355 : 12 ≤ b 30 := R.lipLoForward (x:=29) h15342
  have h15367 : 11 ≤ b 31 := R.lipLoForward (x:=30) h15355
  have h15378 : 10 ≤ b 32 := R.lipLoForward (x:=31) h15367
  have h15388 : 9 ≤ b 33 := R.lipLoForward (x:=32) h15378
  have h15397 : 8 ≤ b 34 := R.lipLoForward (x:=33) h15388
  have h15405 : 7 ≤ b 35 := R.lipLoForward (x:=34) h15397
  have h15412 : 6 ≤ b 36 := R.lipLoForward (x:=35) h15405
  have h15418 : 5 ≤ b 37 := R.lipLoForward (x:=36) h15412
  have h15421 : 8 ≤ b 37 := a129 (b 37) h15418 h404 h405 h406
  have h15422 : 7 ≤ b 38 := R.lipLoForward (x:=37) h15421
  have h15462 : C 38 ≤ 101 := R.winHiY (x:=16) (y:=38) h15215 h67 h15422 h155 h157 h333 h61
  have h15463 : 29 ≤ C 15 := R.winLoPrev (x:=16) (y:=38) h15215 h67 h15422 h155 h157 h425 h333
  have h15483 : 15 ≤ b 15 := R.lipLoBack (x:=15) h15215
  have h15539 : False := R.winFalse (x:=15) (y:=37) h15483 h63 h15421 h151 h15462 h350 h15463 h15185
  exact h15539

theorem N116 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h27 : b 6 ≤ 6)
    (h33 : C 8 ≤ 12) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 14) (h61 : C 15 ≤ 29)
    (h63 : b 15 ≤ 15) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h115 : b 28 ≤ 17) (h117 : C 29 ≤ 71)
    (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7)
    (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128)
    (h196 : 1 ≤ C 2) (h198 : 2 ≤ b 2) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3)
    (h331 : 25 ≤ C 14) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10)
    (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37)
    (h376 : 28 ≤ C 15) (h389 : 6 ≤ b 6) (h401 : b 15 ≠ 11) (h402 : b 15 ≠ 12) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6)
    (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h12738 : C 5 ≤ 6) (h12755 : b 20 ≠ 4) (h12756 : b 20 ≠ 5) (h12768 : b 20 ≠ 17)
    (h12769 : b 20 ≠ 18) (h12770 : b 20 ≠ 19) (h12846 : b 18 ≠ 15) (h12862 : b 17 ≠ 7) (h12870 : b 17 ≠ 15) (h12871 : b 19 ≠ 5)
    (h12872 : b 19 ≠ 6) (h12873 : b 19 ≠ 7) (h12874 : b 19 ≠ 8) (h12881 : b 19 ≠ 15) (h12882 : b 19 ≠ 16) (h12883 : b 19 ≠ 17)
    (h14953 : 8 ≤ C 6) (h14954 : C 6 ≤ 8) (h14961 : 22 ≤ C 12) (h14968 : 10 ≤ b 12) (h14973 : 19 ≤ C 11) (h14974 : 23 ≤ C 13)
    (h14975 : 9 ≤ b 13) (h14978 : 8 ≤ b 14) (h14981 : 7 ≤ b 15) (h14995 : C 7 ≤ 9) (branchEq : b 11 = 11) : False := by
  have h15010 : 11 ≤ b 11 := branchEq.ge
  have h15011 : b 11 ≤ 11 := branchEq.le
  have h15022 : b 11 = 11 := le_antisymm h15011 h15010
  have h15023 : 49 ≤ C 22 := R.capLoRight (x:=11) (v:=11) h15022 h14973 h1
  have h15024 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h15023
  have h15025 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h15023
  have h15038 : b 22 ≠ 18 := R.capNe (x:=22) (v:=18) h17 h161 h15023
  have h15039 : b 22 ≠ 19 := R.capNe (x:=22) (v:=19) h13 h165 h15023
  rcases a113 (C 13) h14974 h53 with hcase | hcase
  · exact N117 (R:=R) h1 h4 h5 h6 h7 h11 h61 h63 h67 h151 h155 h157 h196 h198 h333 h338 h339 h340 h341 h342 h343 h344 h345 h350 h404 h405 h406 h425 h12768 h12769 h12770 h12846 h12870 h12881 h12882 h12883 h14961 h14968 h15038 h15039 hcase
  · exact N118 (R:=R) h1 h4 h5 h6 h7 h9 h11 h13 h15 h17 h19 h27 h33 h49 h57 h59 h61 h63 h65 h67 h69 h73 h77 h81 h85 h89 h90 h93 h97 h101 h105 h109 h113 h115 h117 h141 h145 h149 h151 h153 h155 h157 h161 h165 h169 h173 h177 h196 h198 h200 h204 h216 h247 h331 h333 h337 h338 h342 h343 h344 h345 h350 h376 h389 h401 h402 h404 h405 h406 h12738 h12755 h12756 h12768 h12769 h12770 h12846 h12862 h12870 h12871 h12872 h12873 h12874 h12881 h12882 h12883 h14953 h14954 h14975 h14978 h14981 h14995 h15024 h15025 h15038 h15039 hcase

theorem N115 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h27 : b 6 ≤ 6)
    (h33 : C 8 ≤ 12) (h41 : C 10 ≤ 17) (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27)
    (h59 : b 14 ≤ 14) (h61 : C 15 ≤ 29) (h63 : b 15 ≤ 15) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69)
    (h115 : b 28 ≤ 17) (h117 : C 29 ≤ 71) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8)
    (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118)
    (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h196 : 1 ≤ C 2) (h198 : 2 ≤ b 2) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4)
    (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h331 : 25 ≤ C 14) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8)
    (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14)
    (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37) (h376 : 28 ≤ C 15) (h389 : 6 ≤ b 6) (h401 : b 15 ≠ 11) (h402 : b 15 ≠ 12)
    (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h12738 : C 5 ≤ 6) (h12755 : b 20 ≠ 4)
    (h12756 : b 20 ≠ 5) (h12768 : b 20 ≠ 17) (h12769 : b 20 ≠ 18) (h12770 : b 20 ≠ 19) (h12846 : b 18 ≠ 15) (h12862 : b 17 ≠ 7)
    (h12870 : b 17 ≠ 15) (h12871 : b 19 ≠ 5) (h12872 : b 19 ≠ 6) (h12873 : b 19 ≠ 7) (h12874 : b 19 ≠ 8) (h12881 : b 19 ≠ 15)
    (h12882 : b 19 ≠ 16) (h12883 : b 19 ≠ 17) (h14953 : 8 ≤ C 6) (h14954 : C 6 ≤ 8) (h14961 : 22 ≤ C 12) (h14968 : 10 ≤ b 12)
    (h14973 : 19 ≤ C 11) (h14974 : 23 ≤ C 13) (h14975 : 9 ≤ b 13) (h14978 : 8 ≤ b 14) (h14981 : 7 ≤ b 15) (h14984 : 6 ≤ b 16)
    (h14993 : 10 ≤ b 11) (branchEq : C 7 = 9) : False := by
  have h14995 : C 7 ≤ 9 := branchEq.le
  rcases a131 (b 11) h14993 h47 with hcase | hcase
  · exact N116 (R:=R) h1 h4 h5 h6 h7 h9 h11 h13 h15 h17 h19 h27 h33 h49 h53 h57 h59 h61 h63 h65 h67 h69 h73 h77 h81 h85 h89 h90 h93 h97 h101 h105 h109 h113 h115 h117 h141 h145 h149 h151 h153 h155 h157 h161 h165 h169 h173 h177 h196 h198 h200 h204 h216 h247 h331 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h350 h376 h389 h401 h402 h404 h405 h406 h425 h12738 h12755 h12756 h12768 h12769 h12770 h12846 h12862 h12870 h12871 h12872 h12873 h12874 h12881 h12882 h12883 h14953 h14954 h14961 h14968 h14973 h14974 h14975 h14978 h14981 h14995 hcase
  · exact N127 (R:=R) h41 h69 h73 h77 h81 h85 h90 h93 h97 h101 h105 h109 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h12755 h12756 h12862 h12871 h12872 h12873 h12874 h14984 hcase

theorem N114 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h27 : b 6 ≤ 6)
    (h29 : C 7 ≤ 10) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h41 : C 10 ≤ 17) (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 22)
    (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 14) (h61 : C 15 ≤ 29) (h63 : b 15 ≤ 15) (h65 : C 16 ≤ 32)
    (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48)
    (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62)
    (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h115 : b 28 ≤ 17) (h117 : C 29 ≤ 71) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95)
    (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110)
    (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h196 : 1 ≤ C 2) (h198 : 2 ≤ b 2)
    (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h286 : 9 ≤ C 7) (h298 : 7 ≤ b 7)
    (h331 : 25 ≤ C 14) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10)
    (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37)
    (h376 : 28 ≤ C 15) (h389 : 6 ≤ b 6) (h401 : b 15 ≠ 11) (h402 : b 15 ≠ 12) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6)
    (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h12738 : C 5 ≤ 6) (h12744 : 17 ≤ C 10) (h12755 : b 20 ≠ 4) (h12756 : b 20 ≠ 5)
    (h12768 : b 20 ≠ 17) (h12769 : b 20 ≠ 18) (h12770 : b 20 ≠ 19) (h12799 : 9 ≤ b 11) (h12804 : 8 ≤ b 12) (h12846 : b 18 ≠ 15)
    (h12862 : b 17 ≠ 7) (h12870 : b 17 ≠ 15) (h12871 : b 19 ≠ 5) (h12872 : b 19 ≠ 6) (h12873 : b 19 ≠ 7) (h12874 : b 19 ≠ 8)
    (h12881 : b 19 ≠ 15) (h12882 : b 19 ≠ 16) (h12883 : b 19 ≠ 17) (branchEq : C 6 = 8) : False := by
  have h14953 : 8 ≤ C 6 := branchEq.ge
  have h14954 : C 6 ≤ 8 := branchEq.le
  have h14960 : b 6 = 6 := le_antisymm h27 h389
  have h14961 : 22 ≤ C 12 := R.capLoRight (x:=6) (v:=6) h14960 h14953 h1
  have h14966 : b 12 ≠ 8 := R.capNe (x:=12) (v:=8) h17 h81 h14961
  have h14967 : b 12 ≠ 9 := R.capNe (x:=12) (v:=9) h13 h85 h14961
  have h14968 : 10 ≤ b 12 := a133 (b 12) h12804 h14966 h14967
  have h14973 : 19 ≤ C 11 := R.curvLo (x:=11) h12744 h14961
  have h14974 : 23 ≤ C 13 := R.curvLo (x:=13) h14961 h331
  have h14975 : 9 ≤ b 13 := R.lipLoForward (x:=12) h14968
  have h14978 : 8 ≤ b 14 := R.lipLoForward (x:=13) h14975
  have h14981 : 7 ≤ b 15 := R.lipLoForward (x:=14) h14978
  have h14984 : 6 ≤ b 16 := R.lipLoForward (x:=15) h14981
  have h14992 : b 11 ≠ 9 := R.capNe (x:=11) (v:=9) h9 h81 h14973
  have h14993 : 10 ≤ b 11 := a98 (b 11) h12799 h14992
  rcases a99 (C 7) h286 h29 with hcase | hcase
  · exact N115 (R:=R) h1 h4 h5 h6 h7 h9 h11 h13 h15 h17 h19 h27 h33 h41 h47 h49 h53 h57 h59 h61 h63 h65 h67 h69 h73 h77 h81 h85 h89 h90 h93 h97 h101 h105 h109 h113 h115 h117 h141 h145 h149 h151 h153 h155 h157 h161 h165 h169 h173 h177 h196 h198 h200 h204 h216 h247 h331 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h350 h376 h389 h401 h402 h404 h405 h406 h425 h12738 h12755 h12756 h12768 h12769 h12770 h12846 h12862 h12870 h12871 h12872 h12873 h12874 h12881 h12882 h12883 h14953 h14954 h14961 h14968 h14973 h14974 h14975 h14978 h14981 h14984 h14993 hcase
  · exact N128 (R:=R) h1 h5 h9 h13 h17 h27 h31 h49 h53 h57 h59 h61 h65 h69 h73 h77 h81 h85 h89 h93 h97 h101 h105 h109 h115 h117 h141 h145 h149 h153 h157 h161 h165 h169 h173 h177 h298 h342 h343 h344 h345 h389 h12738 h12768 h12769 h12770 h12846 h12870 h12881 h12882 h12883 h14953 h14954 h14978 hcase

theorem N113 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h27 : b 6 ≤ 6)
    (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 14)
    (h61 : C 15 ≤ 29) (h65 : C 16 ≤ 32) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h115 : b 28 ≤ 17) (h119 : b 29 ≤ 16)
    (h121 : C 30 ≤ 74) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128)
    (h298 : 7 ≤ b 7) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h389 : 6 ≤ b 6)
    (h12738 : C 5 ≤ 6) (h12768 : b 20 ≠ 17) (h12769 : b 20 ≠ 18) (h12770 : b 20 ≠ 19) (h12814 : 6 ≤ b 14) (h12846 : b 18 ≠ 15)
    (h12870 : b 17 ≠ 15) (h12881 : b 19 ≠ 15) (h12882 : b 19 ≠ 16) (h12883 : b 19 ≠ 17) (h13093 : 7 ≤ C 6) (h13094 : C 6 ≤ 7)
    (branchEq : C 7 = 10) : False := by
  have h14586 : 10 ≤ C 7 := branchEq.ge
  have h14587 : C 7 ≤ 10 := branchEq.le
  have h14594 : b 7 = 7 := le_antisymm h31 h298
  have h14595 : 27 ≤ C 14 := R.capLoRight (x:=7) (v:=7) h14594 h14586 h1
  have h14599 : b 14 ≠ 6 := R.capNe (x:=14) (v:=6) h33 h81 h14595
  have h14600 : b 14 ≠ 7 := R.capNe (x:=14) (v:=7) h14587 h85 h14595
  have h14601 : b 14 ≠ 8 := R.capNe (x:=14) (v:=8) h13094 h89 h14595
  have h14602 : b 14 ≠ 9 := R.capNe (x:=14) (v:=9) h12738 h93 h14595
  have h14603 : b 14 ≠ 10 := R.capNe (x:=14) (v:=10) h17 h97 h14595
  have h14604 : b 14 ≠ 11 := R.capNe (x:=14) (v:=11) h13 h101 h14595
  have h14605 : b 14 ≠ 12 := R.capNe (x:=14) (v:=12) h9 h105 h14595
  have h14606 : b 14 ≠ 13 := R.capNe (x:=14) (v:=13) h5 h109 h14595
  have h14607 : 14 ≤ b 14 := a126 (b 14) h12814 h14599 h14600 h14601 h14602 h14603 h14604 h14605 h14606
  have h14608 : b 14 = 14 := le_antisymm h59 h14607
  have h14609 : 68 ≤ C 28 := R.capLoRight (x:=14) (v:=14) h14608 h14595 h1
  have h14619 : b 28 ≠ 12 := R.capNe (x:=28) (v:=12) h65 h161 h14609
  have h14620 : b 28 ≠ 13 := R.capNe (x:=28) (v:=13) h61 h165 h14609
  have h14621 : b 28 ≠ 14 := R.capNe (x:=28) (v:=14) h57 h169 h14609
  have h14622 : b 28 ≠ 15 := R.capNe (x:=28) (v:=15) h53 h173 h14609
  have h14623 : b 28 ≠ 16 := R.capNe (x:=28) (v:=16) h49 h177 h14609
  have h14652 : 13 ≤ b 15 := R.lipLoForward (x:=14) h14607
  have h14658 : 12 ≤ b 16 := R.lipLoForward (x:=15) h14652
  have h14661 : 16 ≤ b 16 := a37 (b 16) h14658 h342 h343 h344 h345
  have h14662 : 15 ≤ b 17 := R.lipLoForward (x:=16) h14661
  have h14665 : 16 ≤ b 17 := a69 (b 17) h14662 h12870
  have h14666 : 15 ≤ b 18 := R.lipLoForward (x:=17) h14665
  have h14670 : 16 ≤ b 18 := a69 (b 18) h14666 h12846
  have h14671 : 15 ≤ b 19 := R.lipLoForward (x:=18) h14670
  have h14675 : 18 ≤ b 19 := a122 (b 19) h14671 h12881 h12882 h12883
  have h14676 : 17 ≤ b 20 := R.lipLoForward (x:=19) h14675
  have h14679 : 20 ≤ b 20 := a121 (b 20) h14676 h12768 h12769 h12770
  have h14680 : 19 ≤ b 21 := R.lipLoForward (x:=20) h14679
  have h14699 : 18 ≤ b 22 := R.lipLoForward (x:=21) h14680
  have h14717 : 17 ≤ b 23 := R.lipLoForward (x:=22) h14699
  have h14734 : 16 ≤ b 24 := R.lipLoForward (x:=23) h14717
  have h14750 : 15 ≤ b 25 := R.lipLoForward (x:=24) h14734
  have h14765 : 14 ≤ b 26 := R.lipLoForward (x:=25) h14750
  have h14779 : 13 ≤ b 27 := R.lipLoForward (x:=26) h14765
  have h14792 : 12 ≤ b 28 := R.lipLoForward (x:=27) h14779
  have h14795 : 17 ≤ b 28 := a127 (b 28) h14792 h14619 h14620 h14621 h14622 h14623
  have h14796 : 16 ≤ b 29 := R.lipLoForward (x:=28) h14795
  have h14949 : 71 ≤ C 29 := R.winLoNext (x:=6) (y:=28) h389 h27 h14795 h115 h14609 h13093 h12738
  have h14952 : False := R.winFalse (x:=7) (y:=29) h298 h31 h14796 h119 h121 h14949 h14586 h13094
  exact h14952

theorem N112 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h33 : C 8 ≤ 12) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48)
    (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65)
    (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h12755 : b 20 ≠ 4) (h12756 : b 20 ≠ 5) (h12862 : b 17 ≠ 7) (h12871 : b 19 ≠ 5)
    (h12872 : b 19 ≠ 6) (h12873 : b 19 ≠ 7) (h12874 : b 19 ≠ 8) (h14048 : 29 ≤ C 15) (branchEq : b 15 = 7) : False := by
  have h14424 : 7 ≤ b 15 := branchEq.ge
  have h14425 : b 15 ≤ 7 := branchEq.le
  have h14433 : b 16 ≤ 8 := R.lipHiForward (x:=15) h14425
  have h14435 : b 16 ≤ 6 := a88 (b 16) h14433 h337 h338
  have h14436 : b 17 ≤ 7 := R.lipHiForward (x:=16) h14435
  have h14439 : b 17 ≤ 6 := a11 (b 17) h14436 h12862
  have h14440 : b 18 ≤ 7 := R.lipHiForward (x:=17) h14439
  have h14444 : b 19 ≤ 8 := R.lipHiForward (x:=18) h14440
  have h14447 : b 19 ≤ 4 := a125 (b 19) h14444 h12871 h12872 h12873 h12874
  have h14448 : b 20 ≤ 5 := R.lipHiForward (x:=19) h14447
  have h14450 : b 20 ≤ 3 := a6 (b 20) h14448 h12755 h12756
  have h14451 : b 21 ≤ 4 := R.lipHiForward (x:=20) h14450
  have h14469 : b 22 ≤ 5 := R.lipHiForward (x:=21) h14451
  have h14577 : b 15 = 7 := le_antisymm h14425 h14424
  have h14578 : 53 ≤ C 22 := R.capLoRight (x:=15) (v:=7) h14577 h14048 h33
  have h14580 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h14578
  have h14581 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h81 h97 h14578
  have h14582 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h14578
  have h14583 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h14578
  have h14584 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h14578
  have h14585 : False := a22 (b 22) h90 h14469 h14580 h14581 h14582 h14583 h14584
  exact h14585

theorem N111 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h57 : C 14 ≤ 27) (h67 : b 16 ≤ 16) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45)
    (h151 : b 37 ≤ 8) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118)
    (h333 : 32 ≤ C 16) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7)
    (h12768 : b 20 ≠ 17) (h12769 : b 20 ≠ 18) (h12770 : b 20 ≠ 19) (h12846 : b 18 ≠ 15) (h12870 : b 17 ≠ 15) (h12881 : b 19 ≠ 15)
    (h12882 : b 19 ≠ 16) (h12883 : b 19 ≠ 17) (h14048 : 29 ≤ C 15) (h14049 : C 15 ≤ 29) (branchEq : b 15 = 15) : False := by
  have h14075 : 15 ≤ b 15 := branchEq.ge
  have h14076 : b 15 ≤ 15 := branchEq.le
  have h14086 : 14 ≤ b 16 := R.lipLoForward (x:=15) h14075
  have h14088 : 16 ≤ b 16 := a87 (b 16) h14086 h344 h345
  have h14089 : 15 ≤ b 17 := R.lipLoForward (x:=16) h14088
  have h14092 : 16 ≤ b 17 := a69 (b 17) h14089 h12870
  have h14093 : 15 ≤ b 18 := R.lipLoForward (x:=17) h14092
  have h14097 : 16 ≤ b 18 := a69 (b 18) h14093 h12846
  have h14098 : 15 ≤ b 19 := R.lipLoForward (x:=18) h14097
  have h14101 : 18 ≤ b 19 := a122 (b 19) h14098 h12881 h12882 h12883
  have h14102 : 17 ≤ b 20 := R.lipLoForward (x:=19) h14101
  have h14105 : 20 ≤ b 20 := a121 (b 20) h14102 h12768 h12769 h12770
  have h14106 : 19 ≤ b 21 := R.lipLoForward (x:=20) h14105
  have h14125 : 18 ≤ b 22 := R.lipLoForward (x:=21) h14106
  have h14143 : 17 ≤ b 23 := R.lipLoForward (x:=22) h14125
  have h14160 : 16 ≤ b 24 := R.lipLoForward (x:=23) h14143
  have h14176 : 15 ≤ b 25 := R.lipLoForward (x:=24) h14160
  have h14191 : 14 ≤ b 26 := R.lipLoForward (x:=25) h14176
  have h14205 : 13 ≤ b 27 := R.lipLoForward (x:=26) h14191
  have h14218 : 12 ≤ b 28 := R.lipLoForward (x:=27) h14205
  have h14230 : 11 ≤ b 29 := R.lipLoForward (x:=28) h14218
  have h14241 : 10 ≤ b 30 := R.lipLoForward (x:=29) h14230
  have h14306 : b 15 = 15 := le_antisymm h14076 h14075
  have h14307 : 73 ≤ C 30 := R.capLoRight (x:=15) (v:=15) h14306 h14048 h1
  have h14311 : b 30 ≠ 10 := R.capNe (x:=30) (v:=10) h81 h161 h14307
  have h14312 : b 30 ≠ 11 := R.capNe (x:=30) (v:=11) h77 h165 h14307
  have h14313 : b 30 ≠ 12 := R.capNe (x:=30) (v:=12) h73 h169 h14307
  have h14314 : 13 ≤ b 30 := a124 (b 30) h14241 h14311 h14312 h14313
  have h14369 : 12 ≤ b 31 := R.lipLoForward (x:=30) h14314
  have h14373 : 11 ≤ b 32 := R.lipLoForward (x:=31) h14369
  have h14376 : 10 ≤ b 33 := R.lipLoForward (x:=32) h14373
  have h14380 : 9 ≤ b 34 := R.lipLoForward (x:=33) h14376
  have h14384 : 8 ≤ b 35 := R.lipLoForward (x:=34) h14380
  have h14388 : 7 ≤ b 36 := R.lipLoForward (x:=35) h14384
  have h14392 : 6 ≤ b 37 := R.lipLoForward (x:=36) h14388
  have h14394 : 8 ≤ b 37 := a34 (b 37) h14392 h405 h406
  have h14395 : 7 ≤ b 38 := R.lipLoForward (x:=37) h14394
  have h14421 : 102 ≤ C 38 := R.winLoNext (x:=15) (y:=37) h14075 h14076 h14394 h151 h350 h14048 h57
  have h14423 : False := R.winFalse (x:=16) (y:=38) h14088 h67 h14395 h155 h157 h14421 h333 h14049
  exact h14423

theorem N110 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h33 : C 8 ≤ 12) (h37 : C 9 ≤ 14) (h41 : C 10 ≤ 17)
    (h57 : C 14 ≤ 27) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60)
    (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h151 : b 37 ≤ 8) (h155 : b 38 ≤ 7)
    (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7)
    (h338 : b 16 ≠ 8) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37) (h401 : b 15 ≠ 11) (h402 : b 15 ≠ 12)
    (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h12738 : C 5 ≤ 6) (h12755 : b 20 ≠ 4) (h12756 : b 20 ≠ 5) (h12768 : b 20 ≠ 17)
    (h12769 : b 20 ≠ 18) (h12770 : b 20 ≠ 19) (h12819 : 5 ≤ b 15) (h12846 : b 18 ≠ 15) (h12862 : b 17 ≠ 7) (h12870 : b 17 ≠ 15)
    (h12871 : b 19 ≠ 5) (h12872 : b 19 ≠ 6) (h12873 : b 19 ≠ 7) (h12874 : b 19 ≠ 8) (h12881 : b 19 ≠ 15) (h12882 : b 19 ≠ 16)
    (h12883 : b 19 ≠ 17) (h13105 : b 15 ≠ 9) (h13111 : C 7 ≤ 9) (branchEq : C 15 = 29) : False := by
  have h14048 : 29 ≤ C 15 := branchEq.ge
  have h14049 : C 15 ≤ 29 := branchEq.le
  have h14060 : b 15 ≠ 5 := R.capNe (x:=15) (v:=5) h41 h81 h14048
  have h14061 : b 15 ≠ 6 := R.capNe (x:=15) (v:=6) h37 h85 h14048
  have h14062 : b 15 ≠ 8 := R.capNe (x:=15) (v:=8) h13111 h93 h14048
  have h14063 : b 15 ≠ 10 := R.capNe (x:=15) (v:=10) h12738 h101 h14048
  have h14064 : b 15 ≠ 13 := R.capNe (x:=15) (v:=13) h9 h113 h14048
  have h14065 : b 15 ≠ 14 := R.capNe (x:=15) (v:=14) h5 h117 h14048
  have h14066 : 7 ≤ b 15 := a40 (b 15) h12819 h14060 h14061
  rcases a89 (b 15) h14066 h63 h14062 h13105 h14063 h401 h402 h14064 h14065 with hcase | hcase
  · exact N111 (R:=R) h1 h57 h67 h73 h77 h81 h151 h155 h157 h161 h165 h169 h333 h344 h345 h350 h405 h406 h12768 h12769 h12770 h12846 h12870 h12881 h12882 h12883 h14048 h14049 hcase
  · exact N112 (R:=R) h33 h69 h73 h77 h81 h85 h90 h93 h97 h101 h105 h109 h337 h338 h12755 h12756 h12862 h12871 h12872 h12873 h12874 h14048 hcase

theorem N109 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4)
    (h33 : C 8 ≤ 12) (h67 : b 16 ≤ 16) (h81 : C 20 ≤ 45) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62)
    (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h216 : 2 ≤ C 3)
    (h247 : 3 ≤ b 3) (h333 : 32 ≤ C 16) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15)
    (h402 : b 15 ≠ 12) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38)
    (h12768 : b 20 ≠ 17) (h12769 : b 20 ≠ 18) (h12770 : b 20 ≠ 19) (h12814 : 6 ≤ b 14) (h12846 : b 18 ≠ 15) (h12870 : b 17 ≠ 15)
    (h12881 : b 19 ≠ 15) (h12882 : b 19 ≠ 16) (h12883 : b 19 ≠ 17) (h13131 : C 15 ≤ 28) (h13147 : b 14 ≠ 7) (branchEq : C 14 = 26) : False := by
  have h13734 : 26 ≤ C 14 := branchEq.ge
  have h13746 : b 14 ≠ 6 := R.capNe (x:=14) (v:=6) h33 h81 h13734
  have h13747 : b 14 ≠ 10 := R.capNe (x:=14) (v:=10) h17 h97 h13734
  have h13748 : b 14 ≠ 11 := R.capNe (x:=14) (v:=11) h13 h101 h13734
  have h13749 : b 14 ≠ 12 := R.capNe (x:=14) (v:=12) h9 h105 h13734
  have h13750 : 8 ≤ b 14 := a34 (b 14) h12814 h13746 h13147
  have h13755 : b 14 ≠ 9 := R.winNeY (x:=3) (y:=14) (v:=9) h247 h15 h13131 h13734 h216 h9
  have h13756 : b 14 ≠ 8 := R.winNeY (x:=4) (y:=14) (v:=8) h204 h19 h13131 h13734 h200 h13
  have h13757 : 13 ≤ b 14 := a35 (b 14) h13750 h13756 h13755 h13747 h13748 h13749
  have h13764 : 12 ≤ b 15 := R.lipLoForward (x:=14) h13757
  have h13770 : 13 ≤ b 15 := a36 (b 15) h13764 h402
  have h13771 : 12 ≤ b 16 := R.lipLoForward (x:=15) h13770
  have h13774 : 16 ≤ b 16 := a37 (b 16) h13771 h342 h343 h344 h345
  have h13775 : 15 ≤ b 17 := R.lipLoForward (x:=16) h13774
  have h13779 : 16 ≤ b 17 := a69 (b 17) h13775 h12870
  have h13780 : 15 ≤ b 18 := R.lipLoForward (x:=17) h13779
  have h13784 : 16 ≤ b 18 := a69 (b 18) h13780 h12846
  have h13785 : 15 ≤ b 19 := R.lipLoForward (x:=18) h13784
  have h13788 : 18 ≤ b 19 := a122 (b 19) h13785 h12881 h12882 h12883
  have h13789 : 17 ≤ b 20 := R.lipLoForward (x:=19) h13788
  have h13792 : 20 ≤ b 20 := a121 (b 20) h13789 h12768 h12769 h12770
  have h13793 : 19 ≤ b 21 := R.lipLoForward (x:=20) h13792
  have h13812 : 18 ≤ b 22 := R.lipLoForward (x:=21) h13793
  have h13830 : 17 ≤ b 23 := R.lipLoForward (x:=22) h13812
  have h13847 : 16 ≤ b 24 := R.lipLoForward (x:=23) h13830
  have h13863 : 15 ≤ b 25 := R.lipLoForward (x:=24) h13847
  have h13878 : 14 ≤ b 26 := R.lipLoForward (x:=25) h13863
  have h13892 : 13 ≤ b 27 := R.lipLoForward (x:=26) h13878
  have h13905 : 12 ≤ b 28 := R.lipLoForward (x:=27) h13892
  have h13917 : 11 ≤ b 29 := R.lipLoForward (x:=28) h13905
  have h13928 : 10 ≤ b 30 := R.lipLoForward (x:=29) h13917
  have h13938 : 9 ≤ b 31 := R.lipLoForward (x:=30) h13928
  have h13947 : 8 ≤ b 32 := R.lipLoForward (x:=31) h13938
  have h13981 : b 16 = 16 := le_antisymm h67 h13774
  have h13982 : 80 ≤ C 32 := R.capLoRight (x:=16) (v:=16) h13981 h333 h1
  have h13984 : b 32 ≠ 8 := R.capNe (x:=32) (v:=8) h97 h161 h13982
  have h13985 : 9 ≤ b 32 := a123 (b 32) h13947 h13984
  have h13998 : b 38 ≠ 7 := R.winNeY (x:=16) (y:=38) (v:=7) h13774 h67 h157 h425 h333 h13131
  have h13999 : b 38 ≤ 6 := a11 (b 38) h155 h13998
  have h14030 : 8 ≤ b 33 := R.lipLoForward (x:=32) h13985
  have h14032 : 7 ≤ b 34 := R.lipLoForward (x:=33) h14030
  have h14034 : 6 ≤ b 35 := R.lipLoForward (x:=34) h14032
  have h14036 : 5 ≤ b 36 := R.lipLoForward (x:=35) h14034
  have h14038 : 4 ≤ b 37 := R.lipLoForward (x:=36) h14036
  have h14040 : 8 ≤ b 37 := a38 (b 37) h14038 h403 h404 h405 h406
  have h14041 : 7 ≤ b 38 := R.lipLoForward (x:=37) h14040
  have h14047 : False := a39 (b 38) h14041 h13999
  exact h14047

theorem N108 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h45 : C 11 ≤ 21) (h53 : C 13 ≤ 24) (h67 : b 16 ≤ 16)
    (h75 : b 18 ≤ 18) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h101 : C 25 ≤ 60) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74)
    (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106)
    (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7)
    (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13)
    (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h12768 : b 20 ≠ 17) (h12769 : b 20 ≠ 18)
    (h12770 : b 20 ≠ 19) (h12838 : b 18 ≠ 6) (h12839 : b 18 ≠ 8) (h12840 : b 18 ≠ 9) (h12841 : b 18 ≠ 10) (h12842 : b 18 ≠ 11)
    (h12843 : b 18 ≠ 12) (h12844 : b 18 ≠ 13) (h12845 : b 18 ≠ 14) (h12846 : b 18 ≠ 15) (h12883 : b 19 ≠ 17) (h13127 : 4 ≤ b 18)
    (h13131 : C 15 ≤ 28) (h13149 : C 14 ≤ 25) (branchEq : C 18 = 38) : False := by
  have h13426 : 38 ≤ C 18 := branchEq.ge
  have h13438 : b 18 ≠ 16 := R.capNe (x:=18) (v:=16) h9 h137 h13426
  have h13439 : b 18 ≠ 17 := R.capNe (x:=18) (v:=17) h5 h141 h13426
  have h13440 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h13149 h89 h13426
  have h13441 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h13426
  have h13442 : b 18 ≠ 7 := R.capNe (x:=18) (v:=7) h45 h101 h13426
  have h13443 : 18 ≤ b 18 := a61 (b 18) h13127 h13440 h13441 h12838 h13442 h12839 h12840 h12841 h12842 h12843 h12844 h12845 h12846 h13438 h13439
  have h13444 : b 18 = 18 := le_antisymm h75 h13443
  have h13445 : 94 ≤ C 36 := R.capLoRight (x:=18) (v:=18) h13444 h13426 h1
  have h13446 : b 36 ≠ 4 := R.capNe (x:=36) (v:=4) h129 h161 h13445
  have h13447 : b 36 ≠ 5 := R.capNe (x:=36) (v:=5) h125 h165 h13445
  have h13448 : b 36 ≠ 6 := R.capNe (x:=36) (v:=6) h121 h169 h13445
  have h13449 : b 36 ≠ 7 := R.capNe (x:=36) (v:=7) h117 h173 h13445
  have h13457 : 17 ≤ b 17 := R.lipLoBack (x:=17) h13443
  have h13462 : 17 ≤ b 19 := R.lipLoForward (x:=18) h13443
  have h13465 : 18 ≤ b 19 := a120 (b 19) h13462 h12883
  have h13466 : 17 ≤ b 20 := R.lipLoForward (x:=19) h13465
  have h13469 : 20 ≤ b 20 := a121 (b 20) h13466 h12768 h12769 h12770
  have h13470 : 19 ≤ b 21 := R.lipLoForward (x:=20) h13469
  have h13489 : 18 ≤ b 22 := R.lipLoForward (x:=21) h13470
  have h13507 : 17 ≤ b 23 := R.lipLoForward (x:=22) h13489
  have h13524 : 16 ≤ b 24 := R.lipLoForward (x:=23) h13507
  have h13540 : 15 ≤ b 25 := R.lipLoForward (x:=24) h13524
  have h13555 : 14 ≤ b 26 := R.lipLoForward (x:=25) h13540
  have h13569 : 13 ≤ b 27 := R.lipLoForward (x:=26) h13555
  have h13582 : 12 ≤ b 28 := R.lipLoForward (x:=27) h13569
  have h13594 : 11 ≤ b 29 := R.lipLoForward (x:=28) h13582
  have h13605 : 10 ≤ b 30 := R.lipLoForward (x:=29) h13594
  have h13615 : 9 ≤ b 31 := R.lipLoForward (x:=30) h13605
  have h13624 : 8 ≤ b 32 := R.lipLoForward (x:=31) h13615
  have h13632 : 7 ≤ b 33 := R.lipLoForward (x:=32) h13624
  have h13639 : 6 ≤ b 34 := R.lipLoForward (x:=33) h13632
  have h13645 : 5 ≤ b 35 := R.lipLoForward (x:=34) h13639
  have h13650 : 4 ≤ b 36 := R.lipLoForward (x:=35) h13645
  have h13654 : 8 ≤ b 36 := a38 (b 36) h13650 h13446 h13447 h13448 h13449
  have h13655 : 7 ≤ b 37 := R.lipLoForward (x:=36) h13654
  have h13658 : 8 ≤ b 37 := a46 (b 37) h13655 h406
  have h13659 : 7 ≤ b 38 := R.lipLoForward (x:=37) h13658
  have h13697 : b 16 ≠ 16 := R.winNeX (x:=16) (y:=38) (v:=16) h13659 h155 h157 h425 h333 h13131
  have h13698 : b 16 ≤ 6 := a49 (b 16) h67 h337 h338 h339 h340 h341 h342 h343 h344 h345 h13697
  have h13731 : b 17 ≤ 7 := R.lipHiForward (x:=16) h13698
  have h13733 : False := a116 (b 17) h13457 h13731
  exact h13733

end OddIntervalColoring.Replay45H134
