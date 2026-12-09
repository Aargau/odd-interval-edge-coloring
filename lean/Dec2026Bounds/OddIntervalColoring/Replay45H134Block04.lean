import Dec2026Bounds.OddIntervalColoring.Replay45H134Bounds
import Dec2026Bounds.OddIntervalColoring.Replay45H134Block05


namespace OddIntervalColoring.Replay45H134

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N89 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h27 : b 6 ≤ 6)
    (h33 : C 8 ≤ 12) (h41 : C 10 ≤ 17) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22) (h51 : b 12 ≤ 12) (h53 : C 13 ≤ 24)
    (h55 : b 13 ≤ 13) (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 14) (h61 : C 15 ≤ 29) (h63 : b 15 ≤ 15) (h65 : C 16 ≤ 32)
    (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48)
    (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62)
    (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h115 : b 28 ≤ 17) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h125 : C 31 ≤ 78)
    (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98)
    (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114)
    (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h196 : 1 ≤ C 2) (h198 : 2 ≤ b 2)
    (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h263 : 114 ≤ C 41) (h331 : 25 ≤ C 14)
    (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11)
    (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37)
    (h371 : 2 ≤ b 37) (h376 : 28 ≤ C 15) (h389 : 6 ≤ b 6) (h401 : b 15 ≠ 11) (h402 : b 15 ≠ 12) (h403 : b 37 ≠ 4)
    (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h1698 : C 5 ≤ 5) (h1708 : b 15 ≠ 10)
    (h9509 : 8 ≤ C 6) (h9510 : C 6 ≤ 8) (h9517 : 22 ≤ C 12) (h9525 : 10 ≤ b 12) (h9534 : 23 ≤ C 13) (h9540 : 9 ≤ b 13)
    (h9547 : 8 ≤ b 14) (h9553 : 7 ≤ b 15) (h9561 : 5 ≤ b 17) (h9669 : C 7 ≤ 9) (h10153 : 14 ≤ C 9) (h10154 : C 9 ≤ 14)
    (branchEq : b 9 = 9) : False := by
  have h10169 : 9 ≤ b 9 := branchEq.ge
  have h10170 : b 9 ≤ 9 := branchEq.le
  have h10179 : b 9 = 9 := le_antisymm h10170 h10169
  have h10180 : 37 ≤ C 18 := R.capLoRight (x:=9) (v:=9) h10179 h10153 h1
  have h10181 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h10180
  have h10189 : b 18 ≠ 15 := R.capNe (x:=18) (v:=15) h13 h133 h10180
  have h10198 : 34 ≤ C 17 := R.curvLo (x:=17) h333 h10180
  have h10212 : b 17 ≠ 7 := R.capNe (x:=17) (v:=7) h41 h97 h10198
  have h10220 : b 17 ≠ 15 := R.capNe (x:=17) (v:=15) h9 h129 h10198
  have h10221 : b 17 ≠ 6 := R.winNeY (x:=6) (y:=17) (v:=6) h389 h27 h73 h10198 h9509 h1698
  rcases a113 (C 13) h9534 h53 with hcase | hcase
  · exact N90 (R:=R) h1 h4 h5 h6 h7 h11 h33 h41 h45 h49 h51 h63 h67 h137 h141 h145 h149 h151 h153 h155 h157 h161 h165 h169 h173 h196 h198 h333 h338 h339 h340 h341 h342 h343 h344 h345 h350 h376 h406 h1698 h9510 h9517 h9525 h9669 h10154 h10189 h10220 hcase
  · exact N91 (R:=R) h1 h4 h5 h6 h7 h9 h11 h13 h15 h17 h19 h27 h33 h41 h45 h49 h55 h57 h59 h61 h63 h65 h67 h69 h73 h77 h81 h85 h89 h90 h93 h97 h101 h105 h109 h113 h115 h117 h121 h125 h129 h137 h141 h145 h149 h151 h153 h155 h157 h161 h165 h167 h169 h173 h177 h196 h198 h200 h204 h216 h247 h263 h331 h333 h337 h338 h342 h343 h344 h345 h348 h350 h371 h376 h389 h401 h402 h403 h404 h405 h406 h425 h1698 h1708 h9509 h9510 h9540 h9547 h9553 h9561 h9669 h10154 h10181 h10189 h10212 h10220 h10221 hcase

theorem N88 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h27 : b 6 ≤ 6)
    (h33 : C 8 ≤ 12) (h39 : b 9 ≤ 9) (h41 : C 10 ≤ 17) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22) (h51 : b 12 ≤ 12)
    (h53 : C 13 ≤ 24) (h55 : b 13 ≤ 13) (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 14) (h61 : C 15 ≤ 29) (h63 : b 15 ≤ 15)
    (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45)
    (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60)
    (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h115 : b 28 ≤ 17) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74)
    (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95)
    (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110)
    (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h196 : 1 ≤ C 2)
    (h198 : 2 ≤ b 2) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h263 : 114 ≤ C 41)
    (h304 : 7 ≤ b 9) (h331 : 25 ≤ C 14) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9)
    (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15)
    (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h376 : 28 ≤ C 15) (h389 : 6 ≤ b 6) (h401 : b 15 ≠ 11)
    (h402 : b 15 ≠ 12) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38)
    (h1698 : C 5 ≤ 5) (h1708 : b 15 ≠ 10) (h9509 : 8 ≤ C 6) (h9510 : C 6 ≤ 8) (h9517 : 22 ≤ C 12) (h9525 : 10 ≤ b 12)
    (h9534 : 23 ≤ C 13) (h9540 : 9 ≤ b 13) (h9547 : 8 ≤ b 14) (h9553 : 7 ≤ b 15) (h9561 : 5 ≤ b 17) (h9669 : C 7 ≤ 9)
    (branchEq : C 9 = 14) : False := by
  have h10153 : 14 ≤ C 9 := branchEq.ge
  have h10154 : C 9 ≤ 14 := branchEq.le
  have h10163 : b 9 ≠ 7 := R.capNe (x:=9) (v:=7) h9 h65 h10153
  have h10164 : 8 ≤ b 9 := a46 (b 9) h304 h10163
  rcases a47 (b 9) h10164 h39 with hcase | hcase
  · exact N89 (R:=R) h1 h4 h5 h6 h7 h9 h11 h13 h15 h17 h19 h27 h33 h41 h45 h49 h51 h53 h55 h57 h59 h61 h63 h65 h67 h69 h73 h77 h81 h85 h89 h90 h93 h97 h101 h105 h109 h113 h115 h117 h121 h125 h129 h133 h137 h141 h145 h149 h151 h153 h155 h157 h161 h165 h167 h169 h173 h177 h196 h198 h200 h204 h216 h247 h263 h331 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h348 h350 h371 h376 h389 h401 h402 h403 h404 h405 h406 h425 h1698 h1708 h9509 h9510 h9517 h9525 h9534 h9540 h9547 h9553 h9561 h9669 h10153 h10154 hcase
  · exact N100 (R:=R) h5 h41 h45 h49 h89 h93 h97 h337 h338 h339 h340 h341 h342 h343 h344 h345 h9561 h10153 hcase

theorem N87 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h33 : C 8 ≤ 12) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22) (h51 : b 12 ≤ 12) (h53 : C 13 ≤ 24)
    (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 29) (h63 : b 15 ≤ 15) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h89 : C 22 ≤ 53)
    (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98)
    (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114)
    (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h206 : 12 ≤ C 8) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8)
    (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14)
    (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37) (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h1698 : C 5 ≤ 5) (h9510 : C 6 ≤ 8)
    (h9517 : 22 ≤ C 12) (h9559 : 6 ≤ b 16) (h9669 : C 7 ≤ 9) (branchEq : C 9 = 13) : False := by
  have h9688 : C 9 ≤ 13 := branchEq.le
  have h9689 : C 10 ≤ 16 := R.curvHiRight (x:=9) h9688 h206
  have h9698 : b 16 ≠ 6 := R.capNe (x:=16) (v:=6) h9689 h89 h333
  have h9699 : 16 ≤ b 16 := a41 (b 16) h9559 h9698 h337 h338 h339 h340 h341 h342 h343 h344 h345
  have h9722 : 15 ≤ b 15 := R.lipLoBack (x:=15) h9699
  have h9728 : 15 ≤ b 17 := R.lipLoForward (x:=16) h9699
  have h9739 : 14 ≤ b 18 := R.lipLoForward (x:=17) h9728
  have h9750 : 13 ≤ b 19 := R.lipLoForward (x:=18) h9739
  have h9761 : 12 ≤ b 20 := R.lipLoForward (x:=19) h9750
  have h9772 : 11 ≤ b 21 := R.lipLoForward (x:=20) h9761
  have h9783 : 10 ≤ b 22 := R.lipLoForward (x:=21) h9772
  have h9793 : 9 ≤ b 23 := R.lipLoForward (x:=22) h9783
  have h9802 : 8 ≤ b 24 := R.lipLoForward (x:=23) h9793
  have h9857 : 14 ≤ b 14 := R.lipLoBack (x:=14) h9722
  have h9879 : 13 ≤ b 13 := R.lipLoBack (x:=13) h9857
  have h9903 : 12 ≤ b 12 := R.lipLoBack (x:=12) h9879
  have h9906 : b 12 = 12 := le_antisymm h51 h9903
  have h9907 : 56 ≤ C 24 := R.capLoRight (x:=12) (v:=12) h9906 h9517 h1
  have h9908 : b 24 ≠ 8 := R.capNe (x:=24) (v:=8) h65 h129 h9907
  have h9909 : b 24 ≠ 9 := R.capNe (x:=24) (v:=9) h61 h133 h9907
  have h9910 : b 24 ≠ 10 := R.capNe (x:=24) (v:=10) h57 h137 h9907
  have h9911 : b 24 ≠ 11 := R.capNe (x:=24) (v:=11) h53 h141 h9907
  have h9912 : b 24 ≠ 12 := R.capNe (x:=24) (v:=12) h49 h145 h9907
  have h9913 : b 24 ≠ 13 := R.capNe (x:=24) (v:=13) h45 h149 h9907
  have h9914 : b 24 ≠ 14 := R.capNe (x:=24) (v:=14) h9689 h153 h9907
  have h9915 : b 24 ≠ 15 := R.capNe (x:=24) (v:=15) h9688 h157 h9907
  have h9916 : b 24 ≠ 16 := R.capNe (x:=24) (v:=16) h33 h161 h9907
  have h9917 : b 24 ≠ 17 := R.capNe (x:=24) (v:=17) h9669 h165 h9907
  have h9918 : b 24 ≠ 18 := R.capNe (x:=24) (v:=18) h9510 h169 h9907
  have h9919 : b 24 ≠ 19 := R.capNe (x:=24) (v:=19) h1698 h173 h9907
  have h9920 : 20 ≤ b 24 := a100 (b 24) h9802 h9908 h9909 h9910 h9911 h9912 h9913 h9914 h9915 h9916 h9917 h9918 h9919
  have h9957 : 19 ≤ b 25 := R.lipLoForward (x:=24) h9920
  have h9970 : 18 ≤ b 26 := R.lipLoForward (x:=25) h9957
  have h9979 : 17 ≤ b 27 := R.lipLoForward (x:=26) h9970
  have h9992 : 16 ≤ b 28 := R.lipLoForward (x:=27) h9979
  have h10005 : 15 ≤ b 29 := R.lipLoForward (x:=28) h9992
  have h10018 : 14 ≤ b 30 := R.lipLoForward (x:=29) h10005
  have h10031 : 13 ≤ b 31 := R.lipLoForward (x:=30) h10018
  have h10044 : 12 ≤ b 32 := R.lipLoForward (x:=31) h10031
  have h10052 : 11 ≤ b 33 := R.lipLoForward (x:=32) h10044
  have h10063 : 10 ≤ b 34 := R.lipLoForward (x:=33) h10052
  have h10073 : 9 ≤ b 35 := R.lipLoForward (x:=34) h10063
  have h10082 : 8 ≤ b 36 := R.lipLoForward (x:=35) h10073
  have h10090 : 7 ≤ b 37 := R.lipLoForward (x:=36) h10082
  have h10093 : 8 ≤ b 37 := a46 (b 37) h10090 h406
  have h10094 : 7 ≤ b 38 := R.lipLoForward (x:=37) h10093
  have h10128 : C 38 ≤ 101 := R.winHiY (x:=16) (y:=38) h9699 h67 h10094 h155 h157 h333 h61
  have h10129 : 29 ≤ C 15 := R.winLoPrev (x:=16) (y:=38) h9699 h67 h10094 h155 h157 h425 h333
  have h10152 : False := R.winFalse (x:=15) (y:=37) h9722 h63 h10093 h151 h10128 h350 h10129 h57
  exact h10152

theorem N86 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h27 : b 6 ≤ 6)
    (h33 : C 8 ≤ 12) (h37 : C 9 ≤ 14) (h39 : b 9 ≤ 9) (h41 : C 10 ≤ 17) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22)
    (h51 : b 12 ≤ 12) (h53 : C 13 ≤ 24) (h55 : b 13 ≤ 13) (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 14) (h61 : C 15 ≤ 29)
    (h63 : b 15 ≤ 15) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h115 : b 28 ≤ 17) (h117 : C 29 ≤ 71)
    (h121 : C 30 ≤ 74) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92)
    (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106)
    (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128)
    (h196 : 1 ≤ C 2) (h198 : 2 ≤ b 2) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h206 : 12 ≤ C 8) (h216 : 2 ≤ C 3)
    (h247 : 3 ≤ b 3) (h263 : 114 ≤ C 41) (h304 : 7 ≤ b 9) (h331 : 25 ≤ C 14) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7)
    (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13)
    (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h351 : 13 ≤ C 9) (h371 : 2 ≤ b 37)
    (h376 : 28 ≤ C 15) (h389 : 6 ≤ b 6) (h401 : b 15 ≠ 11) (h402 : b 15 ≠ 12) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5)
    (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h1698 : C 5 ≤ 5) (h1708 : b 15 ≠ 10) (h9509 : 8 ≤ C 6)
    (h9510 : C 6 ≤ 8) (h9517 : 22 ≤ C 12) (h9525 : 10 ≤ b 12) (h9534 : 23 ≤ C 13) (h9540 : 9 ≤ b 13) (h9547 : 8 ≤ b 14)
    (h9553 : 7 ≤ b 15) (h9559 : 6 ≤ b 16) (h9561 : 5 ≤ b 17) (branchEq : C 7 = 9) : False := by
  have h9669 : C 7 ≤ 9 := branchEq.le
  rcases a94 (C 9) h351 h37 with hcase | hcase
  · exact N87 (R:=R) h1 h33 h45 h49 h51 h53 h57 h61 h63 h65 h67 h89 h129 h133 h137 h141 h145 h149 h151 h153 h155 h157 h161 h165 h169 h173 h206 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h350 h406 h425 h1698 h9510 h9517 h9559 h9669 hcase
  · exact N88 (R:=R) h1 h4 h5 h6 h7 h9 h11 h13 h15 h17 h19 h27 h33 h39 h41 h45 h49 h51 h53 h55 h57 h59 h61 h63 h65 h67 h69 h73 h77 h81 h85 h89 h90 h93 h97 h101 h105 h109 h113 h115 h117 h121 h125 h129 h133 h137 h141 h145 h149 h151 h153 h155 h157 h161 h165 h167 h169 h173 h177 h196 h198 h200 h204 h216 h247 h263 h304 h331 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h348 h350 h371 h376 h389 h401 h402 h403 h404 h405 h406 h425 h1698 h1708 h9509 h9510 h9517 h9525 h9534 h9540 h9547 h9553 h9561 h9669 hcase

theorem N85 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h27 : b 6 ≤ 6)
    (h29 : C 7 ≤ 10) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h37 : C 9 ≤ 14) (h39 : b 9 ≤ 9) (h41 : C 10 ≤ 17)
    (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22) (h51 : b 12 ≤ 12) (h53 : C 13 ≤ 24) (h55 : b 13 ≤ 13) (h57 : C 14 ≤ 27)
    (h59 : b 14 ≤ 14) (h61 : C 15 ≤ 29) (h63 : b 15 ≤ 15) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69)
    (h115 : b 28 ≤ 17) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85)
    (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102)
    (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118)
    (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h196 : 1 ≤ C 2) (h198 : 2 ≤ b 2) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4)
    (h206 : 12 ≤ C 8) (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h263 : 114 ≤ C 41) (h286 : 9 ≤ C 7) (h298 : 7 ≤ b 7)
    (h304 : 7 ≤ b 9) (h321 : 4 ≤ b 12) (h331 : 25 ≤ C 14) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8)
    (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14)
    (h345 : b 16 ≠ 15) (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h351 : 13 ≤ C 9) (h371 : 2 ≤ b 37) (h376 : 28 ≤ C 15)
    (h389 : 6 ≤ b 6) (h401 : b 15 ≠ 11) (h402 : b 15 ≠ 12) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6)
    (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h1698 : C 5 ≤ 5) (h1707 : b 12 ≠ 7) (h1708 : b 15 ≠ 10) (branchEq : C 6 = 8) : False := by
  have h9509 : 8 ≤ C 6 := branchEq.ge
  have h9510 : C 6 ≤ 8 := branchEq.le
  have h9516 : b 6 = 6 := le_antisymm h27 h389
  have h9517 : 22 ≤ C 12 := R.capLoRight (x:=6) (v:=6) h9516 h9509 h1
  have h9520 : b 12 ≠ 4 := R.capNe (x:=12) (v:=4) h33 h65 h9517
  have h9521 : b 12 ≠ 5 := R.capNe (x:=12) (v:=5) h29 h69 h9517
  have h9522 : b 12 ≠ 6 := R.capNe (x:=12) (v:=6) h9510 h73 h9517
  have h9523 : b 12 ≠ 8 := R.capNe (x:=12) (v:=8) h17 h81 h9517
  have h9524 : b 12 ≠ 9 := R.capNe (x:=12) (v:=9) h13 h85 h9517
  have h9525 : 10 ≤ b 12 := a117 (b 12) h321 h9520 h9521 h9522 h1707 h9523 h9524
  have h9534 : 23 ≤ C 13 := R.curvLo (x:=13) h9517 h331
  have h9540 : 9 ≤ b 13 := R.lipLoForward (x:=12) h9525
  have h9547 : 8 ≤ b 14 := R.lipLoForward (x:=13) h9540
  have h9553 : 7 ≤ b 15 := R.lipLoForward (x:=14) h9547
  have h9559 : 6 ≤ b 16 := R.lipLoForward (x:=15) h9553
  have h9561 : 5 ≤ b 17 := R.lipLoForward (x:=16) h9559
  rcases a99 (C 7) h286 h29 with hcase | hcase
  · exact N86 (R:=R) h1 h4 h5 h6 h7 h9 h11 h13 h15 h17 h19 h27 h33 h37 h39 h41 h45 h49 h51 h53 h55 h57 h59 h61 h63 h65 h67 h69 h73 h77 h81 h85 h89 h90 h93 h97 h101 h105 h109 h113 h115 h117 h121 h125 h129 h133 h137 h141 h145 h149 h151 h153 h155 h157 h161 h165 h167 h169 h173 h177 h196 h198 h200 h204 h206 h216 h247 h263 h304 h331 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h348 h350 h351 h371 h376 h389 h401 h402 h403 h404 h405 h406 h425 h1698 h1708 h9509 h9510 h9517 h9525 h9534 h9540 h9547 h9553 h9559 h9561 hcase
  · exact N101 (R:=R) h1 h5 h9 h13 h17 h27 h31 h37 h41 h45 h49 h53 h55 h57 h59 h61 h65 h69 h73 h77 h81 h85 h89 h93 h97 h101 h105 h109 h115 h117 h129 h133 h137 h141 h145 h149 h153 h157 h161 h165 h169 h173 h177 h298 h342 h343 h344 h345 h389 h1698 h9509 h9510 h9517 h9547 hcase

theorem N84part1 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h89 : C 22 ≤ 53) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74)
    (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h138 : 1 ≤ b 34) (h139 : b 34 ≤ 11)
    (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h153 : C 38 ≤ 102) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110)
    (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h181 : C 45 ≤ 134) (h9270 : 5 ≤ b 28)
    (h9286 : b 28 ≤ 6) (h9467 : C 23 ≤ 53) (h9482 : C 24 ≤ 53) (h9483 : 89 ≤ C 34) (h9484 : b 28 ≠ 5) : False := by
  have h9485 : 6 ≤ b 28 := a58 (b 28) h9270 h9484
  have h9486 : b 28 = 6 := le_antisymm h9286 h9485
  have h9487 : C 28 ≤ 68 := R.capHi (x:=28) (v:=6) h9486 h89 h137
  have h9497 : b 34 ≠ 1 := R.capNe (x:=34) (v:=1) h133 h141 h9483
  have h9498 : b 34 ≠ 2 := R.capNe (x:=34) (v:=2) h129 h145 h9483
  have h9499 : b 34 ≠ 3 := R.capNe (x:=34) (v:=3) h125 h149 h9483
  have h9500 : b 34 ≠ 4 := R.capNe (x:=34) (v:=4) h121 h153 h9483
  have h9501 : b 34 ≠ 5 := R.capNe (x:=34) (v:=5) h117 h157 h9483
  have h9502 : b 34 ≠ 6 := R.capNe (x:=34) (v:=6) h9487 h161 h9483
  have h9503 : b 34 ≠ 7 := R.capNe (x:=34) (v:=7) h109 h165 h9483
  have h9504 : b 34 ≠ 8 := R.capNe (x:=34) (v:=8) h105 h169 h9483
  have h9505 : b 34 ≠ 9 := R.capNe (x:=34) (v:=9) h101 h173 h9483
  have h9506 : b 34 ≠ 10 := R.capNe (x:=34) (v:=10) h9482 h177 h9483
  have h9507 : b 34 ≠ 11 := R.capNe (x:=34) (v:=11) h9467 h181 h9483
  have h9508 : False := a44 (b 34) h138 h139 h9497 h9498 h9499 h9500 h9501 h9502 h9503 h9504 h9505 h9506 h9507
  exact h9508

theorem N84 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h27 : b 6 ≤ 6)
    (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h37 : C 9 ≤ 14) (h41 : C 10 ≤ 17) (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 22)
    (h51 : b 12 ≤ 12) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 14) (h61 : C 15 ≤ 29) (h65 : C 16 ≤ 32)
    (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h115 : b 28 ≤ 17)
    (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89)
    (h138 : 1 ≤ b 34) (h139 : b 34 ≤ 11) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h153 : C 38 ≤ 102)
    (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128)
    (h181 : C 45 ≤ 134) (h298 : 7 ≤ b 7) (h328 : 2 ≤ b 14) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14)
    (h345 : b 16 ≠ 15) (h389 : 6 ≤ b 6) (h400 : 20 ≤ C 12) (h1698 : C 5 ≤ 5) (h1713 : 7 ≤ C 6) (h1714 : C 6 ≤ 7)
    (branchEq : C 7 = 10) : False := by
  have h9069 : 10 ≤ C 7 := branchEq.ge
  have h9070 : C 7 ≤ 10 := branchEq.le
  have h9077 : b 7 = 7 := le_antisymm h31 h298
  have h9078 : 27 ≤ C 14 := R.capLoRight (x:=7) (v:=7) h9077 h9069 h1
  have h9080 : b 14 ≠ 2 := R.capNe (x:=14) (v:=2) h49 h65 h9078
  have h9081 : b 14 ≠ 4 := R.capNe (x:=14) (v:=4) h41 h73 h9078
  have h9082 : b 14 ≠ 5 := R.capNe (x:=14) (v:=5) h37 h77 h9078
  have h9083 : b 14 ≠ 6 := R.capNe (x:=14) (v:=6) h33 h81 h9078
  have h9084 : b 14 ≠ 7 := R.capNe (x:=14) (v:=7) h9070 h85 h9078
  have h9085 : b 14 ≠ 8 := R.capNe (x:=14) (v:=8) h1714 h89 h9078
  have h9086 : b 14 ≠ 9 := R.capNe (x:=14) (v:=9) h1698 h93 h9078
  have h9087 : b 14 ≠ 10 := R.capNe (x:=14) (v:=10) h17 h97 h9078
  have h9088 : b 14 ≠ 11 := R.capNe (x:=14) (v:=11) h13 h101 h9078
  have h9089 : b 14 ≠ 12 := R.capNe (x:=14) (v:=12) h9 h105 h9078
  have h9090 : b 14 ≠ 13 := R.capNe (x:=14) (v:=13) h5 h109 h9078
  have h9091 : 3 ≤ b 14 := a15 (b 14) h328 h9080
  have h9096 : b 14 ≠ 3 := R.winNeY (x:=6) (y:=14) (v:=3) h389 h27 h61 h9078 h1713 h1698
  have h9097 : 14 ≤ b 14 := a95 (b 14) h9091 h9096 h9081 h9082 h9083 h9084 h9085 h9086 h9087 h9088 h9089 h9090
  have h9101 : 13 ≤ b 13 := R.lipLoBack (x:=13) h9097
  have h9112 : 13 ≤ b 15 := R.lipLoForward (x:=14) h9097
  have h9120 : 12 ≤ b 16 := R.lipLoForward (x:=15) h9112
  have h9124 : 16 ≤ b 16 := a37 (b 16) h9120 h342 h343 h344 h345
  have h9125 : 15 ≤ b 17 := R.lipLoForward (x:=16) h9124
  have h9140 : 14 ≤ b 18 := R.lipLoForward (x:=17) h9125
  have h9154 : 13 ≤ b 19 := R.lipLoForward (x:=18) h9140
  have h9167 : 12 ≤ b 20 := R.lipLoForward (x:=19) h9154
  have h9179 : 11 ≤ b 21 := R.lipLoForward (x:=20) h9167
  have h9190 : 10 ≤ b 22 := R.lipLoForward (x:=21) h9179
  have h9200 : 9 ≤ b 23 := R.lipLoForward (x:=22) h9190
  have h9209 : 8 ≤ b 24 := R.lipLoForward (x:=23) h9200
  have h9217 : 7 ≤ b 25 := R.lipLoForward (x:=24) h9209
  have h9224 : 6 ≤ b 26 := R.lipLoForward (x:=25) h9217
  have h9230 : 5 ≤ b 27 := R.lipLoForward (x:=26) h9224
  have h9235 : 4 ≤ b 28 := R.lipLoForward (x:=27) h9230
  have h9246 : b 14 = 14 := le_antisymm h59 h9097
  have h9247 : 68 ≤ C 28 := R.capLoRight (x:=14) (v:=14) h9246 h9078 h1
  have h9259 : b 28 ≠ 4 := R.capNe (x:=28) (v:=4) h97 h129 h9247
  have h9260 : b 28 ≠ 7 := R.capNe (x:=28) (v:=7) h85 h141 h9247
  have h9261 : b 28 ≠ 8 := R.capNe (x:=28) (v:=8) h81 h145 h9247
  have h9262 : b 28 ≠ 9 := R.capNe (x:=28) (v:=9) h77 h149 h9247
  have h9263 : b 28 ≠ 10 := R.capNe (x:=28) (v:=10) h73 h153 h9247
  have h9264 : b 28 ≠ 11 := R.capNe (x:=28) (v:=11) h69 h157 h9247
  have h9265 : b 28 ≠ 12 := R.capNe (x:=28) (v:=12) h65 h161 h9247
  have h9266 : b 28 ≠ 13 := R.capNe (x:=28) (v:=13) h61 h165 h9247
  have h9267 : b 28 ≠ 14 := R.capNe (x:=28) (v:=14) h57 h169 h9247
  have h9268 : b 28 ≠ 15 := R.capNe (x:=28) (v:=15) h53 h173 h9247
  have h9269 : b 28 ≠ 16 := R.capNe (x:=28) (v:=16) h49 h177 h9247
  have h9270 : 5 ≤ b 28 := a60 (b 28) h9235 h9259
  have h9285 : b 28 ≠ 17 := R.winNeY (x:=6) (y:=28) (v:=17) h389 h27 h117 h9247 h1713 h1698
  have h9286 : b 28 ≤ 6 := a96 (b 28) h115 h9260 h9261 h9262 h9263 h9264 h9265 h9266 h9267 h9268 h9269 h9285
  have h9305 : 12 ≤ b 12 := R.lipLoBack (x:=12) h9101
  have h9312 : b 27 ≤ 7 := R.lipHiBack (x:=27) h9286
  have h9356 : b 12 = 12 := le_antisymm h51 h9305
  have h9357 : 52 ≤ C 24 := R.capLoRight (x:=12) (v:=12) h9356 h400 h1
  have h9358 : 18 ≤ C 11 := R.winLoPrev (x:=12) (y:=28) h9305 h51 h9270 h9286 h117 h9247 h400
  have h9368 : 11 ≤ b 11 := R.lipLoBack (x:=11) h9305
  have h9375 : b 26 ≤ 8 := R.lipHiBack (x:=26) h9312
  have h9383 : b 11 = 11 := le_antisymm h47 h9368
  have h9384 : 47 ≤ C 22 := R.capLoRight (x:=11) (v:=11) h9383 h9358 h1
  have h9385 : b 22 ≠ 10 := R.capNe (x:=22) (v:=10) h49 h129 h9384
  have h9390 : 11 ≤ b 22 := a97 (b 22) h9190 h9385
  have h9394 : 49 ≤ C 23 := R.curvLo (x:=23) h9384 h9357
  have h9404 : 10 ≤ b 23 := R.lipLoForward (x:=22) h9390
  have h9406 : 9 ≤ b 24 := R.lipLoForward (x:=23) h9404
  have h9412 : b 25 ≤ 9 := R.lipHiBack (x:=25) h9375
  have h9436 : b 24 ≤ 10 := R.lipHiBack (x:=24) h9412
  have h9454 : b 23 ≤ 11 := R.lipHiBack (x:=23) h9436
  have h9466 : 53 ≤ C 24 := R.winLoNext (x:=7) (y:=23) h298 h31 h9404 h9454 h9394 h9069 h1714
  have h9467 : C 23 ≤ 53 := R.winHiY (x:=7) (y:=23) h298 h31 h9404 h9454 h97 h9069 h1714
  have h9479 : b 24 ≠ 9 := R.capNe (x:=24) (v:=9) h61 h133 h9466
  have h9480 : 10 ≤ b 24 := a98 (b 24) h9406 h9479
  have h9481 : b 24 = 10 := le_antisymm h9436 h9480
  have h9482 : C 24 ≤ 53 := R.capHi (x:=24) (v:=10) h9481 h57 h137
  have h9483 : 89 ≤ C 34 := R.capLoRight (x:=24) (v:=10) h9481 h9466 h57
  have h9484 : b 28 ≠ 5 := R.capNe (x:=28) (v:=5) h9467 h133 h9247
  exact N84part1 (R:=R) h89 h101 h105 h109 h117 h121 h125 h129 h133 h137 h138 h139 h141 h145 h149 h153 h157 h161 h165 h169 h173 h177 h181 h9270 h9286 h9467 h9482 h9483 h9484

theorem N83 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h41 : C 10 ≤ 17) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h85 : C 21 ≤ 48)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9)
    (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15)
    (h1766 : 4 ≤ b 17) (h4968 : 14 ≤ C 9) (branchEq : b 9 = 8) : False := by
  have h8941 : 8 ≤ b 9 := branchEq.ge
  have h8942 : b 9 ≤ 8 := branchEq.le
  have h8943 : b 10 ≤ 9 := R.lipHiForward (x:=9) h8942
  have h8945 : b 11 ≤ 10 := R.lipHiForward (x:=10) h8943
  have h8947 : b 12 ≤ 11 := R.lipHiForward (x:=11) h8945
  have h8949 : b 13 ≤ 12 := R.lipHiForward (x:=12) h8947
  have h8951 : b 14 ≤ 13 := R.lipHiForward (x:=13) h8949
  have h8953 : b 15 ≤ 14 := R.lipHiForward (x:=14) h8951
  have h8955 : b 16 ≤ 15 := R.lipHiForward (x:=15) h8953
  have h8957 : b 16 ≤ 6 := a91 (b 16) h8955 h337 h338 h339 h340 h341 h342 h343 h344 h345
  have h8958 : b 17 ≤ 7 := R.lipHiForward (x:=16) h8957
  have h9062 : b 9 = 8 := le_antisymm h8942 h8941
  have h9063 : 36 ≤ C 17 := R.capLoRight (x:=9) (v:=8) h9062 h4968 h5
  have h9064 : b 17 ≠ 4 := R.capNe (x:=17) (v:=4) h53 h85 h9063
  have h9065 : b 17 ≠ 5 := R.capNe (x:=17) (v:=5) h49 h89 h9063
  have h9066 : b 17 ≠ 6 := R.capNe (x:=17) (v:=6) h45 h93 h9063
  have h9067 : b 17 ≠ 7 := R.capNe (x:=17) (v:=7) h41 h97 h9063
  have h9068 : False := a92 (b 17) h1766 h8958 h9064 h9065 h9066 h9067
  exact h9068

theorem N82 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h33 : C 8 ≤ 12) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27) (h65 : C 16 ≤ 32)
    (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69)
    (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h337 : b 16 ≠ 7)
    (h338 : b 16 ≠ 8) (h5057 : b 17 ≠ 7) (h7161 : 29 ≤ C 15) (h7162 : C 15 ≤ 29) (branchEq : b 15 = 7) : False := by
  have h8813 : 7 ≤ b 15 := branchEq.ge
  have h8814 : b 15 ≤ 7 := branchEq.le
  have h8822 : b 16 ≤ 8 := R.lipHiForward (x:=15) h8814
  have h8824 : b 16 ≤ 6 := a88 (b 16) h8822 h337 h338
  have h8825 : b 17 ≤ 7 := R.lipHiForward (x:=16) h8824
  have h8828 : b 17 ≤ 6 := a11 (b 17) h8825 h5057
  have h8829 : b 18 ≤ 7 := R.lipHiForward (x:=17) h8828
  have h8833 : b 19 ≤ 8 := R.lipHiForward (x:=18) h8829
  have h8845 : b 20 ≤ 9 := R.lipHiForward (x:=19) h8833
  have h8857 : b 21 ≤ 10 := R.lipHiForward (x:=20) h8845
  have h8869 : b 22 ≤ 11 := R.lipHiForward (x:=21) h8857
  have h8925 : b 15 = 7 := le_antisymm h8814 h8813
  have h8926 : 53 ≤ C 22 := R.capLoRight (x:=15) (v:=7) h8925 h7161 h33
  have h8929 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h8926
  have h8930 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h81 h97 h8926
  have h8931 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h8926
  have h8932 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h8926
  have h8933 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h8926
  have h8934 : b 22 ≠ 6 := R.capNe (x:=22) (v:=6) h65 h113 h8926
  have h8935 : b 22 ≠ 7 := R.capNe (x:=22) (v:=7) h7162 h117 h8926
  have h8936 : b 22 ≠ 8 := R.capNe (x:=22) (v:=8) h57 h121 h8926
  have h8937 : b 22 ≠ 9 := R.capNe (x:=22) (v:=9) h53 h125 h8926
  have h8938 : b 22 ≠ 10 := R.capNe (x:=22) (v:=10) h49 h129 h8926
  have h8939 : b 22 ≠ 11 := R.capNe (x:=22) (v:=11) h45 h133 h8926
  have h8940 : False := a44 (b 22) h90 h8869 h8929 h8930 h8931 h8932 h8933 h8934 h8935 h8936 h8937 h8938 h8939
  exact h8940

theorem N81 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h7208 : 16 ≤ b 18) (h8424 : b 18 ≤ 17)
    (branchEq : C 18 = 38) : False := by
  have h8791 : 38 ≤ C 18 := branchEq.ge
  have h8810 : b 18 ≠ 16 := R.capNe (x:=18) (v:=16) h9 h137 h8791
  have h8811 : b 18 ≠ 17 := R.capNe (x:=18) (v:=17) h5 h141 h8791
  have h8812 : False := a86 (b 18) h7208 h8424 h8810 h8811
  exact h8812

theorem N80 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4)
    (h19 : b 4 ≤ 4) (h23 : b 5 ≤ 5) (h27 : b 6 ≤ 6) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h97 : C 24 ≤ 57)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74)
    (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h138 : 1 ≤ b 34) (h139 : b 34 ≤ 11) (h141 : C 35 ≤ 92)
    (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h153 : C 38 ≤ 102) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114)
    (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h181 : C 45 ≤ 134) (h196 : 1 ≤ C 2) (h198 : 2 ≤ b 2)
    (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h298 : 7 ≤ b 7) (h389 : 6 ≤ b 6)
    (h426 : 5 ≤ b 5) (h1697 : 5 ≤ C 5) (h1698 : C 5 ≤ 5) (h1713 : 7 ≤ C 6) (h1714 : C 6 ≤ 7) (h1729 : 9 ≤ C 7)
    (h7260 : 11 ≤ b 23) (h8470 : 37 ≤ C 18) (branchEq : b 18 = 16) : False := by
  have h8613 : 16 ≤ b 18 := branchEq.ge
  have h8614 : b 18 ≤ 16 := branchEq.le
  have h8615 : b 19 ≤ 17 := R.lipHiForward (x:=18) h8614
  have h8617 : b 20 ≤ 18 := R.lipHiForward (x:=19) h8615
  have h8619 : b 21 ≤ 19 := R.lipHiForward (x:=20) h8617
  have h8621 : b 22 ≤ 20 := R.lipHiForward (x:=21) h8619
  have h8623 : b 23 ≤ 21 := R.lipHiForward (x:=22) h8621
  have h8642 : b 18 = 16 := le_antisymm h8614 h8613
  have h8643 : 89 ≤ C 34 := R.capLoRight (x:=18) (v:=16) h8642 h8470 h9
  have h8644 : b 34 ≠ 1 := R.capNe (x:=34) (v:=1) h133 h141 h8643
  have h8645 : b 34 ≠ 2 := R.capNe (x:=34) (v:=2) h129 h145 h8643
  have h8646 : b 34 ≠ 3 := R.capNe (x:=34) (v:=3) h125 h149 h8643
  have h8647 : b 34 ≠ 4 := R.capNe (x:=34) (v:=4) h121 h153 h8643
  have h8648 : b 34 ≠ 5 := R.capNe (x:=34) (v:=5) h117 h157 h8643
  have h8649 : b 34 ≠ 6 := R.capNe (x:=34) (v:=6) h113 h161 h8643
  have h8650 : b 34 ≠ 7 := R.capNe (x:=34) (v:=7) h109 h165 h8643
  have h8651 : b 34 ≠ 8 := R.capNe (x:=34) (v:=8) h105 h169 h8643
  have h8652 : b 34 ≠ 9 := R.capNe (x:=34) (v:=9) h101 h173 h8643
  have h8653 : b 34 ≠ 10 := R.capNe (x:=34) (v:=10) h97 h177 h8643
  have h8654 : 11 ≤ b 34 := a83 (b 34) h138 h8644 h8645 h8646 h8647 h8648 h8649 h8650 h8651 h8652 h8653
  have h8655 : b 34 = 11 := le_antisymm h139 h8654
  have h8656 : 55 ≤ C 23 := R.capLoLeft (x:=34) (v:=11) h8655 h8643 h181
  have h8662 : b 23 ≠ 20 := R.winNeY (x:=2) (y:=23) (v:=20) h198 h11 h97 h8656 h196 h5
  have h8663 : b 23 ≠ 18 := R.winNeY (x:=3) (y:=23) (v:=18) h247 h15 h97 h8656 h216 h9
  have h8664 : b 23 ≠ 16 := R.winNeY (x:=4) (y:=23) (v:=16) h204 h19 h97 h8656 h200 h13
  have h8665 : b 23 ≠ 17 := R.winNeY (x:=4) (y:=23) (v:=17) h204 h19 h97 h8656 h200 h13
  have h8666 : b 23 ≠ 14 := R.winNeY (x:=5) (y:=23) (v:=14) h426 h23 h97 h8656 h1697 h17
  have h8667 : b 23 ≠ 12 := R.winNeY (x:=6) (y:=23) (v:=12) h389 h27 h97 h8656 h1713 h1698
  have h8668 : b 23 ≠ 13 := R.winNeY (x:=6) (y:=23) (v:=13) h389 h27 h97 h8656 h1713 h1698
  have h8669 : b 23 ≠ 11 := R.winNeY (x:=7) (y:=23) (v:=11) h298 h31 h97 h8656 h1729 h1714
  have h8670 : 15 ≤ b 23 := a84 (b 23) h7260 h8669 h8667 h8668 h8666
  have h8787 : b 23 ≠ 19 := R.capNe (x:=23) (v:=19) h17 h169 h8656
  have h8788 : b 23 ≠ 21 := R.capNe (x:=23) (v:=21) h9 h177 h8656
  have h8789 : b 23 ≠ 15 := R.capNe (x:=23) (v:=15) h33 h153 h8656
  have h8790 : False := a85 (b 23) h8670 h8623 h8789 h8664 h8665 h8663 h8787 h8662 h8788
  exact h8790

theorem N79 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h53 : C 13 ≤ 24) (h59 : b 14 ≤ 14) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69)
    (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h142 : 1 ≤ b 35)
    (h145 : C 36 ≤ 95) (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h157 : C 39 ≤ 106)
    (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h350 : 98 ≤ C 37)
    (h7161 : 29 ≤ C 15) (h7186 : 15 ≤ b 15) (h7187 : b 15 ≤ 15) (h7188 : 14 ≤ b 14) (h8451 : C 17 ≤ 34) (h8470 : 37 ≤ C 18)
    (branchEq : b 18 = 17) : False := by
  have h8493 : 17 ≤ b 18 := branchEq.ge
  have h8494 : b 18 ≤ 17 := branchEq.le
  have h8542 : b 18 = 17 := le_antisymm h8494 h8493
  have h8543 : 91 ≤ C 35 := R.capLoRight (x:=18) (v:=17) h8542 h8470 h5
  have h8544 : b 35 ≠ 2 := R.capNe (x:=35) (v:=2) h133 h149 h8543
  have h8545 : b 35 ≠ 3 := R.capNe (x:=35) (v:=3) h129 h153 h8543
  have h8546 : b 35 ≠ 4 := R.capNe (x:=35) (v:=4) h125 h157 h8543
  have h8547 : b 35 ≠ 5 := R.capNe (x:=35) (v:=5) h121 h161 h8543
  have h8548 : b 35 ≠ 6 := R.capNe (x:=35) (v:=6) h117 h165 h8543
  have h8549 : b 35 ≠ 7 := R.capNe (x:=35) (v:=7) h113 h169 h8543
  have h8550 : b 35 ≠ 8 := R.capNe (x:=35) (v:=8) h109 h173 h8543
  have h8551 : b 35 ≠ 9 := R.capNe (x:=35) (v:=9) h105 h177 h8543
  have h8557 : b 35 ≠ 1 := R.winNeY (x:=18) (y:=35) (v:=1) h8493 h8494 h145 h8543 h8470 h8451
  have h8558 : 10 ≤ b 35 := a82 (b 35) h142 h8557 h8544 h8545 h8546 h8547 h8548 h8549 h8550 h8551
  have h8562 : 94 ≤ C 36 := R.curvLo (x:=36) h8543 h350
  have h8572 : 9 ≤ b 36 := R.lipLoForward (x:=35) h8558
  have h8581 : 8 ≤ b 37 := R.lipLoForward (x:=36) h8572
  have h8610 : C 14 ≤ 26 := R.winHiX (x:=14) (y:=36) h7188 h59 h8572 h147 h149 h8562 h53
  have h8612 : False := R.winFalse (x:=15) (y:=37) h7186 h7187 h8581 h151 h153 h350 h7161 h8610
  exact h8612

theorem N78 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4)
    (h19 : b 4 ≤ 4) (h23 : b 5 ≤ 5) (h27 : b 6 ≤ 6) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h53 : C 13 ≤ 24)
    (h59 : b 14 ≤ 14) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69)
    (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h138 : 1 ≤ b 34)
    (h139 : b 34 ≤ 11) (h141 : C 35 ≤ 92) (h142 : 1 ≤ b 35) (h145 : C 36 ≤ 95) (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 98)
    (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118)
    (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h181 : C 45 ≤ 134) (h196 : 1 ≤ C 2) (h198 : 2 ≤ b 2) (h200 : 4 ≤ C 4)
    (h204 : 4 ≤ b 4) (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h298 : 7 ≤ b 7) (h350 : 98 ≤ C 37) (h389 : 6 ≤ b 6)
    (h426 : 5 ≤ b 5) (h1697 : 5 ≤ C 5) (h1698 : C 5 ≤ 5) (h1713 : 7 ≤ C 6) (h1714 : C 6 ≤ 7) (h1729 : 9 ≤ C 7)
    (h7161 : 29 ≤ C 15) (h7186 : 15 ≤ b 15) (h7187 : b 15 ≤ 15) (h7188 : 14 ≤ b 14) (h7208 : 16 ≤ b 18) (h7260 : 11 ≤ b 23)
    (h8424 : b 18 ≤ 17) (h8451 : C 17 ≤ 34) (branchEq : C 18 = 37) : False := by
  have h8470 : 37 ≤ C 18 := branchEq.ge
  rcases a70 (b 18) h7208 h8424 with hcase | hcase
  · exact N79 (R:=R) h5 h53 h59 h105 h109 h113 h117 h121 h125 h129 h133 h142 h145 h147 h149 h151 h153 h157 h161 h165 h169 h173 h177 h350 h7161 h7186 h7187 h7188 h8451 h8470 hcase
  · exact N80 (R:=R) h5 h9 h11 h13 h15 h17 h19 h23 h27 h31 h33 h97 h101 h105 h109 h113 h117 h121 h125 h129 h133 h138 h139 h141 h145 h149 h153 h157 h161 h165 h169 h173 h177 h181 h196 h198 h200 h204 h216 h247 h298 h389 h426 h1697 h1698 h1713 h1714 h1729 h7260 h8470 hcase

theorem N77 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4)
    (h19 : b 4 ≤ 4) (h23 : b 5 ≤ 5) (h27 : b 6 ≤ 6) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h53 : C 13 ≤ 24)
    (h59 : b 14 ≤ 14) (h73 : C 18 ≤ 38) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65)
    (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85)
    (h137 : C 34 ≤ 89) (h138 : 1 ≤ b 34) (h139 : b 34 ≤ 11) (h141 : C 35 ≤ 92) (h142 : 1 ≤ b 35) (h145 : C 36 ≤ 95)
    (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110)
    (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h181 : C 45 ≤ 134) (h196 : 1 ≤ C 2)
    (h198 : 2 ≤ b 2) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h298 : 7 ≤ b 7)
    (h350 : 98 ≤ C 37) (h389 : 6 ≤ b 6) (h426 : 5 ≤ b 5) (h1697 : 5 ≤ C 5) (h1698 : C 5 ≤ 5) (h1713 : 7 ≤ C 6)
    (h1714 : C 6 ≤ 7) (h1729 : 9 ≤ C 7) (h5020 : 37 ≤ C 18) (h7161 : 29 ≤ C 15) (h7186 : 15 ≤ b 15) (h7187 : b 15 ≤ 15)
    (h7188 : 14 ≤ b 14) (h7208 : 16 ≤ b 18) (h7260 : 11 ≤ b 23) (branchEq : b 17 = 16) : False := by
  have h8422 : 16 ≤ b 17 := branchEq.ge
  have h8423 : b 17 ≤ 16 := branchEq.le
  have h8424 : b 18 ≤ 17 := R.lipHiForward (x:=17) h8423
  have h8450 : b 17 = 16 := le_antisymm h8423 h8422
  have h8451 : C 17 ≤ 34 := R.capHi (x:=17) (v:=16) h8450 h5 h133
  rcases a64 (C 18) h5020 h73 with hcase | hcase
  · exact N78 (R:=R) h5 h9 h11 h13 h15 h17 h19 h23 h27 h31 h33 h53 h59 h97 h101 h105 h109 h113 h117 h121 h125 h129 h133 h138 h139 h141 h142 h145 h147 h149 h151 h153 h157 h161 h165 h169 h173 h177 h181 h196 h198 h200 h204 h216 h247 h298 h350 h389 h426 h1697 h1698 h1713 h1714 h1729 h7161 h7186 h7187 h7188 h7208 h7260 h8424 h8451 hcase
  · exact N81 (R:=R) h5 h9 h137 h141 h7208 h8424 hcase

theorem N76 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h35 : b 8 ≤ 8) (h65 : C 16 ≤ 32) (h69 : C 17 ≤ 36) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57)
    (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h153 : C 38 ≤ 102) (h173 : C 43 ≤ 123)
    (h177 : C 44 ≤ 128) (h206 : 12 ≤ C 8) (h266 : 8 ≤ b 8) (h1730 : C 7 ≤ 9) (h7340 : b 30 ≠ 9) (h7341 : b 30 ≠ 10)
    (h7342 : b 30 ≠ 11) (h7343 : b 30 ≠ 12) (h8096 : 6 ≤ b 30) (branchEq : C 30 = 74) : False := by
  have h8390 : 74 ≤ C 30 := branchEq.ge
  have h8410 : b 30 ≠ 6 := R.capNe (x:=30) (v:=6) h97 h145 h8390
  have h8411 : b 30 ≠ 7 := R.capNe (x:=30) (v:=7) h93 h149 h8390
  have h8412 : b 30 ≠ 8 := R.capNe (x:=30) (v:=8) h89 h153 h8390
  have h8413 : b 30 ≠ 13 := R.capNe (x:=30) (v:=13) h69 h173 h8390
  have h8414 : b 30 ≠ 14 := R.capNe (x:=30) (v:=14) h65 h177 h8390
  have h8415 : 15 ≤ b 30 := a81 (b 30) h8096 h8410 h8411 h8412 h7340 h7341 h7342 h7343 h8413 h8414
  have h8421 : False := R.winFalse (x:=8) (y:=30) h266 h35 h8415 h123 h125 h8390 h206 h1730
  exact h8421

theorem N75 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h79 : b 19 ≤ 19) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h113 : C 28 ≤ 69) (h131 : b 32 ≤ 13) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h165 : C 41 ≤ 114)
    (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h181 : C 45 ≤ 134) (h263 : 114 ≤ C 41)
    (h348 : 4 ≤ b 41) (h7344 : b 32 ≠ 5) (h7345 : b 32 ≠ 6) (h7346 : b 32 ≠ 7) (h7347 : b 32 ≠ 8) (h8030 : C 18 ≤ 38)
    (h8063 : 17 ≤ b 19) (h8102 : 4 ≤ b 32) (branchEq : C 32 = 81) : False := by
  have h8282 : 81 ≤ C 32 := branchEq.ge
  have h8302 : b 32 ≠ 4 := R.capNe (x:=32) (v:=4) h113 h145 h8282
  have h8303 : b 32 ≠ 9 := R.capNe (x:=32) (v:=9) h93 h165 h8282
  have h8304 : b 32 ≠ 10 := R.capNe (x:=32) (v:=10) h89 h169 h8282
  have h8305 : b 32 ≠ 11 := R.capNe (x:=32) (v:=11) h85 h173 h8282
  have h8306 : b 32 ≠ 12 := R.capNe (x:=32) (v:=12) h81 h177 h8282
  have h8307 : 13 ≤ b 32 := a79 (b 32) h8102 h8302 h7344 h7345 h7346 h7347 h8303 h8304 h8305 h8306
  have h8308 : b 32 = 13 := le_antisymm h131 h8307
  have h8309 : 41 ≤ C 19 := R.capLoLeft (x:=32) (v:=13) h8308 h8282 h181
  have h8318 : b 19 ≠ 19 := R.winNeX (x:=19) (y:=41) (v:=19) h348 h167 h169 h263 h8309 h8030
  have h8319 : b 19 ≤ 18 := a74 (b 19) h79 h8318
  have h8387 : b 19 ≠ 17 := R.capNe (x:=19) (v:=17) h9 h145 h8309
  have h8388 : b 19 ≠ 18 := R.capNe (x:=19) (v:=18) h5 h149 h8309
  have h8389 : False := a80 (b 19) h8063 h8319 h8387 h8388
  exact h8389

theorem N74 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h53 : C 13 ≤ 24) (h59 : b 14 ≤ 14) (h113 : C 28 ≤ 69) (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92)
    (h146 : 1 ≤ b 36) (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 98) (h153 : C 38 ≤ 102) (h157 : C 39 ≤ 106) (h177 : C 44 ≤ 128)
    (h7161 : 29 ≤ C 15) (h7186 : 15 ≤ b 15) (h7187 : b 15 ≤ 15) (h7188 : 14 ≤ b 14) (h8053 : b 36 ≠ 4) (h8054 : b 36 ≠ 5)
    (h8055 : b 36 ≠ 6) (h8056 : b 36 ≠ 7) (branchEq : C 36 = 95) : False := by
  have h8247 : 95 ≤ C 36 := branchEq.ge
  have h8267 : b 36 ≠ 1 := R.capNe (x:=36) (v:=1) h141 h149 h8247
  have h8268 : b 36 ≠ 2 := R.capNe (x:=36) (v:=2) h137 h153 h8247
  have h8269 : b 36 ≠ 3 := R.capNe (x:=36) (v:=3) h133 h157 h8247
  have h8270 : b 36 ≠ 8 := R.capNe (x:=36) (v:=8) h113 h177 h8247
  have h8271 : 9 ≤ b 36 := a78 (b 36) h146 h8267 h8268 h8269 h8053 h8054 h8055 h8056 h8270
  have h8279 : C 14 ≤ 25 := R.winHiX (x:=14) (y:=36) h7188 h59 h8271 h147 h149 h8247 h53
  have h8281 : False := R.winFalse (x:=15) (y:=36) h7186 h7187 h8271 h147 h149 h8247 h7161 h8279
  exact h8281

theorem N73 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h57 : C 14 ≤ 27) (h67 : b 16 ≤ 16) (h151 : b 37 ≤ 8) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h167 : b 41 ≤ 4)
    (h169 : C 42 ≤ 118) (h171 : b 42 ≤ 3) (h173 : C 43 ≤ 123) (h233 : 118 ≤ C 42) (h263 : 114 ≤ C 41) (h333 : 32 ≤ C 16)
    (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h396 : 3 ≤ b 42) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5)
    (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h7161 : 29 ≤ C 15) (h7162 : C 15 ≤ 29) (h7186 : 15 ≤ b 15) (h7187 : b 15 ≤ 15)
    (h7199 : 16 ≤ b 16) (branchEq : C 36 = 94) : False := by
  have h8160 : C 36 ≤ 94 := branchEq.le
  have h8190 : b 37 ≠ 2 := R.winNeX (x:=37) (y:=41) (v:=2) h348 h167 h169 h263 h350 h8160
  have h8191 : 3 ≤ b 37 := a15 (b 37) h371 h8190
  have h8192 : b 37 ≠ 3 := R.winNeX (x:=37) (y:=42) (v:=3) h396 h171 h173 h233 h350 h8160
  have h8193 : 8 ≤ b 37 := a77 (b 37) h8191 h8192 h403 h404 h405 h406
  have h8219 : 7 ≤ b 38 := R.lipLoForward (x:=37) h8193
  have h8244 : 102 ≤ C 38 := R.winLoNext (x:=15) (y:=37) h7186 h7187 h8193 h151 h350 h7161 h57
  have h8246 : False := R.winFalse (x:=16) (y:=38) h7199 h67 h8219 h155 h157 h8244 h333 h7162
  exact h8246

theorem N72 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 14) (h67 : b 16 ≤ 16) (h113 : C 28 ≤ 69) (h133 : C 33 ≤ 85)
    (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h146 : 1 ≤ b 36) (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 98)
    (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118)
    (h171 : b 42 ≤ 3) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h233 : 118 ≤ C 42) (h263 : 114 ≤ C 41) (h333 : 32 ≤ C 16)
    (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h396 : 3 ≤ b 42) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5)
    (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h7161 : 29 ≤ C 15) (h7162 : C 15 ≤ 29) (h7186 : 15 ≤ b 15) (h7187 : b 15 ≤ 15)
    (h7188 : 14 ≤ b 14) (h7199 : 16 ≤ b 16) (h8052 : 94 ≤ C 36) (h8053 : b 36 ≠ 4) (h8054 : b 36 ≠ 5) (h8055 : b 36 ≠ 6)
    (h8056 : b 36 ≠ 7) : False := by
  rcases a7 (C 36) h8052 h145 with hcase | hcase
  · exact N73 (R:=R) h57 h67 h151 h155 h157 h167 h169 h171 h173 h233 h263 h333 h348 h350 h371 h396 h403 h404 h405 h406 h7161 h7162 h7186 h7187 h7199 hcase
  · exact N74 (R:=R) h53 h59 h113 h133 h137 h141 h146 h147 h149 h153 h157 h177 h7161 h7186 h7187 h7188 h8053 h8054 h8055 h8056 hcase

end OddIntervalColoring.Replay45H134
