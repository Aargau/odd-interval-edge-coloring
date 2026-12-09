import Dec2026Bounds.OddIntervalColoring.Replay45H134Bounds
import Dec2026Bounds.OddIntervalColoring.Replay45H134Block04


namespace OddIntervalColoring.Replay45H134

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N71 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 14) (h67 : b 16 ≤ 16)
    (h79 : b 19 ≤ 19) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h113 : C 28 ≤ 69)
    (h129 : C 32 ≤ 81) (h131 : b 32 ≤ 13) (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95)
    (h146 : 1 ≤ b 36) (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7)
    (h157 : C 39 ≤ 106) (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h171 : b 42 ≤ 3) (h173 : C 43 ≤ 123)
    (h177 : C 44 ≤ 128) (h181 : C 45 ≤ 134) (h233 : 118 ≤ C 42) (h263 : 114 ≤ C 41) (h333 : 32 ≤ C 16) (h348 : 4 ≤ b 41)
    (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h396 : 3 ≤ b 42) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6)
    (h406 : b 37 ≠ 7) (h7161 : 29 ≤ C 15) (h7162 : C 15 ≤ 29) (h7186 : 15 ≤ b 15) (h7187 : b 15 ≤ 15) (h7188 : 14 ≤ b 14)
    (h7199 : 16 ≤ b 16) (h7339 : 80 ≤ C 32) (h7344 : b 32 ≠ 5) (h7345 : b 32 ≠ 6) (h7346 : b 32 ≠ 7) (h7347 : b 32 ≠ 8)
    (h8030 : C 18 ≤ 38) (h8052 : 94 ≤ C 36) (h8053 : b 36 ≠ 4) (h8054 : b 36 ≠ 5) (h8055 : b 36 ≠ 6) (h8056 : b 36 ≠ 7)
    (h8063 : 17 ≤ b 19) (h8102 : 4 ≤ b 32) : False := by
  rcases a9 (C 32) h7339 h129 with hcase | hcase
  · exact N72 (R:=R) h53 h57 h59 h67 h113 h133 h137 h141 h145 h146 h147 h149 h151 h153 h155 h157 h167 h169 h171 h173 h177 h233 h263 h333 h348 h350 h371 h396 h403 h404 h405 h406 h7161 h7162 h7186 h7187 h7188 h7199 h8052 h8053 h8054 h8055 h8056
  · exact N75 (R:=R) h5 h9 h79 h81 h85 h89 h93 h113 h131 h145 h149 h165 h167 h169 h173 h177 h181 h263 h348 h7344 h7345 h7346 h7347 h8030 h8063 h8102 hcase

theorem N70 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h35 : b 8 ≤ 8) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27)
    (h59 : b 14 ≤ 14) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h75 : b 18 ≤ 18) (h79 : b 19 ≤ 19)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h113 : C 28 ≤ 69)
    (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h131 : b 32 ≤ 13)
    (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h146 : 1 ≤ b 36) (h147 : b 36 ≤ 9)
    (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110)
    (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h171 : b 42 ≤ 3) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128)
    (h181 : C 45 ≤ 134) (h206 : 12 ≤ C 8) (h233 : 118 ≤ C 42) (h263 : 114 ≤ C 41) (h266 : 8 ≤ b 8) (h333 : 32 ≤ C 16)
    (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h396 : 3 ≤ b 42) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5)
    (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h1730 : C 7 ≤ 9) (h7161 : 29 ≤ C 15) (h7162 : C 15 ≤ 29) (h7186 : 15 ≤ b 15)
    (h7187 : b 15 ≤ 15) (h7188 : 14 ≤ b 14) (h7199 : 16 ≤ b 16) (h7208 : 16 ≤ b 18) (h7337 : 73 ≤ C 30) (h7339 : 80 ≤ C 32)
    (h7340 : b 30 ≠ 9) (h7341 : b 30 ≠ 10) (h7342 : b 30 ≠ 11) (h7343 : b 30 ≠ 12) (h7344 : b 32 ≠ 5) (h7345 : b 32 ≠ 6)
    (h7346 : b 32 ≠ 7) (h7347 : b 32 ≠ 8) (branchEq : C 18 = 38) : False := by
  have h8029 : 38 ≤ C 18 := branchEq.ge
  have h8030 : C 18 ≤ 38 := branchEq.le
  have h8048 : b 18 ≠ 16 := R.capNe (x:=18) (v:=16) h9 h137 h8029
  have h8049 : b 18 ≠ 17 := R.capNe (x:=18) (v:=17) h5 h141 h8029
  have h8050 : 18 ≤ b 18 := a65 (b 18) h7208 h8048 h8049
  have h8051 : b 18 = 18 := le_antisymm h75 h8050
  have h8052 : 94 ≤ C 36 := R.capLoRight (x:=18) (v:=18) h8051 h8029 h1
  have h8053 : b 36 ≠ 4 := R.capNe (x:=36) (v:=4) h129 h161 h8052
  have h8054 : b 36 ≠ 5 := R.capNe (x:=36) (v:=5) h125 h165 h8052
  have h8055 : b 36 ≠ 6 := R.capNe (x:=36) (v:=6) h121 h169 h8052
  have h8056 : b 36 ≠ 7 := R.capNe (x:=36) (v:=7) h117 h173 h8052
  have h8063 : 17 ≤ b 19 := R.lipLoForward (x:=18) h8050
  have h8066 : 16 ≤ b 20 := R.lipLoForward (x:=19) h8063
  have h8069 : 15 ≤ b 21 := R.lipLoForward (x:=20) h8066
  have h8072 : 14 ≤ b 22 := R.lipLoForward (x:=21) h8069
  have h8075 : 13 ≤ b 23 := R.lipLoForward (x:=22) h8072
  have h8078 : 12 ≤ b 24 := R.lipLoForward (x:=23) h8075
  have h8081 : 11 ≤ b 25 := R.lipLoForward (x:=24) h8078
  have h8084 : 10 ≤ b 26 := R.lipLoForward (x:=25) h8081
  have h8087 : 9 ≤ b 27 := R.lipLoForward (x:=26) h8084
  have h8090 : 8 ≤ b 28 := R.lipLoForward (x:=27) h8087
  have h8093 : 7 ≤ b 29 := R.lipLoForward (x:=28) h8090
  have h8096 : 6 ≤ b 30 := R.lipLoForward (x:=29) h8093
  have h8099 : 5 ≤ b 31 := R.lipLoForward (x:=30) h8096
  have h8102 : 4 ≤ b 32 := R.lipLoForward (x:=31) h8099
  rcases a23 (C 30) h7337 h121 with hcase | hcase
  · exact N71 (R:=R) h5 h9 h53 h57 h59 h67 h79 h81 h85 h89 h93 h113 h129 h131 h133 h137 h141 h145 h146 h147 h149 h151 h153 h155 h157 h165 h167 h169 h171 h173 h177 h181 h233 h263 h333 h348 h350 h371 h396 h403 h404 h405 h406 h7161 h7162 h7186 h7187 h7188 h7199 h7339 h7344 h7345 h7346 h7347 h8030 h8052 h8053 h8054 h8055 h8056 h8063 h8102
  · exact N76 (R:=R) h35 h65 h69 h89 h93 h97 h123 h125 h145 h149 h153 h173 h177 h206 h266 h1730 h7340 h7341 h7342 h7343 h8096 hcase

theorem N69 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h35 : b 8 ≤ 8) (h65 : C 16 ≤ 32) (h69 : C 17 ≤ 36) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92)
    (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h153 : C 38 ≤ 102) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h206 : 12 ≤ C 8)
    (h266 : 8 ≤ b 8) (h1730 : C 7 ≤ 9) (h7316 : 4 ≤ b 30) (h7340 : b 30 ≠ 9) (h7341 : b 30 ≠ 10) (h7342 : b 30 ≠ 11)
    (h7343 : b 30 ≠ 12) (branchEq : C 30 = 74) : False := by
  have h7996 : 74 ≤ C 30 := branchEq.ge
  have h8015 : b 30 ≠ 4 := R.capNe (x:=30) (v:=4) h105 h137 h7996
  have h8016 : b 30 ≠ 5 := R.capNe (x:=30) (v:=5) h101 h141 h7996
  have h8017 : b 30 ≠ 6 := R.capNe (x:=30) (v:=6) h97 h145 h7996
  have h8018 : b 30 ≠ 7 := R.capNe (x:=30) (v:=7) h93 h149 h7996
  have h8019 : b 30 ≠ 8 := R.capNe (x:=30) (v:=8) h89 h153 h7996
  have h8020 : b 30 ≠ 13 := R.capNe (x:=30) (v:=13) h69 h173 h7996
  have h8021 : b 30 ≠ 14 := R.capNe (x:=30) (v:=14) h65 h177 h7996
  have h8022 : 15 ≤ b 30 := a76 (b 30) h7316 h8015 h8016 h8017 h8018 h8019 h7340 h7341 h7342 h7343 h8020 h8021
  have h8028 : False := R.winFalse (x:=8) (y:=30) h266 h35 h8022 h123 h125 h7996 h206 h1730
  exact h8028

theorem N68 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h79 : b 19 ≤ 19) (h81 : C 20 ≤ 45)
    (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h131 : b 32 ≤ 13)
    (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4)
    (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h181 : C 45 ≤ 134) (h263 : 114 ≤ C 41) (h348 : 4 ≤ b 41)
    (h7209 : 15 ≤ b 19) (h7323 : 2 ≤ b 32) (h7344 : b 32 ≠ 5) (h7345 : b 32 ≠ 6) (h7346 : b 32 ≠ 7) (h7347 : b 32 ≠ 8)
    (h7467 : C 18 ≤ 37) (h7490 : C 30 ≤ 73) (branchEq : C 32 = 81) : False := by
  have h7876 : 81 ≤ C 32 := branchEq.ge
  have h7895 : b 32 ≠ 2 := R.capNe (x:=32) (v:=2) h7490 h137 h7876
  have h7896 : b 32 ≠ 3 := R.capNe (x:=32) (v:=3) h117 h141 h7876
  have h7897 : b 32 ≠ 4 := R.capNe (x:=32) (v:=4) h113 h145 h7876
  have h7898 : b 32 ≠ 9 := R.capNe (x:=32) (v:=9) h93 h165 h7876
  have h7899 : b 32 ≠ 10 := R.capNe (x:=32) (v:=10) h89 h169 h7876
  have h7900 : b 32 ≠ 11 := R.capNe (x:=32) (v:=11) h85 h173 h7876
  have h7901 : b 32 ≠ 12 := R.capNe (x:=32) (v:=12) h81 h177 h7876
  have h7902 : 13 ≤ b 32 := a73 (b 32) h7323 h7895 h7896 h7897 h7344 h7345 h7346 h7347 h7898 h7899 h7900 h7901
  have h7903 : b 32 = 13 := le_antisymm h131 h7902
  have h7904 : 41 ≤ C 19 := R.capLoLeft (x:=32) (v:=13) h7903 h7876 h181
  have h7912 : b 19 ≠ 19 := R.winNeX (x:=19) (y:=41) (v:=19) h348 h167 h169 h263 h7904 h7467
  have h7913 : b 19 ≤ 18 := a74 (b 19) h79 h7912
  have h7991 : b 19 ≠ 16 := R.capNe (x:=19) (v:=16) h13 h141 h7904
  have h7992 : b 19 ≠ 17 := R.capNe (x:=19) (v:=17) h9 h145 h7904
  have h7993 : b 19 ≠ 18 := R.capNe (x:=19) (v:=18) h5 h149 h7904
  have h7994 : b 19 ≠ 15 := R.capNe (x:=19) (v:=15) h17 h137 h7904
  have h7995 : False := a75 (b 19) h7209 h7913 h7994 h7991 h7992 h7993
  exact h7995

theorem N67 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h67 : b 16 ≤ 16) (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98)
    (h154 : 1 ≤ b 38) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118)
    (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h333 : 32 ≤ C 16) (h7162 : C 15 ≤ 29) (h7199 : 16 ≤ b 16) (h7514 : C 32 ≤ 80)
    (branchEq : C 38 = 102) : False := by
  have h7841 : 102 ≤ C 38 := branchEq.ge
  have h7860 : b 38 ≠ 1 := R.capNe (x:=38) (v:=1) h149 h157 h7841
  have h7861 : b 38 ≠ 2 := R.capNe (x:=38) (v:=2) h145 h161 h7841
  have h7862 : b 38 ≠ 3 := R.capNe (x:=38) (v:=3) h141 h165 h7841
  have h7863 : b 38 ≠ 4 := R.capNe (x:=38) (v:=4) h137 h169 h7841
  have h7864 : b 38 ≠ 5 := R.capNe (x:=38) (v:=5) h133 h173 h7841
  have h7865 : b 38 ≠ 6 := R.capNe (x:=38) (v:=6) h7514 h177 h7841
  have h7866 : 7 ≤ b 38 := a17 (b 38) h154 h7860 h7861 h7862 h7863 h7864 h7865
  have h7875 : False := R.winFalse (x:=16) (y:=38) h7199 h67 h7866 h155 h157 h7841 h333 h7162
  exact h7875

theorem N66 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h117 : C 29 ≤ 71) (h125 : C 31 ≤ 78) (h133 : C 33 ≤ 85) (h138 : 1 ≤ b 34) (h141 : C 35 ≤ 92)
    (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h157 : C 39 ≤ 106) (h7466 : 37 ≤ C 18) (h7490 : C 30 ≤ 73) (h7514 : C 32 ≤ 80)
    (h7537 : C 38 ≤ 101) (h7586 : b 34 ≤ 5) (branchEq : b 18 = 16) : False := by
  have h7814 : 16 ≤ b 18 := branchEq.ge
  have h7815 : b 18 ≤ 16 := branchEq.le
  have h7833 : b 18 = 16 := le_antisymm h7815 h7814
  have h7834 : 89 ≤ C 34 := R.capLoRight (x:=18) (v:=16) h7833 h7466 h9
  have h7835 : b 34 ≠ 1 := R.capNe (x:=34) (v:=1) h133 h141 h7834
  have h7836 : b 34 ≠ 2 := R.capNe (x:=34) (v:=2) h7514 h145 h7834
  have h7837 : b 34 ≠ 3 := R.capNe (x:=34) (v:=3) h125 h149 h7834
  have h7838 : b 34 ≠ 4 := R.capNe (x:=34) (v:=4) h7490 h7537 h7834
  have h7839 : b 34 ≠ 5 := R.capNe (x:=34) (v:=5) h117 h157 h7834
  have h7840 : False := a22 (b 34) h138 h7586 h7835 h7836 h7837 h7838 h7839
  exact h7840

theorem N65 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h141 : C 35 ≤ 92) (h7162 : C 15 ≤ 29) (h7489 : 73 ≤ C 30) (h7619 : b 30 ≤ 5) (h7670 : b 25 ≤ 10) (branchEq : b 18 = 17) : False := by
  have h7735 : 17 ≤ b 18 := branchEq.ge
  have h7737 : 16 ≤ b 19 := R.lipLoForward (x:=18) h7735
  have h7739 : 15 ≤ b 20 := R.lipLoForward (x:=19) h7737
  have h7741 : 14 ≤ b 21 := R.lipLoForward (x:=20) h7739
  have h7743 : 13 ≤ b 22 := R.lipLoForward (x:=21) h7741
  have h7745 : 12 ≤ b 23 := R.lipLoForward (x:=22) h7743
  have h7747 : 11 ≤ b 24 := R.lipLoForward (x:=23) h7745
  have h7749 : 10 ≤ b 25 := R.lipLoForward (x:=24) h7747
  have h7751 : 9 ≤ b 26 := R.lipLoForward (x:=25) h7749
  have h7753 : 8 ≤ b 27 := R.lipLoForward (x:=26) h7751
  have h7755 : 7 ≤ b 28 := R.lipLoForward (x:=27) h7753
  have h7757 : 6 ≤ b 29 := R.lipLoForward (x:=28) h7755
  have h7759 : 5 ≤ b 30 := R.lipLoForward (x:=29) h7757
  have h7799 : b 25 = 10 := le_antisymm h7670 h7749
  have h7800 : C 25 ≤ 55 := R.capHi (x:=25) (v:=10) h7799 h7162 h141
  have h7812 : b 30 ≠ 5 := R.capNe (x:=30) (v:=5) h7800 h141 h7489
  have h7813 : False := a71 (b 30) h7759 h7619 h7812
  exact h7813

theorem N64 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h57 : C 14 ≤ 27) (h117 : C 29 ≤ 71) (h125 : C 31 ≤ 78) (h133 : C 33 ≤ 85) (h138 : 1 ≤ b 34)
    (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110)
    (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h263 : 114 ≤ C 41) (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37)
    (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h7161 : 29 ≤ C 15) (h7162 : C 15 ≤ 29)
    (h7186 : 15 ≤ b 15) (h7187 : b 15 ≤ 15) (h7208 : 16 ≤ b 18) (h7344 : b 32 ≠ 5) (h7345 : b 32 ≠ 6) (h7346 : b 32 ≠ 7)
    (h7370 : 76 ≤ C 31) (h7466 : 37 ≤ C 18) (h7489 : 73 ≤ C 30) (h7490 : C 30 ≤ 73) (h7514 : C 32 ≤ 80) (branchEq : C 38 = 101) : False := by
  have h7537 : C 38 ≤ 101 := branchEq.le
  have h7559 : b 37 ≠ 8 := R.winNeY (x:=15) (y:=37) (v:=8) h7186 h7187 h7537 h350 h7161 h57
  have h7560 : b 37 ≤ 3 := a16 (b 37) h151 h403 h404 h405 h406 h7559
  have h7561 : b 31 ≠ 5 := R.winNeX (x:=31) (y:=37) (v:=5) h371 h7560 h7537 h350 h7370 h7490
  have h7562 : 94 ≤ C 36 := R.winLoPrev (x:=37) (y:=41) h371 h7560 h348 h167 h169 h263 h350
  have h7565 : b 36 ≤ 4 := R.lipHiBack (x:=36) h7560
  have h7577 : b 36 ≠ 4 := R.capNe (x:=36) (v:=4) h7514 h161 h7562
  have h7578 : b 36 ≤ 3 := a0 (b 36) h7565 h7577
  have h7579 : b 35 ≤ 4 := R.lipHiBack (x:=35) h7578
  have h7586 : b 34 ≤ 5 := R.lipHiBack (x:=34) h7579
  have h7593 : b 33 ≤ 6 := R.lipHiBack (x:=33) h7586
  have h7600 : b 32 ≤ 7 := R.lipHiBack (x:=32) h7593
  have h7606 : b 32 ≤ 4 := a13 (b 32) h7600 h7344 h7345 h7346
  have h7607 : b 31 ≤ 5 := R.lipHiBack (x:=31) h7606
  have h7616 : b 31 ≤ 4 := a72 (b 31) h7607 h7561
  have h7619 : b 30 ≤ 5 := R.lipHiBack (x:=30) h7616
  have h7626 : b 29 ≤ 6 := R.lipHiBack (x:=29) h7619
  have h7637 : b 28 ≤ 7 := R.lipHiBack (x:=28) h7626
  have h7648 : b 27 ≤ 8 := R.lipHiBack (x:=27) h7637
  have h7659 : b 26 ≤ 9 := R.lipHiBack (x:=26) h7648
  have h7670 : b 25 ≤ 10 := R.lipHiBack (x:=25) h7659
  have h7681 : b 24 ≤ 11 := R.lipHiBack (x:=24) h7670
  have h7693 : b 23 ≤ 12 := R.lipHiBack (x:=23) h7681
  have h7705 : b 22 ≤ 13 := R.lipHiBack (x:=22) h7693
  have h7715 : b 21 ≤ 14 := R.lipHiBack (x:=21) h7705
  have h7723 : b 20 ≤ 15 := R.lipHiBack (x:=20) h7715
  have h7729 : b 19 ≤ 16 := R.lipHiBack (x:=19) h7723
  have h7733 : b 18 ≤ 17 := R.lipHiBack (x:=18) h7729
  rcases a70 (b 18) h7208 h7733 with hcase | hcase
  · exact N65 (R:=R) h141 h7162 h7489 h7619 h7670 hcase
  · exact N66 (R:=R) h9 h117 h125 h133 h138 h141 h145 h149 h157 h7466 h7490 h7514 h7537 h7586 hcase

theorem N63 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h57 : C 14 ≤ 27) (h67 : b 16 ≤ 16) (h117 : C 29 ≤ 71) (h125 : C 31 ≤ 78) (h133 : C 33 ≤ 85)
    (h137 : C 34 ≤ 89) (h138 : 1 ≤ b 34) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8)
    (h153 : C 38 ≤ 102) (h154 : 1 ≤ b 38) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114)
    (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h263 : 114 ≤ C 41) (h333 : 32 ≤ C 16)
    (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6)
    (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h7161 : 29 ≤ C 15) (h7162 : C 15 ≤ 29) (h7186 : 15 ≤ b 15) (h7187 : b 15 ≤ 15)
    (h7199 : 16 ≤ b 16) (h7208 : 16 ≤ b 18) (h7344 : b 32 ≠ 5) (h7345 : b 32 ≠ 6) (h7346 : b 32 ≠ 7) (h7370 : 76 ≤ C 31)
    (h7466 : 37 ≤ C 18) (h7489 : 73 ≤ C 30) (h7490 : C 30 ≤ 73) (branchEq : C 32 = 80) : False := by
  have h7514 : C 32 ≤ 80 := branchEq.le
  rcases a18 (C 38) h425 h153 with hcase | hcase
  · exact N64 (R:=R) h9 h57 h117 h125 h133 h138 h141 h145 h149 h151 h157 h161 h167 h169 h263 h348 h350 h371 h403 h404 h405 h406 h7161 h7162 h7186 h7187 h7208 h7344 h7345 h7346 h7370 h7466 h7489 h7490 h7514 hcase
  · exact N67 (R:=R) h67 h133 h137 h141 h145 h149 h154 h155 h157 h161 h165 h169 h173 h177 h333 h7162 h7199 h7514 hcase

theorem N62 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h57 : C 14 ≤ 27) (h67 : b 16 ≤ 16)
    (h79 : b 19 ≤ 19) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h113 : C 28 ≤ 69)
    (h117 : C 29 ≤ 71) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h131 : b 32 ≤ 13) (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89)
    (h138 : 1 ≤ b 34) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102)
    (h154 : 1 ≤ b 38) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4)
    (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h181 : C 45 ≤ 134) (h263 : 114 ≤ C 41) (h333 : 32 ≤ C 16)
    (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6)
    (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h7161 : 29 ≤ C 15) (h7162 : C 15 ≤ 29) (h7186 : 15 ≤ b 15) (h7187 : b 15 ≤ 15)
    (h7199 : 16 ≤ b 16) (h7208 : 16 ≤ b 18) (h7209 : 15 ≤ b 19) (h7323 : 2 ≤ b 32) (h7339 : 80 ≤ C 32) (h7344 : b 32 ≠ 5)
    (h7345 : b 32 ≠ 6) (h7346 : b 32 ≠ 7) (h7347 : b 32 ≠ 8) (h7370 : 76 ≤ C 31) (h7466 : 37 ≤ C 18) (h7467 : C 18 ≤ 37)
    (branchEq : C 30 = 73) : False := by
  have h7489 : 73 ≤ C 30 := branchEq.ge
  have h7490 : C 30 ≤ 73 := branchEq.le
  rcases a9 (C 32) h7339 h129 with hcase | hcase
  · exact N63 (R:=R) h9 h57 h67 h117 h125 h133 h137 h138 h141 h145 h149 h151 h153 h154 h155 h157 h161 h165 h167 h169 h173 h177 h263 h333 h348 h350 h371 h403 h404 h405 h406 h425 h7161 h7162 h7186 h7187 h7199 h7208 h7344 h7345 h7346 h7370 h7466 h7489 h7490 hcase
  · exact N68 (R:=R) h5 h9 h13 h17 h79 h81 h85 h89 h93 h113 h117 h131 h137 h141 h145 h149 h165 h167 h169 h173 h177 h181 h263 h348 h7209 h7323 h7344 h7345 h7346 h7347 h7467 h7490 hcase

theorem N61 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h35 : b 8 ≤ 8) (h57 : C 14 ≤ 27)
    (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h79 : b 19 ≤ 19) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h113 : C 28 ≤ 69)
    (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h131 : b 32 ≤ 13)
    (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h138 : 1 ≤ b 34) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98)
    (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h154 : 1 ≤ b 38) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110)
    (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h181 : C 45 ≤ 134)
    (h206 : 12 ≤ C 8) (h263 : 114 ≤ C 41) (h266 : 8 ≤ b 8) (h333 : 32 ≤ C 16) (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37)
    (h371 : 2 ≤ b 37) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38)
    (h1730 : C 7 ≤ 9) (h7161 : 29 ≤ C 15) (h7162 : C 15 ≤ 29) (h7186 : 15 ≤ b 15) (h7187 : b 15 ≤ 15) (h7199 : 16 ≤ b 16)
    (h7208 : 16 ≤ b 18) (h7209 : 15 ≤ b 19) (h7316 : 4 ≤ b 30) (h7323 : 2 ≤ b 32) (h7337 : 73 ≤ C 30) (h7339 : 80 ≤ C 32)
    (h7340 : b 30 ≠ 9) (h7341 : b 30 ≠ 10) (h7342 : b 30 ≠ 11) (h7343 : b 30 ≠ 12) (h7344 : b 32 ≠ 5) (h7345 : b 32 ≠ 6)
    (h7346 : b 32 ≠ 7) (h7347 : b 32 ≠ 8) (h7370 : 76 ≤ C 31) (branchEq : C 18 = 37) : False := by
  have h7466 : 37 ≤ C 18 := branchEq.ge
  have h7467 : C 18 ≤ 37 := branchEq.le
  rcases a23 (C 30) h7337 h121 with hcase | hcase
  · exact N62 (R:=R) h5 h9 h13 h17 h57 h67 h79 h81 h85 h89 h93 h113 h117 h125 h129 h131 h133 h137 h138 h141 h145 h149 h151 h153 h154 h155 h157 h161 h165 h167 h169 h173 h177 h181 h263 h333 h348 h350 h371 h403 h404 h405 h406 h425 h7161 h7162 h7186 h7187 h7199 h7208 h7209 h7323 h7339 h7344 h7345 h7346 h7347 h7370 h7466 h7467 hcase
  · exact N69 (R:=R) h35 h65 h69 h89 h93 h97 h101 h105 h123 h125 h137 h141 h145 h149 h153 h173 h177 h206 h266 h1730 h7316 h7340 h7341 h7342 h7343 hcase

theorem N60 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h35 : b 8 ≤ 8)
    (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 14) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 38) (h75 : b 18 ≤ 18) (h79 : b 19 ≤ 19) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71)
    (h121 : C 30 ≤ 74) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h131 : b 32 ≤ 13) (h133 : C 33 ≤ 85)
    (h137 : C 34 ≤ 89) (h138 : 1 ≤ b 34) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h146 : 1 ≤ b 36) (h147 : b 36 ≤ 9)
    (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h154 : 1 ≤ b 38) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106)
    (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h171 : b 42 ≤ 3) (h173 : C 43 ≤ 123)
    (h177 : C 44 ≤ 128) (h181 : C 45 ≤ 134) (h206 : 12 ≤ C 8) (h233 : 118 ≤ C 42) (h263 : 114 ≤ C 41) (h266 : 8 ≤ b 8)
    (h333 : 32 ≤ C 16) (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h396 : 3 ≤ b 42) (h403 : b 37 ≠ 4)
    (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h1730 : C 7 ≤ 9) (h5020 : 37 ≤ C 18)
    (h7161 : 29 ≤ C 15) (h7162 : C 15 ≤ 29) (h7186 : 15 ≤ b 15) (h7187 : b 15 ≤ 15) (h7188 : 14 ≤ b 14) (h7199 : 16 ≤ b 16)
    (h7208 : 16 ≤ b 18) (h7209 : 15 ≤ b 19) (h7316 : 4 ≤ b 30) (h7323 : 2 ≤ b 32) (h7337 : 73 ≤ C 30) (h7339 : 80 ≤ C 32)
    (h7340 : b 30 ≠ 9) (h7341 : b 30 ≠ 10) (h7342 : b 30 ≠ 11) (h7343 : b 30 ≠ 12) (h7344 : b 32 ≠ 5) (h7345 : b 32 ≠ 6)
    (h7346 : b 32 ≠ 7) (h7347 : b 32 ≠ 8) (h7370 : 76 ≤ C 31) : False := by
  rcases a64 (C 18) h5020 h73 with hcase | hcase
  · exact N61 (R:=R) h5 h9 h13 h17 h35 h57 h65 h67 h69 h79 h81 h85 h89 h93 h97 h101 h105 h113 h117 h121 h123 h125 h129 h131 h133 h137 h138 h141 h145 h149 h151 h153 h154 h155 h157 h161 h165 h167 h169 h173 h177 h181 h206 h263 h266 h333 h348 h350 h371 h403 h404 h405 h406 h425 h1730 h7161 h7162 h7186 h7187 h7199 h7208 h7209 h7316 h7323 h7337 h7339 h7340 h7341 h7342 h7343 h7344 h7345 h7346 h7347 h7370 hcase
  · exact N70 (R:=R) h1 h5 h9 h35 h53 h57 h59 h65 h67 h69 h75 h79 h81 h85 h89 h93 h97 h113 h117 h121 h123 h125 h129 h131 h133 h137 h141 h145 h146 h147 h149 h151 h153 h155 h157 h161 h165 h167 h169 h171 h173 h177 h181 h206 h233 h263 h266 h333 h348 h350 h371 h396 h403 h404 h405 h406 h1730 h7161 h7162 h7186 h7187 h7188 h7199 h7208 h7337 h7339 h7340 h7341 h7342 h7343 h7344 h7345 h7346 h7347 hcase

theorem N59 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3)
    (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h23 : b 5 ≤ 5) (h27 : b 6 ≤ 6) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12)
    (h35 : b 8 ≤ 8) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 14) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16)
    (h69 : C 17 ≤ 36) (h71 : b 17 ≤ 17) (h73 : C 18 ≤ 38) (h75 : b 18 ≤ 18) (h77 : C 19 ≤ 41) (h79 : b 19 ≤ 19)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60)
    (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h123 : b 30 ≤ 15)
    (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h131 : b 32 ≤ 13) (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h138 : 1 ≤ b 34)
    (h139 : b 34 ≤ 11) (h141 : C 35 ≤ 92) (h142 : 1 ≤ b 35) (h145 : C 36 ≤ 95) (h146 : 1 ≤ b 36) (h147 : b 36 ≤ 9)
    (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h154 : 1 ≤ b 38) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106)
    (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h171 : b 42 ≤ 3) (h173 : C 43 ≤ 123)
    (h177 : C 44 ≤ 128) (h181 : C 45 ≤ 134) (h196 : 1 ≤ C 2) (h198 : 2 ≤ b 2) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4)
    (h206 : 12 ≤ C 8) (h216 : 2 ≤ C 3) (h233 : 118 ≤ C 42) (h247 : 3 ≤ b 3) (h263 : 114 ≤ C 41) (h266 : 8 ≤ b 8)
    (h298 : 7 ≤ b 7) (h333 : 32 ≤ C 16) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37)
    (h371 : 2 ≤ b 37) (h389 : 6 ≤ b 6) (h396 : 3 ≤ b 42) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6)
    (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h426 : 5 ≤ b 5) (h1697 : 5 ≤ C 5) (h1698 : C 5 ≤ 5) (h1713 : 7 ≤ C 6)
    (h1714 : C 6 ≤ 7) (h1729 : 9 ≤ C 7) (h1730 : C 7 ≤ 9) (h5020 : 37 ≤ C 18) (h5029 : b 18 ≠ 15) (h5065 : b 17 ≠ 15)
    (h7161 : 29 ≤ C 15) (h7162 : C 15 ≤ 29) (branchEq : b 15 = 15) : False := by
  have h7186 : 15 ≤ b 15 := branchEq.ge
  have h7187 : b 15 ≤ 15 := branchEq.le
  have h7188 : 14 ≤ b 14 := R.lipLoBack (x:=14) h7186
  have h7197 : 14 ≤ b 16 := R.lipLoForward (x:=15) h7186
  have h7199 : 16 ≤ b 16 := a87 (b 16) h7197 h344 h345
  have h7200 : 15 ≤ b 17 := R.lipLoForward (x:=16) h7199
  have h7203 : 16 ≤ b 17 := a69 (b 17) h7200 h5065
  have h7204 : 15 ≤ b 18 := R.lipLoForward (x:=17) h7203
  have h7208 : 16 ≤ b 18 := a69 (b 18) h7204 h5029
  have h7209 : 15 ≤ b 19 := R.lipLoForward (x:=18) h7208
  have h7222 : 14 ≤ b 20 := R.lipLoForward (x:=19) h7209
  have h7235 : 13 ≤ b 21 := R.lipLoForward (x:=20) h7222
  have h7248 : 12 ≤ b 22 := R.lipLoForward (x:=21) h7235
  have h7260 : 11 ≤ b 23 := R.lipLoForward (x:=22) h7248
  have h7271 : 10 ≤ b 24 := R.lipLoForward (x:=23) h7260
  have h7281 : 9 ≤ b 25 := R.lipLoForward (x:=24) h7271
  have h7290 : 8 ≤ b 26 := R.lipLoForward (x:=25) h7281
  have h7298 : 7 ≤ b 27 := R.lipLoForward (x:=26) h7290
  have h7305 : 6 ≤ b 28 := R.lipLoForward (x:=27) h7298
  have h7311 : 5 ≤ b 29 := R.lipLoForward (x:=28) h7305
  have h7316 : 4 ≤ b 30 := R.lipLoForward (x:=29) h7311
  have h7320 : 3 ≤ b 31 := R.lipLoForward (x:=30) h7316
  have h7323 : 2 ≤ b 32 := R.lipLoForward (x:=31) h7320
  have h7336 : b 15 = 15 := le_antisymm h7187 h7186
  have h7337 : 73 ≤ C 30 := R.capLoRight (x:=15) (v:=15) h7336 h7161 h1
  have h7338 : b 16 = 16 := le_antisymm h67 h7199
  have h7339 : 80 ≤ C 32 := R.capLoRight (x:=16) (v:=16) h7338 h333 h1
  have h7340 : b 30 ≠ 9 := R.capNe (x:=30) (v:=9) h85 h157 h7337
  have h7341 : b 30 ≠ 10 := R.capNe (x:=30) (v:=10) h81 h161 h7337
  have h7342 : b 30 ≠ 11 := R.capNe (x:=30) (v:=11) h77 h165 h7337
  have h7343 : b 30 ≠ 12 := R.capNe (x:=30) (v:=12) h73 h169 h7337
  have h7344 : b 32 ≠ 5 := R.capNe (x:=32) (v:=5) h109 h149 h7339
  have h7345 : b 32 ≠ 6 := R.capNe (x:=32) (v:=6) h105 h153 h7339
  have h7346 : b 32 ≠ 7 := R.capNe (x:=32) (v:=7) h101 h157 h7339
  have h7347 : b 32 ≠ 8 := R.capNe (x:=32) (v:=8) h97 h161 h7339
  have h7370 : 76 ≤ C 31 := R.curvLo (x:=31) h7337 h7339
  rcases a70 (b 17) h7203 h71 with hcase | hcase
  · exact N60 (R:=R) h1 h5 h9 h13 h17 h35 h53 h57 h59 h65 h67 h69 h73 h75 h79 h81 h85 h89 h93 h97 h101 h105 h113 h117 h121 h123 h125 h129 h131 h133 h137 h138 h141 h145 h146 h147 h149 h151 h153 h154 h155 h157 h161 h165 h167 h169 h171 h173 h177 h181 h206 h233 h263 h266 h333 h348 h350 h371 h396 h403 h404 h405 h406 h425 h1730 h5020 h7161 h7162 h7186 h7187 h7188 h7199 h7208 h7209 h7316 h7323 h7337 h7339 h7340 h7341 h7342 h7343 h7344 h7345 h7346 h7347 h7370
  · exact N77 (R:=R) h5 h9 h11 h13 h15 h17 h19 h23 h27 h31 h33 h53 h59 h73 h97 h101 h105 h109 h113 h117 h121 h125 h129 h133 h137 h138 h139 h141 h142 h145 h147 h149 h151 h153 h157 h161 h165 h169 h173 h177 h181 h196 h198 h200 h204 h216 h247 h298 h350 h389 h426 h1697 h1698 h1713 h1714 h1729 h5020 h7161 h7186 h7187 h7188 h7208 h7260 hcase

theorem N58 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3)
    (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h23 : b 5 ≤ 5) (h27 : b 6 ≤ 6) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12)
    (h35 : b 8 ≤ 8) (h41 : C 10 ≤ 17) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27)
    (h59 : b 14 ≤ 14) (h63 : b 15 ≤ 15) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h71 : b 17 ≤ 17)
    (h73 : C 18 ≤ 38) (h75 : b 18 ≤ 18) (h77 : C 19 ≤ 41) (h79 : b 19 ≤ 19) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48)
    (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62)
    (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78)
    (h129 : C 32 ≤ 81) (h131 : b 32 ≤ 13) (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h138 : 1 ≤ b 34) (h139 : b 34 ≤ 11)
    (h141 : C 35 ≤ 92) (h142 : 1 ≤ b 35) (h145 : C 36 ≤ 95) (h146 : 1 ≤ b 36) (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 98)
    (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h154 : 1 ≤ b 38) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110)
    (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h171 : b 42 ≤ 3) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128)
    (h181 : C 45 ≤ 134) (h196 : 1 ≤ C 2) (h198 : 2 ≤ b 2) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h206 : 12 ≤ C 8)
    (h216 : 2 ≤ C 3) (h233 : 118 ≤ C 42) (h247 : 3 ≤ b 3) (h263 : 114 ≤ C 41) (h266 : 8 ≤ b 8) (h298 : 7 ≤ b 7)
    (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h348 : 4 ≤ b 41)
    (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h389 : 6 ≤ b 6) (h396 : 3 ≤ b 42) (h401 : b 15 ≠ 11) (h402 : b 15 ≠ 12)
    (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h426 : 5 ≤ b 5)
    (h1697 : 5 ≤ C 5) (h1698 : C 5 ≤ 5) (h1708 : b 15 ≠ 10) (h1713 : 7 ≤ C 6) (h1714 : C 6 ≤ 7) (h1724 : b 15 ≠ 9)
    (h1729 : 9 ≤ C 7) (h1730 : C 7 ≤ 9) (h4969 : C 9 ≤ 14) (h5009 : 5 ≤ b 15) (h5020 : 37 ≤ C 18) (h5029 : b 18 ≠ 15)
    (h5057 : b 17 ≠ 7) (h5065 : b 17 ≠ 15) (branchEq : C 15 = 29) : False := by
  have h7161 : 29 ≤ C 15 := branchEq.ge
  have h7162 : C 15 ≤ 29 := branchEq.le
  have h7172 : b 15 ≠ 5 := R.capNe (x:=15) (v:=5) h41 h81 h7161
  have h7173 : b 15 ≠ 6 := R.capNe (x:=15) (v:=6) h4969 h85 h7161
  have h7174 : b 15 ≠ 8 := R.capNe (x:=15) (v:=8) h1730 h93 h7161
  have h7175 : b 15 ≠ 13 := R.capNe (x:=15) (v:=13) h9 h113 h7161
  have h7176 : b 15 ≠ 14 := R.capNe (x:=15) (v:=14) h5 h117 h7161
  have h7177 : 7 ≤ b 15 := a40 (b 15) h5009 h7172 h7173
  rcases a89 (b 15) h7177 h63 h7174 h1724 h1708 h401 h402 h7175 h7176 with hcase | hcase
  · exact N59 (R:=R) h1 h5 h9 h11 h13 h15 h17 h19 h23 h27 h31 h33 h35 h53 h57 h59 h65 h67 h69 h71 h73 h75 h77 h79 h81 h85 h89 h93 h97 h101 h105 h109 h113 h117 h121 h123 h125 h129 h131 h133 h137 h138 h139 h141 h142 h145 h146 h147 h149 h151 h153 h154 h155 h157 h161 h165 h167 h169 h171 h173 h177 h181 h196 h198 h200 h204 h206 h216 h233 h247 h263 h266 h298 h333 h344 h345 h348 h350 h371 h389 h396 h403 h404 h405 h406 h425 h426 h1697 h1698 h1713 h1714 h1729 h1730 h5020 h5029 h5065 h7161 h7162 hcase
  · exact N82 (R:=R) h33 h45 h49 h53 h57 h65 h69 h73 h77 h81 h85 h90 h93 h97 h101 h105 h109 h113 h117 h121 h125 h129 h133 h337 h338 h5057 h7161 h7162 hcase

theorem N57 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h113 : C 28 ≤ 69) (h121 : C 30 ≤ 74) (h129 : C 32 ≤ 81)
    (h134 : 1 ≤ b 33) (h137 : C 34 ≤ 89) (h138 : 1 ≤ b 34) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h153 : C 38 ≤ 102)
    (h333 : 32 ≤ C 16) (h5039 : 34 ≤ C 17) (h5154 : C 15 ≤ 28) (h6439 : 16 ≤ b 16) (h6564 : 2 ≤ b 32) (h6739 : b 33 ≤ 5)
    (h6741 : b 33 ≠ 4) (branchEq : b 17 = 16) : False := by
  have h7106 : 16 ≤ b 17 := branchEq.ge
  have h7107 : b 17 ≤ 16 := branchEq.le
  have h7126 : b 17 = 16 := le_antisymm h7107 h7106
  have h7128 : 84 ≤ C 33 := R.capLoRight (x:=17) (v:=16) h7126 h5039 h5
  have h7129 : b 33 ≠ 3 := R.capNe (x:=33) (v:=3) h121 h145 h7128
  have h7130 : b 33 ≠ 5 := R.capNe (x:=33) (v:=5) h113 h153 h7128
  have h7131 : b 33 ≤ 2 := a67 (b 33) h6739 h7129 h6741 h7130
  have h7136 : b 33 ≠ 2 := R.winNeY (x:=16) (y:=33) (v:=2) h6439 h67 h137 h7128 h333 h5154
  have h7137 : b 33 ≤ 1 := a2 (b 33) h7131 h7136
  have h7138 : 88 ≤ C 34 := R.winLoNext (x:=17) (y:=33) h7106 h7107 h134 h7137 h7128 h5039 h65
  have h7139 : b 34 ≠ 1 := R.winNeY (x:=33) (y:=34) (v:=1) h134 h7137 h141 h7138 h7128 h129
  have h7140 : 2 ≤ b 34 := a10 (b 34) h138 h7139
  have h7145 : b 32 ≤ 2 := R.lipHiBack (x:=32) h7137
  have h7148 : b 34 ≤ 2 := R.lipHiForward (x:=33) h7137
  have h7153 : b 32 = 2 := le_antisymm h7145 h6564
  have h7154 : C 32 ≤ 80 := R.capHi (x:=32) (v:=2) h7153 h121 h137
  have h7156 : b 33 = 1 := le_antisymm h7137 h134
  have h7158 : 89 ≤ C 34 := R.capLoRight (x:=33) (v:=1) h7156 h7128 h7154
  have h7159 : b 34 ≠ 2 := R.capNe (x:=34) (v:=2) h7154 h145 h7158
  have h7160 : False := a68 (b 34) h7140 h7148 h7159
  exact h7160

theorem N56 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h17 : C 4 ≤ 4) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95)
    (h6449 : 16 ≤ b 18) (h6634 : 66 ≤ C 28) (h6762 : b 28 ≤ 8) (h6832 : b 20 ≤ 16) (branchEq : C 18 = 38) : False := by
  have h7008 : 38 ≤ C 18 := branchEq.ge
  have h7027 : b 18 ≠ 16 := R.capNe (x:=18) (v:=16) h9 h137 h7008
  have h7028 : b 18 ≠ 17 := R.capNe (x:=18) (v:=17) h5 h141 h7008
  have h7029 : 18 ≤ b 18 := a65 (b 18) h6449 h7027 h7028
  have h7037 : 17 ≤ b 19 := R.lipLoForward (x:=18) h7029
  have h7040 : 16 ≤ b 20 := R.lipLoForward (x:=19) h7037
  have h7043 : 15 ≤ b 21 := R.lipLoForward (x:=20) h7040
  have h7046 : 14 ≤ b 22 := R.lipLoForward (x:=21) h7043
  have h7049 : 13 ≤ b 23 := R.lipLoForward (x:=22) h7046
  have h7052 : 12 ≤ b 24 := R.lipLoForward (x:=23) h7049
  have h7055 : 11 ≤ b 25 := R.lipLoForward (x:=24) h7052
  have h7058 : 10 ≤ b 26 := R.lipLoForward (x:=25) h7055
  have h7061 : 9 ≤ b 27 := R.lipLoForward (x:=26) h7058
  have h7064 : 8 ≤ b 28 := R.lipLoForward (x:=27) h7061
  have h7087 : b 20 = 16 := le_antisymm h6832 h7040
  have h7088 : C 20 ≤ 41 := R.capHi (x:=20) (v:=16) h7087 h17 h145
  have h7104 : b 28 ≠ 8 := R.capNe (x:=28) (v:=8) h7088 h145 h6634
  have h7105 : False := a66 (b 28) h7064 h6762 h7104
  exact h7105

theorem N55 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95)
    (h6564 : 2 ≤ b 32) (h6721 : b 32 ≤ 4) (branchEq : C 32 = 81) : False := by
  have h6985 : 81 ≤ C 32 := branchEq.ge
  have h7004 : b 32 ≠ 2 := R.capNe (x:=32) (v:=2) h121 h137 h6985
  have h7005 : b 32 ≠ 3 := R.capNe (x:=32) (v:=3) h117 h141 h6985
  have h7006 : b 32 ≠ 4 := R.capNe (x:=32) (v:=4) h113 h145 h6985
  have h7007 : False := a8 (b 32) h6564 h6721 h7004 h7005 h7006
  exact h7007

theorem N54 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h146 : 1 ≤ b 36) (h149 : C 37 ≤ 98) (h153 : C 38 ≤ 102)
    (h157 : C 39 ≤ 106) (h6642 : b 36 ≤ 3) (branchEq : C 36 = 95) : False := by
  have h6962 : 95 ≤ C 36 := branchEq.ge
  have h6981 : b 36 ≠ 1 := R.capNe (x:=36) (v:=1) h141 h149 h6962
  have h6982 : b 36 ≠ 2 := R.capNe (x:=36) (v:=2) h137 h153 h6962
  have h6983 : b 36 ≠ 3 := R.capNe (x:=36) (v:=3) h133 h157 h6962
  have h6984 : False := a5 (b 36) h146 h6642 h6981 h6982 h6983
  exact h6984

end OddIntervalColoring.Replay45H134
