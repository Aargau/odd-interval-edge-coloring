import Dec2026Bounds.OddIntervalColoring.Replay45H134Bounds
import Dec2026Bounds.OddIntervalColoring.Replay45H134Block03
import Dec2026Bounds.OddIntervalColoring.Replay45H134Block04


namespace OddIntervalColoring.Replay45H134

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N53 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h67 : b 16 ≤ 16) (h113 : C 28 ≤ 69) (h121 : C 30 ≤ 74) (h134 : 1 ≤ b 33) (h137 : C 34 ≤ 89) (h138 : 1 ≤ b 34)
    (h141 : C 35 ≤ 92) (h142 : 1 ≤ b 35) (h333 : 32 ≤ C 16) (h5154 : C 15 ≤ 28) (h6439 : 16 ≤ b 16) (h6564 : 2 ≤ b 32)
    (h6659 : b 35 ≤ 4) (h6721 : b 32 ≤ 4) (h6724 : 83 ≤ C 33) (h6728 : 89 ≤ C 35) (h6886 : 80 ≤ C 32) (h6887 : C 32 ≤ 80)
    (h6910 : b 33 ≤ 3) (h6911 : b 34 ≤ 4) (branchEq : C 36 = 94) : False := by
  have h6914 : C 36 ≤ 94 := branchEq.le
  have h6934 : b 32 ≠ 4 := R.capNe (x:=32) (v:=4) h113 h6914 h6886
  have h6935 : b 32 ≤ 3 := a0 (b 32) h6721 h6934
  have h6936 : b 33 ≠ 3 := R.capNe (x:=33) (v:=3) h121 h6914 h6724
  have h6937 : b 33 ≤ 2 := a1 (b 33) h6910 h6936
  have h6943 : 84 ≤ C 33 := R.winLoNext (x:=16) (y:=32) h6439 h67 h6564 h6935 h6886 h333 h5154
  have h6944 : b 33 ≠ 2 := R.winNeY (x:=16) (y:=33) (v:=2) h6439 h67 h137 h6943 h333 h5154
  have h6945 : b 33 ≤ 1 := a2 (b 33) h6937 h6944
  have h6946 : b 35 ≠ 4 := R.winNeY (x:=16) (y:=35) (v:=4) h6439 h67 h6914 h6728 h333 h5154
  have h6947 : b 35 ≤ 3 := a0 (b 35) h6659 h6946
  have h6949 : 89 ≤ C 34 := R.winLoNext (x:=33) (y:=33) h134 h6945 h134 h6945 h6943 h6943 h6887
  have h6950 : C 33 ≤ 84 := R.winHiY (x:=33) (y:=33) h134 h6945 h134 h6945 h137 h6943 h6887
  have h6951 : 92 ≤ C 35 := R.winLoNext (x:=33) (y:=34) h134 h6945 h138 h6911 h6949 h6943 h6887
  have h6952 : b 34 ≠ 1 := R.winNeY (x:=33) (y:=34) (v:=1) h134 h6945 h141 h6949 h6943 h6887
  have h6953 : b 34 ≠ 2 := R.winNeY (x:=33) (y:=34) (v:=2) h134 h6945 h141 h6949 h6943 h6887
  have h6954 : b 34 ≠ 3 := R.winNeY (x:=33) (y:=34) (v:=3) h134 h6945 h141 h6949 h6943 h6887
  have h6955 : 4 ≤ b 34 := a3 (b 34) h138 h6952 h6953 h6954
  have h6956 : b 35 ≠ 2 := R.winNeY (x:=33) (y:=35) (v:=2) h134 h6945 h6914 h6951 h6943 h6887
  have h6957 : b 35 ≠ 3 := R.winNeY (x:=33) (y:=35) (v:=3) h134 h6945 h6914 h6951 h6943 h6887
  have h6958 : b 35 ≤ 1 := a4 (b 35) h6947 h6956 h6957
  have h6961 : False := R.winFalse (x:=34) (y:=35) h6955 h6911 h142 h6958 h6914 h6951 h6949 h6950
  exact h6961

theorem N52 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h67 : b 16 ≤ 16) (h113 : C 28 ≤ 69) (h121 : C 30 ≤ 74) (h133 : C 33 ≤ 85) (h134 : 1 ≤ b 33) (h137 : C 34 ≤ 89)
    (h138 : 1 ≤ b 34) (h141 : C 35 ≤ 92) (h142 : 1 ≤ b 35) (h145 : C 36 ≤ 95) (h146 : 1 ≤ b 36) (h149 : C 37 ≤ 98)
    (h153 : C 38 ≤ 102) (h157 : C 39 ≤ 106) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h263 : 114 ≤ C 41) (h333 : 32 ≤ C 16)
    (h348 : 4 ≤ b 41) (h5154 : C 15 ≤ 28) (h6439 : 16 ≤ b 16) (h6564 : 2 ≤ b 32) (h6607 : 94 ≤ C 36) (h6642 : b 36 ≤ 3)
    (h6659 : b 35 ≤ 4) (h6721 : b 32 ≤ 4) (h6724 : 83 ≤ C 33) (h6728 : 89 ≤ C 35) (h6739 : b 33 ≤ 5) (h6741 : b 33 ≠ 4)
    (branchEq : C 32 = 80) : False := by
  have h6886 : 80 ≤ C 32 := branchEq.ge
  have h6887 : C 32 ≤ 80 := branchEq.le
  have h6909 : b 33 ≠ 5 := R.winNeX (x:=33) (y:=41) (v:=5) h348 h167 h169 h263 h6724 h6887
  have h6910 : b 33 ≤ 3 := a6 (b 33) h6739 h6741 h6909
  have h6911 : b 34 ≤ 4 := R.lipHiForward (x:=33) h6910
  rcases a7 (C 36) h6607 h145 with hcase | hcase
  · exact N53 (R:=R) h67 h113 h121 h134 h137 h138 h141 h142 h333 h5154 h6439 h6564 h6659 h6721 h6724 h6728 h6886 h6887 h6910 h6911 hcase
  · exact N54 (R:=R) h133 h137 h141 h146 h149 h153 h157 h6642 hcase

theorem N51 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h67 : b 16 ≤ 16) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85)
    (h134 : 1 ≤ b 33) (h137 : C 34 ≤ 89) (h138 : 1 ≤ b 34) (h141 : C 35 ≤ 92) (h142 : 1 ≤ b 35) (h145 : C 36 ≤ 95)
    (h146 : 1 ≤ b 36) (h149 : C 37 ≤ 98) (h153 : C 38 ≤ 102) (h157 : C 39 ≤ 106) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118)
    (h263 : 114 ≤ C 41) (h333 : 32 ≤ C 16) (h348 : 4 ≤ b 41) (h5154 : C 15 ≤ 28) (h6439 : 16 ≤ b 16) (h6564 : 2 ≤ b 32)
    (h6567 : 80 ≤ C 32) (h6607 : 94 ≤ C 36) (h6642 : b 36 ≤ 3) (h6659 : b 35 ≤ 4) (h6721 : b 32 ≤ 4) (h6724 : 83 ≤ C 33)
    (h6728 : 89 ≤ C 35) (h6739 : b 33 ≤ 5) (h6741 : b 33 ≠ 4) : False := by
  rcases a9 (C 32) h6567 h129 with hcase | hcase
  · exact N52 (R:=R) h67 h113 h121 h133 h134 h137 h138 h141 h142 h145 h146 h149 h153 h157 h167 h169 h263 h333 h348 h5154 h6439 h6564 h6607 h6642 h6659 h6721 h6724 h6728 h6739 h6741 hcase
  · exact N55 (R:=R) h113 h117 h121 h137 h141 h145 h6564 h6721 hcase

theorem N50 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h17 : C 4 ≤ 4) (h67 : b 16 ≤ 16) (h73 : C 18 ≤ 38) (h113 : C 28 ≤ 69)
    (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h134 : 1 ≤ b 33) (h137 : C 34 ≤ 89)
    (h138 : 1 ≤ b 34) (h141 : C 35 ≤ 92) (h142 : 1 ≤ b 35) (h145 : C 36 ≤ 95) (h146 : 1 ≤ b 36) (h149 : C 37 ≤ 98)
    (h153 : C 38 ≤ 102) (h157 : C 39 ≤ 106) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h263 : 114 ≤ C 41) (h333 : 32 ≤ C 16)
    (h348 : 4 ≤ b 41) (h5020 : 37 ≤ C 18) (h5154 : C 15 ≤ 28) (h6439 : 16 ≤ b 16) (h6449 : 16 ≤ b 18) (h6564 : 2 ≤ b 32)
    (h6567 : 80 ≤ C 32) (h6607 : 94 ≤ C 36) (h6634 : 66 ≤ C 28) (h6642 : b 36 ≤ 3) (h6659 : b 35 ≤ 4) (h6721 : b 32 ≤ 4)
    (h6724 : 83 ≤ C 33) (h6728 : 89 ≤ C 35) (h6739 : b 33 ≤ 5) (h6741 : b 33 ≠ 4) (h6762 : b 28 ≤ 8) (h6832 : b 20 ≤ 16) : False := by
  rcases a64 (C 18) h5020 h73 with hcase | hcase
  · exact N51 (R:=R) h67 h113 h117 h121 h129 h133 h134 h137 h138 h141 h142 h145 h146 h149 h153 h157 h167 h169 h263 h333 h348 h5154 h6439 h6564 h6567 h6607 h6642 h6659 h6721 h6724 h6728 h6739 h6741
  · exact N56 (R:=R) h5 h9 h17 h137 h141 h145 h6449 h6634 h6762 h6832 hcase

theorem N49 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4)
    (h19 : b 4 ≤ 4) (h33 : C 8 ≤ 12) (h59 : b 14 ≤ 14) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h71 : b 17 ≤ 17)
    (h73 : C 18 ≤ 38) (h81 : C 20 ≤ 45) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65)
    (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h134 : 1 ≤ b 33)
    (h137 : C 34 ≤ 89) (h138 : 1 ≤ b 34) (h141 : C 35 ≤ 92) (h142 : 1 ≤ b 35) (h145 : C 36 ≤ 95) (h146 : 1 ≤ b 36)
    (h149 : C 37 ≤ 98) (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h167 : b 41 ≤ 4)
    (h169 : C 42 ≤ 118) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h263 : 114 ≤ C 41)
    (h333 : 32 ≤ C 16) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h348 : 4 ≤ b 41)
    (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h402 : b 15 ≠ 12) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6)
    (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h5005 : 6 ≤ b 14) (h5020 : 37 ≤ C 18) (h5029 : b 18 ≠ 15) (h5039 : 34 ≤ C 17)
    (h5065 : b 17 ≠ 15) (h5154 : C 15 ≤ 28) (h5169 : b 14 ≠ 7) (branchEq : C 14 = 26) : False := by
  have h6401 : 26 ≤ C 14 := branchEq.ge
  have h6412 : b 14 ≠ 6 := R.capNe (x:=14) (v:=6) h33 h81 h6401
  have h6413 : b 14 ≠ 10 := R.capNe (x:=14) (v:=10) h17 h97 h6401
  have h6414 : b 14 ≠ 11 := R.capNe (x:=14) (v:=11) h13 h101 h6401
  have h6415 : b 14 ≠ 12 := R.capNe (x:=14) (v:=12) h9 h105 h6401
  have h6416 : 8 ≤ b 14 := a34 (b 14) h5005 h6412 h5169
  have h6421 : b 14 ≠ 9 := R.winNeY (x:=3) (y:=14) (v:=9) h247 h15 h5154 h6401 h216 h9
  have h6422 : b 14 ≠ 8 := R.winNeY (x:=4) (y:=14) (v:=8) h204 h19 h5154 h6401 h200 h13
  have h6423 : 13 ≤ b 14 := a35 (b 14) h6416 h6422 h6421 h6413 h6414 h6415
  have h6430 : 12 ≤ b 15 := R.lipLoForward (x:=14) h6423
  have h6435 : 13 ≤ b 15 := a36 (b 15) h6430 h402
  have h6436 : 12 ≤ b 16 := R.lipLoForward (x:=15) h6435
  have h6439 : 16 ≤ b 16 := a37 (b 16) h6436 h342 h343 h344 h345
  have h6440 : 15 ≤ b 17 := R.lipLoForward (x:=16) h6439
  have h6444 : 16 ≤ b 17 := a69 (b 17) h6440 h5065
  have h6445 : 15 ≤ b 18 := R.lipLoForward (x:=17) h6444
  have h6449 : 16 ≤ b 18 := a69 (b 18) h6445 h5029
  have h6450 : 15 ≤ b 19 := R.lipLoForward (x:=18) h6449
  have h6463 : 14 ≤ b 20 := R.lipLoForward (x:=19) h6450
  have h6476 : 13 ≤ b 21 := R.lipLoForward (x:=20) h6463
  have h6489 : 12 ≤ b 22 := R.lipLoForward (x:=21) h6476
  have h6501 : 11 ≤ b 23 := R.lipLoForward (x:=22) h6489
  have h6512 : 10 ≤ b 24 := R.lipLoForward (x:=23) h6501
  have h6522 : 9 ≤ b 25 := R.lipLoForward (x:=24) h6512
  have h6531 : 8 ≤ b 26 := R.lipLoForward (x:=25) h6522
  have h6539 : 7 ≤ b 27 := R.lipLoForward (x:=26) h6531
  have h6546 : 6 ≤ b 28 := R.lipLoForward (x:=27) h6539
  have h6552 : 5 ≤ b 29 := R.lipLoForward (x:=28) h6546
  have h6557 : 4 ≤ b 30 := R.lipLoForward (x:=29) h6552
  have h6561 : 3 ≤ b 31 := R.lipLoForward (x:=30) h6557
  have h6564 : 2 ≤ b 32 := R.lipLoForward (x:=31) h6561
  have h6566 : b 16 = 16 := le_antisymm h67 h6439
  have h6567 : 80 ≤ C 32 := R.capLoRight (x:=16) (v:=16) h6566 h333 h1
  have h6568 : b 32 ≠ 5 := R.capNe (x:=32) (v:=5) h109 h149 h6567
  have h6569 : b 32 ≠ 6 := R.capNe (x:=32) (v:=6) h105 h153 h6567
  have h6570 : b 32 ≠ 7 := R.capNe (x:=32) (v:=7) h101 h157 h6567
  have h6581 : b 38 ≠ 7 := R.winNeY (x:=16) (y:=38) (v:=7) h6439 h67 h157 h425 h333 h5154
  have h6582 : b 38 ≤ 6 := a11 (b 38) h155 h6581
  have h6595 : 15 ≤ b 15 := R.lipLoBack (x:=15) h6439
  have h6598 : b 37 ≤ 7 := R.lipHiBack (x:=37) h6582
  have h6600 : b 37 ≤ 3 := a12 (b 37) h6598 h403 h404 h405 h406
  have h6607 : 94 ≤ C 36 := R.winLoPrev (x:=37) (y:=41) h371 h6600 h348 h167 h169 h263 h350
  have h6620 : 14 ≤ b 14 := R.lipLoBack (x:=14) h6595
  have h6622 : b 36 ≤ 4 := R.lipHiBack (x:=36) h6600
  have h6633 : b 14 = 14 := le_antisymm h59 h6620
  have h6634 : 66 ≤ C 28 := R.capLoRight (x:=14) (v:=14) h6633 h6401 h1
  have h6641 : b 36 ≠ 4 := R.capNe (x:=36) (v:=4) h129 h161 h6607
  have h6642 : b 36 ≤ 3 := a0 (b 36) h6622 h6641
  have h6649 : 88 ≤ C 35 := R.winLoPrev (x:=36) (y:=37) h146 h6642 h371 h6600 h153 h350 h6607
  have h6659 : b 35 ≤ 4 := R.lipHiBack (x:=35) h6642
  have h6682 : b 34 ≤ 5 := R.lipHiBack (x:=34) h6659
  have h6702 : b 33 ≤ 6 := R.lipHiBack (x:=33) h6682
  have h6715 : b 32 ≤ 7 := R.lipHiBack (x:=32) h6702
  have h6721 : b 32 ≤ 4 := a13 (b 32) h6715 h6568 h6569 h6570
  have h6724 : 83 ≤ C 33 := R.winLoNext (x:=16) (y:=32) h6439 h67 h6564 h6721 h6567 h333 h5154
  have h6727 : 85 ≤ C 34 := R.curvLo (x:=34) h6724 h6649
  have h6728 : 89 ≤ C 35 := R.curvLo (x:=35) h6727 h6607
  have h6729 : b 31 ≤ 5 := R.lipHiBack (x:=31) h6721
  have h6739 : b 33 ≤ 5 := R.lipHiForward (x:=32) h6721
  have h6741 : b 33 ≠ 4 := R.capNe (x:=33) (v:=4) h117 h149 h6724
  have h6742 : b 30 ≤ 6 := R.lipHiBack (x:=30) h6729
  have h6752 : b 29 ≤ 7 := R.lipHiBack (x:=29) h6742
  have h6762 : b 28 ≤ 8 := R.lipHiBack (x:=28) h6752
  have h6766 : b 27 ≤ 9 := R.lipHiBack (x:=27) h6762
  have h6776 : b 26 ≤ 10 := R.lipHiBack (x:=26) h6766
  have h6786 : b 25 ≤ 11 := R.lipHiBack (x:=25) h6776
  have h6796 : b 24 ≤ 12 := R.lipHiBack (x:=24) h6786
  have h6806 : b 23 ≤ 13 := R.lipHiBack (x:=23) h6796
  have h6816 : b 22 ≤ 14 := R.lipHiBack (x:=22) h6806
  have h6825 : b 21 ≤ 15 := R.lipHiBack (x:=21) h6816
  have h6832 : b 20 ≤ 16 := R.lipHiBack (x:=20) h6825
  rcases a70 (b 17) h6444 h71 with hcase | hcase
  · exact N50 (R:=R) h5 h9 h17 h67 h73 h113 h117 h121 h129 h133 h134 h137 h138 h141 h142 h145 h146 h149 h153 h157 h167 h169 h263 h333 h348 h5020 h5154 h6439 h6449 h6564 h6567 h6607 h6634 h6642 h6659 h6721 h6724 h6728 h6739 h6741 h6762 h6832
  · exact N57 (R:=R) h5 h65 h67 h113 h121 h129 h134 h137 h138 h141 h145 h153 h333 h5039 h5154 h6439 h6564 h6739 h6741 hcase

theorem N48 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h45 : C 11 ≤ 21) (h53 : C 13 ≤ 24) (h65 : C 16 ≤ 32)
    (h67 : b 16 ≤ 16) (h71 : b 17 ≤ 17) (h75 : b 18 ≤ 18) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h101 : C 25 ≤ 60)
    (h121 : C 30 ≤ 74) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95)
    (h146 : 1 ≤ b 36) (h149 : C 37 ≤ 98) (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110)
    (h333 : 32 ≤ C 16) (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6)
    (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h5021 : b 18 ≠ 6) (h5022 : b 18 ≠ 8) (h5023 : b 18 ≠ 9) (h5024 : b 18 ≠ 10)
    (h5025 : b 18 ≠ 11) (h5026 : b 18 ≠ 12) (h5027 : b 18 ≠ 13) (h5028 : b 18 ≠ 14) (h5029 : b 18 ≠ 15) (h5036 : 4 ≤ b 18)
    (h5154 : C 15 ≤ 28) (h5171 : C 14 ≤ 25) (branchEq : C 18 = 38) : False := by
  have h6050 : 38 ≤ C 18 := branchEq.ge
  have h6061 : b 18 ≠ 16 := R.capNe (x:=18) (v:=16) h9 h137 h6050
  have h6062 : b 18 ≠ 17 := R.capNe (x:=18) (v:=17) h5 h141 h6050
  have h6063 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h5171 h89 h6050
  have h6064 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h6050
  have h6065 : b 18 ≠ 7 := R.capNe (x:=18) (v:=7) h45 h101 h6050
  have h6066 : 18 ≤ b 18 := a61 (b 18) h5036 h6063 h6064 h5021 h6065 h5022 h5023 h5024 h5025 h5026 h5027 h5028 h5029 h6061 h6062
  have h6067 : b 18 = 18 := le_antisymm h75 h6066
  have h6068 : 94 ≤ C 36 := R.capLoRight (x:=18) (v:=18) h6067 h6050 h1
  have h6069 : b 36 ≠ 4 := R.capNe (x:=36) (v:=4) h129 h161 h6068
  have h6093 : 17 ≤ b 17 := R.lipLoBack (x:=17) h6066
  have h6098 : 17 ≤ b 19 := R.lipLoForward (x:=18) h6066
  have h6113 : 16 ≤ b 20 := R.lipLoForward (x:=19) h6098
  have h6128 : 15 ≤ b 21 := R.lipLoForward (x:=20) h6113
  have h6143 : 14 ≤ b 22 := R.lipLoForward (x:=21) h6128
  have h6157 : 13 ≤ b 23 := R.lipLoForward (x:=22) h6143
  have h6170 : 12 ≤ b 24 := R.lipLoForward (x:=23) h6157
  have h6182 : 11 ≤ b 25 := R.lipLoForward (x:=24) h6170
  have h6193 : 10 ≤ b 26 := R.lipLoForward (x:=25) h6182
  have h6203 : 9 ≤ b 27 := R.lipLoForward (x:=26) h6193
  have h6212 : 8 ≤ b 28 := R.lipLoForward (x:=27) h6203
  have h6220 : 7 ≤ b 29 := R.lipLoForward (x:=28) h6212
  have h6227 : 6 ≤ b 30 := R.lipLoForward (x:=29) h6220
  have h6233 : 5 ≤ b 31 := R.lipLoForward (x:=30) h6227
  have h6238 : 4 ≤ b 32 := R.lipLoForward (x:=31) h6233
  have h6242 : 3 ≤ b 33 := R.lipLoForward (x:=32) h6238
  have h6245 : 2 ≤ b 34 := R.lipLoForward (x:=33) h6242
  have h6247 : b 17 = 17 := le_antisymm h71 h6093
  have h6267 : 16 ≤ b 16 := R.lipLoBack (x:=16) h6093
  have h6277 : b 38 ≠ 7 := R.winNeY (x:=16) (y:=38) (v:=7) h6267 h67 h157 h425 h333 h5154
  have h6278 : b 38 ≤ 6 := a11 (b 38) h155 h6277
  have h6295 : b 37 ≤ 7 := R.lipHiBack (x:=37) h6278
  have h6297 : b 37 ≤ 3 := a12 (b 37) h6295 h403 h404 h405 h406
  have h6300 : 35 ≤ C 17 := R.winLoPrev (x:=18) (y:=37) h6066 h75 h371 h6297 h153 h350 h6050
  have h6319 : b 36 ≤ 4 := R.lipHiBack (x:=36) h6297
  have h6322 : b 36 ≤ 3 := a0 (b 36) h6319 h6069
  have h6330 : 87 ≤ C 34 := R.capLoRight (x:=17) (v:=17) h6247 h6300 h1
  have h6331 : b 34 ≠ 3 := R.capNe (x:=34) (v:=3) h125 h149 h6330
  have h6332 : b 34 ≠ 4 := R.capNe (x:=34) (v:=4) h121 h153 h6330
  have h6337 : b 36 ≠ 3 := R.winNeY (x:=17) (y:=36) (v:=3) h6093 h71 h149 h6068 h6300 h65
  have h6338 : b 36 ≤ 2 := a1 (b 36) h6322 h6337
  have h6357 : b 35 ≤ 3 := R.lipHiBack (x:=35) h6338
  have h6387 : b 34 ≤ 4 := R.lipHiBack (x:=34) h6357
  have h6391 : b 34 ≤ 2 := a62 (b 34) h6387 h6331 h6332
  have h6394 : b 34 = 2 := le_antisymm h6391 h6245
  have h6395 : C 34 ≤ 87 := R.capHi (x:=34) (v:=2) h6394 h129 h145
  have h6397 : 95 ≤ C 36 := R.capLoRight (x:=34) (v:=2) h6394 h6330 h129
  have h6398 : b 36 ≠ 1 := R.capNe (x:=36) (v:=1) h141 h149 h6397
  have h6399 : b 36 ≠ 2 := R.capNe (x:=36) (v:=2) h6395 h153 h6397
  have h6400 : False := a63 (b 36) h146 h6338 h6398 h6399
  exact h6400

theorem N47 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45)
    (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 57)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74)
    (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95)
    (h149 : C 37 ≤ 98) (h154 : 1 ≤ b 38) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114)
    (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8)
    (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14)
    (h345 : b 16 ≠ 15) (h5021 : b 18 ≠ 6) (h5039 : 34 ≤ C 17) (h5057 : b 17 ≠ 7) (h5154 : C 15 ≤ 28) (h5171 : C 14 ≤ 25)
    (h5186 : C 18 ≤ 37) (h5200 : b 17 ≠ 6) (h5202 : 5 ≤ b 17) (branchEq : C 38 = 102) : False := by
  have h5853 : 102 ≤ C 38 := branchEq.ge
  have h5864 : b 38 ≠ 1 := R.capNe (x:=38) (v:=1) h149 h157 h5853
  have h5865 : b 38 ≠ 2 := R.capNe (x:=38) (v:=2) h145 h161 h5853
  have h5866 : b 38 ≠ 3 := R.capNe (x:=38) (v:=3) h141 h165 h5853
  have h5867 : b 38 ≠ 4 := R.capNe (x:=38) (v:=4) h137 h169 h5853
  have h5868 : b 38 ≠ 5 := R.capNe (x:=38) (v:=5) h133 h173 h5853
  have h5869 : b 38 ≠ 6 := R.capNe (x:=38) (v:=6) h129 h177 h5853
  have h5870 : 7 ≤ b 38 := a17 (b 38) h154 h5864 h5865 h5866 h5867 h5868 h5869
  have h5877 : b 16 ≠ 16 := R.winNeX (x:=16) (y:=38) (v:=16) h5870 h155 h157 h5853 h333 h5154
  have h5878 : b 16 ≤ 6 := a49 (b 16) h67 h337 h338 h339 h340 h341 h342 h343 h344 h345 h5877
  have h5897 : b 17 ≤ 7 := R.lipHiForward (x:=16) h5878
  have h5900 : b 17 ≤ 5 := a50 (b 17) h5897 h5200 h5057
  have h5901 : b 18 ≤ 6 := R.lipHiForward (x:=17) h5900
  have h5906 : b 18 ≤ 5 := a30 (b 18) h5901 h5021
  have h5907 : b 19 ≤ 6 := R.lipHiForward (x:=18) h5906
  have h5921 : b 20 ≤ 7 := R.lipHiForward (x:=19) h5907
  have h5935 : b 21 ≤ 8 := R.lipHiForward (x:=20) h5921
  have h5949 : b 22 ≤ 9 := R.lipHiForward (x:=21) h5935
  have h5963 : b 23 ≤ 10 := R.lipHiForward (x:=22) h5949
  have h6023 : b 17 = 5 := le_antisymm h5900 h5202
  have h6024 : C 17 ≤ 35 := R.capHi (x:=17) (v:=5) h6023 h49 h89
  have h6025 : 51 ≤ C 22 := R.capLoRight (x:=17) (v:=5) h6023 h5039 h49
  have h6026 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h81 h97 h6025
  have h6027 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h6025
  have h6028 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h5186 h105 h6025
  have h6029 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h6024 h109 h6025
  have h6030 : b 22 ≠ 6 := R.capNe (x:=22) (v:=6) h65 h113 h6025
  have h6031 : b 22 ≠ 7 := R.capNe (x:=22) (v:=7) h5154 h117 h6025
  have h6032 : b 22 ≠ 8 := R.capNe (x:=22) (v:=8) h5171 h121 h6025
  have h6033 : b 22 ≠ 9 := R.capNe (x:=22) (v:=9) h53 h125 h6025
  have h6034 : b 22 ≤ 1 := a51 (b 22) h5949 h6026 h6027 h6028 h6029 h6030 h6031 h6032 h6033
  have h6035 : b 22 = 1 := le_antisymm h6034 h90
  have h6036 : C 22 ≤ 51 := R.capHi (x:=22) (v:=1) h6035 h85 h93
  have h6038 : 55 ≤ C 23 := R.capLoRight (x:=22) (v:=1) h6035 h6025 h85
  have h6039 : b 23 ≠ 1 := R.capNe (x:=23) (v:=1) h6036 h97 h6038
  have h6040 : b 23 ≠ 2 := R.capNe (x:=23) (v:=2) h85 h101 h6038
  have h6041 : b 23 ≠ 3 := R.capNe (x:=23) (v:=3) h81 h105 h6038
  have h6042 : b 23 ≠ 4 := R.capNe (x:=23) (v:=4) h77 h109 h6038
  have h6043 : b 23 ≠ 5 := R.capNe (x:=23) (v:=5) h5186 h113 h6038
  have h6044 : b 23 ≠ 6 := R.capNe (x:=23) (v:=6) h6024 h117 h6038
  have h6045 : b 23 ≠ 7 := R.capNe (x:=23) (v:=7) h65 h121 h6038
  have h6046 : b 23 ≠ 8 := R.capNe (x:=23) (v:=8) h5154 h125 h6038
  have h6047 : b 23 ≠ 9 := R.capNe (x:=23) (v:=9) h5171 h129 h6038
  have h6048 : b 23 ≠ 10 := R.capNe (x:=23) (v:=10) h53 h133 h6038
  have h6049 : False := a52 (b 23) h94 h5963 h6039 h6040 h6041 h6042 h6043 h6044 h6045 h6046 h6047 h6048
  exact h6049

theorem N46 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45)
    (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 57)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74)
    (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h141 : C 35 ≤ 92) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8)
    (h165 : C 41 ≤ 114) (h173 : C 43 ≤ 123) (h176 : 128 ≤ C 44) (h178 : 1 ≤ b 44) (h179 : b 44 ≤ 1) (h181 : C 45 ≤ 134)
    (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11)
    (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37) (h403 : b 37 ≠ 4)
    (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h429 : 2 ≤ b 39) (h5021 : b 18 ≠ 6) (h5039 : 34 ≤ C 17)
    (h5057 : b 17 ≠ 7) (h5154 : C 15 ≤ 28) (h5171 : C 14 ≤ 25) (h5186 : C 18 ≤ 37) (h5200 : b 17 ≠ 6) (h5202 : 5 ≤ b 17)
    (h5204 : C 38 ≤ 101) (h5220 : b 39 ≠ 3) (branchEq : C 39 = 106) : False := by
  have h5622 : 106 ≤ C 39 := branchEq.ge
  have h5633 : b 39 ≠ 2 := R.capNe (x:=39) (v:=2) h149 h165 h5622
  have h5634 : b 39 ≠ 4 := R.capNe (x:=39) (v:=4) h141 h173 h5622
  have h5635 : 5 ≤ b 39 := a57 (b 39) h429 h5633 h5220 h5634
  have h5643 : b 39 ≠ 5 := R.winNeX (x:=39) (y:=44) (v:=5) h178 h179 h181 h176 h5622 h5204
  have h5644 : 6 ≤ b 39 := a58 (b 39) h5635 h5643
  have h5646 : 5 ≤ b 38 := R.lipLoBack (x:=38) h5644
  have h5671 : 4 ≤ b 37 := R.lipLoBack (x:=37) h5646
  have h5674 : 8 ≤ b 37 := a38 (b 37) h5671 h403 h404 h405 h406
  have h5687 : b 16 ≠ 16 := R.winNeX (x:=16) (y:=37) (v:=16) h5674 h151 h5204 h350 h333 h5154
  have h5688 : b 16 ≤ 6 := a49 (b 16) h67 h337 h338 h339 h340 h341 h342 h343 h344 h345 h5687
  have h5702 : b 17 ≤ 7 := R.lipHiForward (x:=16) h5688
  have h5705 : b 17 ≤ 5 := a50 (b 17) h5702 h5200 h5057
  have h5706 : b 18 ≤ 6 := R.lipHiForward (x:=17) h5705
  have h5711 : b 18 ≤ 5 := a30 (b 18) h5706 h5021
  have h5712 : b 19 ≤ 6 := R.lipHiForward (x:=18) h5711
  have h5726 : b 20 ≤ 7 := R.lipHiForward (x:=19) h5712
  have h5740 : b 21 ≤ 8 := R.lipHiForward (x:=20) h5726
  have h5754 : b 22 ≤ 9 := R.lipHiForward (x:=21) h5740
  have h5768 : b 23 ≤ 10 := R.lipHiForward (x:=22) h5754
  have h5826 : b 17 = 5 := le_antisymm h5705 h5202
  have h5827 : C 17 ≤ 35 := R.capHi (x:=17) (v:=5) h5826 h49 h89
  have h5828 : 51 ≤ C 22 := R.capLoRight (x:=17) (v:=5) h5826 h5039 h49
  have h5829 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h81 h97 h5828
  have h5830 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h5828
  have h5831 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h5186 h105 h5828
  have h5832 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h5827 h109 h5828
  have h5833 : b 22 ≠ 6 := R.capNe (x:=22) (v:=6) h65 h113 h5828
  have h5834 : b 22 ≠ 7 := R.capNe (x:=22) (v:=7) h5154 h117 h5828
  have h5835 : b 22 ≠ 8 := R.capNe (x:=22) (v:=8) h5171 h121 h5828
  have h5836 : b 22 ≠ 9 := R.capNe (x:=22) (v:=9) h53 h125 h5828
  have h5837 : b 22 ≤ 1 := a51 (b 22) h5754 h5829 h5830 h5831 h5832 h5833 h5834 h5835 h5836
  have h5838 : b 22 = 1 := le_antisymm h5837 h90
  have h5839 : C 22 ≤ 51 := R.capHi (x:=22) (v:=1) h5838 h85 h93
  have h5841 : 55 ≤ C 23 := R.capLoRight (x:=22) (v:=1) h5838 h5828 h85
  have h5842 : b 23 ≠ 1 := R.capNe (x:=23) (v:=1) h5839 h97 h5841
  have h5843 : b 23 ≠ 2 := R.capNe (x:=23) (v:=2) h85 h101 h5841
  have h5844 : b 23 ≠ 3 := R.capNe (x:=23) (v:=3) h81 h105 h5841
  have h5845 : b 23 ≠ 4 := R.capNe (x:=23) (v:=4) h77 h109 h5841
  have h5846 : b 23 ≠ 5 := R.capNe (x:=23) (v:=5) h5186 h113 h5841
  have h5847 : b 23 ≠ 6 := R.capNe (x:=23) (v:=6) h5827 h117 h5841
  have h5848 : b 23 ≠ 7 := R.capNe (x:=23) (v:=7) h65 h121 h5841
  have h5849 : b 23 ≠ 8 := R.capNe (x:=23) (v:=8) h5154 h125 h5841
  have h5850 : b 23 ≠ 9 := R.capNe (x:=23) (v:=9) h5171 h129 h5841
  have h5851 : b 23 ≠ 10 := R.capNe (x:=23) (v:=10) h53 h133 h5841
  have h5852 : False := a52 (b 23) h94 h5768 h5842 h5843 h5844 h5845 h5846 h5847 h5848 h5849 h5850 h5851
  exact h5852

theorem N45 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h133 : C 33 ≤ 85) (h138 : 1 ≤ b 34) (h161 : C 40 ≤ 110) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h171 : b 42 ≤ 3)
    (h173 : C 43 ≤ 123) (h233 : 118 ≤ C 42) (h263 : 114 ≤ C 41) (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h396 : 3 ≤ b 42)
    (h5204 : C 38 ≤ 101) (branchEq : b 37 = 3) : False := by
  have h5550 : 3 ≤ b 37 := branchEq.ge
  have h5551 : b 37 ≤ 3 := branchEq.le
  have h5552 : b 36 ≤ 4 := R.lipHiBack (x:=36) h5551
  have h5573 : b 37 = 3 := le_antisymm h5551 h5550
  have h5574 : 89 ≤ C 34 := R.capLoLeft (x:=37) (v:=3) h5573 h350 h161
  have h5589 : b 34 ≠ 1 := R.winNeX (x:=34) (y:=37) (v:=1) h5550 h5551 h5204 h350 h5574 h133
  have h5590 : b 34 ≠ 2 := R.winNeX (x:=34) (y:=37) (v:=2) h5550 h5551 h5204 h350 h5574 h133
  have h5591 : b 34 ≠ 3 := R.winNeX (x:=34) (y:=37) (v:=3) h5550 h5551 h5204 h350 h5574 h133
  have h5592 : 4 ≤ b 34 := a3 (b 34) h138 h5589 h5590 h5591
  have h5594 : b 34 ≠ 4 := R.winNeX (x:=34) (y:=41) (v:=4) h348 h167 h169 h263 h5574 h133
  have h5595 : b 34 ≠ 5 := R.winNeX (x:=34) (y:=41) (v:=5) h348 h167 h169 h263 h5574 h133
  have h5596 : 6 ≤ b 34 := a53 (b 34) h5592 h5594 h5595
  have h5598 : b 34 ≠ 6 := R.winNeX (x:=34) (y:=42) (v:=6) h396 h171 h173 h233 h5574 h133
  have h5599 : 7 ≤ b 34 := a54 (b 34) h5596 h5598
  have h5611 : 6 ≤ b 35 := R.lipLoForward (x:=34) h5599
  have h5617 : 5 ≤ b 36 := R.lipLoForward (x:=35) h5611
  have h5621 : False := a55 (b 36) h5617 h5552
  exact h5621

theorem N44 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45)
    (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 57)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74)
    (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8)
    (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14)
    (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37) (h5021 : b 18 ≠ 6) (h5039 : 34 ≤ C 17) (h5057 : b 17 ≠ 7) (h5154 : C 15 ≤ 28)
    (h5171 : C 14 ≤ 25) (h5186 : C 18 ≤ 37) (h5200 : b 17 ≠ 6) (h5202 : 5 ≤ b 17) (h5204 : C 38 ≤ 101) (branchEq : b 37 = 8) : False := by
  have h5327 : 8 ≤ b 37 := branchEq.ge
  have h5328 : b 37 ≤ 8 := branchEq.le
  have h5372 : b 16 ≠ 16 := R.winNeX (x:=16) (y:=37) (v:=16) h5327 h5328 h5204 h350 h333 h5154
  have h5373 : b 16 ≤ 6 := a49 (b 16) h67 h337 h338 h339 h340 h341 h342 h343 h344 h345 h5372
  have h5403 : b 17 ≤ 7 := R.lipHiForward (x:=16) h5373
  have h5406 : b 17 ≤ 5 := a50 (b 17) h5403 h5200 h5057
  have h5407 : b 18 ≤ 6 := R.lipHiForward (x:=17) h5406
  have h5412 : b 18 ≤ 5 := a30 (b 18) h5407 h5021
  have h5413 : b 19 ≤ 6 := R.lipHiForward (x:=18) h5412
  have h5427 : b 20 ≤ 7 := R.lipHiForward (x:=19) h5413
  have h5441 : b 21 ≤ 8 := R.lipHiForward (x:=20) h5427
  have h5455 : b 22 ≤ 9 := R.lipHiForward (x:=21) h5441
  have h5469 : b 23 ≤ 10 := R.lipHiForward (x:=22) h5455
  have h5523 : b 17 = 5 := le_antisymm h5406 h5202
  have h5524 : C 17 ≤ 35 := R.capHi (x:=17) (v:=5) h5523 h49 h89
  have h5525 : 51 ≤ C 22 := R.capLoRight (x:=17) (v:=5) h5523 h5039 h49
  have h5526 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h81 h97 h5525
  have h5527 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h5525
  have h5528 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h5186 h105 h5525
  have h5529 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h5524 h109 h5525
  have h5530 : b 22 ≠ 6 := R.capNe (x:=22) (v:=6) h65 h113 h5525
  have h5531 : b 22 ≠ 7 := R.capNe (x:=22) (v:=7) h5154 h117 h5525
  have h5532 : b 22 ≠ 8 := R.capNe (x:=22) (v:=8) h5171 h121 h5525
  have h5533 : b 22 ≠ 9 := R.capNe (x:=22) (v:=9) h53 h125 h5525
  have h5534 : b 22 ≤ 1 := a51 (b 22) h5455 h5526 h5527 h5528 h5529 h5530 h5531 h5532 h5533
  have h5535 : b 22 = 1 := le_antisymm h5534 h90
  have h5536 : C 22 ≤ 51 := R.capHi (x:=22) (v:=1) h5535 h85 h93
  have h5538 : 55 ≤ C 23 := R.capLoRight (x:=22) (v:=1) h5535 h5525 h85
  have h5539 : b 23 ≠ 1 := R.capNe (x:=23) (v:=1) h5536 h97 h5538
  have h5540 : b 23 ≠ 2 := R.capNe (x:=23) (v:=2) h85 h101 h5538
  have h5541 : b 23 ≠ 3 := R.capNe (x:=23) (v:=3) h81 h105 h5538
  have h5542 : b 23 ≠ 4 := R.capNe (x:=23) (v:=4) h77 h109 h5538
  have h5543 : b 23 ≠ 5 := R.capNe (x:=23) (v:=5) h5186 h113 h5538
  have h5544 : b 23 ≠ 6 := R.capNe (x:=23) (v:=6) h5524 h117 h5538
  have h5545 : b 23 ≠ 7 := R.capNe (x:=23) (v:=7) h65 h121 h5538
  have h5546 : b 23 ≠ 8 := R.capNe (x:=23) (v:=8) h5154 h125 h5538
  have h5547 : b 23 ≠ 9 := R.capNe (x:=23) (v:=9) h5171 h129 h5538
  have h5548 : b 23 ≠ 10 := R.capNe (x:=23) (v:=10) h53 h133 h5538
  have h5549 : False := a52 (b 23) h94 h5469 h5539 h5540 h5541 h5542 h5543 h5544 h5545 h5546 h5547 h5548
  exact h5549

theorem N43 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45)
    (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 57)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74)
    (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h138 : 1 ≤ b 34) (h141 : C 35 ≤ 92) (h151 : b 37 ≤ 8)
    (h161 : C 40 ≤ 110) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h171 : b 42 ≤ 3) (h173 : C 43 ≤ 123) (h233 : 118 ≤ C 42)
    (h263 : 114 ≤ C 41) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10)
    (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h348 : 4 ≤ b 41)
    (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h396 : 3 ≤ b 42) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6)
    (h406 : b 37 ≠ 7) (h5021 : b 18 ≠ 6) (h5039 : 34 ≤ C 17) (h5057 : b 17 ≠ 7) (h5154 : C 15 ≤ 28) (h5171 : C 14 ≤ 25)
    (h5186 : C 18 ≤ 37) (h5200 : b 17 ≠ 6) (h5202 : 5 ≤ b 17) (h5204 : C 38 ≤ 101) (branchEq : C 39 = 105) : False := by
  have h5224 : C 39 ≤ 105 := branchEq.le
  have h5234 : b 37 ≠ 2 := R.capNe (x:=37) (v:=2) h141 h5224 h350
  have h5235 : 3 ≤ b 37 := a15 (b 37) h371 h5234
  rcases a56 (b 37) h5235 h151 h403 h404 h405 h406 with hcase | hcase
  · exact N44 (R:=R) h49 h53 h65 h67 h77 h81 h85 h89 h90 h93 h94 h97 h101 h105 h109 h113 h117 h121 h125 h129 h133 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h350 h5021 h5039 h5057 h5154 h5171 h5186 h5200 h5202 h5204 hcase
  · exact N45 (R:=R) h133 h138 h161 h167 h169 h171 h173 h233 h263 h348 h350 h396 h5204 hcase

theorem N42 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45)
    (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 57)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74)
    (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h138 : 1 ≤ b 34) (h141 : C 35 ≤ 92) (h149 : C 37 ≤ 98)
    (h151 : b 37 ≤ 8) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118)
    (h171 : b 42 ≤ 3) (h173 : C 43 ≤ 123) (h175 : b 43 ≤ 2) (h176 : 128 ≤ C 44) (h177 : C 44 ≤ 128) (h178 : 1 ≤ b 44)
    (h179 : b 44 ≤ 1) (h181 : C 45 ≤ 134) (h215 : 123 ≤ C 43) (h233 : 118 ≤ C 42) (h235 : 2 ≤ b 43) (h263 : 114 ≤ C 41)
    (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11)
    (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37)
    (h371 : 2 ≤ b 37) (h396 : 3 ≤ b 42) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7)
    (h408 : 105 ≤ C 39) (h429 : 2 ≤ b 39) (h5021 : b 18 ≠ 6) (h5039 : 34 ≤ C 17) (h5057 : b 17 ≠ 7) (h5154 : C 15 ≤ 28)
    (h5171 : C 14 ≤ 25) (h5186 : C 18 ≤ 37) (h5200 : b 17 ≠ 6) (h5202 : 5 ≤ b 17) (branchEq : C 38 = 101) : False := by
  have h5204 : C 38 ≤ 101 := branchEq.le
  have h5220 : b 39 ≠ 3 := R.winNeX (x:=39) (y:=43) (v:=3) h235 h175 h177 h215 h408 h5204
  rcases a59 (C 39) h408 h157 with hcase | hcase
  · exact N43 (R:=R) h49 h53 h65 h67 h77 h81 h85 h89 h90 h93 h94 h97 h101 h105 h109 h113 h117 h121 h125 h129 h133 h138 h141 h151 h161 h167 h169 h171 h173 h233 h263 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h348 h350 h371 h396 h403 h404 h405 h406 h5021 h5039 h5057 h5154 h5171 h5186 h5200 h5202 h5204 hcase
  · exact N46 (R:=R) h49 h53 h65 h67 h77 h81 h85 h89 h90 h93 h94 h97 h101 h105 h109 h113 h117 h121 h125 h129 h133 h141 h149 h151 h165 h173 h176 h178 h179 h181 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h350 h403 h404 h405 h406 h429 h5021 h5039 h5057 h5154 h5171 h5186 h5200 h5202 h5204 h5220 hcase

theorem N41 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h27 : b 6 ≤ 6) (h31 : b 7 ≤ 7) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16)
    (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56)
    (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69)
    (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89)
    (h138 : 1 ≤ b 34) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102)
    (h154 : 1 ≤ b 38) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4)
    (h169 : C 42 ≤ 118) (h171 : b 42 ≤ 3) (h173 : C 43 ≤ 123) (h175 : b 43 ≤ 2) (h176 : 128 ≤ C 44) (h177 : C 44 ≤ 128)
    (h178 : 1 ≤ b 44) (h179 : b 44 ≤ 1) (h181 : C 45 ≤ 134) (h215 : 123 ≤ C 43) (h233 : 118 ≤ C 42) (h235 : 2 ≤ b 43)
    (h263 : 114 ≤ C 41) (h298 : 7 ≤ b 7) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9)
    (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15)
    (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h389 : 6 ≤ b 6) (h396 : 3 ≤ b 42) (h403 : b 37 ≠ 4)
    (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h408 : 105 ≤ C 39) (h425 : 101 ≤ C 38) (h429 : 2 ≤ b 39)
    (h1698 : C 5 ≤ 5) (h1713 : 7 ≤ C 6) (h1714 : C 6 ≤ 7) (h1729 : 9 ≤ C 7) (h1766 : 4 ≤ b 17) (h5021 : b 18 ≠ 6)
    (h5039 : 34 ≤ C 17) (h5057 : b 17 ≠ 7) (h5154 : C 15 ≤ 28) (h5171 : C 14 ≤ 25) (branchEq : C 18 = 37) : False := by
  have h5186 : C 18 ≤ 37 := branchEq.le
  have h5200 : b 17 ≠ 6 := R.winNeY (x:=6) (y:=17) (v:=6) h389 h27 h5186 h5039 h1713 h1698
  have h5201 : b 17 ≠ 4 := R.winNeY (x:=7) (y:=17) (v:=4) h298 h31 h5186 h5039 h1729 h1714
  have h5202 : 5 ≤ b 17 := a60 (b 17) h1766 h5201
  rcases a18 (C 38) h425 h153 with hcase | hcase
  · exact N42 (R:=R) h49 h53 h65 h67 h77 h81 h85 h89 h90 h93 h94 h97 h101 h105 h109 h113 h117 h121 h125 h129 h133 h138 h141 h149 h151 h157 h161 h165 h167 h169 h171 h173 h175 h176 h177 h178 h179 h181 h215 h233 h235 h263 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h348 h350 h371 h396 h403 h404 h405 h406 h408 h429 h5021 h5039 h5057 h5154 h5171 h5186 h5200 h5202 hcase
  · exact N47 (R:=R) h49 h53 h65 h67 h77 h81 h85 h89 h90 h93 h94 h97 h101 h105 h109 h113 h117 h121 h125 h129 h133 h137 h141 h145 h149 h154 h155 h157 h161 h165 h169 h173 h177 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h5021 h5039 h5057 h5154 h5171 h5186 h5200 h5202 hcase

theorem N40 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h27 : b 6 ≤ 6) (h31 : b 7 ≤ 7) (h45 : C 11 ≤ 21)
    (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h71 : b 17 ≤ 17) (h73 : C 18 ≤ 38)
    (h75 : b 18 ≤ 18) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65)
    (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85)
    (h137 : C 34 ≤ 89) (h138 : 1 ≤ b 34) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h146 : 1 ≤ b 36) (h149 : C 37 ≤ 98)
    (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h154 : 1 ≤ b 38) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110)
    (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h171 : b 42 ≤ 3) (h173 : C 43 ≤ 123) (h175 : b 43 ≤ 2)
    (h176 : 128 ≤ C 44) (h177 : C 44 ≤ 128) (h178 : 1 ≤ b 44) (h179 : b 44 ≤ 1) (h181 : C 45 ≤ 134) (h215 : 123 ≤ C 43)
    (h233 : 118 ≤ C 42) (h235 : 2 ≤ b 43) (h263 : 114 ≤ C 41) (h298 : 7 ≤ b 7) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7)
    (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13)
    (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h389 : 6 ≤ b 6)
    (h396 : 3 ≤ b 42) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h408 : 105 ≤ C 39)
    (h425 : 101 ≤ C 38) (h429 : 2 ≤ b 39) (h1698 : C 5 ≤ 5) (h1713 : 7 ≤ C 6) (h1714 : C 6 ≤ 7) (h1729 : 9 ≤ C 7)
    (h1766 : 4 ≤ b 17) (h5020 : 37 ≤ C 18) (h5021 : b 18 ≠ 6) (h5022 : b 18 ≠ 8) (h5023 : b 18 ≠ 9) (h5024 : b 18 ≠ 10)
    (h5025 : b 18 ≠ 11) (h5026 : b 18 ≠ 12) (h5027 : b 18 ≠ 13) (h5028 : b 18 ≠ 14) (h5029 : b 18 ≠ 15) (h5036 : 4 ≤ b 18)
    (h5039 : 34 ≤ C 17) (h5057 : b 17 ≠ 7) (h5154 : C 15 ≤ 28) (branchEq : C 14 = 25) : False := by
  have h5171 : C 14 ≤ 25 := branchEq.le
  rcases a64 (C 18) h5020 h73 with hcase | hcase
  · exact N41 (R:=R) h27 h31 h49 h53 h65 h67 h77 h81 h85 h89 h90 h93 h94 h97 h101 h105 h109 h113 h117 h121 h125 h129 h133 h137 h138 h141 h145 h149 h151 h153 h154 h155 h157 h161 h165 h167 h169 h171 h173 h175 h176 h177 h178 h179 h181 h215 h233 h235 h263 h298 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h348 h350 h371 h389 h396 h403 h404 h405 h406 h408 h425 h429 h1698 h1713 h1714 h1729 h1766 h5021 h5039 h5057 h5154 h5171 hcase
  · exact N48 (R:=R) h1 h5 h9 h45 h53 h65 h67 h71 h75 h89 h93 h101 h121 h125 h129 h137 h141 h145 h146 h149 h153 h155 h157 h161 h333 h350 h371 h403 h404 h405 h406 h425 h5021 h5022 h5023 h5024 h5025 h5026 h5027 h5028 h5029 h5036 h5154 h5171 hcase

theorem N39 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4)
    (h19 : b 4 ≤ 4) (h27 : b 6 ≤ 6) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22)
    (h53 : C 13 ≤ 24) (h59 : b 14 ≤ 14) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h71 : b 17 ≤ 17) (h73 : C 18 ≤ 38)
    (h75 : b 18 ≤ 18) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65)
    (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85)
    (h134 : 1 ≤ b 33) (h137 : C 34 ≤ 89) (h138 : 1 ≤ b 34) (h141 : C 35 ≤ 92) (h142 : 1 ≤ b 35) (h145 : C 36 ≤ 95)
    (h146 : 1 ≤ b 36) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h154 : 1 ≤ b 38) (h155 : b 38 ≤ 7)
    (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h171 : b 42 ≤ 3)
    (h173 : C 43 ≤ 123) (h175 : b 43 ≤ 2) (h176 : 128 ≤ C 44) (h177 : C 44 ≤ 128) (h178 : 1 ≤ b 44) (h179 : b 44 ≤ 1)
    (h181 : C 45 ≤ 134) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h215 : 123 ≤ C 43) (h216 : 2 ≤ C 3) (h233 : 118 ≤ C 42)
    (h235 : 2 ≤ b 43) (h247 : 3 ≤ b 3) (h263 : 114 ≤ C 41) (h298 : 7 ≤ b 7) (h331 : 25 ≤ C 14) (h333 : 32 ≤ C 16)
    (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12)
    (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37)
    (h389 : 6 ≤ b 6) (h396 : 3 ≤ b 42) (h402 : b 15 ≠ 12) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6)
    (h406 : b 37 ≠ 7) (h408 : 105 ≤ C 39) (h425 : 101 ≤ C 38) (h429 : 2 ≤ b 39) (h1698 : C 5 ≤ 5) (h1713 : 7 ≤ C 6)
    (h1714 : C 6 ≤ 7) (h1729 : 9 ≤ C 7) (h1766 : 4 ≤ b 17) (h5005 : 6 ≤ b 14) (h5020 : 37 ≤ C 18) (h5021 : b 18 ≠ 6)
    (h5022 : b 18 ≠ 8) (h5023 : b 18 ≠ 9) (h5024 : b 18 ≠ 10) (h5025 : b 18 ≠ 11) (h5026 : b 18 ≠ 12) (h5027 : b 18 ≠ 13)
    (h5028 : b 18 ≠ 14) (h5029 : b 18 ≠ 15) (h5036 : 4 ≤ b 18) (h5039 : 34 ≤ C 17) (h5057 : b 17 ≠ 7) (h5065 : b 17 ≠ 15)
    (branchEq : C 15 = 28) : False := by
  have h5154 : C 15 ≤ 28 := branchEq.le
  have h5155 : C 14 ≤ 26 := R.curvHiLeft (x:=15) h5154 h333
  have h5169 : b 14 ≠ 7 := R.winNeY (x:=4) (y:=14) (v:=7) h204 h19 h5154 h331 h200 h13
  rcases a14 (C 14) h331 h5155 with hcase | hcase
  · exact N40 (R:=R) h1 h5 h9 h27 h31 h45 h49 h53 h65 h67 h71 h73 h75 h77 h81 h85 h89 h90 h93 h94 h97 h101 h105 h109 h113 h117 h121 h125 h129 h133 h137 h138 h141 h145 h146 h149 h151 h153 h154 h155 h157 h161 h165 h167 h169 h171 h173 h175 h176 h177 h178 h179 h181 h215 h233 h235 h263 h298 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h348 h350 h371 h389 h396 h403 h404 h405 h406 h408 h425 h429 h1698 h1713 h1714 h1729 h1766 h5020 h5021 h5022 h5023 h5024 h5025 h5026 h5027 h5028 h5029 h5036 h5039 h5057 h5154 hcase
  · exact N49 (R:=R) h1 h5 h9 h13 h15 h17 h19 h33 h59 h65 h67 h71 h73 h81 h97 h101 h105 h109 h113 h117 h121 h129 h133 h134 h137 h138 h141 h142 h145 h146 h149 h153 h155 h157 h161 h167 h169 h200 h204 h216 h247 h263 h333 h342 h343 h344 h345 h348 h350 h371 h402 h403 h404 h405 h406 h425 h5005 h5020 h5029 h5039 h5065 h5154 h5169 hcase

theorem N38 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3)
    (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h23 : b 5 ≤ 5) (h27 : b 6 ≤ 6) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12)
    (h35 : b 8 ≤ 8) (h41 : C 10 ≤ 17) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27)
    (h59 : b 14 ≤ 14) (h61 : C 15 ≤ 29) (h63 : b 15 ≤ 15) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36)
    (h71 : b 17 ≤ 17) (h73 : C 18 ≤ 38) (h75 : b 18 ≤ 18) (h77 : C 19 ≤ 41) (h79 : b 19 ≤ 19) (h81 : C 20 ≤ 45)
    (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 57)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74)
    (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h131 : b 32 ≤ 13) (h133 : C 33 ≤ 85) (h134 : 1 ≤ b 33)
    (h137 : C 34 ≤ 89) (h138 : 1 ≤ b 34) (h139 : b 34 ≤ 11) (h141 : C 35 ≤ 92) (h142 : 1 ≤ b 35) (h145 : C 36 ≤ 95)
    (h146 : 1 ≤ b 36) (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h154 : 1 ≤ b 38)
    (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118)
    (h171 : b 42 ≤ 3) (h173 : C 43 ≤ 123) (h175 : b 43 ≤ 2) (h176 : 128 ≤ C 44) (h177 : C 44 ≤ 128) (h178 : 1 ≤ b 44)
    (h179 : b 44 ≤ 1) (h181 : C 45 ≤ 134) (h196 : 1 ≤ C 2) (h198 : 2 ≤ b 2) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4)
    (h206 : 12 ≤ C 8) (h215 : 123 ≤ C 43) (h216 : 2 ≤ C 3) (h233 : 118 ≤ C 42) (h235 : 2 ≤ b 43) (h247 : 3 ≤ b 3)
    (h263 : 114 ≤ C 41) (h266 : 8 ≤ b 8) (h298 : 7 ≤ b 7) (h331 : 25 ≤ C 14) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7)
    (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13)
    (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h376 : 28 ≤ C 15)
    (h389 : 6 ≤ b 6) (h396 : 3 ≤ b 42) (h401 : b 15 ≠ 11) (h402 : b 15 ≠ 12) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5)
    (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h408 : 105 ≤ C 39) (h425 : 101 ≤ C 38) (h426 : 5 ≤ b 5) (h429 : 2 ≤ b 39)
    (h1697 : 5 ≤ C 5) (h1698 : C 5 ≤ 5) (h1707 : b 12 ≠ 7) (h1708 : b 15 ≠ 10) (h1713 : 7 ≤ C 6) (h1714 : C 6 ≤ 7)
    (h1723 : b 12 ≠ 6) (h1724 : b 15 ≠ 9) (h1729 : 9 ≤ C 7) (h1730 : C 7 ≤ 9) (h1766 : 4 ≤ b 17) (h1770 : 3 ≤ b 18)
    (h4968 : 14 ≤ C 9) (h4969 : C 9 ≤ 14) (branchEq : b 9 = 9) : False := by
  have h4992 : 9 ≤ b 9 := branchEq.ge
  have h4993 : b 9 ≤ 9 := branchEq.le
  have h4994 : 8 ≤ b 10 := R.lipLoForward (x:=9) h4992
  have h4996 : 7 ≤ b 11 := R.lipLoForward (x:=10) h4994
  have h4998 : 6 ≤ b 12 := R.lipLoForward (x:=11) h4996
  have h5000 : 8 ≤ b 12 := a34 (b 12) h4998 h1723 h1707
  have h5001 : 7 ≤ b 13 := R.lipLoForward (x:=12) h5000
  have h5005 : 6 ≤ b 14 := R.lipLoForward (x:=13) h5001
  have h5009 : 5 ≤ b 15 := R.lipLoForward (x:=14) h5005
  have h5019 : b 9 = 9 := le_antisymm h4993 h4992
  have h5020 : 37 ≤ C 18 := R.capLoRight (x:=9) (v:=9) h5019 h4968 h1
  have h5021 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h5020
  have h5022 : b 18 ≠ 8 := R.capNe (x:=18) (v:=8) h41 h105 h5020
  have h5023 : b 18 ≠ 9 := R.capNe (x:=18) (v:=9) h4969 h109 h5020
  have h5024 : b 18 ≠ 10 := R.capNe (x:=18) (v:=10) h33 h113 h5020
  have h5025 : b 18 ≠ 11 := R.capNe (x:=18) (v:=11) h1730 h117 h5020
  have h5026 : b 18 ≠ 12 := R.capNe (x:=18) (v:=12) h1714 h121 h5020
  have h5027 : b 18 ≠ 13 := R.capNe (x:=18) (v:=13) h1698 h125 h5020
  have h5028 : b 18 ≠ 14 := R.capNe (x:=18) (v:=14) h17 h129 h5020
  have h5029 : b 18 ≠ 15 := R.capNe (x:=18) (v:=15) h13 h133 h5020
  have h5035 : b 18 ≠ 3 := R.winNeY (x:=8) (y:=18) (v:=3) h266 h35 h77 h5020 h206 h1730
  have h5036 : 4 ≤ b 18 := a90 (b 18) h1770 h5035
  have h5039 : 34 ≤ C 17 := R.curvLo (x:=17) h333 h5020
  have h5057 : b 17 ≠ 7 := R.capNe (x:=17) (v:=7) h41 h97 h5039
  have h5065 : b 17 ≠ 15 := R.capNe (x:=17) (v:=15) h9 h129 h5039
  rcases a25 (C 15) h376 h61 with hcase | hcase
  · exact N39 (R:=R) h1 h5 h9 h13 h15 h17 h19 h27 h31 h33 h45 h49 h53 h59 h65 h67 h71 h73 h75 h77 h81 h85 h89 h90 h93 h94 h97 h101 h105 h109 h113 h117 h121 h125 h129 h133 h134 h137 h138 h141 h142 h145 h146 h149 h151 h153 h154 h155 h157 h161 h165 h167 h169 h171 h173 h175 h176 h177 h178 h179 h181 h200 h204 h215 h216 h233 h235 h247 h263 h298 h331 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h348 h350 h371 h389 h396 h402 h403 h404 h405 h406 h408 h425 h429 h1698 h1713 h1714 h1729 h1766 h5005 h5020 h5021 h5022 h5023 h5024 h5025 h5026 h5027 h5028 h5029 h5036 h5039 h5057 h5065 hcase
  · exact N58 (R:=R) h1 h5 h9 h11 h13 h15 h17 h19 h23 h27 h31 h33 h35 h41 h45 h49 h53 h57 h59 h63 h65 h67 h69 h71 h73 h75 h77 h79 h81 h85 h89 h90 h93 h97 h101 h105 h109 h113 h117 h121 h123 h125 h129 h131 h133 h137 h138 h139 h141 h142 h145 h146 h147 h149 h151 h153 h154 h155 h157 h161 h165 h167 h169 h171 h173 h177 h181 h196 h198 h200 h204 h206 h216 h233 h247 h263 h266 h298 h333 h337 h338 h344 h345 h348 h350 h371 h389 h396 h401 h402 h403 h404 h405 h406 h425 h426 h1697 h1698 h1708 h1713 h1714 h1724 h1729 h1730 h4969 h5009 h5020 h5029 h5057 h5065 hcase

theorem N37 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3)
    (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h23 : b 5 ≤ 5) (h27 : b 6 ≤ 6) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12)
    (h35 : b 8 ≤ 8) (h39 : b 9 ≤ 9) (h41 : C 10 ≤ 17) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24)
    (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 14) (h61 : C 15 ≤ 29) (h63 : b 15 ≤ 15) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16)
    (h69 : C 17 ≤ 36) (h71 : b 17 ≤ 17) (h73 : C 18 ≤ 38) (h75 : b 18 ≤ 18) (h77 : C 19 ≤ 41) (h79 : b 19 ≤ 19)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h94 : 1 ≤ b 23)
    (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71)
    (h121 : C 30 ≤ 74) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h131 : b 32 ≤ 13) (h133 : C 33 ≤ 85)
    (h134 : 1 ≤ b 33) (h137 : C 34 ≤ 89) (h138 : 1 ≤ b 34) (h139 : b 34 ≤ 11) (h141 : C 35 ≤ 92) (h142 : 1 ≤ b 35)
    (h145 : C 36 ≤ 95) (h146 : 1 ≤ b 36) (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102)
    (h154 : 1 ≤ b 38) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4)
    (h169 : C 42 ≤ 118) (h171 : b 42 ≤ 3) (h173 : C 43 ≤ 123) (h175 : b 43 ≤ 2) (h176 : 128 ≤ C 44) (h177 : C 44 ≤ 128)
    (h178 : 1 ≤ b 44) (h179 : b 44 ≤ 1) (h181 : C 45 ≤ 134) (h196 : 1 ≤ C 2) (h198 : 2 ≤ b 2) (h200 : 4 ≤ C 4)
    (h204 : 4 ≤ b 4) (h206 : 12 ≤ C 8) (h215 : 123 ≤ C 43) (h216 : 2 ≤ C 3) (h233 : 118 ≤ C 42) (h235 : 2 ≤ b 43)
    (h247 : 3 ≤ b 3) (h263 : 114 ≤ C 41) (h266 : 8 ≤ b 8) (h298 : 7 ≤ b 7) (h304 : 7 ≤ b 9) (h331 : 25 ≤ C 14)
    (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11)
    (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37)
    (h371 : 2 ≤ b 37) (h376 : 28 ≤ C 15) (h389 : 6 ≤ b 6) (h396 : 3 ≤ b 42) (h401 : b 15 ≠ 11) (h402 : b 15 ≠ 12)
    (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h408 : 105 ≤ C 39) (h425 : 101 ≤ C 38)
    (h426 : 5 ≤ b 5) (h429 : 2 ≤ b 39) (h1697 : 5 ≤ C 5) (h1698 : C 5 ≤ 5) (h1707 : b 12 ≠ 7) (h1708 : b 15 ≠ 10)
    (h1713 : 7 ≤ C 6) (h1714 : C 6 ≤ 7) (h1723 : b 12 ≠ 6) (h1724 : b 15 ≠ 9) (h1729 : 9 ≤ C 7) (h1730 : C 7 ≤ 9)
    (h1766 : 4 ≤ b 17) (h1770 : 3 ≤ b 18) (branchEq : C 9 = 14) : False := by
  have h4968 : 14 ≤ C 9 := branchEq.ge
  have h4969 : C 9 ≤ 14 := branchEq.le
  have h4978 : b 9 ≠ 7 := R.capNe (x:=9) (v:=7) h9 h65 h4968
  have h4979 : 8 ≤ b 9 := a46 (b 9) h304 h4978
  rcases a47 (b 9) h4979 h39 with hcase | hcase
  · exact N38 (R:=R) h1 h5 h9 h11 h13 h15 h17 h19 h23 h27 h31 h33 h35 h41 h45 h49 h53 h57 h59 h61 h63 h65 h67 h69 h71 h73 h75 h77 h79 h81 h85 h89 h90 h93 h94 h97 h101 h105 h109 h113 h117 h121 h123 h125 h129 h131 h133 h134 h137 h138 h139 h141 h142 h145 h146 h147 h149 h151 h153 h154 h155 h157 h161 h165 h167 h169 h171 h173 h175 h176 h177 h178 h179 h181 h196 h198 h200 h204 h206 h215 h216 h233 h235 h247 h263 h266 h298 h331 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h348 h350 h371 h376 h389 h396 h401 h402 h403 h404 h405 h406 h408 h425 h426 h429 h1697 h1698 h1707 h1708 h1713 h1714 h1723 h1724 h1729 h1730 h1766 h1770 h4968 h4969 hcase
  · exact N83 (R:=R) h5 h41 h45 h49 h53 h85 h89 h93 h97 h337 h338 h339 h340 h341 h342 h343 h344 h345 h1766 h4968 hcase

theorem N36 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 29) (h65 : C 16 ≤ 32)
    (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h86 : 1 ≤ b 21)
    (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65)
    (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85)
    (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11)
    (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h1745 : 5 ≤ b 16) (h1869 : b 16 ≠ 6)
    (branchEq : b 9 = 8) : False := by
  have h4799 : b 9 ≤ 8 := branchEq.le
  have h4800 : b 10 ≤ 9 := R.lipHiForward (x:=9) h4799
  have h4802 : b 11 ≤ 10 := R.lipHiForward (x:=10) h4800
  have h4804 : b 12 ≤ 11 := R.lipHiForward (x:=11) h4802
  have h4806 : b 13 ≤ 12 := R.lipHiForward (x:=12) h4804
  have h4808 : b 14 ≤ 13 := R.lipHiForward (x:=13) h4806
  have h4810 : b 15 ≤ 14 := R.lipHiForward (x:=14) h4808
  have h4812 : b 16 ≤ 15 := R.lipHiForward (x:=15) h4810
  have h4814 : b 16 ≤ 5 := a42 (b 16) h4812 h1869 h337 h338 h339 h340 h341 h342 h343 h344 h345
  have h4815 : b 17 ≤ 6 := R.lipHiForward (x:=16) h4814
  have h4827 : b 18 ≤ 7 := R.lipHiForward (x:=17) h4815
  have h4839 : b 19 ≤ 8 := R.lipHiForward (x:=18) h4827
  have h4851 : b 20 ≤ 9 := R.lipHiForward (x:=19) h4839
  have h4863 : b 21 ≤ 10 := R.lipHiForward (x:=20) h4851
  have h4875 : b 22 ≤ 11 := R.lipHiForward (x:=21) h4863
  have h4934 : b 16 = 5 := le_antisymm h4814 h1745
  have h4936 : 48 ≤ C 21 := R.capLoRight (x:=16) (v:=5) h4934 h333 h45
  have h4943 : b 21 ≠ 2 := R.capNe (x:=21) (v:=2) h77 h93 h4936
  have h4944 : b 21 ≠ 3 := R.capNe (x:=21) (v:=3) h73 h97 h4936
  have h4945 : b 21 ≠ 4 := R.capNe (x:=21) (v:=4) h69 h101 h4936
  have h4946 : b 21 ≠ 5 := R.capNe (x:=21) (v:=5) h65 h105 h4936
  have h4947 : b 21 ≠ 6 := R.capNe (x:=21) (v:=6) h61 h109 h4936
  have h4948 : b 21 ≠ 7 := R.capNe (x:=21) (v:=7) h57 h113 h4936
  have h4949 : b 21 ≠ 8 := R.capNe (x:=21) (v:=8) h53 h117 h4936
  have h4950 : b 21 ≠ 9 := R.capNe (x:=21) (v:=9) h49 h121 h4936
  have h4951 : b 21 ≠ 10 := R.capNe (x:=21) (v:=10) h45 h125 h4936
  have h4952 : b 21 ≤ 1 := a43 (b 21) h4863 h4943 h4944 h4945 h4946 h4947 h4948 h4949 h4950 h4951
  have h4953 : b 21 = 1 := le_antisymm h4952 h86
  have h4955 : 52 ≤ C 22 := R.capLoRight (x:=21) (v:=1) h4953 h4936 h81
  have h4956 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h4955
  have h4957 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h81 h97 h4955
  have h4958 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h4955
  have h4959 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h4955
  have h4960 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h4955
  have h4961 : b 22 ≠ 6 := R.capNe (x:=22) (v:=6) h65 h113 h4955
  have h4962 : b 22 ≠ 7 := R.capNe (x:=22) (v:=7) h61 h117 h4955
  have h4963 : b 22 ≠ 8 := R.capNe (x:=22) (v:=8) h57 h121 h4955
  have h4964 : b 22 ≠ 9 := R.capNe (x:=22) (v:=9) h53 h125 h4955
  have h4965 : b 22 ≠ 10 := R.capNe (x:=22) (v:=10) h49 h129 h4955
  have h4966 : b 22 ≠ 11 := R.capNe (x:=22) (v:=11) h45 h133 h4955
  have h4967 : False := a44 (b 22) h90 h4875 h4956 h4957 h4958 h4959 h4960 h4961 h4962 h4963 h4964 h4965 h4966
  exact h4967

end OddIntervalColoring.Replay45H134
