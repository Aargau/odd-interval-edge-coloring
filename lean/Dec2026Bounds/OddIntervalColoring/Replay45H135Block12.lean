import Dec2026Bounds.OddIntervalColoring.Replay45H135Bounds
import Dec2026Bounds.OddIntervalColoring.Replay45H135Block13


namespace OddIntervalColoring.Replay45H135

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N233 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3004 : C 5 ≤ 5) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32)
    (h25891 : b 16 ≠ 7) (h25916 : 7 ≤ b 11) (h26053 : b 15 ≠ 5) (h26054 : b 16 ≠ 5) (h26055 : b 16 ≠ 6) (h26660 : 18 ≤ C 11)
    (branchEq : b 10 = 8) : False := by
  have h27039 : b 10 ≤ 8 := branchEq.le
  have h27040 : b 11 ≤ 9 := R.lipHiForward (x:=10) h27039
  have h27043 : b 12 ≤ 10 := R.lipHiForward (x:=11) h27040
  have h27046 : b 13 ≤ 11 := R.lipHiForward (x:=12) h27043
  have h27049 : b 14 ≤ 12 := R.lipHiForward (x:=13) h27046
  have h27052 : b 15 ≤ 13 := R.lipHiForward (x:=14) h27049
  have h27055 : b 16 ≤ 14 := R.lipHiForward (x:=15) h27052
  have h27057 : b 16 ≤ 4 := a16 (b 16) h27055 h26054 h26055 h25891 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h27058 : b 17 ≤ 5 := R.lipHiForward (x:=16) h27057
  have h27062 : b 18 ≤ 6 := R.lipHiForward (x:=17) h27058
  have h27183 : b 15 ≤ 5 := R.lipHiBack (x:=15) h27057
  have h27191 : b 15 ≤ 4 := a5 (b 15) h27183 h26053
  have h27199 : b 14 ≤ 5 := R.lipHiBack (x:=14) h27191
  have h27212 : b 13 ≤ 6 := R.lipHiBack (x:=13) h27199
  have h27223 : b 12 ≤ 7 := R.lipHiBack (x:=12) h27212
  have h27227 : b 11 ≤ 8 := R.lipHiBack (x:=11) h27223
  rcases a17 (b 11) h25916 h27227 with hcase | hcase
  · exact N234 (R:=R) h77 h81 h3004 h3560 h3586 h27057 h27212 h27223 hcase
  · exact N235 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3587 h26660 h27062 hcase

theorem N232 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42)
    (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3091 : 28 ≤ C 15) (h3587 : C 16 ≤ 32)
    (h25891 : b 16 ≠ 7) (h26053 : b 15 ≠ 5) (h26054 : b 16 ≠ 5) (h26055 : b 16 ≠ 6) (h26661 : C 11 ≤ 18) (branchEq : b 10 = 9) : False := by
  have h26857 : 9 ≤ b 10 := branchEq.ge
  have h26858 : b 10 ≤ 9 := branchEq.le
  have h26859 : 8 ≤ b 11 := R.lipLoForward (x:=10) h26857
  have h26861 : b 11 ≤ 10 := R.lipHiForward (x:=10) h26858
  have h26863 : 7 ≤ b 12 := R.lipLoForward (x:=11) h26859
  have h26865 : b 12 ≤ 11 := R.lipHiForward (x:=11) h26861
  have h26867 : 6 ≤ b 13 := R.lipLoForward (x:=12) h26863
  have h26869 : b 13 ≤ 12 := R.lipHiForward (x:=12) h26865
  have h26871 : 5 ≤ b 14 := R.lipLoForward (x:=13) h26867
  have h26873 : b 14 ≤ 13 := R.lipHiForward (x:=13) h26869
  have h26875 : 4 ≤ b 15 := R.lipLoForward (x:=14) h26871
  have h26877 : b 15 ≤ 14 := R.lipHiForward (x:=14) h26873
  have h26879 : b 16 ≤ 15 := R.lipHiForward (x:=15) h26877
  have h26883 : b 16 ≤ 4 := a3 (b 16) h26879 h26054 h26055 h25891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h26886 : b 17 ≤ 5 := R.lipHiForward (x:=16) h26883
  have h26890 : b 18 ≤ 6 := R.lipHiForward (x:=17) h26886
  have h26893 : b 19 ≤ 7 := R.lipHiForward (x:=18) h26890
  have h27013 : b 15 ≤ 5 := R.lipHiBack (x:=15) h26883
  have h27022 : b 15 ≤ 4 := a5 (b 15) h27013 h26053
  have h27025 : b 15 = 4 := le_antisymm h27022 h26875
  have h27026 : C 15 ≤ 28 := R.capHi (x:=15) (v:=4) h27025 h26661 h77
  have h27027 : 42 ≤ C 19 := R.capLoRight (x:=15) (v:=4) h27025 h3091 h26661
  have h27030 : b 19 ≠ 1 := R.capNe (x:=19) (v:=1) h73 h81 h27027
  have h27031 : b 19 ≠ 2 := R.capNe (x:=19) (v:=2) h69 h85 h27027
  have h27032 : b 19 ≠ 3 := R.capNe (x:=19) (v:=3) h3587 h89 h27027
  have h27033 : b 19 ≠ 4 := R.capNe (x:=19) (v:=4) h27026 h93 h27027
  have h27034 : b 19 ≠ 5 := R.capNe (x:=19) (v:=5) h57 h97 h27027
  have h27035 : b 19 ≠ 6 := R.capNe (x:=19) (v:=6) h53 h101 h27027
  have h27036 : b 19 ≠ 7 := R.capNe (x:=19) (v:=7) h49 h105 h27027
  have h27037 : False := a49 (b 19) h78 h26893 h27030 h27031 h27032 h27033 h27034 h27035 h27036
  exact h27037

theorem N231 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h129 : C 32 ≤ 82) (h159 : b 39 ≤ 6) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15)
    (h3614 : 6 ≤ b 39) (h21201 : 107 ≤ C 39) (h21301 : C 33 ≤ 85) (h21319 : C 40 ≤ 110) (h25891 : b 16 ≠ 7) (h25935 : 37 ≤ C 18)
    (h25942 : b 18 ≠ 14) (h25943 : b 18 ≠ 15) (h25970 : b 17 ≤ 16) (h25979 : b 18 ≤ 17) (h26053 : b 15 ≠ 5) (h26054 : b 16 ≠ 5)
    (h26055 : b 16 ≠ 6) (branchEq : b 10 = 10) : False := by
  have h26679 : 10 ≤ b 10 := branchEq.ge
  have h26681 : 9 ≤ b 11 := R.lipLoForward (x:=10) h26679
  have h26684 : 8 ≤ b 12 := R.lipLoForward (x:=11) h26681
  have h26687 : 7 ≤ b 13 := R.lipLoForward (x:=12) h26684
  have h26690 : 6 ≤ b 14 := R.lipLoForward (x:=13) h26687
  have h26693 : 5 ≤ b 15 := R.lipLoForward (x:=14) h26690
  have h26696 : 6 ≤ b 15 := a0 (b 15) h26693 h26053
  have h26697 : 5 ≤ b 16 := R.lipLoForward (x:=15) h26696
  have h26701 : 16 ≤ b 16 := a1 (b 16) h26697 h26054 h26055 h25891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h26702 : 15 ≤ b 17 := R.lipLoForward (x:=16) h26701
  have h26709 : 14 ≤ b 18 := R.lipLoForward (x:=17) h26702
  have h26716 : 16 ≤ b 18 := a53 (b 18) h26709 h25942 h25943
  have h26838 : 35 ≤ C 17 := R.winLoPrev (x:=18) (y:=39) h26716 h25979 h3614 h159 h21319 h21201 h25935
  have h26854 : b 17 ≠ 16 := R.capNe (x:=17) (v:=16) h5 h21301 h26838
  have h26855 : b 17 ≠ 15 := R.capNe (x:=17) (v:=15) h9 h129 h26838
  have h26856 : False := a116 (b 17) h26702 h25970 h26855 h26854
  exact h26856

theorem N230 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h17 : C 4 ≤ 4) (h43 : b 10 ≤ 10) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25)
    (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42)
    (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h129 : C 32 ≤ 82) (h159 : b 39 ≤ 6) (h3004 : C 5 ≤ 5) (h3013 : b 16 ≠ 8)
    (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14)
    (h3020 : b 16 ≠ 15) (h3091 : 28 ≤ C 15) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3614 : 6 ≤ b 39)
    (h21201 : 107 ≤ C 39) (h21301 : C 33 ≤ 85) (h21319 : C 40 ≤ 110) (h25891 : b 16 ≠ 7) (h25914 : 8 ≤ b 10) (h25916 : 7 ≤ b 11)
    (h25935 : 37 ≤ C 18) (h25942 : b 18 ≠ 14) (h25943 : b 18 ≠ 15) (h25970 : b 17 ≤ 16) (h25979 : b 18 ≤ 17) (h26053 : b 15 ≠ 5)
    (h26054 : b 16 ≠ 5) (h26055 : b 16 ≠ 6) (branchEq : C 11 = 18) : False := by
  have h26660 : 18 ≤ C 11 := branchEq.ge
  have h26661 : C 11 ≤ 18 := branchEq.le
  rcases a18 (b 10) h25914 h43 with hcase | hcase | hcase
  · exact N231 (R:=R) h5 h9 h129 h159 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3614 h21201 h21301 h21319 h25891 h25935 h25942 h25943 h25970 h25979 h26053 h26054 h26055 hcase
  · exact N232 (R:=R) h49 h53 h57 h69 h73 h77 h78 h81 h85 h89 h93 h97 h101 h105 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3091 h3587 h25891 h26053 h26054 h26055 h26661 hcase
  · exact N233 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3004 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3560 h3586 h3587 h25891 h25916 h26053 h26054 h26055 h26660 hcase

theorem N229 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h17 : C 4 ≤ 4) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45)
    (h129 : C 32 ≤ 82) (h159 : b 39 ≤ 6) (h3004 : C 5 ≤ 5) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3546 : C 6 ≤ 7)
    (h3614 : 6 ≤ b 39) (h21201 : 107 ≤ C 39) (h21301 : C 33 ≤ 85) (h21319 : C 40 ≤ 110) (h25891 : b 16 ≠ 7) (h25918 : 6 ≤ b 12)
    (h25935 : 37 ≤ C 18) (h25942 : b 18 ≠ 14) (h25943 : b 18 ≠ 15) (h25970 : b 17 ≤ 16) (h25979 : b 18 ≤ 17) (h26054 : b 16 ≠ 5)
    (h26055 : b 16 ≠ 6) (branchEq : C 12 = 21) : False := by
  have h26487 : 21 ≤ C 12 := branchEq.ge
  have h26498 : b 12 ≠ 6 := R.capNe (x:=12) (v:=6) h3546 h73 h26487
  have h26499 : b 12 ≠ 7 := R.capNe (x:=12) (v:=7) h3004 h77 h26487
  have h26500 : b 12 ≠ 8 := R.capNe (x:=12) (v:=8) h17 h81 h26487
  have h26501 : 9 ≤ b 12 := a58 (b 12) h25918 h26498 h26499 h26500
  have h26512 : 8 ≤ b 13 := R.lipLoForward (x:=12) h26501
  have h26516 : 7 ≤ b 14 := R.lipLoForward (x:=13) h26512
  have h26520 : 6 ≤ b 15 := R.lipLoForward (x:=14) h26516
  have h26522 : 5 ≤ b 16 := R.lipLoForward (x:=15) h26520
  have h26525 : 16 ≤ b 16 := a1 (b 16) h26522 h26054 h26055 h25891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h26526 : 15 ≤ b 17 := R.lipLoForward (x:=16) h26525
  have h26532 : 14 ≤ b 18 := R.lipLoForward (x:=17) h26526
  have h26538 : 16 ≤ b 18 := a53 (b 18) h26532 h25942 h25943
  have h26641 : 35 ≤ C 17 := R.winLoPrev (x:=18) (y:=39) h26538 h25979 h3614 h159 h21319 h21201 h25935
  have h26657 : b 17 ≠ 16 := R.capNe (x:=17) (v:=16) h5 h21301 h26641
  have h26658 : b 17 ≠ 15 := R.capNe (x:=17) (v:=15) h9 h129 h26641
  have h26659 : False := a116 (b 17) h26526 h25970 h26658 h26657
  exact h26659

theorem N228 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3091 : 28 ≤ C 15)
    (h3587 : C 16 ≤ 32) (h25891 : b 16 ≠ 7) (h25924 : 3 ≤ b 15) (h26054 : b 16 ≠ 5) (h26055 : b 16 ≠ 6) (h26078 : b 15 ≠ 4)
    (h26079 : b 16 ≠ 4) (h26091 : C 12 ≤ 20) (branchEq : b 10 = 8) : False := by
  have h26313 : b 10 ≤ 8 := branchEq.le
  have h26314 : b 11 ≤ 9 := R.lipHiForward (x:=10) h26313
  have h26317 : b 12 ≤ 10 := R.lipHiForward (x:=11) h26314
  have h26320 : b 13 ≤ 11 := R.lipHiForward (x:=12) h26317
  have h26323 : b 14 ≤ 12 := R.lipHiForward (x:=13) h26320
  have h26326 : b 15 ≤ 13 := R.lipHiForward (x:=14) h26323
  have h26329 : b 16 ≤ 14 := R.lipHiForward (x:=15) h26326
  have h26331 : b 16 ≤ 3 := a57 (b 16) h26329 h26079 h26054 h26055 h25891 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h26332 : b 17 ≤ 4 := R.lipHiForward (x:=16) h26331
  have h26336 : b 18 ≤ 5 := R.lipHiForward (x:=17) h26332
  have h26468 : b 15 ≤ 4 := R.lipHiBack (x:=15) h26331
  have h26476 : b 15 ≤ 3 := a10 (b 15) h26468 h26078
  have h26477 : b 15 = 3 := le_antisymm h26476 h25924
  have h26478 : C 15 ≤ 28 := R.capHi (x:=15) (v:=3) h26477 h26091 h73
  have h26479 : 39 ≤ C 18 := R.capLoRight (x:=15) (v:=3) h26477 h3091 h26091
  have h26481 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h26479
  have h26482 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h26479
  have h26483 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h26478 h85 h26479
  have h26484 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h26479
  have h26485 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h26479
  have h26486 : False := a43 (b 18) h74 h26336 h26481 h26482 h26483 h26484 h26485
  exact h26486

theorem N227 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13)
    (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h25891 : b 16 ≠ 7) (h26053 : b 15 ≠ 5) (h26054 : b 16 ≠ 5) (h26055 : b 16 ≠ 6)
    (h26078 : b 15 ≠ 4) (branchEq : b 10 = 9) : False := by
  have h26283 : 9 ≤ b 10 := branchEq.ge
  have h26284 : b 10 ≤ 9 := branchEq.le
  have h26285 : 8 ≤ b 11 := R.lipLoForward (x:=10) h26283
  have h26287 : b 11 ≤ 10 := R.lipHiForward (x:=10) h26284
  have h26289 : 7 ≤ b 12 := R.lipLoForward (x:=11) h26285
  have h26291 : b 12 ≤ 11 := R.lipHiForward (x:=11) h26287
  have h26293 : 6 ≤ b 13 := R.lipLoForward (x:=12) h26289
  have h26295 : b 13 ≤ 12 := R.lipHiForward (x:=12) h26291
  have h26297 : 5 ≤ b 14 := R.lipLoForward (x:=13) h26293
  have h26299 : b 14 ≤ 13 := R.lipHiForward (x:=13) h26295
  have h26301 : 4 ≤ b 15 := R.lipLoForward (x:=14) h26297
  have h26303 : b 15 ≤ 14 := R.lipHiForward (x:=14) h26299
  have h26305 : 6 ≤ b 15 := a55 (b 15) h26301 h26078 h26053
  have h26306 : b 16 ≤ 15 := R.lipHiForward (x:=15) h26303
  have h26308 : 5 ≤ b 16 := R.lipLoForward (x:=15) h26305
  have h26311 : False := a56 (b 16) h26308 h26306 h26054 h26055 h25891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  exact h26311

theorem N226 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h129 : C 32 ≤ 82) (h159 : b 39 ≤ 6) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15)
    (h3614 : 6 ≤ b 39) (h21201 : 107 ≤ C 39) (h21301 : C 33 ≤ 85) (h21319 : C 40 ≤ 110) (h25891 : b 16 ≠ 7) (h25935 : 37 ≤ C 18)
    (h25942 : b 18 ≠ 14) (h25943 : b 18 ≠ 15) (h25970 : b 17 ≤ 16) (h25979 : b 18 ≤ 17) (h26053 : b 15 ≠ 5) (h26054 : b 16 ≠ 5)
    (h26055 : b 16 ≠ 6) (branchEq : b 10 = 10) : False := by
  have h26109 : 10 ≤ b 10 := branchEq.ge
  have h26111 : 9 ≤ b 11 := R.lipLoForward (x:=10) h26109
  have h26114 : 8 ≤ b 12 := R.lipLoForward (x:=11) h26111
  have h26117 : 7 ≤ b 13 := R.lipLoForward (x:=12) h26114
  have h26120 : 6 ≤ b 14 := R.lipLoForward (x:=13) h26117
  have h26123 : 5 ≤ b 15 := R.lipLoForward (x:=14) h26120
  have h26125 : 6 ≤ b 15 := a0 (b 15) h26123 h26053
  have h26126 : 5 ≤ b 16 := R.lipLoForward (x:=15) h26125
  have h26129 : 16 ≤ b 16 := a1 (b 16) h26126 h26054 h26055 h25891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h26130 : 15 ≤ b 17 := R.lipLoForward (x:=16) h26129
  have h26136 : 14 ≤ b 18 := R.lipLoForward (x:=17) h26130
  have h26142 : 16 ≤ b 18 := a53 (b 18) h26136 h25942 h25943
  have h26264 : 35 ≤ C 17 := R.winLoPrev (x:=18) (y:=39) h26142 h25979 h3614 h159 h21319 h21201 h25935
  have h26280 : b 17 ≠ 16 := R.capNe (x:=17) (v:=16) h5 h21301 h26264
  have h26281 : b 17 ≠ 15 := R.capNe (x:=17) (v:=15) h9 h129 h26264
  have h26282 : False := a116 (b 17) h26130 h25970 h26281 h26280
  exact h26282

theorem N225 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h43 : b 10 ≤ 10) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h129 : C 32 ≤ 82) (h159 : b 39 ≤ 6) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3091 : 28 ≤ C 15)
    (h3587 : C 16 ≤ 32) (h3614 : 6 ≤ b 39) (h21201 : 107 ≤ C 39) (h21301 : C 33 ≤ 85) (h21319 : C 40 ≤ 110) (h25891 : b 16 ≠ 7)
    (h25914 : 8 ≤ b 10) (h25924 : 3 ≤ b 15) (h25935 : 37 ≤ C 18) (h25942 : b 18 ≠ 14) (h25943 : b 18 ≠ 15) (h25970 : b 17 ≤ 16)
    (h25979 : b 18 ≤ 17) (h26053 : b 15 ≠ 5) (h26054 : b 16 ≠ 5) (h26055 : b 16 ≠ 6) (h26078 : b 15 ≠ 4) (h26079 : b 16 ≠ 4)
    (branchEq : C 12 = 20) : False := by
  have h26091 : C 12 ≤ 20 := branchEq.le
  rcases a18 (b 10) h25914 h43 with hcase | hcase | hcase
  · exact N226 (R:=R) h5 h9 h129 h159 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3614 h21201 h21301 h21319 h25891 h25935 h25942 h25943 h25970 h25979 h26053 h26054 h26055 hcase
  · exact N227 (R:=R) h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h25891 h26053 h26054 h26055 h26078 hcase
  · exact N228 (R:=R) h53 h57 h69 h73 h74 h77 h81 h85 h89 h93 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3091 h3587 h25891 h25924 h26054 h26055 h26078 h26079 h26091 hcase

theorem N224 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h17 : C 4 ≤ 4) (h43 : b 10 ≤ 10) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h129 : C 32 ≤ 82) (h159 : b 39 ≤ 6) (h3004 : C 5 ≤ 5) (h3013 : b 16 ≠ 8)
    (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14)
    (h3020 : b 16 ≠ 15) (h3091 : 28 ≤ C 15) (h3111 : 20 ≤ C 12) (h3546 : C 6 ≤ 7) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32)
    (h3614 : 6 ≤ b 39) (h21201 : 107 ≤ C 39) (h21301 : C 33 ≤ 85) (h21319 : C 40 ≤ 110) (h25891 : b 16 ≠ 7) (h25914 : 8 ≤ b 10)
    (h25918 : 6 ≤ b 12) (h25924 : 3 ≤ b 15) (h25935 : 37 ≤ C 18) (h25942 : b 18 ≠ 14) (h25943 : b 18 ≠ 15) (h25970 : b 17 ≤ 16)
    (h25979 : b 18 ≤ 17) (h26041 : 15 ≤ C 10) (h26053 : b 15 ≠ 5) (h26054 : b 16 ≠ 5) (h26055 : b 16 ≠ 6) (branchEq : C 11 = 17) : False := by
  have h26067 : C 11 ≤ 17 := branchEq.le
  have h26068 : C 12 ≤ 21 := R.curvHiRight (x:=11) h26067 h26041
  have h26078 : b 15 ≠ 4 := R.capNe (x:=15) (v:=4) h26067 h77 h3091
  have h26079 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h26068 h81 h3586
  rcases a29 (C 12) h3111 h26068 with hcase | hcase
  · exact N225 (R:=R) h5 h9 h43 h53 h57 h69 h73 h74 h77 h81 h85 h89 h93 h129 h159 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3091 h3587 h3614 h21201 h21301 h21319 h25891 h25914 h25924 h25935 h25942 h25943 h25970 h25979 h26053 h26054 h26055 h26078 h26079 hcase
  · exact N229 (R:=R) h5 h9 h17 h73 h77 h81 h129 h159 h3004 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3546 h3614 h21201 h21301 h21319 h25891 h25918 h25935 h25942 h25943 h25970 h25979 h26054 h26055 hcase

theorem N223 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h17 : C 4 ≤ 4) (h43 : b 10 ≤ 10) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25)
    (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42)
    (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h129 : C 32 ≤ 82) (h159 : b 39 ≤ 6) (h3004 : C 5 ≤ 5) (h3013 : b 16 ≠ 8)
    (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14)
    (h3020 : b 16 ≠ 15) (h3091 : 28 ≤ C 15) (h3111 : 20 ≤ C 12) (h3132 : 17 ≤ C 11) (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3614 : 6 ≤ b 39) (h21201 : 107 ≤ C 39) (h21301 : C 33 ≤ 85) (h21319 : C 40 ≤ 110)
    (h25879 : 14 ≤ C 9) (h25891 : b 16 ≠ 7) (h25914 : 8 ≤ b 10) (h25916 : 7 ≤ b 11) (h25918 : 6 ≤ b 12) (h25924 : 3 ≤ b 15)
    (h25935 : 37 ≤ C 18) (h25942 : b 18 ≠ 14) (h25943 : b 18 ≠ 15) (h25970 : b 17 ≤ 16) (h25979 : b 18 ≤ 17) (branchEq : C 10 = 15) : False := by
  have h26041 : 15 ≤ C 10 := branchEq.ge
  have h26042 : C 10 ≤ 15 := branchEq.le
  have h26043 : C 11 ≤ 18 := R.curvHiRight (x:=10) h26042 h25879
  have h26053 : b 15 ≠ 5 := R.capNe (x:=15) (v:=5) h26042 h81 h3091
  have h26054 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h26043 h85 h3586
  have h26055 : b 16 ≠ 6 := R.capNe (x:=16) (v:=6) h26042 h89 h3586
  rcases a15 (C 11) h3132 h26043 with hcase | hcase
  · exact N224 (R:=R) h5 h9 h17 h43 h53 h57 h69 h73 h74 h77 h81 h85 h89 h93 h129 h159 h3004 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3091 h3111 h3546 h3586 h3587 h3614 h21201 h21301 h21319 h25891 h25914 h25918 h25924 h25935 h25942 h25943 h25970 h25979 h26041 h26053 h26054 h26055 hcase
  · exact N230 (R:=R) h5 h9 h17 h43 h49 h53 h57 h61 h69 h73 h74 h77 h78 h81 h85 h89 h93 h97 h101 h105 h129 h159 h3004 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3091 h3560 h3586 h3587 h3614 h21201 h21301 h21319 h25891 h25914 h25916 h25935 h25942 h25943 h25970 h25979 h26053 h26054 h26055 hcase

theorem N222 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h31 : b 7 ≤ 7)
    (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h41 : C 10 ≤ 17) (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21) (h47 : b 11 ≤ 11)
    (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36)
    (h71 : b 17 ≤ 17) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45)
    (h82 : 1 ≤ b 20) (h85 : C 21 ≤ 49) (h86 : 1 ≤ b 21) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h113 : C 28 ≤ 69) (h119 : b 29 ≤ 16)
    (h121 : C 30 ≤ 75) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 82) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92)
    (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99) (h159 : b 39 ≤ 6) (h206 : 12 ≤ C 8) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8)
    (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13)
    (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3051 : 7 ≤ b 7) (h3091 : 28 ≤ C 15) (h3111 : 20 ≤ C 12) (h3131 : 15 ≤ C 10)
    (h3132 : 17 ≤ C 11) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32)
    (h3614 : 6 ≤ b 39) (h3642 : b 29 ≠ 14) (h3674 : b 29 ≠ 8) (h3675 : b 29 ≠ 9) (h3676 : b 29 ≠ 10) (h3677 : b 29 ≠ 11)
    (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13) (h3680 : b 29 ≠ 15) (h3881 : 71 ≤ C 29) (h3882 : C 29 ≤ 71) (h3900 : C 38 ≤ 102)
    (h21201 : 107 ≤ C 39) (h21202 : C 39 ≤ 107) (h21259 : 6 ≤ b 29) (h21266 : 5 ≤ b 28) (h21301 : C 33 ≤ 85) (h21319 : C 40 ≤ 110)
    (h25879 : 14 ≤ C 9) (h25880 : C 9 ≤ 14) (h25891 : b 16 ≠ 7) (branchEq : b 9 = 9) : False := by
  have h25912 : 9 ≤ b 9 := branchEq.ge
  have h25913 : b 9 ≤ 9 := branchEq.le
  have h25914 : 8 ≤ b 10 := R.lipLoForward (x:=9) h25912
  have h25916 : 7 ≤ b 11 := R.lipLoForward (x:=10) h25914
  have h25918 : 6 ≤ b 12 := R.lipLoForward (x:=11) h25916
  have h25920 : 5 ≤ b 13 := R.lipLoForward (x:=12) h25918
  have h25922 : 4 ≤ b 14 := R.lipLoForward (x:=13) h25920
  have h25924 : 3 ≤ b 15 := R.lipLoForward (x:=14) h25922
  have h25934 : b 9 = 9 := le_antisymm h25913 h25912
  have h25935 : 37 ≤ C 18 := R.capLoRight (x:=9) (v:=9) h25934 h25879 h1
  have h25936 : b 18 ≠ 8 := R.capNe (x:=18) (v:=8) h41 h105 h25935
  have h25942 : b 18 ≠ 14 := R.capNe (x:=18) (v:=14) h17 h129 h25935
  have h25943 : b 18 ≠ 15 := R.capNe (x:=18) (v:=15) h13 h21301 h25935
  have h25953 : 34 ≤ C 17 := R.curvLo (x:=17) h3586 h25935
  have h25969 : b 17 ≠ 17 := R.winNeX (x:=17) (y:=39) (v:=17) h3614 h159 h21319 h21201 h25953 h3587
  have h25970 : b 17 ≤ 16 := a83 (b 17) h71 h25969
  have h25979 : b 18 ≤ 17 := R.lipHiForward (x:=17) h25970
  have h25981 : b 19 ≤ 18 := R.lipHiForward (x:=18) h25979
  have h25983 : b 20 ≤ 19 := R.lipHiForward (x:=19) h25981
  rcases a77 (C 10) h3131 h41 with hcase | hcase | hcase
  · exact N223 (R:=R) h5 h9 h17 h43 h49 h53 h57 h61 h69 h73 h74 h77 h78 h81 h85 h89 h93 h97 h101 h105 h129 h159 h3004 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3091 h3111 h3132 h3546 h3560 h3586 h3587 h3614 h21201 h21301 h21319 h25879 h25891 h25914 h25916 h25918 h25924 h25935 h25942 h25943 h25970 h25979 hcase
  · exact N236 (R:=R) h5 h9 h35 h43 h47 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h101 h105 h109 h129 h141 h145 h159 h206 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3560 h3586 h3587 h3614 h3674 h3675 h3676 h3677 h3678 h3679 h3881 h21201 h21259 h21266 h21301 h21319 h25879 h25891 h25914 h25935 h25942 h25943 h25970 h25979 hcase
  · exact N243 (R:=R) h1 h5 h9 h13 h17 h31 h33 h35 h43 h45 h47 h49 h53 h57 h61 h67 h69 h73 h77 h81 h82 h85 h86 h89 h90 h93 h97 h101 h105 h109 h113 h119 h121 h123 h125 h129 h137 h141 h145 h149 h206 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3051 h3546 h3559 h3560 h3586 h3587 h3642 h3676 h3677 h3678 h3679 h3680 h3881 h3882 h3900 h21202 h21301 h25880 h25891 h25914 h25935 h25936 h25942 h25943 h25983 hcase

theorem N221 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h31 : b 7 ≤ 7)
    (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h39 : b 9 ≤ 9) (h41 : C 10 ≤ 17) (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21)
    (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h67 : b 16 ≤ 16)
    (h69 : C 17 ≤ 36) (h70 : 1 ≤ b 17) (h71 : b 17 ≤ 17) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42)
    (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h85 : C 21 ≤ 49) (h86 : 1 ≤ b 21) (h89 : C 22 ≤ 53)
    (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66)
    (h113 : C 28 ≤ 69) (h119 : b 29 ≤ 16) (h121 : C 30 ≤ 75) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 82)
    (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99) (h159 : b 39 ≤ 6) (h206 : 12 ≤ C 8)
    (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3051 : 7 ≤ b 7) (h3057 : 7 ≤ b 9)
    (h3091 : 28 ≤ C 15) (h3111 : 20 ≤ C 12) (h3131 : 15 ≤ C 10) (h3132 : 17 ≤ C 11) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7)
    (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3614 : 6 ≤ b 39) (h3642 : b 29 ≠ 14) (h3674 : b 29 ≠ 8)
    (h3675 : b 29 ≠ 9) (h3676 : b 29 ≠ 10) (h3677 : b 29 ≠ 11) (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13) (h3680 : b 29 ≠ 15)
    (h3881 : 71 ≤ C 29) (h3882 : C 29 ≤ 71) (h3900 : C 38 ≤ 102) (h21201 : 107 ≤ C 39) (h21202 : C 39 ≤ 107) (h21259 : 6 ≤ b 29)
    (h21266 : 5 ≤ b 28) (h21301 : C 33 ≤ 85) (h21319 : C 40 ≤ 110) (branchEq : C 9 = 14) : False := by
  have h25879 : 14 ≤ C 9 := branchEq.ge
  have h25880 : C 9 ≤ 14 := branchEq.le
  have h25889 : b 9 ≠ 7 := R.capNe (x:=9) (v:=7) h9 h3587 h25879
  have h25890 : 8 ≤ b 9 := a78 (b 9) h3057 h25889
  have h25891 : b 16 ≠ 7 := R.capNe (x:=16) (v:=7) h25880 h93 h3586
  rcases a50 (b 9) h25890 h39 with hcase | hcase
  · exact N222 (R:=R) h1 h5 h9 h13 h17 h31 h33 h35 h41 h43 h45 h47 h49 h53 h57 h61 h67 h69 h71 h73 h74 h77 h78 h81 h82 h85 h86 h89 h90 h93 h97 h101 h105 h109 h113 h119 h121 h123 h125 h129 h137 h141 h145 h149 h159 h206 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3051 h3091 h3111 h3131 h3132 h3546 h3559 h3560 h3586 h3587 h3614 h3642 h3674 h3675 h3676 h3677 h3678 h3679 h3680 h3881 h3882 h3900 h21201 h21202 h21259 h21266 h21301 h21319 h25879 h25880 h25891 hcase
  · exact N251 (R:=R) h5 h41 h45 h49 h53 h57 h61 h70 h73 h77 h81 h85 h89 h93 h97 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3587 h25879 h25891 hcase

theorem N220 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30)
    (h69 : C 17 ≤ 36) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3587 : C 16 ≤ 32) (h21358 : b 16 ≠ 6)
    (h21359 : b 16 ≠ 7) (h23989 : 16 ≤ C 10) (h24001 : 8 ≤ b 10) (branchEq : b 9 = 7) : False := by
  have h25731 : b 9 ≤ 7 := branchEq.le
  have h25732 : b 10 ≤ 8 := R.lipHiForward (x:=9) h25731
  have h25735 : b 11 ≤ 9 := R.lipHiForward (x:=10) h25732
  have h25738 : b 12 ≤ 10 := R.lipHiForward (x:=11) h25735
  have h25741 : b 13 ≤ 11 := R.lipHiForward (x:=12) h25738
  have h25744 : b 14 ≤ 12 := R.lipHiForward (x:=13) h25741
  have h25747 : b 15 ≤ 13 := R.lipHiForward (x:=14) h25744
  have h25750 : b 16 ≤ 14 := R.lipHiForward (x:=15) h25747
  have h25752 : b 16 ≤ 5 := a39 (b 16) h25750 h21358 h21359 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h25753 : b 17 ≤ 6 := R.lipHiForward (x:=16) h25752
  have h25765 : b 18 ≤ 7 := R.lipHiForward (x:=17) h25753
  have h25869 : b 10 = 8 := le_antisymm h25732 h24001
  have h25870 : 39 ≤ C 18 := R.capLoRight (x:=10) (v:=8) h25869 h23989 h9
  have h25871 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h25870
  have h25872 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h25870
  have h25873 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h25870
  have h25874 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h25870
  have h25875 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h25870
  have h25876 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h25870
  have h25877 : b 18 ≠ 7 := R.capNe (x:=18) (v:=7) h45 h101 h25870
  have h25878 : False := a49 (b 18) h74 h25765 h25871 h25872 h25873 h25874 h25875 h25876 h25877
  exact h25878

theorem N219 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30)
    (h69 : C 17 ≤ 36) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h3587 : C 16 ≤ 32) (h23989 : 16 ≤ C 10) (h25279 : b 18 ≤ 7)
    (branchEq : b 10 = 8) : False := by
  have h25707 : 8 ≤ b 10 := branchEq.ge
  have h25708 : b 10 ≤ 8 := branchEq.le
  have h25720 : b 10 = 8 := le_antisymm h25708 h25707
  have h25721 : 39 ≤ C 18 := R.capLoRight (x:=10) (v:=8) h25720 h23989 h9
  have h25722 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h25721
  have h25723 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h25721
  have h25724 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h25721
  have h25725 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h25721
  have h25726 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h25721
  have h25727 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h25721
  have h25728 : b 18 ≠ 7 := R.capNe (x:=18) (v:=7) h45 h101 h25721
  have h25729 : False := a49 (b 18) h74 h25279 h25722 h25723 h25724 h25725 h25726 h25727 h25728
  exact h25729

theorem N218 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h35 : b 8 ≤ 8) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63)
    (h109 : C 27 ≤ 66) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h159 : b 39 ≤ 6) (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8)
    (h3560 : C 7 ≤ 9) (h3614 : 6 ≤ b 39) (h3674 : b 29 ≠ 8) (h3675 : b 29 ≠ 9) (h3676 : b 29 ≠ 10) (h3677 : b 29 ≠ 11)
    (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13) (h3881 : 71 ≤ C 29) (h21201 : 107 ≤ C 39) (h21259 : 6 ≤ b 29) (h21266 : 5 ≤ b 28)
    (h21301 : C 33 ≤ 85) (h21319 : C 40 ≤ 110) (h23989 : 16 ≤ C 10) (h25291 : b 19 ≤ 8) (branchEq : b 10 = 9) : False := by
  have h25472 : 9 ≤ b 10 := branchEq.ge
  have h25473 : b 10 ≤ 9 := branchEq.le
  have h25497 : b 10 = 9 := le_antisymm h25473 h25472
  have h25498 : 41 ≤ C 19 := R.capLoRight (x:=10) (v:=9) h25497 h23989 h5
  have h25499 : b 19 ≠ 5 := R.capNe (x:=19) (v:=5) h57 h97 h25498
  have h25500 : b 19 ≠ 6 := R.capNe (x:=19) (v:=6) h53 h101 h25498
  have h25501 : b 19 ≠ 7 := R.capNe (x:=19) (v:=7) h49 h105 h25498
  have h25502 : b 19 ≠ 8 := R.capNe (x:=19) (v:=8) h45 h109 h25498
  have h25503 : b 19 ≤ 4 := a47 (b 19) h25291 h25499 h25500 h25501 h25502
  have h25514 : b 19 ≠ 4 := R.winNeY (x:=8) (y:=19) (v:=4) h3010 h35 h81 h25498 h206 h3560
  have h25515 : b 19 ≤ 3 := a10 (b 19) h25503 h25514
  have h25531 : b 20 ≤ 4 := R.lipHiForward (x:=19) h25515
  have h25537 : b 21 ≤ 5 := R.lipHiForward (x:=20) h25531
  have h25543 : b 22 ≤ 6 := R.lipHiForward (x:=21) h25537
  have h25549 : b 23 ≤ 7 := R.lipHiForward (x:=22) h25543
  have h25555 : b 24 ≤ 8 := R.lipHiForward (x:=23) h25549
  have h25561 : b 25 ≤ 9 := R.lipHiForward (x:=24) h25555
  have h25567 : b 26 ≤ 10 := R.lipHiForward (x:=25) h25561
  have h25573 : b 27 ≤ 11 := R.lipHiForward (x:=26) h25567
  have h25579 : b 28 ≤ 12 := R.lipHiForward (x:=27) h25573
  have h25585 : b 29 ≤ 13 := R.lipHiForward (x:=28) h25579
  have h25587 : b 29 ≤ 7 := a115 (b 29) h25585 h3674 h3675 h3676 h3677 h3678 h3679
  have h25614 : 68 ≤ C 28 := R.winLoPrev (x:=29) (y:=39) h21259 h25587 h3614 h159 h21319 h21201 h3881
  have h25638 : b 28 ≤ 8 := R.lipHiBack (x:=28) h25587
  have h25642 : b 28 ≠ 8 := R.capNe (x:=28) (v:=8) h81 h145 h25614
  have h25643 : b 28 ≠ 7 := R.capNe (x:=28) (v:=7) h85 h141 h25614
  have h25644 : b 28 ≤ 6 := a101 (b 28) h25638 h25643 h25642
  have h25651 : b 28 ≠ 6 := R.winNeX (x:=28) (y:=39) (v:=6) h3614 h159 h21319 h21201 h25614 h109
  have h25652 : b 28 ≤ 5 := a11 (b 28) h25644 h25651
  have h25661 : b 29 ≤ 6 := R.lipHiForward (x:=28) h25652
  have h25671 : b 28 = 5 := le_antisymm h25652 h21266
  have h25672 : C 28 ≤ 68 := R.capHi (x:=28) (v:=5) h25671 h93 h21301
  have h25706 : False := R.winFalse (x:=29) (y:=39) h21259 h25661 h3614 h159 h21319 h21201 h3881 h25672
  exact h25706

theorem N217 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h35 : b 8 ≤ 8) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25)
    (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45)
    (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63)
    (h109 : C 27 ≤ 66) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h159 : b 39 ≤ 6) (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8)
    (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13)
    (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3560 : C 7 ≤ 9) (h3587 : C 16 ≤ 32) (h3614 : 6 ≤ b 39) (h3674 : b 29 ≠ 8)
    (h3675 : b 29 ≠ 9) (h3676 : b 29 ≠ 10) (h3677 : b 29 ≠ 11) (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13) (h3881 : 71 ≤ C 29)
    (h21201 : 107 ≤ C 39) (h21259 : 6 ≤ b 29) (h21266 : 5 ≤ b 28) (h21301 : C 33 ≤ 85) (h21319 : C 40 ≤ 110) (h21358 : b 16 ≠ 6)
    (h21359 : b 16 ≠ 7) (h23989 : 16 ≤ C 10) (h24001 : 8 ≤ b 10) (branchEq : b 9 = 8) : False := by
  have h25251 : b 9 ≤ 8 := branchEq.le
  have h25252 : b 10 ≤ 9 := R.lipHiForward (x:=9) h25251
  have h25254 : b 11 ≤ 10 := R.lipHiForward (x:=10) h25252
  have h25256 : b 12 ≤ 11 := R.lipHiForward (x:=11) h25254
  have h25258 : b 13 ≤ 12 := R.lipHiForward (x:=12) h25256
  have h25260 : b 14 ≤ 13 := R.lipHiForward (x:=13) h25258
  have h25262 : b 15 ≤ 14 := R.lipHiForward (x:=14) h25260
  have h25264 : b 16 ≤ 15 := R.lipHiForward (x:=15) h25262
  have h25266 : b 16 ≤ 5 := a37 (b 16) h25264 h21358 h21359 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h25267 : b 17 ≤ 6 := R.lipHiForward (x:=16) h25266
  have h25279 : b 18 ≤ 7 := R.lipHiForward (x:=17) h25267
  have h25291 : b 19 ≤ 8 := R.lipHiForward (x:=18) h25279
  rcases a50 (b 10) h24001 h25252 with hcase | hcase
  · exact N218 (R:=R) h5 h35 h45 h49 h53 h57 h81 h85 h93 h97 h101 h105 h109 h141 h145 h159 h206 h3010 h3560 h3614 h3674 h3675 h3676 h3677 h3678 h3679 h3881 h21201 h21259 h21266 h21301 h21319 h23989 h25291 hcase
  · exact N219 (R:=R) h9 h45 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h101 h3587 h23989 h25279 hcase

theorem N216 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30)
    (h69 : C 17 ≤ 36) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3587 : C 16 ≤ 32) (h21358 : b 16 ≠ 6)
    (h21359 : b 16 ≠ 7) (h23989 : 16 ≤ C 10) (branchEq : b 10 = 8) : False := by
  have h25109 : 8 ≤ b 10 := branchEq.ge
  have h25110 : b 10 ≤ 8 := branchEq.le
  have h25111 : b 11 ≤ 9 := R.lipHiForward (x:=10) h25110
  have h25114 : b 12 ≤ 10 := R.lipHiForward (x:=11) h25111
  have h25117 : b 13 ≤ 11 := R.lipHiForward (x:=12) h25114
  have h25120 : b 14 ≤ 12 := R.lipHiForward (x:=13) h25117
  have h25123 : b 15 ≤ 13 := R.lipHiForward (x:=14) h25120
  have h25126 : b 16 ≤ 14 := R.lipHiForward (x:=15) h25123
  have h25128 : b 16 ≤ 5 := a39 (b 16) h25126 h21358 h21359 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h25129 : b 17 ≤ 6 := R.lipHiForward (x:=16) h25128
  have h25137 : b 18 ≤ 7 := R.lipHiForward (x:=17) h25129
  have h25240 : b 10 = 8 := le_antisymm h25110 h25109
  have h25241 : 39 ≤ C 18 := R.capLoRight (x:=10) (v:=8) h25240 h23989 h9
  have h25242 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h25241
  have h25243 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h25241
  have h25244 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h25241
  have h25245 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h25241
  have h25246 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h25241
  have h25247 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h25241
  have h25248 : b 18 ≠ 7 := R.capNe (x:=18) (v:=7) h45 h101 h25241
  have h25249 : False := a49 (b 18) h74 h25137 h25242 h25243 h25244 h25245 h25246 h25247 h25248
  exact h25249

end OddIntervalColoring.Replay45H135
