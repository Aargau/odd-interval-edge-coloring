import Dec2026Bounds.OddIntervalColoring.Replay45H135Bounds
import Dec2026Bounds.OddIntervalColoring.Replay45H135Block12


namespace OddIntervalColoring.Replay45H135

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N215 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h35 : b 8 ≤ 8) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63)
    (h109 : C 27 ≤ 66) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h159 : b 39 ≤ 6) (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8)
    (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13)
    (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3560 : C 7 ≤ 9) (h3614 : 6 ≤ b 39) (h3674 : b 29 ≠ 8) (h3675 : b 29 ≠ 9)
    (h3676 : b 29 ≠ 10) (h3677 : b 29 ≠ 11) (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13) (h3881 : 71 ≤ C 29) (h21201 : 107 ≤ C 39)
    (h21259 : 6 ≤ b 29) (h21266 : 5 ≤ b 28) (h21301 : C 33 ≤ 85) (h21319 : C 40 ≤ 110) (h21358 : b 16 ≠ 6) (h21359 : b 16 ≠ 7)
    (h23989 : 16 ≤ C 10) (branchEq : b 10 = 9) : False := by
  have h24738 : 9 ≤ b 10 := branchEq.ge
  have h24739 : b 10 ≤ 9 := branchEq.le
  have h24742 : b 11 ≤ 10 := R.lipHiForward (x:=10) h24739
  have h24746 : b 12 ≤ 11 := R.lipHiForward (x:=11) h24742
  have h24750 : b 13 ≤ 12 := R.lipHiForward (x:=12) h24746
  have h24754 : b 14 ≤ 13 := R.lipHiForward (x:=13) h24750
  have h24758 : b 15 ≤ 14 := R.lipHiForward (x:=14) h24754
  have h24760 : b 16 ≤ 15 := R.lipHiForward (x:=15) h24758
  have h24764 : b 16 ≤ 5 := a37 (b 16) h24760 h21358 h21359 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h24767 : b 17 ≤ 6 := R.lipHiForward (x:=16) h24764
  have h24775 : b 18 ≤ 7 := R.lipHiForward (x:=17) h24767
  have h24786 : b 19 ≤ 8 := R.lipHiForward (x:=18) h24775
  have h24878 : b 10 = 9 := le_antisymm h24739 h24738
  have h24879 : 41 ≤ C 19 := R.capLoRight (x:=10) (v:=9) h24878 h23989 h5
  have h24880 : b 19 ≠ 5 := R.capNe (x:=19) (v:=5) h57 h97 h24879
  have h24881 : b 19 ≠ 6 := R.capNe (x:=19) (v:=6) h53 h101 h24879
  have h24882 : b 19 ≠ 7 := R.capNe (x:=19) (v:=7) h49 h105 h24879
  have h24883 : b 19 ≠ 8 := R.capNe (x:=19) (v:=8) h45 h109 h24879
  have h24884 : b 19 ≤ 4 := a47 (b 19) h24786 h24880 h24881 h24882 h24883
  have h24895 : b 19 ≠ 4 := R.winNeY (x:=8) (y:=19) (v:=4) h3010 h35 h81 h24879 h206 h3560
  have h24896 : b 19 ≤ 3 := a10 (b 19) h24884 h24895
  have h24920 : b 20 ≤ 4 := R.lipHiForward (x:=19) h24896
  have h24926 : b 21 ≤ 5 := R.lipHiForward (x:=20) h24920
  have h24932 : b 22 ≤ 6 := R.lipHiForward (x:=21) h24926
  have h24938 : b 23 ≤ 7 := R.lipHiForward (x:=22) h24932
  have h24944 : b 24 ≤ 8 := R.lipHiForward (x:=23) h24938
  have h24950 : b 25 ≤ 9 := R.lipHiForward (x:=24) h24944
  have h24956 : b 26 ≤ 10 := R.lipHiForward (x:=25) h24950
  have h24962 : b 27 ≤ 11 := R.lipHiForward (x:=26) h24956
  have h24968 : b 28 ≤ 12 := R.lipHiForward (x:=27) h24962
  have h24974 : b 29 ≤ 13 := R.lipHiForward (x:=28) h24968
  have h24976 : b 29 ≤ 7 := a115 (b 29) h24974 h3674 h3675 h3676 h3677 h3678 h3679
  have h25003 : 68 ≤ C 28 := R.winLoPrev (x:=29) (y:=39) h21259 h24976 h3614 h159 h21319 h21201 h3881
  have h25034 : b 28 ≤ 8 := R.lipHiBack (x:=28) h24976
  have h25038 : b 28 ≠ 8 := R.capNe (x:=28) (v:=8) h81 h145 h25003
  have h25039 : b 28 ≠ 7 := R.capNe (x:=28) (v:=7) h85 h141 h25003
  have h25040 : b 28 ≤ 6 := a101 (b 28) h25034 h25039 h25038
  have h25047 : b 28 ≠ 6 := R.winNeX (x:=28) (y:=39) (v:=6) h3614 h159 h21319 h21201 h25003 h109
  have h25048 : b 28 ≤ 5 := a11 (b 28) h25040 h25047
  have h25062 : b 29 ≤ 6 := R.lipHiForward (x:=28) h25048
  have h25072 : b 28 = 5 := le_antisymm h25048 h21266
  have h25073 : C 28 ≤ 68 := R.capHi (x:=28) (v:=5) h25072 h93 h21301
  have h25108 : False := R.winFalse (x:=29) (y:=39) h21259 h25062 h3614 h159 h21319 h21201 h3881 h25073
  exact h25108

theorem N214 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3586 : 32 ≤ C 16) (h21358 : b 16 ≠ 6)
    (h21359 : b 16 ≠ 7) (h23989 : 16 ≤ C 10) (h24136 : 4 ≤ b 16) (branchEq : b 11 = 9) : False := by
  have h24556 : 9 ≤ b 11 := branchEq.ge
  have h24557 : b 11 ≤ 9 := branchEq.le
  have h24558 : b 12 ≤ 10 := R.lipHiForward (x:=11) h24557
  have h24561 : b 13 ≤ 11 := R.lipHiForward (x:=12) h24558
  have h24564 : b 14 ≤ 12 := R.lipHiForward (x:=13) h24561
  have h24567 : b 15 ≤ 13 := R.lipHiForward (x:=14) h24564
  have h24570 : b 16 ≤ 14 := R.lipHiForward (x:=15) h24567
  have h24572 : b 16 ≤ 5 := a39 (b 16) h24570 h21358 h21359 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h24687 : b 11 = 9 := le_antisymm h24557 h24556
  have h24688 : C 11 ≤ 18 := R.capHi (x:=11) (v:=9) h24687 h9 h81
  have h24689 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h24688 h85 h3586
  have h24690 : b 16 ≤ 4 := a5 (b 16) h24572 h24689
  have h24691 : b 16 = 4 := le_antisymm h24690 h24136
  have h24692 : 23 ≤ C 12 := R.capLoLeft (x:=16) (v:=4) h24691 h3586 h81
  have h24734 : 19 ≤ C 11 := R.curvLo (x:=11) h23989 h24692
  have h24737 : False := (by decide : ¬ (19:ℤ) ≤ 18) (le_trans h24734 h24688)
  exact h24737

theorem N213 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h85 : C 21 ≤ 49) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3586 : 32 ≤ C 16) (h21358 : b 16 ≠ 6)
    (h21359 : b 16 ≠ 7) (branchEq : b 11 = 10) : False := by
  have h24408 : 10 ≤ b 11 := branchEq.ge
  have h24409 : b 11 ≤ 10 := branchEq.le
  have h24410 : 9 ≤ b 12 := R.lipLoForward (x:=11) h24408
  have h24412 : b 12 ≤ 11 := R.lipHiForward (x:=11) h24409
  have h24414 : 8 ≤ b 13 := R.lipLoForward (x:=12) h24410
  have h24416 : b 13 ≤ 12 := R.lipHiForward (x:=12) h24412
  have h24418 : 7 ≤ b 14 := R.lipLoForward (x:=13) h24414
  have h24420 : b 14 ≤ 13 := R.lipHiForward (x:=13) h24416
  have h24422 : 6 ≤ b 15 := R.lipLoForward (x:=14) h24418
  have h24424 : b 15 ≤ 14 := R.lipHiForward (x:=14) h24420
  have h24426 : b 16 ≤ 15 := R.lipHiForward (x:=15) h24424
  have h24428 : 5 ≤ b 16 := R.lipLoForward (x:=15) h24422
  have h24430 : b 16 ≤ 5 := a37 (b 16) h24426 h21358 h21359 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h24551 : b 11 = 10 := le_antisymm h24409 h24408
  have h24552 : C 11 ≤ 19 := R.capHi (x:=11) (v:=10) h24551 h5 h85
  have h24554 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h24552 h85 h3586
  have h24555 : False := a38 (b 16) h24428 h24430 h24554
  exact h24555

theorem N212 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h57 : C 14 ≤ 27) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h296 : 99 ≤ C 37) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15)
    (h3586 : 32 ≤ C 16) (h3600 : 8 ≤ b 37) (h3601 : b 37 ≤ 8) (h3900 : C 38 ≤ 102) (h21358 : b 16 ≠ 6) (h21359 : b 16 ≠ 7)
    (branchEq : b 11 = 11) : False := by
  have h24220 : 11 ≤ b 11 := branchEq.ge
  have h24222 : 10 ≤ b 12 := R.lipLoForward (x:=11) h24220
  have h24225 : 9 ≤ b 13 := R.lipLoForward (x:=12) h24222
  have h24228 : 8 ≤ b 14 := R.lipLoForward (x:=13) h24225
  have h24231 : 7 ≤ b 15 := R.lipLoForward (x:=14) h24228
  have h24234 : 6 ≤ b 16 := R.lipLoForward (x:=15) h24231
  have h24237 : 16 ≤ b 16 := a34 (b 16) h24234 h21358 h21359 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h24387 : 29 ≤ C 15 := R.winLoPrev (x:=16) (y:=37) h24237 h67 h3600 h3601 h3900 h296 h3586
  have h24395 : 15 ≤ b 15 := R.lipLoBack (x:=15) h24237
  have h24407 : False := R.winFalse (x:=15) (y:=37) h24395 h63 h3600 h3601 h3900 h296 h24387 h57
  exact h24407

theorem N211 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h47 : b 11 ≤ 11) (h57 : C 14 ≤ 27) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h296 : 99 ≤ C 37) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3586 : 32 ≤ C 16)
    (h3600 : 8 ≤ b 37) (h3601 : b 37 ≤ 8) (h3900 : C 38 ≤ 102) (h21358 : b 16 ≠ 6) (h21359 : b 16 ≠ 7) (h23989 : 16 ≤ C 10)
    (branchEq : b 10 = 10) : False := by
  have h24119 : 10 ≤ b 10 := branchEq.ge
  have h24121 : 9 ≤ b 11 := R.lipLoForward (x:=10) h24119
  have h24124 : 8 ≤ b 12 := R.lipLoForward (x:=11) h24121
  have h24127 : 7 ≤ b 13 := R.lipLoForward (x:=12) h24124
  have h24130 : 6 ≤ b 14 := R.lipLoForward (x:=13) h24127
  have h24133 : 5 ≤ b 15 := R.lipLoForward (x:=14) h24130
  have h24136 : 4 ≤ b 16 := R.lipLoForward (x:=15) h24133
  rcases a40 (b 11) h24121 h47 with hcase | hcase | hcase
  · exact N212 (R:=R) h57 h63 h67 h296 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3586 h3600 h3601 h3900 h21358 h21359 hcase
  · exact N213 (R:=R) h5 h85 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3586 h21358 h21359 hcase
  · exact N214 (R:=R) h9 h81 h85 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3586 h21358 h21359 h23989 h24136 hcase

theorem N210 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h35 : b 8 ≤ 8) (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21) (h47 : b 11 ≤ 11)
    (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16)
    (h69 : C 17 ≤ 36) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h141 : C 35 ≤ 92)
    (h145 : C 36 ≤ 96) (h159 : b 39 ≤ 6) (h206 : 12 ≤ C 8) (h296 : 99 ≤ C 37) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8)
    (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14)
    (h3020 : b 16 ≠ 15) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3600 : 8 ≤ b 37) (h3601 : b 37 ≤ 8)
    (h3614 : 6 ≤ b 39) (h3674 : b 29 ≠ 8) (h3675 : b 29 ≠ 9) (h3676 : b 29 ≠ 10) (h3677 : b 29 ≠ 11) (h3678 : b 29 ≠ 12)
    (h3679 : b 29 ≠ 13) (h3881 : 71 ≤ C 29) (h3900 : C 38 ≤ 102) (h21201 : 107 ≤ C 39) (h21259 : 6 ≤ b 29) (h21266 : 5 ≤ b 28)
    (h21301 : C 33 ≤ 85) (h21319 : C 40 ≤ 110) (h21358 : b 16 ≠ 6) (h21359 : b 16 ≠ 7) (h23989 : 16 ≤ C 10) (h24001 : 8 ≤ b 10) : False := by
  rcases a18 (b 10) h24001 h43 with hcase | hcase | hcase
  · exact N211 (R:=R) h5 h9 h47 h57 h63 h67 h81 h85 h296 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3586 h3600 h3601 h3900 h21358 h21359 h23989 hcase
  · exact N215 (R:=R) h5 h35 h45 h49 h53 h57 h81 h85 h93 h97 h101 h105 h109 h141 h145 h159 h206 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3560 h3614 h3674 h3675 h3676 h3677 h3678 h3679 h3881 h21201 h21259 h21266 h21301 h21319 h21358 h21359 h23989 hcase
  · exact N216 (R:=R) h9 h45 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h101 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3587 h21358 h21359 h23989 hcase

theorem N209 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h35 : b 8 ≤ 8) (h39 : b 9 ≤ 9)
    (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21) (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h61 : C 15 ≤ 30) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60)
    (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h159 : b 39 ≤ 6) (h206 : 12 ≤ C 8)
    (h296 : 99 ≤ C 37) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3057 : 7 ≤ b 9) (h3063 : 6 ≤ b 10)
    (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3600 : 8 ≤ b 37) (h3601 : b 37 ≤ 8) (h3614 : 6 ≤ b 39)
    (h3674 : b 29 ≠ 8) (h3675 : b 29 ≠ 9) (h3676 : b 29 ≠ 10) (h3677 : b 29 ≠ 11) (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13)
    (h3881 : 71 ≤ C 29) (h3900 : C 38 ≤ 102) (h21201 : 107 ≤ C 39) (h21259 : 6 ≤ b 29) (h21266 : 5 ≤ b 28) (h21301 : C 33 ≤ 85)
    (h21319 : C 40 ≤ 110) (h21358 : b 16 ≠ 6) (h21359 : b 16 ≠ 7) (branchEq : C 10 = 16) : False := by
  have h23989 : 16 ≤ C 10 := branchEq.ge
  have h23999 : b 10 ≠ 6 := R.capNe (x:=10) (v:=6) h17 h3587 h23989
  have h24000 : b 10 ≠ 7 := R.capNe (x:=10) (v:=7) h13 h69 h23989
  have h24001 : 8 ≤ b 10 := a51 (b 10) h3063 h23999 h24000
  rcases a22 (b 9) h3057 h39 with hcase | hcase | hcase
  · exact N210 (R:=R) h5 h9 h35 h43 h45 h47 h49 h53 h57 h61 h63 h67 h69 h74 h77 h81 h85 h89 h93 h97 h101 h105 h109 h141 h145 h159 h206 h296 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3560 h3586 h3587 h3600 h3601 h3614 h3674 h3675 h3676 h3677 h3678 h3679 h3881 h3900 h21201 h21259 h21266 h21301 h21319 h21358 h21359 h23989 h24001
  · exact N217 (R:=R) h5 h9 h35 h45 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h101 h105 h109 h141 h145 h159 h206 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3560 h3587 h3614 h3674 h3675 h3676 h3677 h3678 h3679 h3881 h21201 h21259 h21266 h21301 h21319 h21358 h21359 h23989 h24001 hcase
  · exact N220 (R:=R) h9 h45 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h101 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3587 h21358 h21359 h23989 h24001 hcase

theorem N208 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h3004 : C 5 ≤ 5) (h3069 : 5 ≤ b 11) (h3546 : C 6 ≤ 7)
    (h3587 : C 16 ≤ 32) (h23695 : b 11 ≤ 7) (branchEq : C 11 = 19) : False := by
  have h23973 : 19 ≤ C 11 := branchEq.ge
  have h23985 : b 11 ≠ 5 := R.capNe (x:=11) (v:=5) h3546 h3587 h23973
  have h23986 : b 11 ≠ 6 := R.capNe (x:=11) (v:=6) h3004 h69 h23973
  have h23987 : b 11 ≠ 7 := R.capNe (x:=11) (v:=7) h17 h73 h23973
  have h23988 : False := a31 (b 11) h3069 h23695 h23985 h23986 h23987
  exact h23988

theorem N207 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3004 : C 5 ≤ 5) (h3069 : 5 ≤ b 11) (h3546 : C 6 ≤ 7) (h3587 : C 16 ≤ 32) (h23081 : b 18 ≤ 6)
    (h23695 : b 11 ≤ 7) (branchEq : C 11 = 18) : False := by
  have h23949 : 18 ≤ C 11 := branchEq.ge
  have h23961 : b 11 ≠ 5 := R.capNe (x:=11) (v:=5) h3546 h3587 h23949
  have h23962 : b 11 ≠ 6 := R.capNe (x:=11) (v:=6) h3004 h69 h23949
  have h23963 : 7 ≤ b 11 := a30 (b 11) h3069 h23961 h23962
  have h23964 : b 11 = 7 := le_antisymm h23695 h23963
  have h23965 : 39 ≤ C 18 := R.capLoRight (x:=11) (v:=7) h23964 h23949 h17
  have h23966 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h23965
  have h23967 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h23965
  have h23968 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h23965
  have h23969 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h23965
  have h23970 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h23965
  have h23971 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h23965
  have h23972 : False := a14 (b 18) h74 h23081 h23966 h23967 h23968 h23969 h23970 h23971
  exact h23972

theorem N206 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h33 : C 8 ≤ 12) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h3074 : 4 ≤ b 12) (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9)
    (h3587 : C 16 ≤ 32) (h23788 : b 12 ≤ 6) (branchEq : C 12 = 21) : False := by
  have h23933 : 21 ≤ C 12 := branchEq.ge
  have h23945 : b 12 ≠ 4 := R.capNe (x:=12) (v:=4) h33 h3587 h23933
  have h23946 : b 12 ≠ 5 := R.capNe (x:=12) (v:=5) h3560 h69 h23933
  have h23947 : b 12 ≠ 6 := R.capNe (x:=12) (v:=6) h3546 h73 h23933
  have h23948 : False := a28 (b 12) h3074 h23788 h23945 h23946 h23947
  exact h23948

theorem N205 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h57 : C 14 ≤ 27) (h70 : 1 ≤ b 17) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h23741 : b 17 ≠ 2) (h23773 : b 17 ≠ 3) (branchEq : b 16 = 2) : False := by
  have h23844 : 2 ≤ b 16 := branchEq.ge
  have h23845 : b 16 ≤ 2 := branchEq.le
  have h23846 : b 17 ≤ 3 := R.lipHiForward (x:=16) h23845
  have h23848 : b 17 ≤ 1 := a25 (b 17) h23846 h23741 h23773
  have h23849 : b 18 ≤ 2 := R.lipHiForward (x:=17) h23848
  have h23925 : b 16 = 2 := le_antisymm h23845 h23844
  have h23927 : 39 ≤ C 18 := R.capLoRight (x:=16) (v:=2) h23925 h3586 h57
  have h23928 : b 17 = 1 := le_antisymm h23848 h70
  have h23929 : C 17 ≤ 35 := R.capHi (x:=17) (v:=1) h23928 h3587 h73
  have h23930 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h23929 h77 h23927
  have h23931 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h23927
  have h23932 : False := a26 (b 18) h74 h23849 h23930 h23931
  exact h23932

theorem N204 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h23741 : b 17 ≠ 2) (h23749 : b 17 ≤ 4)
    (h23753 : b 19 ≤ 6) (h23773 : b 17 ≠ 3) (branchEq : b 16 = 3) : False := by
  have h23810 : 3 ≤ b 16 := branchEq.ge
  have h23811 : b 16 ≤ 3 := branchEq.le
  have h23814 : 2 ≤ b 17 := R.lipLoForward (x:=16) h23810
  have h23816 : 4 ≤ b 17 := a23 (b 17) h23814 h23741 h23773
  have h23817 : 3 ≤ b 18 := R.lipLoForward (x:=17) h23816
  have h23820 : 2 ≤ b 19 := R.lipLoForward (x:=18) h23817
  have h23832 : b 16 = 3 := le_antisymm h23811 h23810
  have h23834 : 42 ≤ C 19 := R.capLoRight (x:=16) (v:=3) h23832 h3586 h53
  have h23835 : b 17 = 4 := le_antisymm h23749 h23816
  have h23836 : C 17 ≤ 35 := R.capHi (x:=17) (v:=4) h23835 h53 h85
  have h23838 : b 19 ≠ 2 := R.capNe (x:=19) (v:=2) h23836 h85 h23834
  have h23839 : b 19 ≠ 3 := R.capNe (x:=19) (v:=3) h3587 h89 h23834
  have h23840 : b 19 ≠ 4 := R.capNe (x:=19) (v:=4) h61 h93 h23834
  have h23841 : b 19 ≠ 5 := R.capNe (x:=19) (v:=5) h57 h97 h23834
  have h23842 : b 19 ≠ 6 := R.capNe (x:=19) (v:=6) h53 h101 h23834
  have h23843 : False := a24 (b 19) h23820 h23753 h23838 h23839 h23840 h23841 h23842
  exact h23843

theorem N203 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h70 : 1 ≤ b 17) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18)
    (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58)
    (h101 : C 25 ≤ 60) (h3575 : 2 ≤ b 16) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h23731 : b 16 ≤ 3) (h23741 : b 17 ≠ 2)
    (h23749 : b 17 ≤ 4) (h23753 : b 19 ≤ 6) (h23773 : b 17 ≠ 3) : False := by
  rcases a27 (b 16) h3575 h23731 with hcase | hcase
  · exact N204 (R:=R) h53 h57 h61 h85 h89 h93 h97 h101 h3586 h3587 h23741 h23749 h23753 h23773 hcase
  · exact N205 (R:=R) h57 h70 h73 h74 h77 h81 h3586 h3587 h23741 h23773 hcase

theorem N202 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h70 : 1 ≤ b 17) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8)
    (h3074 : 4 ≤ b 12) (h3091 : 28 ≤ C 15) (h3111 : 20 ≤ C 12) (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9) (h3575 : 2 ≤ b 16)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h21368 : 15 ≤ C 10) (h23067 : b 16 ≤ 4) (h23225 : b 15 ≤ 4) (branchEq : C 11 = 17) : False := by
  have h23716 : C 11 ≤ 17 := branchEq.le
  have h23717 : C 12 ≤ 21 := R.curvHiRight (x:=11) h23716 h21368
  have h23728 : b 15 ≠ 4 := R.capNe (x:=15) (v:=4) h23716 h77 h3091
  have h23729 : b 15 ≤ 3 := a10 (b 15) h23225 h23728
  have h23730 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h23717 h81 h3586
  have h23731 : b 16 ≤ 3 := a10 (b 16) h23067 h23730
  have h23740 : 35 ≤ C 17 := R.winLoNext (x:=8) (y:=16) h3010 h35 h3575 h23731 h3586 h206 h3560
  have h23741 : b 17 ≠ 2 := R.winNeY (x:=8) (y:=17) (v:=2) h3010 h35 h73 h23740 h206 h3560
  have h23747 : b 14 ≤ 4 := R.lipHiBack (x:=14) h23729
  have h23749 : b 17 ≤ 4 := R.lipHiForward (x:=16) h23731
  have h23751 : b 18 ≤ 5 := R.lipHiForward (x:=17) h23749
  have h23753 : b 19 ≤ 6 := R.lipHiForward (x:=18) h23751
  have h23773 : b 17 ≠ 3 := R.capNe (x:=17) (v:=3) h57 h81 h23740
  have h23778 : b 13 ≤ 5 := R.lipHiBack (x:=13) h23747
  have h23788 : b 12 ≤ 6 := R.lipHiBack (x:=12) h23778
  rcases a29 (C 12) h3111 h23717 with hcase | hcase
  · exact N203 (R:=R) h53 h57 h61 h70 h73 h74 h77 h81 h85 h89 h93 h97 h101 h3575 h3586 h3587 h23731 h23741 h23749 h23753 h23773
  · exact N206 (R:=R) h33 h69 h73 h3074 h3546 h3560 h3587 h23788 hcase

theorem N201 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h70 : 1 ≤ b 17) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60)
    (h206 : 12 ≤ C 8) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8) (h3069 : 5 ≤ b 11) (h3074 : 4 ≤ b 12) (h3091 : 28 ≤ C 15)
    (h3111 : 20 ≤ C 12) (h3132 : 17 ≤ C 11) (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9) (h3575 : 2 ≤ b 16) (h3586 : 32 ≤ C 16)
    (h3587 : C 16 ≤ 32) (h21368 : 15 ≤ C 10) (h21370 : C 11 ≤ 19) (h23067 : b 16 ≤ 4) (h23081 : b 18 ≤ 6) (h23225 : b 15 ≤ 4)
    (branchEq : b 10 = 6) : False := by
  have h23694 : b 10 ≤ 6 := branchEq.le
  have h23695 : b 11 ≤ 7 := R.lipHiForward (x:=10) h23694
  rcases a32 (C 11) h3132 h21370 with hcase | hcase | hcase
  · exact N202 (R:=R) h33 h35 h53 h57 h61 h69 h70 h73 h74 h77 h81 h85 h89 h93 h97 h101 h206 h3010 h3074 h3091 h3111 h3546 h3560 h3575 h3586 h3587 h21368 h23067 h23225 hcase
  · exact N207 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3004 h3069 h3546 h3587 h23081 h23695 hcase
  · exact N208 (R:=R) h17 h69 h73 h3004 h3069 h3546 h3587 h23695 hcase

theorem N200 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h23269 : b 11 ≤ 8) (h23569 : 7 ≤ b 11)
    (branchEq : C 11 = 19) : False := by
  have h23678 : 19 ≤ C 11 := branchEq.ge
  have h23690 : b 11 ≠ 8 := R.capNe (x:=11) (v:=8) h13 h77 h23678
  have h23691 : b 11 ≠ 7 := R.capNe (x:=11) (v:=7) h17 h73 h23678
  have h23692 : False := a19 (b 11) h23569 h23269 h23691 h23690
  exact h23692

theorem N199 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3587 : C 16 ≤ 32) (h23081 : b 18 ≤ 6) (h23594 : 18 ≤ C 11) (branchEq : b 11 = 7) : False := by
  have h23657 : 7 ≤ b 11 := branchEq.ge
  have h23658 : b 11 ≤ 7 := branchEq.le
  have h23669 : b 11 = 7 := le_antisymm h23658 h23657
  have h23670 : 39 ≤ C 18 := R.capLoRight (x:=11) (v:=7) h23669 h23594 h17
  have h23671 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h23670
  have h23672 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h23670
  have h23673 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h23670
  have h23674 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h23670
  have h23675 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h23670
  have h23676 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h23670
  have h23677 : False := a14 (b 18) h74 h23081 h23671 h23672 h23673 h23674 h23675 h23676
  exact h23677

theorem N198 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h23067 : b 16 ≤ 4)
    (h23247 : b 13 ≤ 6) (h23258 : b 12 ≤ 7) (branchEq : b 11 = 8) : False := by
  have h23614 : 8 ≤ b 11 := branchEq.ge
  have h23616 : 7 ≤ b 12 := R.lipLoForward (x:=11) h23614
  have h23618 : 6 ≤ b 13 := R.lipLoForward (x:=12) h23616
  have h23620 : 5 ≤ b 14 := R.lipLoForward (x:=13) h23618
  have h23622 : 4 ≤ b 15 := R.lipLoForward (x:=14) h23620
  have h23624 : 3 ≤ b 16 := R.lipLoForward (x:=15) h23622
  have h23646 : b 12 = 7 := le_antisymm h23258 h23616
  have h23647 : C 12 ≤ 20 := R.capHi (x:=12) (v:=7) h23646 h3004 h77
  have h23648 : b 13 = 6 := le_antisymm h23247 h23618
  have h23649 : C 13 ≤ 22 := R.capHi (x:=13) (v:=6) h23648 h3560 h77
  have h23654 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h23649 h77 h3586
  have h23655 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h23647 h81 h3586
  have h23656 : False := a9 (b 16) h23624 h23067 h23654 h23655
  exact h23656

end OddIntervalColoring.Replay45H135
