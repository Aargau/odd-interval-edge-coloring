import Dec2026Bounds.OddIntervalColoring.Replay45H135Bounds
import Dec2026Bounds.OddIntervalColoring.Replay45H135Block02


namespace OddIntervalColoring.Replay45H135

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N35 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h3084 : 25 ≤ C 14) (h3091 : 28 ≤ C 15) (h3132 : 17 ≤ C 11) (h3575 : 2 ≤ b 16)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3977 : 15 ≤ C 10) (h3978 : C 10 ≤ 15) (h5758 : b 16 ≤ 4) (h5772 : b 18 ≤ 6)
    (h5917 : b 15 ≤ 4) (h6008 : 4 ≤ b 14) (h6011 : 3 ≤ b 15) (branchEq : b 11 = 7) : False := by
  have h6108 : 7 ≤ b 11 := branchEq.ge
  have h6109 : b 11 ≤ 7 := branchEq.le
  have h6120 : b 11 = 7 := le_antisymm h6109 h6108
  have h6121 : C 11 ≤ 18 := R.capHi (x:=11) (v:=7) h6120 h17 h73
  rcases a15 (C 11) h3132 h6121 with hcase | hcase
  · exact N36 (R:=R) h53 h73 h74 h77 h81 h85 h89 h93 h97 h3084 h3091 h3575 h3586 h3587 h3977 h3978 h5758 h5772 h5917 h6008 h6011 hcase
  · exact N37 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3587 h5772 h6108 h6109 hcase

theorem N34 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h5758 : b 16 ≤ 4)
    (h5941 : b 13 ≤ 6) (h5953 : b 12 ≤ 7) (branchEq : b 11 = 8) : False := by
  have h6068 : 8 ≤ b 11 := branchEq.ge
  have h6070 : 7 ≤ b 12 := R.lipLoForward (x:=11) h6068
  have h6072 : 6 ≤ b 13 := R.lipLoForward (x:=12) h6070
  have h6074 : 5 ≤ b 14 := R.lipLoForward (x:=13) h6072
  have h6076 : 4 ≤ b 15 := R.lipLoForward (x:=14) h6074
  have h6078 : 3 ≤ b 16 := R.lipLoForward (x:=15) h6076
  have h6095 : b 12 = 7 := le_antisymm h5953 h6070
  have h6096 : C 12 ≤ 20 := R.capHi (x:=12) (v:=7) h6095 h3004 h77
  have h6098 : b 13 = 6 := le_antisymm h5941 h6072
  have h6099 : C 13 ≤ 22 := R.capHi (x:=13) (v:=6) h6098 h3560 h77
  have h6105 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h6099 h77 h3586
  have h6106 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h6096 h81 h3586
  have h6107 : False := a9 (b 16) h6078 h5758 h6105 h6106
  exact h6107

theorem N33 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h3004 : C 5 ≤ 5) (h3084 : 25 ≤ C 14) (h3091 : 28 ≤ C 15) (h3132 : 17 ≤ C 11)
    (h3560 : C 7 ≤ 9) (h3575 : 2 ≤ b 16) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3977 : 15 ≤ C 10) (h3978 : C 10 ≤ 15)
    (h5758 : b 16 ≤ 4) (h5772 : b 18 ≤ 6) (h5917 : b 15 ≤ 4) (h5941 : b 13 ≤ 6) (h5953 : b 12 ≤ 7) (h5962 : b 11 ≤ 8)
    (branchEq : b 10 = 8) : False := by
  have h5997 : 8 ≤ b 10 := branchEq.ge
  have h5999 : 7 ≤ b 11 := R.lipLoForward (x:=10) h5997
  have h6002 : 6 ≤ b 12 := R.lipLoForward (x:=11) h5999
  have h6005 : 5 ≤ b 13 := R.lipLoForward (x:=12) h6002
  have h6008 : 4 ≤ b 14 := R.lipLoForward (x:=13) h6005
  have h6011 : 3 ≤ b 15 := R.lipLoForward (x:=14) h6008
  rcases a17 (b 11) h5999 h5962 with hcase | hcase
  · exact N34 (R:=R) h77 h81 h3004 h3560 h3586 h5758 h5941 h5953 hcase
  · exact N35 (R:=R) h17 h49 h53 h57 h61 h69 h73 h74 h77 h81 h85 h89 h93 h97 h3084 h3091 h3132 h3575 h3586 h3587 h3977 h3978 h5758 h5772 h5917 h6008 h6011 hcase

theorem N32 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8)
    (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h70 : 1 ≤ b 17)
    (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h196 : 1 ≤ C 2) (h198 : 2 ≤ b 2) (h206 : 12 ≤ C 8)
    (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3063 : 6 ≤ b 10) (h3069 : 5 ≤ b 11) (h3074 : 4 ≤ b 12)
    (h3084 : 25 ≤ C 14) (h3091 : 28 ≤ C 15) (h3111 : 20 ≤ C 12) (h3132 : 17 ≤ C 11) (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9)
    (h3575 : 2 ≤ b 16) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3967 : b 16 ≠ 6) (h3968 : b 16 ≠ 7) (h3977 : 15 ≤ C 10)
    (h3978 : C 10 ≤ 15) (h3979 : C 11 ≤ 19) (h3988 : b 15 ≠ 5) (h3989 : b 16 ≠ 5) (branchEq : b 9 = 7) : False := by
  have h5737 : b 9 ≤ 7 := branchEq.le
  have h5738 : b 10 ≤ 8 := R.lipHiForward (x:=9) h5737
  have h5741 : b 11 ≤ 9 := R.lipHiForward (x:=10) h5738
  have h5744 : b 12 ≤ 10 := R.lipHiForward (x:=11) h5741
  have h5747 : b 13 ≤ 11 := R.lipHiForward (x:=12) h5744
  have h5750 : b 14 ≤ 12 := R.lipHiForward (x:=13) h5747
  have h5753 : b 15 ≤ 13 := R.lipHiForward (x:=14) h5750
  have h5756 : b 16 ≤ 14 := R.lipHiForward (x:=15) h5753
  have h5758 : b 16 ≤ 4 := a16 (b 16) h5756 h3989 h3967 h3968 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h5759 : b 17 ≤ 5 := R.lipHiForward (x:=16) h5758
  have h5772 : b 18 ≤ 6 := R.lipHiForward (x:=17) h5759
  have h5909 : b 15 ≤ 5 := R.lipHiBack (x:=15) h5758
  have h5917 : b 15 ≤ 4 := a5 (b 15) h5909 h3988
  have h5926 : b 14 ≤ 5 := R.lipHiBack (x:=14) h5917
  have h5941 : b 13 ≤ 6 := R.lipHiBack (x:=13) h5926
  have h5953 : b 12 ≤ 7 := R.lipHiBack (x:=12) h5941
  have h5962 : b 11 ≤ 8 := R.lipHiBack (x:=11) h5953
  rcases a33 (b 10) h3063 h5738 with hcase | hcase | hcase
  · exact N33 (R:=R) h17 h49 h53 h57 h61 h69 h73 h74 h77 h81 h85 h89 h93 h97 h3004 h3084 h3091 h3132 h3560 h3575 h3586 h3587 h3977 h3978 h5758 h5772 h5917 h5941 h5953 h5962 hcase
  · exact N38 (R:=R) h5 h11 h13 h17 h49 h53 h57 h61 h69 h73 h74 h77 h81 h85 h89 h93 h97 h196 h198 h3004 h3560 h3586 h3587 h3977 h3979 h5758 h5772 h5941 h5953 h5962 hcase
  · exact N43 (R:=R) h17 h33 h35 h49 h53 h57 h61 h69 h70 h73 h74 h77 h81 h85 h89 h93 h97 h101 h206 h3004 h3010 h3069 h3074 h3091 h3111 h3132 h3546 h3560 h3575 h3586 h3587 h3977 h3979 h5758 h5772 h5917 hcase

theorem N31 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h5258 : b 11 ≤ 8) (h5612 : 7 ≤ b 11)
    (branchEq : C 11 = 19) : False := by
  have h5721 : 19 ≤ C 11 := branchEq.ge
  have h5733 : b 11 ≠ 8 := R.capNe (x:=11) (v:=8) h13 h77 h5721
  have h5734 : b 11 ≠ 7 := R.capNe (x:=11) (v:=7) h17 h73 h5721
  have h5735 : False := a19 (b 11) h5612 h5258 h5734 h5733
  exact h5735

theorem N30 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3587 : C 16 ≤ 32) (h5062 : b 18 ≤ 6) (h5637 : 18 ≤ C 11) (branchEq : b 11 = 7) : False := by
  have h5700 : 7 ≤ b 11 := branchEq.ge
  have h5701 : b 11 ≤ 7 := branchEq.le
  have h5712 : b 11 = 7 := le_antisymm h5701 h5700
  have h5713 : 39 ≤ C 18 := R.capLoRight (x:=11) (v:=7) h5712 h5637 h17
  have h5714 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h5713
  have h5715 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h5713
  have h5716 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h5713
  have h5717 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h5713
  have h5718 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h5713
  have h5719 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h5713
  have h5720 : False := a14 (b 18) h74 h5062 h5714 h5715 h5716 h5717 h5718 h5719
  exact h5720

theorem N29 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h5048 : b 16 ≤ 4)
    (h5232 : b 13 ≤ 6) (h5245 : b 12 ≤ 7) (branchEq : b 11 = 8) : False := by
  have h5657 : 8 ≤ b 11 := branchEq.ge
  have h5659 : 7 ≤ b 12 := R.lipLoForward (x:=11) h5657
  have h5661 : 6 ≤ b 13 := R.lipLoForward (x:=12) h5659
  have h5663 : 5 ≤ b 14 := R.lipLoForward (x:=13) h5661
  have h5665 : 4 ≤ b 15 := R.lipLoForward (x:=14) h5663
  have h5667 : 3 ≤ b 16 := R.lipLoForward (x:=15) h5665
  have h5689 : b 12 = 7 := le_antisymm h5245 h5659
  have h5690 : C 12 ≤ 20 := R.capHi (x:=12) (v:=7) h5689 h3004 h77
  have h5691 : b 13 = 6 := le_antisymm h5232 h5661
  have h5692 : C 13 ≤ 22 := R.capHi (x:=13) (v:=6) h5691 h3560 h77
  have h5697 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h5692 h77 h3586
  have h5698 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h5690 h81 h3586
  have h5699 : False := a9 (b 16) h5667 h5048 h5697 h5698
  exact h5699

theorem N28 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h5048 : b 16 ≤ 4)
    (h5062 : b 18 ≤ 6) (h5232 : b 13 ≤ 6) (h5245 : b 12 ≤ 7) (h5258 : b 11 ≤ 8) (h5612 : 7 ≤ b 11) (branchEq : C 11 = 18) : False := by
  have h5637 : 18 ≤ C 11 := branchEq.ge
  rcases a17 (b 11) h5612 h5258 with hcase | hcase
  · exact N29 (R:=R) h77 h81 h3004 h3560 h3586 h5048 h5232 h5245 hcase
  · exact N30 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3587 h5062 h5637 hcase

theorem N27 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25)
    (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h196 : 1 ≤ C 2)
    (h198 : 2 ≤ b 2) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3977 : 15 ≤ C 10)
    (h3979 : C 11 ≤ 19) (h5026 : 6 ≤ b 11) (h5048 : b 16 ≤ 4) (h5062 : b 18 ≤ 6) (h5232 : b 13 ≤ 6) (h5245 : b 12 ≤ 7)
    (h5258 : b 11 ≤ 8) (branchEq : b 10 = 7) : False := by
  have h5575 : 7 ≤ b 10 := branchEq.ge
  have h5576 : b 10 ≤ 7 := branchEq.le
  have h5597 : 18 ≤ C 11 := R.winLoNext (x:=2) (y:=10) h198 h11 h5575 h5576 h3977 h196 h5
  have h5611 : b 11 ≠ 6 := R.capNe (x:=11) (v:=6) h3004 h69 h5597
  have h5612 : 7 ≤ b 11 := a20 (b 11) h5026 h5611
  rcases a21 (C 11) h5597 h3979 with hcase | hcase
  · exact N28 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3004 h3560 h3586 h3587 h5048 h5062 h5232 h5245 h5258 h5612 hcase
  · exact N31 (R:=R) h13 h17 h73 h77 h5258 h5612 hcase

theorem N26 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3587 : C 16 ≤ 32) (h5062 : b 18 ≤ 6) (h5441 : 7 ≤ b 11) (h5442 : b 11 ≤ 7) (branchEq : C 11 = 18) : False := by
  have h5554 : 18 ≤ C 11 := branchEq.ge
  have h5566 : b 11 = 7 := le_antisymm h5442 h5441
  have h5567 : 39 ≤ C 18 := R.capLoRight (x:=11) (v:=7) h5566 h5554 h17
  have h5568 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h5567
  have h5569 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h5567
  have h5570 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h5567
  have h5571 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h5567
  have h5572 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h5567
  have h5573 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h5567
  have h5574 : False := a14 (b 18) h74 h5062 h5568 h5569 h5570 h5571 h5572 h5573
  exact h5574

theorem N25 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h53 : C 13 ≤ 25) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h3084 : 25 ≤ C 14) (h3091 : 28 ≤ C 15) (h3575 : 2 ≤ b 16)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3977 : 15 ≤ C 10) (h3978 : C 10 ≤ 15) (h5048 : b 16 ≤ 4) (h5062 : b 18 ≤ 6)
    (h5207 : b 15 ≤ 4) (h5344 : 4 ≤ b 14) (h5346 : 3 ≤ b 15) (branchEq : C 11 = 17) : False := by
  have h5464 : C 11 ≤ 17 := branchEq.le
  have h5465 : C 12 ≤ 21 := R.curvHiRight (x:=11) h5464 h3977
  have h5477 : b 15 ≠ 4 := R.capNe (x:=15) (v:=4) h5464 h77 h3091
  have h5478 : b 15 ≤ 3 := a10 (b 15) h5207 h5477
  have h5479 : b 15 = 3 := le_antisymm h5478 h5346
  have h5480 : C 15 ≤ 28 := R.capHi (x:=15) (v:=3) h5479 h5465 h73
  have h5481 : 38 ≤ C 18 := R.capLoRight (x:=15) (v:=3) h5479 h3091 h5465
  have h5482 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h5465 h81 h3586
  have h5483 : b 16 ≤ 3 := a10 (b 16) h5048 h5482
  have h5484 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h5481
  have h5485 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h5480 h85 h5481
  have h5486 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h5465 h97 h5481
  have h5487 : b 18 ≤ 5 := a11 (b 18) h5062 h5486
  have h5501 : b 18 ≠ 1 := R.winNeY (x:=16) (y:=18) (v:=1) h3575 h5483 h77 h5481 h3586 h5480
  have h5502 : 4 ≤ b 18 := a12 (b 18) h74 h5501 h5484 h5485
  have h5507 : b 14 ≤ 4 := R.lipHiBack (x:=14) h5478
  have h5538 : b 14 = 4 := le_antisymm h5507 h5344
  have h5539 : C 14 ≤ 25 := R.capHi (x:=14) (v:=4) h5538 h3978 h73
  have h5540 : 39 ≤ C 18 := R.capLoRight (x:=14) (v:=4) h5538 h3084 h3978
  have h5551 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h5539 h89 h5540
  have h5552 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h5540
  have h5553 : False := a13 (b 18) h5502 h5487 h5551 h5552
  exact h5553

theorem N24 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h3084 : 25 ≤ C 14) (h3091 : 28 ≤ C 15) (h3132 : 17 ≤ C 11) (h3575 : 2 ≤ b 16)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3977 : 15 ≤ C 10) (h3978 : C 10 ≤ 15) (h5048 : b 16 ≤ 4) (h5062 : b 18 ≤ 6)
    (h5207 : b 15 ≤ 4) (h5344 : 4 ≤ b 14) (h5346 : 3 ≤ b 15) (branchEq : b 11 = 7) : False := by
  have h5441 : 7 ≤ b 11 := branchEq.ge
  have h5442 : b 11 ≤ 7 := branchEq.le
  have h5453 : b 11 = 7 := le_antisymm h5442 h5441
  have h5454 : C 11 ≤ 18 := R.capHi (x:=11) (v:=7) h5453 h17 h73
  rcases a15 (C 11) h3132 h5454 with hcase | hcase
  · exact N25 (R:=R) h53 h73 h74 h77 h81 h85 h89 h93 h97 h3084 h3091 h3575 h3586 h3587 h3977 h3978 h5048 h5062 h5207 h5344 h5346 hcase
  · exact N26 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3587 h5062 h5441 h5442 hcase

theorem N23 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h5048 : b 16 ≤ 4)
    (h5232 : b 13 ≤ 6) (h5245 : b 12 ≤ 7) (branchEq : b 11 = 8) : False := by
  have h5401 : 8 ≤ b 11 := branchEq.ge
  have h5403 : 7 ≤ b 12 := R.lipLoForward (x:=11) h5401
  have h5405 : 6 ≤ b 13 := R.lipLoForward (x:=12) h5403
  have h5407 : 5 ≤ b 14 := R.lipLoForward (x:=13) h5405
  have h5409 : 4 ≤ b 15 := R.lipLoForward (x:=14) h5407
  have h5411 : 3 ≤ b 16 := R.lipLoForward (x:=15) h5409
  have h5428 : b 12 = 7 := le_antisymm h5245 h5403
  have h5429 : C 12 ≤ 20 := R.capHi (x:=12) (v:=7) h5428 h3004 h77
  have h5431 : b 13 = 6 := le_antisymm h5232 h5405
  have h5432 : C 13 ≤ 22 := R.capHi (x:=13) (v:=6) h5431 h3560 h77
  have h5438 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h5432 h77 h3586
  have h5439 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h5429 h81 h3586
  have h5440 : False := a9 (b 16) h5411 h5048 h5438 h5439
  exact h5440

theorem N22 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h3004 : C 5 ≤ 5) (h3084 : 25 ≤ C 14) (h3091 : 28 ≤ C 15) (h3132 : 17 ≤ C 11)
    (h3560 : C 7 ≤ 9) (h3575 : 2 ≤ b 16) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3977 : 15 ≤ C 10) (h3978 : C 10 ≤ 15)
    (h5048 : b 16 ≤ 4) (h5062 : b 18 ≤ 6) (h5207 : b 15 ≤ 4) (h5232 : b 13 ≤ 6) (h5245 : b 12 ≤ 7) (h5258 : b 11 ≤ 8)
    (branchEq : b 10 = 8) : False := by
  have h5336 : 8 ≤ b 10 := branchEq.ge
  have h5338 : 7 ≤ b 11 := R.lipLoForward (x:=10) h5336
  have h5340 : 6 ≤ b 12 := R.lipLoForward (x:=11) h5338
  have h5342 : 5 ≤ b 13 := R.lipLoForward (x:=12) h5340
  have h5344 : 4 ≤ b 14 := R.lipLoForward (x:=13) h5342
  have h5346 : 3 ≤ b 15 := R.lipLoForward (x:=14) h5344
  rcases a17 (b 11) h5338 h5258 with hcase | hcase
  · exact N23 (R:=R) h77 h81 h3004 h3560 h3586 h5048 h5232 h5245 hcase
  · exact N24 (R:=R) h17 h49 h53 h57 h61 h69 h73 h74 h77 h81 h85 h89 h93 h97 h3084 h3091 h3132 h3575 h3586 h3587 h3977 h3978 h5048 h5062 h5207 h5344 h5346 hcase

theorem N21 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h5048 : b 16 ≤ 4)
    (h5232 : b 13 ≤ 6) (h5245 : b 12 ≤ 7) (branchEq : b 10 = 9) : False := by
  have h5288 : 9 ≤ b 10 := branchEq.ge
  have h5290 : 8 ≤ b 11 := R.lipLoForward (x:=10) h5288
  have h5293 : 7 ≤ b 12 := R.lipLoForward (x:=11) h5290
  have h5296 : 6 ≤ b 13 := R.lipLoForward (x:=12) h5293
  have h5299 : 5 ≤ b 14 := R.lipLoForward (x:=13) h5296
  have h5302 : 4 ≤ b 15 := R.lipLoForward (x:=14) h5299
  have h5305 : 3 ≤ b 16 := R.lipLoForward (x:=15) h5302
  have h5323 : b 12 = 7 := le_antisymm h5245 h5293
  have h5324 : C 12 ≤ 20 := R.capHi (x:=12) (v:=7) h5323 h3004 h77
  have h5326 : b 13 = 6 := le_antisymm h5232 h5296
  have h5327 : C 13 ≤ 22 := R.capHi (x:=13) (v:=6) h5326 h3560 h77
  have h5333 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h5327 h77 h3586
  have h5334 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h5324 h81 h3586
  have h5335 : False := a9 (b 16) h5305 h5048 h5333 h5334
  exact h5335

theorem N20 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25)
    (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h196 : 1 ≤ C 2)
    (h198 : 2 ≤ b 2) (h3004 : C 5 ≤ 5) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3084 : 25 ≤ C 14) (h3091 : 28 ≤ C 15)
    (h3132 : 17 ≤ C 11) (h3560 : C 7 ≤ 9) (h3575 : 2 ≤ b 16) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3967 : b 16 ≠ 6)
    (h3968 : b 16 ≠ 7) (h3977 : 15 ≤ C 10) (h3978 : C 10 ≤ 15) (h3979 : C 11 ≤ 19) (h3988 : b 15 ≠ 5) (h3989 : b 16 ≠ 5)
    (branchEq : b 9 = 8) : False := by
  have h5020 : 8 ≤ b 9 := branchEq.ge
  have h5021 : b 9 ≤ 8 := branchEq.le
  have h5022 : 7 ≤ b 10 := R.lipLoForward (x:=9) h5020
  have h5024 : b 10 ≤ 9 := R.lipHiForward (x:=9) h5021
  have h5026 : 6 ≤ b 11 := R.lipLoForward (x:=10) h5022
  have h5028 : b 11 ≤ 10 := R.lipHiForward (x:=10) h5024
  have h5032 : b 12 ≤ 11 := R.lipHiForward (x:=11) h5028
  have h5036 : b 13 ≤ 12 := R.lipHiForward (x:=12) h5032
  have h5040 : b 14 ≤ 13 := R.lipHiForward (x:=13) h5036
  have h5044 : b 15 ≤ 14 := R.lipHiForward (x:=14) h5040
  have h5046 : b 16 ≤ 15 := R.lipHiForward (x:=15) h5044
  have h5048 : b 16 ≤ 4 := a3 (b 16) h5046 h3989 h3967 h3968 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h5049 : b 17 ≤ 5 := R.lipHiForward (x:=16) h5048
  have h5062 : b 18 ≤ 6 := R.lipHiForward (x:=17) h5049
  have h5198 : b 15 ≤ 5 := R.lipHiBack (x:=15) h5048
  have h5207 : b 15 ≤ 4 := a5 (b 15) h5198 h3988
  have h5216 : b 14 ≤ 5 := R.lipHiBack (x:=14) h5207
  have h5232 : b 13 ≤ 6 := R.lipHiBack (x:=13) h5216
  have h5245 : b 12 ≤ 7 := R.lipHiBack (x:=12) h5232
  have h5258 : b 11 ≤ 8 := R.lipHiBack (x:=11) h5245
  rcases a22 (b 10) h5022 h5024 with hcase | hcase | hcase
  · exact N21 (R:=R) h77 h81 h3004 h3560 h3586 h5048 h5232 h5245 hcase
  · exact N22 (R:=R) h17 h49 h53 h57 h61 h69 h73 h74 h77 h81 h85 h89 h93 h97 h3004 h3084 h3091 h3132 h3560 h3575 h3586 h3587 h3977 h3978 h5048 h5062 h5207 h5232 h5245 h5258 hcase
  · exact N27 (R:=R) h5 h11 h13 h17 h49 h53 h57 h61 h69 h73 h74 h77 h81 h85 h89 h93 h97 h196 h198 h3004 h3560 h3586 h3587 h3977 h3979 h5026 h5048 h5062 h5232 h5245 h5258 hcase

theorem N19 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3587 : C 16 ≤ 32) (h4655 : b 18 ≤ 6) (h4885 : 7 ≤ b 11) (h4886 : b 11 ≤ 7) (branchEq : C 11 = 18) : False := by
  have h4999 : 18 ≤ C 11 := branchEq.ge
  have h5011 : b 11 = 7 := le_antisymm h4886 h4885
  have h5012 : 39 ≤ C 18 := R.capLoRight (x:=11) (v:=7) h5011 h4999 h17
  have h5013 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h5012
  have h5014 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h5012
  have h5015 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h5012
  have h5016 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h5012
  have h5017 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h5012
  have h5018 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h5012
  have h5019 : False := a14 (b 18) h74 h4655 h5013 h5014 h5015 h5016 h5017 h5018
  exact h5019

theorem N18 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h53 : C 13 ≤ 25) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h3084 : 25 ≤ C 14) (h3091 : 28 ≤ C 15) (h3575 : 2 ≤ b 16)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3977 : 15 ≤ C 10) (h3978 : C 10 ≤ 15) (h4012 : 4 ≤ b 14) (h4015 : 3 ≤ b 15)
    (h4645 : b 16 ≤ 4) (h4655 : b 18 ≤ 6) (h4801 : b 15 ≤ 4) (branchEq : C 11 = 17) : False := by
  have h4908 : C 11 ≤ 17 := branchEq.le
  have h4909 : C 12 ≤ 21 := R.curvHiRight (x:=11) h4908 h3977
  have h4921 : b 15 ≠ 4 := R.capNe (x:=15) (v:=4) h4908 h77 h3091
  have h4922 : b 15 ≤ 3 := a10 (b 15) h4801 h4921
  have h4923 : b 15 = 3 := le_antisymm h4922 h4015
  have h4924 : C 15 ≤ 28 := R.capHi (x:=15) (v:=3) h4923 h4909 h73
  have h4925 : 38 ≤ C 18 := R.capLoRight (x:=15) (v:=3) h4923 h3091 h4909
  have h4926 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h4909 h81 h3586
  have h4927 : b 16 ≤ 3 := a10 (b 16) h4645 h4926
  have h4928 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h4925
  have h4929 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h4924 h85 h4925
  have h4930 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h4909 h97 h4925
  have h4931 : b 18 ≤ 5 := a11 (b 18) h4655 h4930
  have h4946 : b 18 ≠ 1 := R.winNeY (x:=16) (y:=18) (v:=1) h3575 h4927 h77 h4925 h3586 h4924
  have h4947 : 4 ≤ b 18 := a12 (b 18) h74 h4946 h4928 h4929
  have h4952 : b 14 ≤ 4 := R.lipHiBack (x:=14) h4922
  have h4983 : b 14 = 4 := le_antisymm h4952 h4012
  have h4984 : C 14 ≤ 25 := R.capHi (x:=14) (v:=4) h4983 h3978 h73
  have h4985 : 39 ≤ C 18 := R.capLoRight (x:=14) (v:=4) h4983 h3084 h3978
  have h4996 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h4984 h89 h4985
  have h4997 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h4985
  have h4998 : False := a13 (b 18) h4947 h4931 h4996 h4997
  exact h4998

end OddIntervalColoring.Replay45H135
