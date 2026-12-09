import Dec2026Bounds.OddIntervalColoring.Replay45H135Bounds
import Dec2026Bounds.OddIntervalColoring.Replay45H135Block04
import Dec2026Bounds.OddIntervalColoring.Replay45H135Block05


namespace OddIntervalColoring.Replay45H135

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N71 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h39 : b 9 ≤ 9)
    (h41 : C 10 ≤ 17) (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21) (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25)
    (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h70 : 1 ≤ b 17)
    (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20)
    (h83 : b 20 ≤ 20) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h113 : C 28 ≤ 69) (h119 : b 29 ≤ 16) (h121 : C 30 ≤ 75)
    (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 82) (h133 : C 33 ≤ 86) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92)
    (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124)
    (h177 : C 44 ≤ 129) (h206 : 12 ≤ C 8) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15)
    (h3051 : 7 ≤ b 7) (h3057 : 7 ≤ b 9) (h3091 : 28 ≤ C 15) (h3111 : 20 ≤ C 12) (h3131 : 15 ≤ C 10) (h3132 : 17 ≤ C 11)
    (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3608 : 7 ≤ b 38)
    (h3642 : b 29 ≠ 14) (h3677 : b 29 ≠ 11) (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13) (h3680 : b 29 ≠ 15) (h3881 : 71 ≤ C 29)
    (h3882 : C 29 ≤ 71) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h3947 : b 30 ≠ 10) (branchEq : C 9 = 14) : False := by
  have h8879 : 14 ≤ C 9 := branchEq.ge
  have h8880 : C 9 ≤ 14 := branchEq.le
  have h8889 : b 9 ≠ 7 := R.capNe (x:=9) (v:=7) h9 h3587 h8879
  have h8890 : 8 ≤ b 9 := a78 (b 9) h3057 h8889
  have h8891 : b 16 ≠ 7 := R.capNe (x:=16) (v:=7) h8880 h93 h3586
  rcases a50 (b 9) h8890 h39 with hcase | hcase
  · exact N72 (R:=R) h1 h4 h5 h6 h7 h9 h13 h17 h31 h33 h35 h41 h43 h45 h47 h49 h53 h57 h61 h63 h67 h69 h73 h74 h77 h78 h81 h82 h83 h85 h89 h90 h93 h97 h101 h105 h109 h113 h119 h121 h123 h125 h129 h133 h137 h141 h145 h149 h155 h165 h169 h173 h177 h206 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3051 h3091 h3111 h3131 h3132 h3546 h3559 h3560 h3586 h3587 h3608 h3642 h3677 h3678 h3679 h3680 h3881 h3882 h3899 h3900 h3920 h3947 h8879 h8880 h8891 hcase
  · exact N107 (R:=R) h5 h41 h45 h49 h53 h57 h61 h70 h73 h77 h81 h85 h89 h93 h97 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3587 h8879 h8891 hcase

theorem N70 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30)
    (h69 : C 17 ≤ 36) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3587 : C 16 ≤ 32) (h3967 : b 16 ≠ 6)
    (h3968 : b 16 ≠ 7) (h6715 : 16 ≤ C 10) (h6727 : 8 ≤ b 10) (branchEq : b 9 = 7) : False := by
  have h8731 : b 9 ≤ 7 := branchEq.le
  have h8732 : b 10 ≤ 8 := R.lipHiForward (x:=9) h8731
  have h8735 : b 11 ≤ 9 := R.lipHiForward (x:=10) h8732
  have h8738 : b 12 ≤ 10 := R.lipHiForward (x:=11) h8735
  have h8741 : b 13 ≤ 11 := R.lipHiForward (x:=12) h8738
  have h8744 : b 14 ≤ 12 := R.lipHiForward (x:=13) h8741
  have h8747 : b 15 ≤ 13 := R.lipHiForward (x:=14) h8744
  have h8750 : b 16 ≤ 14 := R.lipHiForward (x:=15) h8747
  have h8752 : b 16 ≤ 5 := a39 (b 16) h8750 h3967 h3968 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h8753 : b 17 ≤ 6 := R.lipHiForward (x:=16) h8752
  have h8765 : b 18 ≤ 7 := R.lipHiForward (x:=17) h8753
  have h8869 : b 10 = 8 := le_antisymm h8732 h6727
  have h8870 : 39 ≤ C 18 := R.capLoRight (x:=10) (v:=8) h8869 h6715 h9
  have h8871 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h8870
  have h8872 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h8870
  have h8873 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h8870
  have h8874 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h8870
  have h8875 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h8870
  have h8876 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h8870
  have h8877 : b 18 ≠ 7 := R.capNe (x:=18) (v:=7) h45 h101 h8870
  have h8878 : False := a49 (b 18) h74 h8765 h8871 h8872 h8873 h8874 h8875 h8876 h8877
  exact h8878

theorem N69 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30)
    (h69 : C 17 ≤ 36) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h3587 : C 16 ≤ 32) (h6715 : 16 ≤ C 10) (h8167 : b 18 ≤ 7)
    (branchEq : b 10 = 8) : False := by
  have h8707 : 8 ≤ b 10 := branchEq.ge
  have h8708 : b 10 ≤ 8 := branchEq.le
  have h8720 : b 10 = 8 := le_antisymm h8708 h8707
  have h8721 : 39 ≤ C 18 := R.capLoRight (x:=10) (v:=8) h8720 h6715 h9
  have h8722 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h8721
  have h8723 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h8721
  have h8724 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h8721
  have h8725 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h8721
  have h8726 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h8721
  have h8727 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h8721
  have h8728 : b 18 ≠ 7 := R.capNe (x:=18) (v:=7) h45 h101 h8721
  have h8729 : False := a49 (b 18) h74 h8167 h8722 h8723 h8724 h8725 h8726 h8727 h8728
  exact h8729

theorem N68 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h69 : C 17 ≤ 36) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h3587 : C 16 ≤ 32) (h8414 : b 19 ≤ 3) (h8417 : 2 ≤ b 19)
    (branchEq : C 19 = 42) : False := by
  have h8692 : 42 ≤ C 19 := branchEq.ge
  have h8704 : b 19 ≠ 2 := R.capNe (x:=19) (v:=2) h69 h85 h8692
  have h8705 : b 19 ≠ 3 := R.capNe (x:=19) (v:=3) h3587 h89 h8692
  have h8706 : False := a46 (b 19) h8417 h8414 h8704 h8705
  exact h8706

theorem N67 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h49 : C 12 ≤ 23) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20)
    (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63)
    (h109 : C 27 ≤ 66) (h3586 : 32 ≤ C 16) (h8154 : b 16 ≤ 5) (h8508 : b 20 ≤ 3) (h8522 : b 22 ≤ 5) (h8574 : C 19 ≤ 41)
    (h8592 : 4 ≤ b 16) (branchEq : b 11 = 9) : False := by
  have h8660 : 9 ≤ b 11 := branchEq.ge
  have h8661 : b 11 ≤ 9 := branchEq.le
  have h8672 : b 11 = 9 := le_antisymm h8661 h8660
  have h8673 : C 11 ≤ 18 := R.capHi (x:=11) (v:=9) h8672 h9 h81
  have h8674 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h8673 h85 h3586
  have h8675 : b 16 ≤ 4 := a5 (b 16) h8154 h8674
  have h8676 : b 16 = 4 := le_antisymm h8675 h8592
  have h8678 : 45 ≤ C 20 := R.capLoRight (x:=16) (v:=4) h8676 h3586 h49
  have h8679 : b 20 ≠ 1 := R.capNe (x:=20) (v:=1) h8574 h85 h8678
  have h8680 : b 20 ≠ 3 := R.capNe (x:=20) (v:=3) h69 h93 h8678
  have h8681 : 2 ≤ b 20 := a41 (b 20) h82 h8679
  have h8682 : b 20 ≤ 2 := a42 (b 20) h8508 h8680
  have h8683 : b 20 = 2 := le_antisymm h8682 h8681
  have h8685 : 53 ≤ C 22 := R.capLoRight (x:=20) (v:=2) h8683 h8678 h73
  have h8686 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h8685
  have h8687 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h81 h97 h8685
  have h8688 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h8574 h101 h8685
  have h8689 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h8685
  have h8690 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h8685
  have h8691 : False := a43 (b 22) h90 h8522 h8686 h8687 h8688 h8689 h8690
  exact h8691

theorem N66 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h85 : C 21 ≤ 49) (h3586 : 32 ≤ C 16) (h8154 : b 16 ≤ 5) (branchEq : b 11 = 10) : False := by
  have h8613 : 10 ≤ b 11 := branchEq.ge
  have h8614 : b 11 ≤ 10 := branchEq.le
  have h8615 : 9 ≤ b 12 := R.lipLoForward (x:=11) h8613
  have h8617 : 8 ≤ b 13 := R.lipLoForward (x:=12) h8615
  have h8619 : 7 ≤ b 14 := R.lipLoForward (x:=13) h8617
  have h8621 : 6 ≤ b 15 := R.lipLoForward (x:=14) h8619
  have h8623 : 5 ≤ b 16 := R.lipLoForward (x:=15) h8621
  have h8644 : b 11 = 10 := le_antisymm h8614 h8613
  have h8645 : C 11 ≤ 19 := R.capHi (x:=11) (v:=10) h8644 h5 h85
  have h8658 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h8645 h85 h3586
  have h8659 : False := a38 (b 16) h8623 h8154 h8658
  exact h8659

theorem N65 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h3586 : 32 ≤ C 16) (h8142 : b 11 ≤ 10)
    (h8154 : b 16 ≤ 5) (h8373 : 8 ≤ b 11) (h8383 : 3 ≤ b 16) (h8411 : 18 ≤ C 11) (h8508 : b 20 ≤ 3) (h8522 : b 22 ≤ 5)
    (branchEq : C 19 = 41) : False := by
  have h8574 : C 19 ≤ 41 := branchEq.le
  have h8585 : b 11 ≠ 8 := R.capNe (x:=11) (v:=8) h13 h8574 h8411
  have h8586 : 9 ≤ b 11 := a44 (b 11) h8373 h8585
  have h8591 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h53 h8574 h3586
  have h8592 : 4 ≤ b 16 := a6 (b 16) h8383 h8591
  rcases a45 (b 11) h8586 h8142 with hcase | hcase
  · exact N66 (R:=R) h5 h85 h3586 h8154 hcase
  · exact N67 (R:=R) h9 h49 h69 h73 h81 h82 h85 h90 h93 h97 h101 h105 h109 h3586 h8154 h8508 h8522 h8574 h8592 hcase

theorem N64 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h13 : C 3 ≤ 2) (h35 : b 8 ≤ 8) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20)
    (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60)
    (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16)
    (h3587 : C 16 ≤ 32) (h3957 : C 9 ≤ 13) (h6715 : 16 ≤ C 10) (h8142 : b 11 ≤ 10) (h8154 : b 16 ≤ 5) (h8179 : b 19 ≤ 8)
    (branchEq : b 10 = 9) : False := by
  have h8371 : 9 ≤ b 10 := branchEq.ge
  have h8372 : b 10 ≤ 9 := branchEq.le
  have h8373 : 8 ≤ b 11 := R.lipLoForward (x:=10) h8371
  have h8375 : 7 ≤ b 12 := R.lipLoForward (x:=11) h8373
  have h8377 : 6 ≤ b 13 := R.lipLoForward (x:=12) h8375
  have h8379 : 5 ≤ b 14 := R.lipLoForward (x:=13) h8377
  have h8381 : 4 ≤ b 15 := R.lipLoForward (x:=14) h8379
  have h8383 : 3 ≤ b 16 := R.lipLoForward (x:=15) h8381
  have h8396 : b 10 = 9 := le_antisymm h8372 h8371
  have h8397 : 41 ≤ C 19 := R.capLoRight (x:=10) (v:=9) h8396 h6715 h5
  have h8398 : b 19 ≠ 5 := R.capNe (x:=19) (v:=5) h57 h97 h8397
  have h8399 : b 19 ≠ 6 := R.capNe (x:=19) (v:=6) h53 h101 h8397
  have h8400 : b 19 ≠ 7 := R.capNe (x:=19) (v:=7) h49 h105 h8397
  have h8401 : b 19 ≠ 8 := R.capNe (x:=19) (v:=8) h45 h109 h8397
  have h8402 : b 19 ≤ 4 := a47 (b 19) h8179 h8398 h8399 h8400 h8401
  have h8411 : 18 ≤ C 11 := R.winLoNext (x:=1) (y:=10) h6 h7 h8371 h8372 h6715 h4 h1
  have h8413 : b 19 ≠ 4 := R.winNeY (x:=8) (y:=19) (v:=4) h3010 h35 h81 h8397 h206 h3560
  have h8414 : b 19 ≤ 3 := a10 (b 19) h8402 h8413
  have h8415 : 44 ≤ C 20 := R.winLoNext (x:=10) (y:=19) h8371 h8372 h78 h8414 h8397 h6715 h3957
  have h8416 : b 19 ≠ 1 := R.winNeY (x:=10) (y:=19) (v:=1) h8371 h8372 h81 h8397 h6715 h3957
  have h8417 : 2 ≤ b 19 := a41 (b 19) h78 h8416
  have h8431 : b 20 ≤ 4 := R.lipHiForward (x:=19) h8414
  have h8507 : b 20 ≠ 4 := R.capNe (x:=20) (v:=4) h3587 h97 h8415
  have h8508 : b 20 ≤ 3 := a10 (b 20) h8431 h8507
  have h8520 : b 21 ≤ 4 := R.lipHiForward (x:=20) h8508
  have h8522 : b 22 ≤ 5 := R.lipHiForward (x:=21) h8520
  rcases a48 (C 19) h8397 h77 with hcase | hcase
  · exact N65 (R:=R) h5 h9 h13 h49 h53 h69 h73 h81 h82 h85 h90 h93 h97 h101 h105 h109 h3586 h8142 h8154 h8373 h8383 h8411 h8508 h8522 hcase
  · exact N68 (R:=R) h69 h85 h89 h3587 h8414 h8417 hcase

theorem N63 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h13 : C 3 ≤ 2) (h35 : b 8 ≤ 8) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19)
    (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8)
    (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13)
    (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3957 : C 9 ≤ 13)
    (h3967 : b 16 ≠ 6) (h3968 : b 16 ≠ 7) (h6715 : 16 ≤ C 10) (h6727 : 8 ≤ b 10) (branchEq : b 9 = 8) : False := by
  have h8139 : b 9 ≤ 8 := branchEq.le
  have h8140 : b 10 ≤ 9 := R.lipHiForward (x:=9) h8139
  have h8142 : b 11 ≤ 10 := R.lipHiForward (x:=10) h8140
  have h8144 : b 12 ≤ 11 := R.lipHiForward (x:=11) h8142
  have h8146 : b 13 ≤ 12 := R.lipHiForward (x:=12) h8144
  have h8148 : b 14 ≤ 13 := R.lipHiForward (x:=13) h8146
  have h8150 : b 15 ≤ 14 := R.lipHiForward (x:=14) h8148
  have h8152 : b 16 ≤ 15 := R.lipHiForward (x:=15) h8150
  have h8154 : b 16 ≤ 5 := a37 (b 16) h8152 h3967 h3968 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h8155 : b 17 ≤ 6 := R.lipHiForward (x:=16) h8154
  have h8167 : b 18 ≤ 7 := R.lipHiForward (x:=17) h8155
  have h8179 : b 19 ≤ 8 := R.lipHiForward (x:=18) h8167
  rcases a50 (b 10) h6727 h8140 with hcase | hcase
  · exact N64 (R:=R) h1 h4 h5 h6 h7 h9 h13 h35 h45 h49 h53 h57 h69 h73 h77 h78 h81 h82 h85 h89 h90 h93 h97 h101 h105 h109 h206 h3010 h3560 h3586 h3587 h3957 h6715 h8142 h8154 h8179 hcase
  · exact N69 (R:=R) h9 h45 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h101 h3587 h6715 h8167 hcase

theorem N62 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30)
    (h69 : C 17 ≤ 36) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3587 : C 16 ≤ 32) (h3967 : b 16 ≠ 6)
    (h3968 : b 16 ≠ 7) (h6715 : 16 ≤ C 10) (branchEq : b 10 = 8) : False := by
  have h7997 : 8 ≤ b 10 := branchEq.ge
  have h7998 : b 10 ≤ 8 := branchEq.le
  have h7999 : b 11 ≤ 9 := R.lipHiForward (x:=10) h7998
  have h8002 : b 12 ≤ 10 := R.lipHiForward (x:=11) h7999
  have h8005 : b 13 ≤ 11 := R.lipHiForward (x:=12) h8002
  have h8008 : b 14 ≤ 12 := R.lipHiForward (x:=13) h8005
  have h8011 : b 15 ≤ 13 := R.lipHiForward (x:=14) h8008
  have h8014 : b 16 ≤ 14 := R.lipHiForward (x:=15) h8011
  have h8016 : b 16 ≤ 5 := a39 (b 16) h8014 h3967 h3968 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h8017 : b 17 ≤ 6 := R.lipHiForward (x:=16) h8016
  have h8025 : b 18 ≤ 7 := R.lipHiForward (x:=17) h8017
  have h8128 : b 10 = 8 := le_antisymm h7998 h7997
  have h8129 : 39 ≤ C 18 := R.capLoRight (x:=10) (v:=8) h8128 h6715 h9
  have h8130 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h8129
  have h8131 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h8129
  have h8132 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h8129
  have h8133 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h8129
  have h8134 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h8129
  have h8135 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h8129
  have h8136 : b 18 ≠ 7 := R.capNe (x:=18) (v:=7) h45 h101 h8129
  have h8137 : False := a49 (b 18) h74 h8025 h8130 h8131 h8132 h8133 h8134 h8135 h8136
  exact h8137

theorem N61 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h69 : C 17 ≤ 36) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h3587 : C 16 ≤ 32) (h7681 : b 19 ≤ 3) (h7684 : 2 ≤ b 19)
    (branchEq : C 19 = 42) : False := by
  have h7982 : 42 ≤ C 19 := branchEq.ge
  have h7994 : b 19 ≠ 2 := R.capNe (x:=19) (v:=2) h69 h85 h7982
  have h7995 : b 19 ≠ 3 := R.capNe (x:=19) (v:=3) h3587 h89 h7982
  have h7996 : False := a46 (b 19) h7684 h7681 h7994 h7995
  exact h7996

theorem N60 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h49 : C 12 ≤ 23) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20)
    (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63)
    (h109 : C 27 ≤ 66) (h3586 : 32 ≤ C 16) (h7549 : b 16 ≤ 5) (h7783 : b 20 ≤ 3) (h7804 : b 22 ≤ 5) (h7864 : C 19 ≤ 41)
    (h7882 : 4 ≤ b 16) (branchEq : b 11 = 9) : False := by
  have h7950 : 9 ≤ b 11 := branchEq.ge
  have h7951 : b 11 ≤ 9 := branchEq.le
  have h7962 : b 11 = 9 := le_antisymm h7951 h7950
  have h7963 : C 11 ≤ 18 := R.capHi (x:=11) (v:=9) h7962 h9 h81
  have h7964 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h7963 h85 h3586
  have h7965 : b 16 ≤ 4 := a5 (b 16) h7549 h7964
  have h7966 : b 16 = 4 := le_antisymm h7965 h7882
  have h7968 : 45 ≤ C 20 := R.capLoRight (x:=16) (v:=4) h7966 h3586 h49
  have h7969 : b 20 ≠ 1 := R.capNe (x:=20) (v:=1) h7864 h85 h7968
  have h7970 : b 20 ≠ 3 := R.capNe (x:=20) (v:=3) h69 h93 h7968
  have h7971 : 2 ≤ b 20 := a41 (b 20) h82 h7969
  have h7972 : b 20 ≤ 2 := a42 (b 20) h7783 h7970
  have h7973 : b 20 = 2 := le_antisymm h7972 h7971
  have h7975 : 53 ≤ C 22 := R.capLoRight (x:=20) (v:=2) h7973 h7968 h73
  have h7976 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h7975
  have h7977 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h81 h97 h7975
  have h7978 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h7864 h101 h7975
  have h7979 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h7975
  have h7980 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h7975
  have h7981 : False := a43 (b 22) h90 h7804 h7976 h7977 h7978 h7979 h7980
  exact h7981

theorem N59 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h85 : C 21 ≤ 49) (h3586 : 32 ≤ C 16) (h7549 : b 16 ≤ 5) (branchEq : b 11 = 10) : False := by
  have h7903 : 10 ≤ b 11 := branchEq.ge
  have h7904 : b 11 ≤ 10 := branchEq.le
  have h7905 : 9 ≤ b 12 := R.lipLoForward (x:=11) h7903
  have h7907 : 8 ≤ b 13 := R.lipLoForward (x:=12) h7905
  have h7909 : 7 ≤ b 14 := R.lipLoForward (x:=13) h7907
  have h7911 : 6 ≤ b 15 := R.lipLoForward (x:=14) h7909
  have h7913 : 5 ≤ b 16 := R.lipLoForward (x:=15) h7911
  have h7934 : b 11 = 10 := le_antisymm h7904 h7903
  have h7935 : C 11 ≤ 19 := R.capHi (x:=11) (v:=10) h7934 h5 h85
  have h7948 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h7935 h85 h3586
  have h7949 : False := a38 (b 16) h7913 h7549 h7948
  exact h7949

theorem N58 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h3586 : 32 ≤ C 16) (h7525 : 8 ≤ b 11)
    (h7527 : b 11 ≤ 10) (h7547 : 3 ≤ b 16) (h7549 : b 16 ≤ 5) (h7678 : 18 ≤ C 11) (h7783 : b 20 ≤ 3) (h7804 : b 22 ≤ 5)
    (branchEq : C 19 = 41) : False := by
  have h7864 : C 19 ≤ 41 := branchEq.le
  have h7875 : b 11 ≠ 8 := R.capNe (x:=11) (v:=8) h13 h7864 h7678
  have h7876 : 9 ≤ b 11 := a44 (b 11) h7525 h7875
  have h7881 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h53 h7864 h3586
  have h7882 : 4 ≤ b 16 := a6 (b 16) h7547 h7881
  rcases a45 (b 11) h7876 h7527 with hcase | hcase
  · exact N59 (R:=R) h5 h85 h3586 h7549 hcase
  · exact N60 (R:=R) h9 h49 h69 h73 h81 h82 h85 h90 h93 h97 h101 h105 h109 h3586 h7549 h7783 h7804 h7864 h7882 hcase

theorem N57 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h13 : C 3 ≤ 2) (h35 : b 8 ≤ 8) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20)
    (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60)
    (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15)
    (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3957 : C 9 ≤ 13) (h3967 : b 16 ≠ 6) (h3968 : b 16 ≠ 7)
    (h6715 : 16 ≤ C 10) (branchEq : b 10 = 9) : False := by
  have h7523 : 9 ≤ b 10 := branchEq.ge
  have h7524 : b 10 ≤ 9 := branchEq.le
  have h7525 : 8 ≤ b 11 := R.lipLoForward (x:=10) h7523
  have h7527 : b 11 ≤ 10 := R.lipHiForward (x:=10) h7524
  have h7529 : 7 ≤ b 12 := R.lipLoForward (x:=11) h7525
  have h7531 : b 12 ≤ 11 := R.lipHiForward (x:=11) h7527
  have h7533 : 6 ≤ b 13 := R.lipLoForward (x:=12) h7529
  have h7535 : b 13 ≤ 12 := R.lipHiForward (x:=12) h7531
  have h7537 : 5 ≤ b 14 := R.lipLoForward (x:=13) h7533
  have h7539 : b 14 ≤ 13 := R.lipHiForward (x:=13) h7535
  have h7541 : 4 ≤ b 15 := R.lipLoForward (x:=14) h7537
  have h7543 : b 15 ≤ 14 := R.lipHiForward (x:=14) h7539
  have h7545 : b 16 ≤ 15 := R.lipHiForward (x:=15) h7543
  have h7547 : 3 ≤ b 16 := R.lipLoForward (x:=15) h7541
  have h7549 : b 16 ≤ 5 := a37 (b 16) h7545 h3967 h3968 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h7552 : b 17 ≤ 6 := R.lipHiForward (x:=16) h7549
  have h7560 : b 18 ≤ 7 := R.lipHiForward (x:=17) h7552
  have h7571 : b 19 ≤ 8 := R.lipHiForward (x:=18) h7560
  have h7663 : b 10 = 9 := le_antisymm h7524 h7523
  have h7664 : 41 ≤ C 19 := R.capLoRight (x:=10) (v:=9) h7663 h6715 h5
  have h7665 : b 19 ≠ 5 := R.capNe (x:=19) (v:=5) h57 h97 h7664
  have h7666 : b 19 ≠ 6 := R.capNe (x:=19) (v:=6) h53 h101 h7664
  have h7667 : b 19 ≠ 7 := R.capNe (x:=19) (v:=7) h49 h105 h7664
  have h7668 : b 19 ≠ 8 := R.capNe (x:=19) (v:=8) h45 h109 h7664
  have h7669 : b 19 ≤ 4 := a47 (b 19) h7571 h7665 h7666 h7667 h7668
  have h7678 : 18 ≤ C 11 := R.winLoNext (x:=1) (y:=10) h6 h7 h7523 h7524 h6715 h4 h1
  have h7680 : b 19 ≠ 4 := R.winNeY (x:=8) (y:=19) (v:=4) h3010 h35 h81 h7664 h206 h3560
  have h7681 : b 19 ≤ 3 := a10 (b 19) h7669 h7680
  have h7682 : 44 ≤ C 20 := R.winLoNext (x:=10) (y:=19) h7523 h7524 h78 h7681 h7664 h6715 h3957
  have h7683 : b 19 ≠ 1 := R.winNeY (x:=10) (y:=19) (v:=1) h7523 h7524 h81 h7664 h6715 h3957
  have h7684 : 2 ≤ b 19 := a41 (b 19) h78 h7683
  have h7706 : b 20 ≤ 4 := R.lipHiForward (x:=19) h7681
  have h7782 : b 20 ≠ 4 := R.capNe (x:=20) (v:=4) h3587 h97 h7682
  have h7783 : b 20 ≤ 3 := a10 (b 20) h7706 h7782
  have h7802 : b 21 ≤ 4 := R.lipHiForward (x:=20) h7783
  have h7804 : b 22 ≤ 5 := R.lipHiForward (x:=21) h7802
  rcases a48 (C 19) h7664 h77 with hcase | hcase
  · exact N58 (R:=R) h5 h9 h13 h49 h53 h69 h73 h81 h82 h85 h90 h93 h97 h101 h105 h109 h3586 h7525 h7527 h7547 h7549 h7678 h7783 h7804 hcase
  · exact N61 (R:=R) h69 h85 h89 h3587 h7681 h7684 hcase

theorem N56 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3586 : 32 ≤ C 16) (h3967 : b 16 ≠ 6)
    (h3968 : b 16 ≠ 7) (h6715 : 16 ≤ C 10) (h6876 : 4 ≤ b 16) (branchEq : b 11 = 9) : False := by
  have h7345 : 9 ≤ b 11 := branchEq.ge
  have h7346 : b 11 ≤ 9 := branchEq.le
  have h7347 : b 12 ≤ 10 := R.lipHiForward (x:=11) h7346
  have h7350 : b 13 ≤ 11 := R.lipHiForward (x:=12) h7347
  have h7353 : b 14 ≤ 12 := R.lipHiForward (x:=13) h7350
  have h7356 : b 15 ≤ 13 := R.lipHiForward (x:=14) h7353
  have h7359 : b 16 ≤ 14 := R.lipHiForward (x:=15) h7356
  have h7361 : b 16 ≤ 5 := a39 (b 16) h7359 h3967 h3968 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h7476 : b 11 = 9 := le_antisymm h7346 h7345
  have h7477 : C 11 ≤ 18 := R.capHi (x:=11) (v:=9) h7476 h9 h81
  have h7478 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h7477 h85 h3586
  have h7479 : b 16 ≤ 4 := a5 (b 16) h7361 h7478
  have h7480 : b 16 = 4 := le_antisymm h7479 h6876
  have h7481 : 23 ≤ C 12 := R.capLoLeft (x:=16) (v:=4) h7480 h3586 h81
  have h7519 : 19 ≤ C 11 := R.curvLo (x:=11) h6715 h7481
  have h7522 : False := (by decide : ¬ (19:ℤ) ≤ 18) (le_trans h7519 h7477)
  exact h7522

theorem N55 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h85 : C 21 ≤ 49) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3586 : 32 ≤ C 16) (h3967 : b 16 ≠ 6)
    (h3968 : b 16 ≠ 7) (branchEq : b 11 = 10) : False := by
  have h7197 : 10 ≤ b 11 := branchEq.ge
  have h7198 : b 11 ≤ 10 := branchEq.le
  have h7199 : 9 ≤ b 12 := R.lipLoForward (x:=11) h7197
  have h7201 : b 12 ≤ 11 := R.lipHiForward (x:=11) h7198
  have h7203 : 8 ≤ b 13 := R.lipLoForward (x:=12) h7199
  have h7205 : b 13 ≤ 12 := R.lipHiForward (x:=12) h7201
  have h7207 : 7 ≤ b 14 := R.lipLoForward (x:=13) h7203
  have h7209 : b 14 ≤ 13 := R.lipHiForward (x:=13) h7205
  have h7211 : 6 ≤ b 15 := R.lipLoForward (x:=14) h7207
  have h7213 : b 15 ≤ 14 := R.lipHiForward (x:=14) h7209
  have h7215 : b 16 ≤ 15 := R.lipHiForward (x:=15) h7213
  have h7217 : 5 ≤ b 16 := R.lipLoForward (x:=15) h7211
  have h7219 : b 16 ≤ 5 := a37 (b 16) h7215 h3967 h3968 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h7340 : b 11 = 10 := le_antisymm h7198 h7197
  have h7341 : C 11 ≤ 19 := R.capHi (x:=11) (v:=10) h7340 h5 h85
  have h7343 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h7341 h85 h3586
  have h7344 : False := a38 (b 16) h7217 h7219 h7343
  exact h7344

theorem N54 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h35 : b 8 ≤ 8) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39)
    (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h123 : b 30 ≤ 15)
    (h125 : C 31 ≤ 78) (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119)
    (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129) (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15)
    (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3608 : 7 ≤ b 38) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102)
    (h3920 : C 39 ≤ 106) (h3947 : b 30 ≠ 10) (h3967 : b 16 ≠ 6) (h3968 : b 16 ≠ 7) (h6898 : b 20 ≠ 12) (h6899 : b 20 ≠ 13)
    (h6900 : b 20 ≠ 14) (h6901 : b 20 ≠ 15) (branchEq : b 11 = 11) : False := by
  have h6968 : 11 ≤ b 11 := branchEq.ge
  have h6970 : 10 ≤ b 12 := R.lipLoForward (x:=11) h6968
  have h6973 : 9 ≤ b 13 := R.lipLoForward (x:=12) h6970
  have h6976 : 8 ≤ b 14 := R.lipLoForward (x:=13) h6973
  have h6979 : 7 ≤ b 15 := R.lipLoForward (x:=14) h6976
  have h6982 : 6 ≤ b 16 := R.lipLoForward (x:=15) h6979
  have h6985 : 16 ≤ b 16 := a34 (b 16) h6982 h3967 h3968 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h6986 : 15 ≤ b 17 := R.lipLoForward (x:=16) h6985
  have h6995 : 14 ≤ b 18 := R.lipLoForward (x:=17) h6986
  have h7007 : 13 ≤ b 19 := R.lipLoForward (x:=18) h6995
  have h7018 : 12 ≤ b 20 := R.lipLoForward (x:=19) h7007
  have h7027 : 16 ≤ b 20 := a35 (b 20) h7018 h6898 h6899 h6900 h6901
  have h7028 : 15 ≤ b 21 := R.lipLoForward (x:=20) h7027
  have h7043 : 14 ≤ b 22 := R.lipLoForward (x:=21) h7028
  have h7057 : 13 ≤ b 23 := R.lipLoForward (x:=22) h7043
  have h7070 : 12 ≤ b 24 := R.lipLoForward (x:=23) h7057
  have h7082 : 11 ≤ b 25 := R.lipLoForward (x:=24) h7070
  have h7093 : 10 ≤ b 26 := R.lipLoForward (x:=25) h7082
  have h7103 : 9 ≤ b 27 := R.lipLoForward (x:=26) h7093
  have h7112 : 8 ≤ b 28 := R.lipLoForward (x:=27) h7103
  have h7120 : 7 ≤ b 29 := R.lipLoForward (x:=28) h7112
  have h7126 : 6 ≤ b 30 := R.lipLoForward (x:=29) h7120
  have h7165 : 30 ≤ C 15 := R.winLoPrev (x:=16) (y:=38) h6985 h67 h3608 h155 h3920 h3899 h3586
  have h7173 : 15 ≤ b 15 := R.lipLoBack (x:=15) h6985
  have h7184 : b 15 = 15 := le_antisymm h63 h7173
  have h7185 : 75 ≤ C 30 := R.capLoRight (x:=15) (v:=15) h7184 h7165 h1
  have h7186 : b 30 ≠ 6 := R.capNe (x:=30) (v:=6) h97 h145 h7185
  have h7187 : b 30 ≠ 7 := R.capNe (x:=30) (v:=7) h93 h149 h7185
  have h7188 : b 30 ≠ 8 := R.capNe (x:=30) (v:=8) h89 h3900 h7185
  have h7189 : b 30 ≠ 9 := R.capNe (x:=30) (v:=9) h85 h3920 h7185
  have h7190 : b 30 ≠ 11 := R.capNe (x:=30) (v:=11) h77 h165 h7185
  have h7191 : b 30 ≠ 12 := R.capNe (x:=30) (v:=12) h73 h169 h7185
  have h7192 : b 30 ≠ 13 := R.capNe (x:=30) (v:=13) h69 h173 h7185
  have h7193 : b 30 ≠ 14 := R.capNe (x:=30) (v:=14) h3587 h177 h7185
  have h7194 : 15 ≤ b 30 := a36 (b 30) h7126 h7186 h7187 h7188 h7189 h3947 h7190 h7191 h7192 h7193
  have h7196 : False := R.winFalse (x:=8) (y:=30) h3010 h35 h7194 h123 h125 h7185 h206 h3560
  exact h7196

end OddIntervalColoring.Replay45H135
