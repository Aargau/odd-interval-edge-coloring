import Dec2026Bounds.OddIntervalColoring.Replay45H135Bounds
import Dec2026Bounds.OddIntervalColoring.Replay45H135Block03


namespace OddIntervalColoring.Replay45H135

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N53 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h47 : b 11 ≤ 11)
    (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45)
    (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78)
    (h129 : C 32 ≤ 82) (h133 : C 33 ≤ 86) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99)
    (h155 : b 38 ≤ 7) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129) (h206 : 12 ≤ C 8)
    (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3608 : 7 ≤ b 38) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106)
    (h3947 : b 30 ≠ 10) (h3967 : b 16 ≠ 6) (h3968 : b 16 ≠ 7) (h6715 : 16 ≤ C 10) (branchEq : b 10 = 10) : False := by
  have h6859 : 10 ≤ b 10 := branchEq.ge
  have h6860 : b 10 ≤ 10 := branchEq.le
  have h6861 : 9 ≤ b 11 := R.lipLoForward (x:=10) h6859
  have h6864 : 8 ≤ b 12 := R.lipLoForward (x:=11) h6861
  have h6867 : 7 ≤ b 13 := R.lipLoForward (x:=12) h6864
  have h6870 : 6 ≤ b 14 := R.lipLoForward (x:=13) h6867
  have h6873 : 5 ≤ b 15 := R.lipLoForward (x:=14) h6870
  have h6876 : 4 ≤ b 16 := R.lipLoForward (x:=15) h6873
  have h6893 : b 10 = 10 := le_antisymm h6860 h6859
  have h6894 : 42 ≤ C 20 := R.capLoRight (x:=10) (v:=10) h6893 h6715 h1
  have h6898 : b 20 ≠ 12 := R.capNe (x:=20) (v:=12) h33 h129 h6894
  have h6899 : b 20 ≠ 13 := R.capNe (x:=20) (v:=13) h3560 h133 h6894
  have h6900 : b 20 ≠ 14 := R.capNe (x:=20) (v:=14) h3546 h137 h6894
  have h6901 : b 20 ≠ 15 := R.capNe (x:=20) (v:=15) h3004 h141 h6894
  rcases a40 (b 11) h6861 h47 with hcase | hcase | hcase
  · exact N54 (R:=R) h1 h35 h63 h67 h69 h73 h77 h85 h89 h93 h97 h123 h125 h145 h149 h155 h165 h169 h173 h177 h206 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3560 h3586 h3587 h3608 h3899 h3900 h3920 h3947 h3967 h3968 h6898 h6899 h6900 h6901 hcase
  · exact N55 (R:=R) h5 h85 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3586 h3967 h3968 hcase
  · exact N56 (R:=R) h9 h81 h85 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3586 h3967 h3968 h6715 h6876 hcase

theorem N52 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h13 : C 3 ≤ 2) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21) (h47 : b 11 ≤ 11)
    (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16)
    (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45)
    (h82 : 1 ≤ b 20) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 82)
    (h133 : C 33 ≤ 86) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7)
    (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129) (h206 : 12 ≤ C 8) (h3004 : C 5 ≤ 5)
    (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12)
    (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16)
    (h3587 : C 16 ≤ 32) (h3608 : 7 ≤ b 38) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h3947 : b 30 ≠ 10)
    (h3957 : C 9 ≤ 13) (h3967 : b 16 ≠ 6) (h3968 : b 16 ≠ 7) (h6715 : 16 ≤ C 10) (h6727 : 8 ≤ b 10) : False := by
  rcases a18 (b 10) h6727 h43 with hcase | hcase | hcase
  · exact N53 (R:=R) h1 h5 h9 h33 h35 h47 h63 h67 h69 h73 h77 h81 h85 h89 h93 h97 h123 h125 h129 h133 h137 h141 h145 h149 h155 h165 h169 h173 h177 h206 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3546 h3560 h3586 h3587 h3608 h3899 h3900 h3920 h3947 h3967 h3968 h6715 hcase
  · exact N57 (R:=R) h1 h4 h5 h6 h7 h9 h13 h35 h45 h49 h53 h57 h69 h73 h77 h78 h81 h82 h85 h89 h90 h93 h97 h101 h105 h109 h206 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3560 h3586 h3587 h3957 h3967 h3968 h6715 hcase
  · exact N62 (R:=R) h9 h45 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h101 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3587 h3967 h3968 h6715 hcase

theorem N51 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h39 : b 9 ≤ 9) (h43 : b 10 ≤ 10)
    (h45 : C 11 ≤ 21) (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30)
    (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42)
    (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h123 : b 30 ≤ 15)
    (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 82) (h133 : C 33 ≤ 86) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96)
    (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129)
    (h206 : 12 ≤ C 8) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3057 : 7 ≤ b 9)
    (h3063 : 6 ≤ b 10) (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3608 : 7 ≤ b 38)
    (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h3947 : b 30 ≠ 10) (h3957 : C 9 ≤ 13) (h3967 : b 16 ≠ 6)
    (h3968 : b 16 ≠ 7) (branchEq : C 10 = 16) : False := by
  have h6715 : 16 ≤ C 10 := branchEq.ge
  have h6725 : b 10 ≠ 6 := R.capNe (x:=10) (v:=6) h17 h3587 h6715
  have h6726 : b 10 ≠ 7 := R.capNe (x:=10) (v:=7) h13 h69 h6715
  have h6727 : 8 ≤ b 10 := a51 (b 10) h3063 h6725 h6726
  rcases a22 (b 9) h3057 h39 with hcase | hcase | hcase
  · exact N52 (R:=R) h1 h4 h5 h6 h7 h9 h13 h33 h35 h43 h45 h47 h49 h53 h57 h61 h63 h67 h69 h73 h74 h77 h78 h81 h82 h85 h89 h90 h93 h97 h101 h105 h109 h123 h125 h129 h133 h137 h141 h145 h149 h155 h165 h169 h173 h177 h206 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3546 h3560 h3586 h3587 h3608 h3899 h3900 h3920 h3947 h3957 h3967 h3968 h6715 h6727
  · exact N63 (R:=R) h1 h4 h5 h6 h7 h9 h13 h35 h45 h49 h53 h57 h61 h69 h73 h74 h77 h78 h81 h82 h85 h89 h90 h93 h97 h101 h105 h109 h206 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3560 h3586 h3587 h3957 h3967 h3968 h6715 h6727 hcase
  · exact N70 (R:=R) h9 h45 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h101 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3587 h3967 h3968 h6715 h6727 hcase

theorem N50 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h3004 : C 5 ≤ 5) (h3069 : 5 ≤ b 11) (h3546 : C 6 ≤ 7)
    (h3587 : C 16 ≤ 32) (h6415 : b 11 ≤ 7) (branchEq : C 11 = 19) : False := by
  have h6699 : 19 ≤ C 11 := branchEq.ge
  have h6711 : b 11 ≠ 5 := R.capNe (x:=11) (v:=5) h3546 h3587 h6699
  have h6712 : b 11 ≠ 6 := R.capNe (x:=11) (v:=6) h3004 h69 h6699
  have h6713 : b 11 ≠ 7 := R.capNe (x:=11) (v:=7) h17 h73 h6699
  have h6714 : False := a31 (b 11) h3069 h6415 h6711 h6712 h6713
  exact h6714

theorem N49 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3004 : C 5 ≤ 5) (h3069 : 5 ≤ b 11) (h3546 : C 6 ≤ 7) (h3587 : C 16 ≤ 32) (h5772 : b 18 ≤ 6)
    (h6415 : b 11 ≤ 7) (branchEq : C 11 = 18) : False := by
  have h6675 : 18 ≤ C 11 := branchEq.ge
  have h6687 : b 11 ≠ 5 := R.capNe (x:=11) (v:=5) h3546 h3587 h6675
  have h6688 : b 11 ≠ 6 := R.capNe (x:=11) (v:=6) h3004 h69 h6675
  have h6689 : 7 ≤ b 11 := a30 (b 11) h3069 h6687 h6688
  have h6690 : b 11 = 7 := le_antisymm h6415 h6689
  have h6691 : 39 ≤ C 18 := R.capLoRight (x:=11) (v:=7) h6690 h6675 h17
  have h6692 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h6691
  have h6693 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h6691
  have h6694 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h6691
  have h6695 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h6691
  have h6696 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h6691
  have h6697 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h6691
  have h6698 : False := a14 (b 18) h74 h5772 h6692 h6693 h6694 h6695 h6696 h6697
  exact h6698

theorem N48 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h33 : C 8 ≤ 12) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h3074 : 4 ≤ b 12) (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9)
    (h3587 : C 16 ≤ 32) (h6514 : b 12 ≤ 6) (branchEq : C 12 = 21) : False := by
  have h6659 : 21 ≤ C 12 := branchEq.ge
  have h6671 : b 12 ≠ 4 := R.capNe (x:=12) (v:=4) h33 h3587 h6659
  have h6672 : b 12 ≠ 5 := R.capNe (x:=12) (v:=5) h3560 h69 h6659
  have h6673 : b 12 ≠ 6 := R.capNe (x:=12) (v:=6) h3546 h73 h6659
  have h6674 : False := a28 (b 12) h3074 h6514 h6671 h6672 h6673
  exact h6674

theorem N47 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h57 : C 14 ≤ 27) (h70 : 1 ≤ b 17) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h6461 : b 17 ≠ 2) (h6492 : b 17 ≠ 3) (branchEq : b 16 = 2) : False := by
  have h6570 : 2 ≤ b 16 := branchEq.ge
  have h6571 : b 16 ≤ 2 := branchEq.le
  have h6572 : b 17 ≤ 3 := R.lipHiForward (x:=16) h6571
  have h6574 : b 17 ≤ 1 := a25 (b 17) h6572 h6461 h6492
  have h6575 : b 18 ≤ 2 := R.lipHiForward (x:=17) h6574
  have h6651 : b 16 = 2 := le_antisymm h6571 h6570
  have h6653 : 39 ≤ C 18 := R.capLoRight (x:=16) (v:=2) h6651 h3586 h57
  have h6654 : b 17 = 1 := le_antisymm h6574 h70
  have h6655 : C 17 ≤ 35 := R.capHi (x:=17) (v:=1) h6654 h3587 h73
  have h6656 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h6655 h77 h6653
  have h6657 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h6653
  have h6658 : False := a26 (b 18) h74 h6575 h6656 h6657
  exact h6658

theorem N46 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h6461 : b 17 ≠ 2) (h6468 : b 17 ≤ 4)
    (h6472 : b 19 ≤ 6) (h6492 : b 17 ≠ 3) (branchEq : b 16 = 3) : False := by
  have h6536 : 3 ≤ b 16 := branchEq.ge
  have h6537 : b 16 ≤ 3 := branchEq.le
  have h6540 : 2 ≤ b 17 := R.lipLoForward (x:=16) h6536
  have h6542 : 4 ≤ b 17 := a23 (b 17) h6540 h6461 h6492
  have h6543 : 3 ≤ b 18 := R.lipLoForward (x:=17) h6542
  have h6546 : 2 ≤ b 19 := R.lipLoForward (x:=18) h6543
  have h6558 : b 16 = 3 := le_antisymm h6537 h6536
  have h6560 : 42 ≤ C 19 := R.capLoRight (x:=16) (v:=3) h6558 h3586 h53
  have h6561 : b 17 = 4 := le_antisymm h6468 h6542
  have h6562 : C 17 ≤ 35 := R.capHi (x:=17) (v:=4) h6561 h53 h85
  have h6564 : b 19 ≠ 2 := R.capNe (x:=19) (v:=2) h6562 h85 h6560
  have h6565 : b 19 ≠ 3 := R.capNe (x:=19) (v:=3) h3587 h89 h6560
  have h6566 : b 19 ≠ 4 := R.capNe (x:=19) (v:=4) h61 h93 h6560
  have h6567 : b 19 ≠ 5 := R.capNe (x:=19) (v:=5) h57 h97 h6560
  have h6568 : b 19 ≠ 6 := R.capNe (x:=19) (v:=6) h53 h101 h6560
  have h6569 : False := a24 (b 19) h6546 h6472 h6564 h6565 h6566 h6567 h6568
  exact h6569

theorem N45 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h70 : 1 ≤ b 17) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18)
    (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58)
    (h101 : C 25 ≤ 60) (h3575 : 2 ≤ b 16) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h6451 : b 16 ≤ 3) (h6461 : b 17 ≠ 2)
    (h6468 : b 17 ≤ 4) (h6472 : b 19 ≤ 6) (h6492 : b 17 ≠ 3) : False := by
  rcases a27 (b 16) h3575 h6451 with hcase | hcase
  · exact N46 (R:=R) h53 h57 h61 h85 h89 h93 h97 h101 h3586 h3587 h6461 h6468 h6472 h6492 hcase
  · exact N47 (R:=R) h57 h70 h73 h74 h77 h81 h3586 h3587 h6461 h6492 hcase

theorem N44 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h70 : 1 ≤ b 17) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8)
    (h3074 : 4 ≤ b 12) (h3091 : 28 ≤ C 15) (h3111 : 20 ≤ C 12) (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9) (h3575 : 2 ≤ b 16)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3977 : 15 ≤ C 10) (h5758 : b 16 ≤ 4) (h5917 : b 15 ≤ 4) (branchEq : C 11 = 17) : False := by
  have h6436 : C 11 ≤ 17 := branchEq.le
  have h6437 : C 12 ≤ 21 := R.curvHiRight (x:=11) h6436 h3977
  have h6448 : b 15 ≠ 4 := R.capNe (x:=15) (v:=4) h6436 h77 h3091
  have h6449 : b 15 ≤ 3 := a10 (b 15) h5917 h6448
  have h6450 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h6437 h81 h3586
  have h6451 : b 16 ≤ 3 := a10 (b 16) h5758 h6450
  have h6460 : 35 ≤ C 17 := R.winLoNext (x:=8) (y:=16) h3010 h35 h3575 h6451 h3586 h206 h3560
  have h6461 : b 17 ≠ 2 := R.winNeY (x:=8) (y:=17) (v:=2) h3010 h35 h73 h6460 h206 h3560
  have h6466 : b 14 ≤ 4 := R.lipHiBack (x:=14) h6449
  have h6468 : b 17 ≤ 4 := R.lipHiForward (x:=16) h6451
  have h6470 : b 18 ≤ 5 := R.lipHiForward (x:=17) h6468
  have h6472 : b 19 ≤ 6 := R.lipHiForward (x:=18) h6470
  have h6492 : b 17 ≠ 3 := R.capNe (x:=17) (v:=3) h57 h81 h6460
  have h6504 : b 13 ≤ 5 := R.lipHiBack (x:=13) h6466
  have h6514 : b 12 ≤ 6 := R.lipHiBack (x:=12) h6504
  rcases a29 (C 12) h3111 h6437 with hcase | hcase
  · exact N45 (R:=R) h53 h57 h61 h70 h73 h74 h77 h81 h85 h89 h93 h97 h101 h3575 h3586 h3587 h6451 h6461 h6468 h6472 h6492
  · exact N48 (R:=R) h33 h69 h73 h3074 h3546 h3560 h3587 h6514 hcase

theorem N43 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h70 : 1 ≤ b 17) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60)
    (h206 : 12 ≤ C 8) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8) (h3069 : 5 ≤ b 11) (h3074 : 4 ≤ b 12) (h3091 : 28 ≤ C 15)
    (h3111 : 20 ≤ C 12) (h3132 : 17 ≤ C 11) (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9) (h3575 : 2 ≤ b 16) (h3586 : 32 ≤ C 16)
    (h3587 : C 16 ≤ 32) (h3977 : 15 ≤ C 10) (h3979 : C 11 ≤ 19) (h5758 : b 16 ≤ 4) (h5772 : b 18 ≤ 6) (h5917 : b 15 ≤ 4)
    (branchEq : b 10 = 6) : False := by
  have h6414 : b 10 ≤ 6 := branchEq.le
  have h6415 : b 11 ≤ 7 := R.lipHiForward (x:=10) h6414
  rcases a32 (C 11) h3132 h3979 with hcase | hcase | hcase
  · exact N44 (R:=R) h33 h35 h53 h57 h61 h69 h70 h73 h74 h77 h81 h85 h89 h93 h97 h101 h206 h3010 h3074 h3091 h3111 h3546 h3560 h3575 h3586 h3587 h3977 h5758 h5917 hcase
  · exact N49 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3004 h3069 h3546 h3587 h5772 h6415 hcase
  · exact N50 (R:=R) h17 h69 h73 h3004 h3069 h3546 h3587 h6415 hcase

theorem N42 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h5962 : b 11 ≤ 8) (h6281 : 7 ≤ b 11)
    (branchEq : C 11 = 19) : False := by
  have h6398 : 19 ≤ C 11 := branchEq.ge
  have h6410 : b 11 ≠ 8 := R.capNe (x:=11) (v:=8) h13 h77 h6398
  have h6411 : b 11 ≠ 7 := R.capNe (x:=11) (v:=7) h17 h73 h6398
  have h6412 : False := a19 (b 11) h6281 h5962 h6411 h6410
  exact h6412

theorem N41 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3587 : C 16 ≤ 32) (h5772 : b 18 ≤ 6) (h6314 : 18 ≤ C 11) (branchEq : b 11 = 7) : False := by
  have h6377 : 7 ≤ b 11 := branchEq.ge
  have h6378 : b 11 ≤ 7 := branchEq.le
  have h6389 : b 11 = 7 := le_antisymm h6378 h6377
  have h6390 : 39 ≤ C 18 := R.capLoRight (x:=11) (v:=7) h6389 h6314 h17
  have h6391 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h6390
  have h6392 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h6390
  have h6393 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h6390
  have h6394 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h6390
  have h6395 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h6390
  have h6396 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h6390
  have h6397 : False := a14 (b 18) h74 h5772 h6391 h6392 h6393 h6394 h6395 h6396
  exact h6397

theorem N40 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h5758 : b 16 ≤ 4)
    (h5941 : b 13 ≤ 6) (h5953 : b 12 ≤ 7) (branchEq : b 11 = 8) : False := by
  have h6334 : 8 ≤ b 11 := branchEq.ge
  have h6336 : 7 ≤ b 12 := R.lipLoForward (x:=11) h6334
  have h6338 : 6 ≤ b 13 := R.lipLoForward (x:=12) h6336
  have h6340 : 5 ≤ b 14 := R.lipLoForward (x:=13) h6338
  have h6342 : 4 ≤ b 15 := R.lipLoForward (x:=14) h6340
  have h6344 : 3 ≤ b 16 := R.lipLoForward (x:=15) h6342
  have h6366 : b 12 = 7 := le_antisymm h5953 h6336
  have h6367 : C 12 ≤ 20 := R.capHi (x:=12) (v:=7) h6366 h3004 h77
  have h6368 : b 13 = 6 := le_antisymm h5941 h6338
  have h6369 : C 13 ≤ 22 := R.capHi (x:=13) (v:=6) h6368 h3560 h77
  have h6374 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h6369 h77 h3586
  have h6375 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h6367 h81 h3586
  have h6376 : False := a9 (b 16) h6344 h5758 h6374 h6375
  exact h6376

theorem N39 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h5758 : b 16 ≤ 4)
    (h5772 : b 18 ≤ 6) (h5941 : b 13 ≤ 6) (h5953 : b 12 ≤ 7) (h5962 : b 11 ≤ 8) (h6281 : 7 ≤ b 11) (branchEq : C 11 = 18) : False := by
  have h6314 : 18 ≤ C 11 := branchEq.ge
  rcases a17 (b 11) h6281 h5962 with hcase | hcase
  · exact N40 (R:=R) h77 h81 h3004 h3560 h3586 h5758 h5941 h5953 hcase
  · exact N41 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3587 h5772 h6314 hcase

theorem N38 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25)
    (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h196 : 1 ≤ C 2)
    (h198 : 2 ≤ b 2) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3977 : 15 ≤ C 10)
    (h3979 : C 11 ≤ 19) (h5758 : b 16 ≤ 4) (h5772 : b 18 ≤ 6) (h5941 : b 13 ≤ 6) (h5953 : b 12 ≤ 7) (h5962 : b 11 ≤ 8)
    (branchEq : b 10 = 7) : False := by
  have h6242 : 7 ≤ b 10 := branchEq.ge
  have h6243 : b 10 ≤ 7 := branchEq.le
  have h6244 : 6 ≤ b 11 := R.lipLoForward (x:=10) h6242
  have h6274 : 18 ≤ C 11 := R.winLoNext (x:=2) (y:=10) h198 h11 h6242 h6243 h3977 h196 h5
  have h6280 : b 11 ≠ 6 := R.capNe (x:=11) (v:=6) h3004 h69 h6274
  have h6281 : 7 ≤ b 11 := a20 (b 11) h6244 h6280
  rcases a21 (C 11) h6274 h3979 with hcase | hcase
  · exact N39 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3004 h3560 h3586 h3587 h5758 h5772 h5941 h5953 h5962 h6281 hcase
  · exact N42 (R:=R) h13 h17 h73 h77 h5962 h6281 hcase

theorem N37 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3587 : C 16 ≤ 32) (h5772 : b 18 ≤ 6) (h6108 : 7 ≤ b 11) (h6109 : b 11 ≤ 7) (branchEq : C 11 = 18) : False := by
  have h6221 : 18 ≤ C 11 := branchEq.ge
  have h6233 : b 11 = 7 := le_antisymm h6109 h6108
  have h6234 : 39 ≤ C 18 := R.capLoRight (x:=11) (v:=7) h6233 h6221 h17
  have h6235 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h6234
  have h6236 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h6234
  have h6237 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h6234
  have h6238 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h6234
  have h6239 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h6234
  have h6240 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h6234
  have h6241 : False := a14 (b 18) h74 h5772 h6235 h6236 h6237 h6238 h6239 h6240
  exact h6241

theorem N36 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h53 : C 13 ≤ 25) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h3084 : 25 ≤ C 14) (h3091 : 28 ≤ C 15) (h3575 : 2 ≤ b 16)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3977 : 15 ≤ C 10) (h3978 : C 10 ≤ 15) (h5758 : b 16 ≤ 4) (h5772 : b 18 ≤ 6)
    (h5917 : b 15 ≤ 4) (h6008 : 4 ≤ b 14) (h6011 : 3 ≤ b 15) (branchEq : C 11 = 17) : False := by
  have h6131 : C 11 ≤ 17 := branchEq.le
  have h6132 : C 12 ≤ 21 := R.curvHiRight (x:=11) h6131 h3977
  have h6144 : b 15 ≠ 4 := R.capNe (x:=15) (v:=4) h6131 h77 h3091
  have h6145 : b 15 ≤ 3 := a10 (b 15) h5917 h6144
  have h6146 : b 15 = 3 := le_antisymm h6145 h6011
  have h6147 : C 15 ≤ 28 := R.capHi (x:=15) (v:=3) h6146 h6132 h73
  have h6148 : 38 ≤ C 18 := R.capLoRight (x:=15) (v:=3) h6146 h3091 h6132
  have h6149 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h6132 h81 h3586
  have h6150 : b 16 ≤ 3 := a10 (b 16) h5758 h6149
  have h6151 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h6148
  have h6152 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h6147 h85 h6148
  have h6153 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h6132 h97 h6148
  have h6154 : b 18 ≤ 5 := a11 (b 18) h5772 h6153
  have h6168 : b 18 ≠ 1 := R.winNeY (x:=16) (y:=18) (v:=1) h3575 h6150 h77 h6148 h3586 h6147
  have h6169 : 4 ≤ b 18 := a12 (b 18) h74 h6168 h6151 h6152
  have h6174 : b 14 ≤ 4 := R.lipHiBack (x:=14) h6145
  have h6205 : b 14 = 4 := le_antisymm h6174 h6008
  have h6206 : C 14 ≤ 25 := R.capHi (x:=14) (v:=4) h6205 h3978 h73
  have h6207 : 39 ≤ C 18 := R.capLoRight (x:=14) (v:=4) h6205 h3084 h3978
  have h6218 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h6206 h89 h6207
  have h6219 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h6207
  have h6220 : False := a13 (b 18) h6169 h6154 h6218 h6219
  exact h6220

end OddIntervalColoring.Replay45H135
