import Dec2026Bounds.OddIntervalColoring.Replay45H135Bounds
import Dec2026Bounds.OddIntervalColoring.Replay45H135Block09


namespace OddIntervalColoring.Replay45H135

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N161 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h15 : b 3 ≤ 3) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h102 : 1 ≤ b 25) (h103 : b 25 ≤ 20)
    (h107 : b 26 ≤ 19) (h121 : C 30 ≤ 75) (h125 : C 31 ≤ 78) (h143 : b 35 ≤ 10) (h181 : C 45 ≤ 135) (h214 : 2 ≤ C 3)
    (h247 : 3 ≤ b 3) (h3560 : C 7 ≤ 9) (h3882 : C 29 ≤ 71) (h13574 : 92 ≤ C 35) (h13587 : 10 ≤ b 35) (h13592 : b 25 ≠ 10)
    (h13608 : b 25 ≠ 4) (h13609 : b 25 ≠ 5) (h13610 : b 25 ≠ 6) (h13611 : b 25 ≠ 7) (h13612 : b 25 ≠ 8) (h13613 : b 25 ≠ 9)
    (h13614 : b 25 ≠ 11) (h13615 : b 25 ≠ 12) (h13616 : b 25 ≠ 13) (h13617 : b 25 ≠ 14) (h13618 : b 25 ≠ 15) (h13619 : b 25 ≠ 16)
    (h13620 : b 25 ≠ 17) (h13621 : b 25 ≠ 18) (h13622 : b 25 ≠ 19) (h13720 : 2 ≤ b 27) (h20864 : 60 ≤ C 25) (h20865 : C 25 ≤ 60)
    (h20875 : b 25 ≠ 3) (branchEq : C 36 = 95) : False := by
  have h20894 : C 36 ≤ 95 := branchEq.le
  have h20914 : b 25 ≠ 1 := R.winNeX (x:=25) (y:=35) (v:=1) h13587 h143 h20894 h13574 h20864 h97
  have h20915 : 2 ≤ b 25 := a41 (b 25) h102 h20914
  rcases a74 (b 25) h20915 h103 h20875 h13608 h13609 h13610 h13611 h13612 h13613 h13592 h13614 h13615 h13616 h13617 h13618 h13619 h13620 h13621 h13622 with hcase | hcase
  · exact N162 (R:=R) h9 h15 h107 h181 h214 h247 h3560 h20864 hcase
  · exact N163 (R:=R) h93 h97 h121 h125 h3882 h13720 h20864 h20865 hcase

theorem N160 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h15 : b 3 ≤ 3) (h33 : C 8 ≤ 12) (h37 : C 9 ≤ 15) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h102 : 1 ≤ b 25) (h103 : b 25 ≤ 20) (h105 : C 26 ≤ 63) (h107 : b 26 ≤ 19)
    (h113 : C 28 ≤ 69) (h121 : C 30 ≤ 75) (h125 : C 31 ≤ 78) (h143 : b 35 ≤ 10) (h145 : C 36 ≤ 96) (h147 : b 36 ≤ 9)
    (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129) (h181 : C 45 ≤ 135) (h214 : 2 ≤ C 3)
    (h247 : 3 ≤ b 3) (h296 : 99 ≤ C 37) (h3560 : C 7 ≤ 9) (h3600 : 8 ≤ b 37) (h3601 : b 37 ≤ 8) (h3608 : 7 ≤ b 38)
    (h3882 : C 29 ≤ 71) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h13574 : 92 ≤ C 35) (h13580 : 95 ≤ C 36)
    (h13587 : 10 ≤ b 35) (h13592 : b 25 ≠ 10) (h13606 : 9 ≤ b 36) (h13608 : b 25 ≠ 4) (h13609 : b 25 ≠ 5) (h13610 : b 25 ≠ 6)
    (h13611 : b 25 ≠ 7) (h13612 : b 25 ≠ 8) (h13613 : b 25 ≠ 9) (h13614 : b 25 ≠ 11) (h13615 : b 25 ≠ 12) (h13616 : b 25 ≠ 13)
    (h13617 : b 25 ≠ 14) (h13618 : b 25 ≠ 15) (h13619 : b 25 ≠ 16) (h13620 : b 25 ≠ 17) (h13621 : b 25 ≠ 18) (h13622 : b 25 ≠ 19)
    (h13636 : b 26 ≠ 6) (h13637 : b 26 ≠ 7) (h13638 : b 26 ≠ 8) (h13639 : b 26 ≠ 9) (h13640 : b 26 ≠ 10) (h13641 : b 26 ≠ 11)
    (h13642 : b 26 ≠ 12) (h13643 : b 26 ≠ 13) (h13644 : b 26 ≠ 14) (h13645 : b 26 ≠ 15) (h13646 : b 26 ≠ 16) (h13720 : 2 ≤ b 27)
    (branchEq : C 25 = 60) : False := by
  have h20864 : 60 ≤ C 25 := branchEq.ge
  have h20865 : C 25 ≤ 60 := branchEq.le
  have h20875 : b 25 ≠ 3 := R.capNe (x:=25) (v:=3) h89 h113 h20864
  rcases a107 (C 36) h13580 h145 with hcase | hcase
  · exact N161 (R:=R) h9 h15 h93 h97 h102 h103 h107 h121 h125 h143 h181 h214 h247 h3560 h3882 h13574 h13587 h13592 h13608 h13609 h13610 h13611 h13612 h13613 h13614 h13615 h13616 h13617 h13618 h13619 h13620 h13621 h13622 h13720 h20864 h20865 h20875 hcase
  · exact N164 (R:=R) h9 h15 h33 h37 h85 h103 h105 h107 h125 h147 h149 h155 h173 h177 h181 h214 h247 h296 h3560 h3600 h3601 h3608 h3899 h3900 h3920 h13592 h13606 h13608 h13609 h13610 h13611 h13612 h13613 h13614 h13615 h13616 h13617 h13618 h13619 h13620 h13621 h13622 h13636 h13637 h13638 h13639 h13640 h13641 h13642 h13643 h13644 h13645 h13646 h13720 h20864 h20875 hcase

theorem N159 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h23 : b 5 ≤ 5) (h27 : b 6 ≤ 6) (h31 : b 7 ≤ 7) (h41 : C 10 ≤ 17) (h53 : C 13 ≤ 25)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h105 : C 26 ≤ 63) (h111 : b 27 ≤ 18) (h113 : C 28 ≤ 69) (h115 : b 28 ≤ 17)
    (h133 : C 33 ≤ 86) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h147 : b 36 ≤ 9) (h155 : b 38 ≤ 7) (h173 : C 43 ≤ 124)
    (h177 : C 44 ≤ 129) (h181 : C 45 ≤ 135) (h296 : 99 ≤ C 37) (h3003 : 5 ≤ C 5) (h3004 : C 5 ≤ 5) (h3051 : 7 ≤ b 7)
    (h3105 : 6 ≤ b 6) (h3127 : 5 ≤ b 5) (h3545 : 7 ≤ C 6) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3600 : 8 ≤ b 37)
    (h3601 : b 37 ≤ 8) (h3608 : 7 ≤ b 38) (h3881 : 71 ≤ C 29) (h3882 : C 29 ≤ 71) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102)
    (h3920 : C 39 ≤ 106) (h13606 : 9 ≤ b 36) (h13647 : b 27 ≠ 8) (h13648 : b 27 ≠ 9) (h13649 : b 27 ≠ 10) (h13650 : b 27 ≠ 11)
    (h13651 : b 27 ≠ 12) (h13652 : b 27 ≠ 13) (h13653 : b 27 ≠ 14) (h13654 : b 27 ≠ 15) (h13655 : b 28 ≠ 8) (h13656 : b 28 ≠ 9)
    (h13657 : b 28 ≠ 10) (h13658 : b 28 ≠ 11) (h13659 : b 28 ≠ 12) (h13660 : b 28 ≠ 13) (h13661 : b 28 ≠ 14) (h13782 : 3 ≤ b 27)
    (branchEq : C 36 = 96) : False := by
  have h20800 : 96 ≤ C 36 := branchEq.ge
  have h20811 : b 36 = 9 := le_antisymm h147 h13606
  have h20812 : 66 ≤ C 27 := R.capLoLeft (x:=36) (v:=9) h20811 h20800 h181
  have h20821 : b 27 ≠ 16 := R.winNeY (x:=6) (y:=27) (v:=16) h3105 h27 h113 h20812 h3545 h3004
  have h20824 : b 27 ≠ 3 := R.winNeX (x:=27) (y:=37) (v:=3) h3600 h3601 h3900 h296 h20812 h105
  have h20825 : b 27 ≠ 4 := R.winNeX (x:=27) (y:=37) (v:=4) h3600 h3601 h3900 h296 h20812 h105
  have h20826 : 5 ≤ b 27 := a103 (b 27) h13782 h20824 h20825
  have h20827 : b 27 ≠ 5 := R.winNeX (x:=27) (y:=38) (v:=5) h3608 h155 h3920 h3899 h20812 h105
  have h20828 : 6 ≤ b 27 := a0 (b 27) h20826 h20827
  have h20830 : 68 ≤ C 28 := R.curvLo (x:=28) h20812 h3881
  have h20843 : b 27 ≠ 17 := R.capNe (x:=27) (v:=17) h41 h177 h20812
  have h20844 : b 27 ≠ 6 := R.capNe (x:=27) (v:=6) h85 h133 h20812
  have h20845 : b 27 ≠ 7 := R.capNe (x:=27) (v:=7) h81 h137 h20812
  have h20846 : 18 ≤ b 27 := a104 (b 27) h20828 h20844 h20845 h13647 h13648 h13649 h13650 h13651 h13652 h13653 h13654 h20821 h20843
  have h20849 : b 28 ≠ 7 := R.capNe (x:=28) (v:=7) h85 h141 h20830
  have h20850 : b 28 ≠ 15 := R.capNe (x:=28) (v:=15) h53 h173 h20830
  have h20851 : 69 ≤ C 28 := R.winLoNext (x:=5) (y:=27) h3127 h23 h20846 h111 h20812 h3003 h17
  have h20852 : b 28 ≠ 17 := R.winNeY (x:=6) (y:=28) (v:=17) h3105 h27 h3882 h20851 h3545 h3004
  have h20853 : b 28 ≤ 16 := a83 (b 28) h115 h20852
  have h20854 : b 28 ≠ 16 := R.winNeY (x:=7) (y:=28) (v:=16) h3051 h31 h3882 h20851 h3559 h3546
  have h20855 : b 28 ≤ 6 := a105 (b 28) h20853 h20849 h13655 h13656 h13657 h13658 h13659 h13660 h13661 h20850 h20854
  have h20860 : 17 ≤ b 28 := R.lipLoForward (x:=27) h20846
  have h20863 : False := a106 (b 28) h20860 h20855
  exact h20863

theorem N158 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h33 : C 8 ≤ 12)
    (h39 : b 9 ≤ 9) (h41 : C 10 ≤ 17) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h74 : 1 ≤ b 18) (h75 : b 18 ≤ 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45)
    (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66)
    (h113 : C 28 ≤ 69) (h121 : C 30 ≤ 75) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 82) (h133 : C 33 ≤ 86) (h137 : C 34 ≤ 90)
    (h141 : C 35 ≤ 92) (h3004 : C 5 ≤ 5) (h3057 : 7 ≤ b 9) (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9) (h3587 : C 16 ≤ 32)
    (h3882 : C 29 ≤ 71) (h13758 : C 25 ≤ 59) (h13787 : C 36 ≤ 95) (branchEq : C 9 = 15) : False := by
  have h20766 : 15 ≤ C 9 := branchEq.ge
  have h20767 : C 9 ≤ 15 := branchEq.le
  have h20776 : b 9 ≠ 8 := R.capNe (x:=9) (v:=8) h5 h69 h20766
  have h20777 : b 9 ≠ 7 := R.capNe (x:=9) (v:=7) h9 h3587 h20766
  have h20778 : 9 ≤ b 9 := a79 (b 9) h3057 h20777 h20776
  have h20779 : b 9 = 9 := le_antisymm h39 h20778
  have h20780 : 39 ≤ C 18 := R.capLoRight (x:=9) (v:=9) h20779 h20766 h1
  have h20781 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h20780
  have h20782 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h20780
  have h20783 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h20780
  have h20784 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h20780
  have h20785 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h20780
  have h20786 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h20780
  have h20787 : b 18 ≠ 7 := R.capNe (x:=18) (v:=7) h45 h13758 h20780
  have h20788 : b 18 ≠ 8 := R.capNe (x:=18) (v:=8) h41 h105 h20780
  have h20789 : b 18 ≠ 9 := R.capNe (x:=18) (v:=9) h20767 h109 h20780
  have h20790 : b 18 ≠ 10 := R.capNe (x:=18) (v:=10) h33 h113 h20780
  have h20791 : b 18 ≠ 11 := R.capNe (x:=18) (v:=11) h3560 h3882 h20780
  have h20792 : b 18 ≠ 12 := R.capNe (x:=18) (v:=12) h3546 h121 h20780
  have h20793 : b 18 ≠ 13 := R.capNe (x:=18) (v:=13) h3004 h125 h20780
  have h20794 : b 18 ≠ 14 := R.capNe (x:=18) (v:=14) h17 h129 h20780
  have h20795 : b 18 ≠ 15 := R.capNe (x:=18) (v:=15) h13 h133 h20780
  have h20796 : b 18 ≠ 16 := R.capNe (x:=18) (v:=16) h9 h137 h20780
  have h20797 : b 18 ≠ 17 := R.capNe (x:=18) (v:=17) h5 h141 h20780
  have h20798 : b 18 ≠ 18 := R.capNe (x:=18) (v:=18) h1 h13787 h20780
  have h20799 : False := a102 (b 18) h74 h75 h20781 h20782 h20783 h20784 h20785 h20786 h20787 h20788 h20789 h20790 h20791 h20792 h20793 h20794 h20795 h20796 h20797 h20798
  exact h20799

theorem N157 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h41 : C 10 ≤ 17) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h61 : C 15 ≤ 30) (h70 : 1 ≤ b 17) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3587 : C 16 ≤ 32)
    (h16954 : 14 ≤ C 9) (h16966 : b 16 ≠ 7) (branchEq : b 9 = 8) : False := by
  have h20600 : 8 ≤ b 9 := branchEq.ge
  have h20601 : b 9 ≤ 8 := branchEq.le
  have h20602 : b 10 ≤ 9 := R.lipHiForward (x:=9) h20601
  have h20604 : b 11 ≤ 10 := R.lipHiForward (x:=10) h20602
  have h20606 : b 12 ≤ 11 := R.lipHiForward (x:=11) h20604
  have h20608 : b 13 ≤ 12 := R.lipHiForward (x:=12) h20606
  have h20610 : b 14 ≤ 13 := R.lipHiForward (x:=13) h20608
  have h20612 : b 15 ≤ 14 := R.lipHiForward (x:=14) h20610
  have h20614 : b 16 ≤ 15 := R.lipHiForward (x:=15) h20612
  have h20616 : b 16 ≤ 6 := a70 (b 16) h20614 h16966 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h20617 : b 17 ≤ 7 := R.lipHiForward (x:=16) h20616
  have h20756 : b 9 = 8 := le_antisymm h20601 h20600
  have h20757 : 36 ≤ C 17 := R.capLoRight (x:=9) (v:=8) h20756 h16954 h5
  have h20758 : b 17 ≠ 1 := R.capNe (x:=17) (v:=1) h3587 h73 h20757
  have h20759 : b 17 ≠ 2 := R.capNe (x:=17) (v:=2) h61 h77 h20757
  have h20760 : b 17 ≠ 3 := R.capNe (x:=17) (v:=3) h57 h81 h20757
  have h20761 : b 17 ≠ 4 := R.capNe (x:=17) (v:=4) h53 h85 h20757
  have h20762 : b 17 ≠ 5 := R.capNe (x:=17) (v:=5) h49 h89 h20757
  have h20763 : b 17 ≠ 6 := R.capNe (x:=17) (v:=6) h45 h93 h20757
  have h20764 : b 17 ≠ 7 := R.capNe (x:=17) (v:=7) h41 h97 h20757
  have h20765 : False := a49 (b 17) h70 h20617 h20758 h20759 h20760 h20761 h20762 h20763 h20764
  exact h20765

theorem N156 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58)
    (h105 : C 26 ≤ 63) (h13758 : C 25 ≤ 59) (h20247 : 45 ≤ C 20) (h20248 : C 20 ≤ 45) (branchEq : b 20 = 2) : False := by
  have h20460 : 2 ≤ b 20 := branchEq.ge
  have h20461 : b 20 ≤ 2 := branchEq.le
  have h20467 : b 21 ≤ 3 := R.lipHiForward (x:=20) h20461
  have h20484 : b 22 ≤ 4 := R.lipHiForward (x:=21) h20467
  have h20592 : b 20 = 2 := le_antisymm h20461 h20460
  have h20594 : 53 ≤ C 22 := R.capLoRight (x:=20) (v:=2) h20592 h20247 h73
  have h20595 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h20594
  have h20596 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h20248 h97 h20594
  have h20597 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h13758 h20594
  have h20598 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h20594
  have h20599 : False := a73 (b 22) h90 h20484 h20595 h20596 h20597 h20598
  exact h20599

theorem N155 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h19 : b 4 ≤ 4) (h103 : b 25 ≤ 20) (h107 : b 26 ≤ 19)
    (h111 : b 27 ≤ 18) (h181 : C 45 ≤ 135) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h214 : 2 ≤ C 3) (h247 : 3 ≤ b 3)
    (h13618 : b 25 ≠ 15) (h13619 : b 25 ≠ 16) (h13620 : b 25 ≠ 17) (h13621 : b 25 ≠ 18) (h13622 : b 25 ≠ 19) (h13757 : 59 ≤ C 25)
    (h16955 : C 9 ≤ 14) (branchEq : b 20 = 20) : False := by
  have h20280 : 20 ≤ b 20 := branchEq.ge
  have h20289 : 19 ≤ b 21 := R.lipLoForward (x:=20) h20280
  have h20306 : 18 ≤ b 22 := R.lipLoForward (x:=21) h20289
  have h20324 : 17 ≤ b 23 := R.lipLoForward (x:=22) h20306
  have h20341 : 16 ≤ b 24 := R.lipLoForward (x:=23) h20324
  have h20355 : 15 ≤ b 25 := R.lipLoForward (x:=24) h20341
  have h20359 : 20 ≤ b 25 := a100 (b 25) h20355 h13618 h13619 h13620 h13621 h13622
  have h20360 : 19 ≤ b 26 := R.lipLoForward (x:=25) h20359
  have h20365 : 18 ≤ b 27 := R.lipLoForward (x:=26) h20360
  have h20434 : b 27 = 18 := le_antisymm h111 h20365
  have h20435 : C 27 ≤ 65 := R.capHi (x:=27) (v:=18) h20434 h16955 h181
  have h20458 : 62 ≤ C 26 := R.winLoNext (x:=3) (y:=25) h247 h15 h20359 h103 h13757 h214 h9
  have h20459 : False := R.winFalse (x:=4) (y:=26) h204 h19 h20360 h107 h20435 h20458 h200 h13
  exact h20459

theorem N154 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h19 : b 4 ≤ 4) (h43 : b 10 ≤ 10) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h82 : 1 ≤ b 20) (h83 : b 20 ≤ 20) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h103 : b 25 ≤ 20) (h105 : C 26 ≤ 63) (h107 : b 26 ≤ 19) (h111 : b 27 ≤ 18)
    (h181 : C 45 ≤ 135) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h214 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h13618 : b 25 ≠ 15)
    (h13619 : b 25 ≠ 16) (h13620 : b 25 ≠ 17) (h13621 : b 25 ≠ 18) (h13622 : b 25 ≠ 19) (h13757 : 59 ≤ C 25) (h13758 : C 25 ≤ 59)
    (h16955 : C 9 ≤ 14) (h19389 : 17 ≤ C 10) (h19403 : 10 ≤ b 10) (h19406 : b 20 ≠ 4) (h19407 : b 20 ≠ 5) (h19408 : b 20 ≠ 6)
    (h19409 : b 20 ≠ 7) (h19410 : b 20 ≠ 8) (h19411 : b 20 ≠ 9) (h19412 : b 20 ≠ 10) (h19413 : b 20 ≠ 11) (h19414 : b 20 ≠ 12)
    (h19415 : b 20 ≠ 13) (h19416 : b 20 ≠ 14) (h19417 : b 20 ≠ 15) (h19418 : b 20 ≠ 16) (h19419 : b 20 ≠ 17) (h19420 : b 20 ≠ 18)
    (h19421 : b 20 ≠ 19) (branchEq : C 20 = 45) : False := by
  have h20247 : 45 ≤ C 20 := branchEq.ge
  have h20248 : C 20 ≤ 45 := branchEq.le
  have h20263 : b 20 ≠ 3 := R.capNe (x:=20) (v:=3) h69 h93 h20247
  have h20278 : b 20 ≠ 1 := R.winNeY (x:=10) (y:=20) (v:=1) h19403 h43 h85 h20247 h19389 h16955
  have h20279 : 2 ≤ b 20 := a41 (b 20) h82 h20278
  rcases a74 (b 20) h20279 h83 h20263 h19406 h19407 h19408 h19409 h19410 h19411 h19412 h19413 h19414 h19415 h19416 h19417 h19418 h19419 h19420 h19421 with hcase | hcase
  · exact N155 (R:=R) h9 h13 h15 h19 h103 h107 h111 h181 h200 h204 h214 h247 h13618 h13619 h13620 h13621 h13622 h13757 h16955 hcase
  · exact N156 (R:=R) h73 h77 h85 h90 h93 h97 h105 h13758 h20247 h20248 hcase

theorem N153 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3586 : 32 ≤ C 16)
    (h13758 : C 25 ≤ 59) (h16966 : b 16 ≠ 7) (h17014 : b 18 ≠ 7) (h17015 : b 18 ≠ 8) (h19390 : C 10 ≤ 17) (h19406 : b 20 ≠ 4)
    (h19407 : b 20 ≠ 5) (h19408 : b 20 ≠ 6) (h19460 : b 19 ≠ 6) (h19461 : b 19 ≠ 7) (h19480 : C 20 ≤ 44) (h19492 : 5 ≤ b 16)
    (branchEq : b 11 = 9) : False := by
  have h20079 : 9 ≤ b 11 := branchEq.ge
  have h20080 : b 11 ≤ 9 := branchEq.le
  have h20081 : b 12 ≤ 10 := R.lipHiForward (x:=11) h20080
  have h20084 : b 13 ≤ 11 := R.lipHiForward (x:=12) h20081
  have h20087 : b 14 ≤ 12 := R.lipHiForward (x:=13) h20084
  have h20090 : b 15 ≤ 13 := R.lipHiForward (x:=14) h20087
  have h20093 : b 16 ≤ 14 := R.lipHiForward (x:=15) h20090
  have h20095 : b 16 ≤ 6 := a71 (b 16) h20093 h16966 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h20096 : b 17 ≤ 7 := R.lipHiForward (x:=16) h20095
  have h20100 : b 18 ≤ 8 := R.lipHiForward (x:=17) h20096
  have h20104 : b 18 ≤ 6 := a101 (b 18) h20100 h17014 h17015
  have h20105 : b 19 ≤ 7 := R.lipHiForward (x:=18) h20104
  have h20108 : b 19 ≤ 5 := a89 (b 19) h20105 h19460 h19461
  have h20109 : b 20 ≤ 6 := R.lipHiForward (x:=19) h20108
  have h20111 : b 20 ≤ 3 := a68 (b 20) h20109 h19406 h19407 h19408
  have h20112 : b 21 ≤ 4 := R.lipHiForward (x:=20) h20111
  have h20130 : b 22 ≤ 5 := R.lipHiForward (x:=21) h20112
  have h20235 : b 11 = 9 := le_antisymm h20080 h20079
  have h20236 : C 11 ≤ 18 := R.capHi (x:=11) (v:=9) h20235 h9 h19480
  have h20237 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h20236 h85 h3586
  have h20238 : 6 ≤ b 16 := a0 (b 16) h19492 h20237
  have h20239 : b 16 = 6 := le_antisymm h20095 h20238
  have h20240 : 53 ≤ C 22 := R.capLoRight (x:=16) (v:=6) h20239 h3586 h19390
  have h20241 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h20240
  have h20242 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h19480 h97 h20240
  have h20243 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h13758 h20240
  have h20244 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h20240
  have h20245 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h20240
  have h20246 : False := a43 (b 22) h90 h20130 h20241 h20242 h20243 h20244 h20245
  exact h20246

theorem N152 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15)
    (h3586 : 32 ≤ C 16) (h13758 : C 25 ≤ 59) (h16966 : b 16 ≠ 7) (h17014 : b 18 ≠ 7) (h17015 : b 18 ≠ 8) (h19390 : C 10 ≤ 17)
    (h19406 : b 20 ≠ 4) (h19407 : b 20 ≠ 5) (h19408 : b 20 ≠ 6) (h19460 : b 19 ≠ 6) (h19461 : b 19 ≠ 7) (h19480 : C 20 ≤ 44)
    (h19492 : 5 ≤ b 16) (branchEq : b 11 = 10) : False := by
  have h19904 : 10 ≤ b 11 := branchEq.ge
  have h19905 : b 11 ≤ 10 := branchEq.le
  have h19908 : b 12 ≤ 11 := R.lipHiForward (x:=11) h19905
  have h19912 : b 13 ≤ 12 := R.lipHiForward (x:=12) h19908
  have h19916 : b 14 ≤ 13 := R.lipHiForward (x:=13) h19912
  have h19920 : b 15 ≤ 14 := R.lipHiForward (x:=14) h19916
  have h19922 : b 16 ≤ 15 := R.lipHiForward (x:=15) h19920
  have h19924 : b 16 ≤ 6 := a70 (b 16) h19922 h16966 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h19925 : b 17 ≤ 7 := R.lipHiForward (x:=16) h19924
  have h19929 : b 18 ≤ 8 := R.lipHiForward (x:=17) h19925
  have h19933 : b 18 ≤ 6 := a101 (b 18) h19929 h17014 h17015
  have h19934 : b 19 ≤ 7 := R.lipHiForward (x:=18) h19933
  have h19937 : b 19 ≤ 5 := a89 (b 19) h19934 h19460 h19461
  have h19938 : b 20 ≤ 6 := R.lipHiForward (x:=19) h19937
  have h19940 : b 20 ≤ 3 := a68 (b 20) h19938 h19406 h19407 h19408
  have h19941 : b 21 ≤ 4 := R.lipHiForward (x:=20) h19940
  have h19959 : b 22 ≤ 5 := R.lipHiForward (x:=21) h19941
  have h20064 : b 11 = 10 := le_antisymm h19905 h19904
  have h20065 : C 11 ≤ 19 := R.capHi (x:=11) (v:=10) h20064 h5 h85
  have h20067 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h20065 h85 h3586
  have h20068 : 6 ≤ b 16 := a0 (b 16) h19492 h20067
  have h20069 : b 16 = 6 := le_antisymm h19924 h20068
  have h20070 : 53 ≤ C 22 := R.capLoRight (x:=16) (v:=6) h20069 h3586 h19390
  have h20073 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h20070
  have h20074 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h19480 h97 h20070
  have h20075 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h13758 h20070
  have h20076 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h20070
  have h20077 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h20070
  have h20078 : False := a43 (b 22) h90 h19959 h20073 h20074 h20075 h20076 h20077
  exact h20078

theorem N151 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h3586 : 32 ≤ C 16) (h13758 : C 25 ≤ 59) (h17014 : b 18 ≠ 7)
    (h17015 : b 18 ≠ 8) (h19390 : C 10 ≤ 17) (h19406 : b 20 ≠ 4) (h19407 : b 20 ≠ 5) (h19408 : b 20 ≠ 6) (h19460 : b 19 ≠ 6)
    (h19461 : b 19 ≠ 7) (h19480 : C 20 ≤ 44) (branchEq : b 16 = 6) : False := by
  have h19760 : 6 ≤ b 16 := branchEq.ge
  have h19761 : b 16 ≤ 6 := branchEq.le
  have h19770 : b 17 ≤ 7 := R.lipHiForward (x:=16) h19761
  have h19774 : b 18 ≤ 8 := R.lipHiForward (x:=17) h19770
  have h19778 : b 18 ≤ 6 := a101 (b 18) h19774 h17014 h17015
  have h19779 : b 19 ≤ 7 := R.lipHiForward (x:=18) h19778
  have h19782 : b 19 ≤ 5 := a89 (b 19) h19779 h19460 h19461
  have h19783 : b 20 ≤ 6 := R.lipHiForward (x:=19) h19782
  have h19785 : b 20 ≤ 3 := a68 (b 20) h19783 h19406 h19407 h19408
  have h19786 : b 21 ≤ 4 := R.lipHiForward (x:=20) h19785
  have h19793 : b 22 ≤ 5 := R.lipHiForward (x:=21) h19786
  have h19896 : b 16 = 6 := le_antisymm h19761 h19760
  have h19897 : 53 ≤ C 22 := R.capLoRight (x:=16) (v:=6) h19896 h3586 h19390
  have h19898 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h19897
  have h19899 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h19480 h97 h19897
  have h19900 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h13758 h19897
  have h19901 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h19897
  have h19902 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h19897
  have h19903 : False := a43 (b 22) h90 h19793 h19898 h19899 h19900 h19901 h19902
  exact h19903

theorem N150 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h19 : b 4 ≤ 4) (h103 : b 25 ≤ 20) (h107 : b 26 ≤ 19)
    (h111 : b 27 ≤ 18) (h181 : C 45 ≤ 135) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h214 : 2 ≤ C 3) (h247 : 3 ≤ b 3)
    (h13618 : b 25 ≠ 15) (h13619 : b 25 ≠ 16) (h13620 : b 25 ≠ 17) (h13621 : b 25 ≠ 18) (h13622 : b 25 ≠ 19) (h13757 : 59 ≤ C 25)
    (h16955 : C 9 ≤ 14) (h17021 : b 18 ≠ 14) (h17022 : b 18 ≠ 15) (h19419 : b 20 ≠ 17) (h19420 : b 20 ≠ 18) (h19421 : b 20 ≠ 19)
    (h19469 : b 19 ≠ 15) (h19470 : b 19 ≠ 16) (h19471 : b 19 ≠ 17) (branchEq : b 16 = 16) : False := by
  have h19578 : 16 ≤ b 16 := branchEq.ge
  have h19588 : 15 ≤ b 17 := R.lipLoForward (x:=16) h19578
  have h19592 : 14 ≤ b 18 := R.lipLoForward (x:=17) h19588
  have h19596 : 16 ≤ b 18 := a53 (b 18) h19592 h17021 h17022
  have h19597 : 15 ≤ b 19 := R.lipLoForward (x:=18) h19596
  have h19600 : 18 ≤ b 19 := a98 (b 19) h19597 h19469 h19470 h19471
  have h19601 : 17 ≤ b 20 := R.lipLoForward (x:=19) h19600
  have h19604 : 20 ≤ b 20 := a99 (b 20) h19601 h19419 h19420 h19421
  have h19605 : 19 ≤ b 21 := R.lipLoForward (x:=20) h19604
  have h19613 : 18 ≤ b 22 := R.lipLoForward (x:=21) h19605
  have h19627 : 17 ≤ b 23 := R.lipLoForward (x:=22) h19613
  have h19644 : 16 ≤ b 24 := R.lipLoForward (x:=23) h19627
  have h19658 : 15 ≤ b 25 := R.lipLoForward (x:=24) h19644
  have h19662 : 20 ≤ b 25 := a100 (b 25) h19658 h13618 h13619 h13620 h13621 h13622
  have h19663 : 19 ≤ b 26 := R.lipLoForward (x:=25) h19662
  have h19668 : 18 ≤ b 27 := R.lipLoForward (x:=26) h19663
  have h19737 : b 27 = 18 := le_antisymm h111 h19668
  have h19738 : C 27 ≤ 65 := R.capHi (x:=27) (v:=18) h19737 h16955 h181
  have h19758 : 62 ≤ C 26 := R.winLoNext (x:=3) (y:=25) h247 h15 h19662 h103 h13757 h214 h9
  have h19759 : False := R.winFalse (x:=4) (y:=26) h204 h19 h19663 h107 h19738 h19758 h200 h13
  exact h19759

theorem N149 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h19 : b 4 ≤ 4) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58)
    (h103 : b 25 ≤ 20) (h105 : C 26 ≤ 63) (h107 : b 26 ≤ 19) (h109 : C 27 ≤ 66) (h111 : b 27 ≤ 18) (h181 : C 45 ≤ 135)
    (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h214 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15)
    (h3586 : 32 ≤ C 16) (h13618 : b 25 ≠ 15) (h13619 : b 25 ≠ 16) (h13620 : b 25 ≠ 17) (h13621 : b 25 ≠ 18) (h13622 : b 25 ≠ 19)
    (h13757 : 59 ≤ C 25) (h13758 : C 25 ≤ 59) (h16955 : C 9 ≤ 14) (h16966 : b 16 ≠ 7) (h17014 : b 18 ≠ 7) (h17015 : b 18 ≠ 8)
    (h17021 : b 18 ≠ 14) (h17022 : b 18 ≠ 15) (h19390 : C 10 ≤ 17) (h19406 : b 20 ≠ 4) (h19407 : b 20 ≠ 5) (h19408 : b 20 ≠ 6)
    (h19419 : b 20 ≠ 17) (h19420 : b 20 ≠ 18) (h19421 : b 20 ≠ 19) (h19460 : b 19 ≠ 6) (h19461 : b 19 ≠ 7) (h19469 : b 19 ≠ 15)
    (h19470 : b 19 ≠ 16) (h19471 : b 19 ≠ 17) (h19480 : C 20 ≤ 44) (branchEq : b 11 = 11) : False := by
  have h19512 : 11 ≤ b 11 := branchEq.ge
  have h19514 : 10 ≤ b 12 := R.lipLoForward (x:=11) h19512
  have h19517 : 9 ≤ b 13 := R.lipLoForward (x:=12) h19514
  have h19520 : 8 ≤ b 14 := R.lipLoForward (x:=13) h19517
  have h19523 : 7 ≤ b 15 := R.lipLoForward (x:=14) h19520
  have h19526 : 6 ≤ b 16 := R.lipLoForward (x:=15) h19523
  rcases a69 (b 16) h19526 h67 h16966 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 with hcase | hcase
  · exact N150 (R:=R) h9 h13 h15 h19 h103 h107 h111 h181 h200 h204 h214 h247 h13618 h13619 h13620 h13621 h13622 h13757 h16955 h17021 h17022 h19419 h19420 h19421 h19469 h19470 h19471 hcase
  · exact N151 (R:=R) h69 h73 h77 h85 h90 h93 h97 h105 h109 h3586 h13758 h17014 h17015 h19390 h19406 h19407 h19408 h19460 h19461 h19480 hcase

theorem N148 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h19 : b 4 ≤ 4) (h47 : b 11 ≤ 11)
    (h49 : C 12 ≤ 23) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49)
    (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h103 : b 25 ≤ 20) (h105 : C 26 ≤ 63) (h107 : b 26 ≤ 19)
    (h109 : C 27 ≤ 66) (h111 : b 27 ≤ 18) (h181 : C 45 ≤ 135) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h214 : 2 ≤ C 3)
    (h247 : 3 ≤ b 3) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12)
    (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3586 : 32 ≤ C 16) (h13618 : b 25 ≠ 15) (h13619 : b 25 ≠ 16)
    (h13620 : b 25 ≠ 17) (h13621 : b 25 ≠ 18) (h13622 : b 25 ≠ 19) (h13757 : 59 ≤ C 25) (h13758 : C 25 ≤ 59) (h16955 : C 9 ≤ 14)
    (h16966 : b 16 ≠ 7) (h17014 : b 18 ≠ 7) (h17015 : b 18 ≠ 8) (h17021 : b 18 ≠ 14) (h17022 : b 18 ≠ 15) (h19390 : C 10 ≤ 17)
    (h19406 : b 20 ≠ 4) (h19407 : b 20 ≠ 5) (h19408 : b 20 ≠ 6) (h19419 : b 20 ≠ 17) (h19420 : b 20 ≠ 18) (h19421 : b 20 ≠ 19)
    (h19437 : 9 ≤ b 11) (h19452 : 4 ≤ b 16) (h19460 : b 19 ≠ 6) (h19461 : b 19 ≠ 7) (h19469 : b 19 ≠ 15) (h19470 : b 19 ≠ 16)
    (h19471 : b 19 ≠ 17) (branchEq : C 20 = 44) : False := by
  have h19480 : C 20 ≤ 44 := branchEq.le
  have h19491 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h49 h19480 h3586
  have h19492 : 5 ≤ b 16 := a72 (b 16) h19452 h19491
  rcases a40 (b 11) h19437 h47 with hcase | hcase | hcase
  · exact N149 (R:=R) h9 h13 h15 h19 h67 h69 h73 h77 h85 h90 h93 h97 h103 h105 h107 h109 h111 h181 h200 h204 h214 h247 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3586 h13618 h13619 h13620 h13621 h13622 h13757 h13758 h16955 h16966 h17014 h17015 h17021 h17022 h19390 h19406 h19407 h19408 h19419 h19420 h19421 h19460 h19461 h19469 h19470 h19471 h19480 hcase
  · exact N152 (R:=R) h5 h69 h73 h77 h85 h90 h93 h97 h105 h109 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3586 h13758 h16966 h17014 h17015 h19390 h19406 h19407 h19408 h19460 h19461 h19480 h19492 hcase
  · exact N153 (R:=R) h9 h69 h73 h77 h85 h90 h93 h97 h105 h109 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3586 h13758 h16966 h17014 h17015 h19390 h19406 h19407 h19408 h19460 h19461 h19480 h19492 hcase

theorem N147 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4)
    (h19 : b 4 ≤ 4) (h33 : C 8 ≤ 12) (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21) (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 23)
    (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39)
    (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h83 : b 20 ≤ 20) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h103 : b 25 ≤ 20) (h105 : C 26 ≤ 63) (h107 : b 26 ≤ 19) (h109 : C 27 ≤ 66)
    (h111 : b 27 ≤ 18) (h113 : C 28 ≤ 69) (h121 : C 30 ≤ 75) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 82) (h133 : C 33 ≤ 86)
    (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h149 : C 37 ≤ 99) (h181 : C 45 ≤ 135) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4)
    (h214 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h3004 : C 5 ≤ 5) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3546 : C 6 ≤ 7)
    (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3882 : C 29 ≤ 71) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106)
    (h13618 : b 25 ≠ 15) (h13619 : b 25 ≠ 16) (h13620 : b 25 ≠ 17) (h13621 : b 25 ≠ 18) (h13622 : b 25 ≠ 19) (h13757 : 59 ≤ C 25)
    (h13758 : C 25 ≤ 59) (h13787 : C 36 ≤ 95) (h16955 : C 9 ≤ 14) (h16966 : b 16 ≠ 7) (h16992 : 8 ≤ b 10) (h17013 : 37 ≤ C 18)
    (h17014 : b 18 ≠ 7) (h17015 : b 18 ≠ 8) (h17021 : b 18 ≠ 14) (h17022 : b 18 ≠ 15) (branchEq : C 10 = 17) : False := by
  have h19389 : 17 ≤ C 10 := branchEq.ge
  have h19390 : C 10 ≤ 17 := branchEq.le
  have h19401 : b 10 ≠ 8 := R.capNe (x:=10) (v:=8) h9 h73 h19389
  have h19402 : b 10 ≠ 9 := R.capNe (x:=10) (v:=9) h5 h77 h19389
  have h19403 : 10 ≤ b 10 := a75 (b 10) h16992 h19401 h19402
  have h19404 : b 10 = 10 := le_antisymm h43 h19403
  have h19405 : 44 ≤ C 20 := R.capLoRight (x:=10) (v:=10) h19404 h19389 h1
  have h19406 : b 20 ≠ 4 := R.capNe (x:=20) (v:=4) h3587 h97 h19405
  have h19407 : b 20 ≠ 5 := R.capNe (x:=20) (v:=5) h61 h13758 h19405
  have h19408 : b 20 ≠ 6 := R.capNe (x:=20) (v:=6) h57 h105 h19405
  have h19409 : b 20 ≠ 7 := R.capNe (x:=20) (v:=7) h53 h109 h19405
  have h19410 : b 20 ≠ 8 := R.capNe (x:=20) (v:=8) h49 h113 h19405
  have h19411 : b 20 ≠ 9 := R.capNe (x:=20) (v:=9) h45 h3882 h19405
  have h19412 : b 20 ≠ 10 := R.capNe (x:=20) (v:=10) h19390 h121 h19405
  have h19413 : b 20 ≠ 11 := R.capNe (x:=20) (v:=11) h16955 h125 h19405
  have h19414 : b 20 ≠ 12 := R.capNe (x:=20) (v:=12) h33 h129 h19405
  have h19415 : b 20 ≠ 13 := R.capNe (x:=20) (v:=13) h3560 h133 h19405
  have h19416 : b 20 ≠ 14 := R.capNe (x:=20) (v:=14) h3546 h137 h19405
  have h19417 : b 20 ≠ 15 := R.capNe (x:=20) (v:=15) h3004 h141 h19405
  have h19418 : b 20 ≠ 16 := R.capNe (x:=20) (v:=16) h17 h13787 h19405
  have h19419 : b 20 ≠ 17 := R.capNe (x:=20) (v:=17) h13 h149 h19405
  have h19420 : b 20 ≠ 18 := R.capNe (x:=20) (v:=18) h9 h3900 h19405
  have h19421 : b 20 ≠ 19 := R.capNe (x:=20) (v:=19) h5 h3920 h19405
  have h19432 : 40 ≤ C 19 := R.curvLo (x:=19) h17013 h19405
  have h19437 : 9 ≤ b 11 := R.lipLoForward (x:=10) h19403
  have h19440 : 8 ≤ b 12 := R.lipLoForward (x:=11) h19437
  have h19443 : 7 ≤ b 13 := R.lipLoForward (x:=12) h19440
  have h19446 : 6 ≤ b 14 := R.lipLoForward (x:=13) h19443
  have h19449 : 5 ≤ b 15 := R.lipLoForward (x:=14) h19446
  have h19452 : 4 ≤ b 16 := R.lipLoForward (x:=15) h19449
  have h19460 : b 19 ≠ 6 := R.capNe (x:=19) (v:=6) h53 h13758 h19432
  have h19461 : b 19 ≠ 7 := R.capNe (x:=19) (v:=7) h49 h105 h19432
  have h19469 : b 19 ≠ 15 := R.capNe (x:=19) (v:=15) h17 h137 h19432
  have h19470 : b 19 ≠ 16 := R.capNe (x:=19) (v:=16) h13 h141 h19432
  have h19471 : b 19 ≠ 17 := R.capNe (x:=19) (v:=17) h9 h13787 h19432
  rcases a76 (C 20) h19405 h81 with hcase | hcase
  · exact N148 (R:=R) h5 h9 h13 h15 h19 h47 h49 h67 h69 h73 h77 h85 h90 h93 h97 h103 h105 h107 h109 h111 h181 h200 h204 h214 h247 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3586 h13618 h13619 h13620 h13621 h13622 h13757 h13758 h16955 h16966 h17014 h17015 h17021 h17022 h19390 h19406 h19407 h19408 h19419 h19420 h19421 h19437 h19452 h19460 h19461 h19469 h19470 h19471 hcase
  · exact N154 (R:=R) h9 h13 h15 h19 h43 h69 h73 h77 h82 h83 h85 h90 h93 h97 h103 h105 h107 h111 h181 h200 h204 h214 h247 h13618 h13619 h13620 h13621 h13622 h13757 h13758 h16955 h19389 h19403 h19406 h19407 h19408 h19409 h19410 h19411 h19412 h19413 h19414 h19415 h19416 h19417 h19418 h19419 h19420 h19421 hcase

theorem N146 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12)
    (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3587 : C 16 ≤ 32) (h16966 : b 16 ≠ 7) (h17014 : b 18 ≠ 7) (h18265 : 16 ≤ C 10)
    (h18277 : b 16 ≠ 6) (branchEq : b 10 = 8) : False := by
  have h19221 : 8 ≤ b 10 := branchEq.ge
  have h19222 : b 10 ≤ 8 := branchEq.le
  have h19223 : b 11 ≤ 9 := R.lipHiForward (x:=10) h19222
  have h19226 : b 12 ≤ 10 := R.lipHiForward (x:=11) h19223
  have h19229 : b 13 ≤ 11 := R.lipHiForward (x:=12) h19226
  have h19232 : b 14 ≤ 12 := R.lipHiForward (x:=13) h19229
  have h19235 : b 15 ≤ 13 := R.lipHiForward (x:=14) h19232
  have h19238 : b 16 ≤ 14 := R.lipHiForward (x:=15) h19235
  have h19240 : b 16 ≤ 5 := a39 (b 16) h19238 h18277 h16966 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h19241 : b 17 ≤ 6 := R.lipHiForward (x:=16) h19240
  have h19245 : b 18 ≤ 7 := R.lipHiForward (x:=17) h19241
  have h19249 : b 18 ≤ 6 := a61 (b 18) h19245 h17014
  have h19380 : b 10 = 8 := le_antisymm h19222 h19221
  have h19381 : 39 ≤ C 18 := R.capLoRight (x:=10) (v:=8) h19380 h18265 h9
  have h19382 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h19381
  have h19383 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h19381
  have h19384 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h19381
  have h19385 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h19381
  have h19386 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h19381
  have h19387 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h19381
  have h19388 : False := a14 (b 18) h74 h19249 h19382 h19383 h19384 h19385 h19386 h19387
  exact h19388

theorem N145 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 58) (h98 : 1 ≤ b 24)
    (h102 : 1 ≤ b 25) (h105 : C 26 ≤ 63) (h143 : b 35 ≤ 10) (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7)
    (h206 : 12 ≤ C 8) (h296 : 99 ≤ C 37) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3560 : C 7 ≤ 9)
    (h3600 : 8 ≤ b 37) (h3601 : b 37 ≤ 8) (h3608 : 7 ≤ b 38) (h3882 : C 29 ≤ 71) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102)
    (h3920 : C 39 ≤ 106) (h13574 : 92 ≤ C 35) (h13587 : 10 ≤ b 35) (h13592 : b 25 ≠ 10) (h13606 : 9 ≤ b 36) (h13608 : b 25 ≠ 4)
    (h13609 : b 25 ≠ 5) (h13610 : b 25 ≠ 6) (h13611 : b 25 ≠ 7) (h13612 : b 25 ≠ 8) (h13613 : b 25 ≠ 9) (h13614 : b 25 ≠ 11)
    (h13615 : b 25 ≠ 12) (h13616 : b 25 ≠ 13) (h13624 : 64 ≤ C 27) (h13757 : 59 ≤ C 25) (h13758 : C 25 ≤ 59) (h13779 : b 26 ≠ 4)
    (h13780 : 4 ≤ b 28) (h13782 : 3 ≤ b 27) (h13784 : 2 ≤ b 26) (h13786 : 95 ≤ C 36) (h13787 : C 36 ≤ 95) (h16954 : 14 ≤ C 9)
    (h16955 : C 9 ≤ 14) (h16966 : b 16 ≠ 7) (h16990 : 9 ≤ b 9) (h16991 : b 9 ≤ 9) (h17014 : b 18 ≠ 7) (h18265 : 16 ≤ C 10)
    (h18277 : b 16 ≠ 6) (branchEq : b 10 = 9) : False := by
  have h18943 : 9 ≤ b 10 := branchEq.ge
  have h18944 : b 10 ≤ 9 := branchEq.le
  have h18947 : b 11 ≤ 10 := R.lipHiForward (x:=10) h18944
  have h18951 : b 12 ≤ 11 := R.lipHiForward (x:=11) h18947
  have h18955 : b 13 ≤ 12 := R.lipHiForward (x:=12) h18951
  have h18959 : b 14 ≤ 13 := R.lipHiForward (x:=13) h18955
  have h18963 : b 15 ≤ 14 := R.lipHiForward (x:=14) h18959
  have h18965 : b 16 ≤ 15 := R.lipHiForward (x:=15) h18963
  have h18969 : b 16 ≤ 5 := a37 (b 16) h18965 h18277 h16966 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h18972 : b 17 ≤ 6 := R.lipHiForward (x:=16) h18969
  have h18976 : b 18 ≤ 7 := R.lipHiForward (x:=17) h18972
  have h18980 : b 18 ≤ 6 := a61 (b 18) h18976 h17014
  have h18981 : b 19 ≤ 7 := R.lipHiForward (x:=18) h18980
  have h18994 : b 20 ≤ 8 := R.lipHiForward (x:=19) h18981
  have h19007 : b 21 ≤ 9 := R.lipHiForward (x:=20) h18994
  have h19020 : b 22 ≤ 10 := R.lipHiForward (x:=21) h19007
  have h19033 : b 23 ≤ 11 := R.lipHiForward (x:=22) h19020
  have h19045 : b 24 ≤ 12 := R.lipHiForward (x:=23) h19033
  have h19055 : b 25 ≤ 13 := R.lipHiForward (x:=24) h19045
  have h19057 : b 25 ≤ 3 := a86 (b 25) h19055 h13608 h13609 h13610 h13611 h13612 h13613 h13592 h13614 h13615 h13616
  have h19058 : b 26 ≤ 4 := R.lipHiForward (x:=25) h19057
  have h19062 : b 26 ≤ 3 := a10 (b 26) h19058 h13779
  have h19063 : b 27 ≤ 4 := R.lipHiForward (x:=26) h19062
  have h19070 : b 28 ≤ 5 := R.lipHiForward (x:=27) h19063
  have h19111 : b 10 = 9 := le_antisymm h18944 h18943
  have h19112 : 41 ≤ C 19 := R.capLoRight (x:=10) (v:=9) h19111 h18265 h5
  have h19113 : b 19 ≠ 5 := R.capNe (x:=19) (v:=5) h57 h97 h19112
  have h19114 : b 19 ≠ 6 := R.capNe (x:=19) (v:=6) h53 h13758 h19112
  have h19115 : b 19 ≠ 7 := R.capNe (x:=19) (v:=7) h49 h105 h19112
  have h19116 : b 19 ≤ 4 := a62 (b 19) h18981 h19113 h19114 h19115
  have h19128 : b 19 ≠ 4 := R.winNeY (x:=8) (y:=19) (v:=4) h3010 h35 h81 h19112 h206 h3560
  have h19129 : b 19 ≤ 3 := a10 (b 19) h19116 h19128
  have h19134 : 56 ≤ C 24 := R.winLoPrev (x:=25) (y:=35) h102 h19057 h13587 h143 h13787 h13574 h13757
  have h19135 : C 26 ≤ 62 := R.winHiX (x:=26) (y:=36) h13784 h19062 h13606 h147 h149 h13786 h13758
  have h19136 : C 27 ≤ 64 := R.winHiX (x:=27) (y:=37) h13782 h19063 h3600 h3601 h3900 h296 h19135
  have h19137 : 62 ≤ C 26 := R.winLoPrev (x:=27) (y:=37) h13782 h19063 h3600 h3601 h3900 h296 h13624
  have h19138 : b 27 ≠ 3 := R.winNeX (x:=27) (y:=37) (v:=3) h3600 h3601 h3900 h296 h13624 h19135
  have h19139 : 4 ≤ b 27 := a6 (b 27) h13782 h19138
  have h19141 : C 28 ≤ 67 := R.winHiX (x:=28) (y:=38) h13780 h19070 h3608 h155 h3920 h3899 h19136
  have h19160 : b 20 ≤ 4 := R.lipHiForward (x:=19) h19129
  have h19165 : b 21 ≤ 5 := R.lipHiForward (x:=20) h19160
  have h19170 : b 22 ≤ 6 := R.lipHiForward (x:=21) h19165
  have h19175 : b 23 ≤ 7 := R.lipHiForward (x:=22) h19170
  have h19185 : b 24 ≤ 4 := R.lipHiBack (x:=24) h19057
  have h19190 : 3 ≤ b 26 := R.lipLoBack (x:=26) h19139
  have h19192 : b 24 ≠ 3 := R.capNe (x:=24) (v:=3) h85 h19136 h19134
  have h19193 : b 24 ≠ 4 := R.capNe (x:=24) (v:=4) h81 h19141 h19134
  have h19194 : b 24 ≤ 2 := a59 (b 24) h19185 h19192 h19193
  have h19195 : b 25 ≠ 3 := R.capNe (x:=25) (v:=3) h89 h19141 h13757
  have h19196 : b 25 ≤ 2 := a42 (b 25) h19057 h19195
  have h19197 : b 26 = 3 := le_antisymm h19062 h19190
  have h19198 : 56 ≤ C 23 := R.capLoLeft (x:=26) (v:=3) h19197 h19137 h3882
  have h19202 : b 23 ≠ 6 := R.winNeY (x:=9) (y:=23) (v:=6) h16990 h16991 h97 h19198 h16954 h33
  have h19203 : b 23 ≠ 7 := R.winNeY (x:=9) (y:=23) (v:=7) h16990 h16991 h97 h19198 h16954 h33
  have h19204 : b 23 ≤ 5 := a89 (b 23) h19175 h19202 h19203
  have h19205 : b 23 ≠ 5 := R.winNeY (x:=10) (y:=23) (v:=5) h18943 h18944 h97 h19198 h18265 h16955
  have h19206 : b 23 ≤ 4 := a5 (b 23) h19204 h19205
  have h19212 : b 23 ≠ 1 := R.winNeX (x:=23) (y:=24) (v:=1) h98 h19194 h13758 h19134 h19198 h89
  have h19213 : 2 ≤ b 23 := a41 (b 23) h94 h19212
  have h19215 : b 23 ≠ 2 := R.winNeX (x:=23) (y:=25) (v:=2) h102 h19196 h19135 h13757 h19198 h89
  have h19216 : 3 ≤ b 23 := a4 (b 23) h19213 h19215
  have h19218 : b 23 ≠ 3 := R.winNeX (x:=23) (y:=26) (v:=3) h19190 h19062 h19136 h19137 h19198 h89
  have h19219 : 4 ≤ b 23 := a6 (b 23) h19216 h19218
  have h19220 : False := R.winFalse (x:=23) (y:=35) h19219 h19206 h13587 h143 h13787 h13574 h19198 h89
  exact h19220

theorem N144 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3586 : 32 ≤ C 16) (h16966 : b 16 ≠ 7)
    (h18265 : 16 ≤ C 10) (h18277 : b 16 ≠ 6) (h18306 : 4 ≤ b 16) (branchEq : b 11 = 9) : False := by
  have h18736 : 9 ≤ b 11 := branchEq.ge
  have h18737 : b 11 ≤ 9 := branchEq.le
  have h18738 : b 12 ≤ 10 := R.lipHiForward (x:=11) h18737
  have h18741 : b 13 ≤ 11 := R.lipHiForward (x:=12) h18738
  have h18744 : b 14 ≤ 12 := R.lipHiForward (x:=13) h18741
  have h18747 : b 15 ≤ 13 := R.lipHiForward (x:=14) h18744
  have h18750 : b 16 ≤ 14 := R.lipHiForward (x:=15) h18747
  have h18752 : b 16 ≤ 5 := a39 (b 16) h18750 h18277 h16966 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h18879 : b 11 = 9 := le_antisymm h18737 h18736
  have h18880 : C 11 ≤ 18 := R.capHi (x:=11) (v:=9) h18879 h9 h81
  have h18881 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h18880 h85 h3586
  have h18882 : b 16 ≤ 4 := a5 (b 16) h18752 h18881
  have h18883 : b 16 = 4 := le_antisymm h18882 h18306
  have h18884 : 23 ≤ C 12 := R.capLoLeft (x:=16) (v:=4) h18883 h3586 h81
  have h18939 : 19 ≤ C 11 := R.curvLo (x:=11) h18265 h18884
  have h18942 : False := (by decide : ¬ (19:ℤ) ≤ 18) (le_trans h18939 h18880)
  exact h18942

end OddIntervalColoring.Replay45H135
