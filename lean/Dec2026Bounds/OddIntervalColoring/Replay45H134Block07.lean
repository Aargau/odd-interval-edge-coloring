import Dec2026Bounds.OddIntervalColoring.Replay45H134Bounds


namespace OddIntervalColoring.Replay45H134

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N128 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h27 : b 6 ≤ 6)
    (h31 : b 7 ≤ 7) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 14) (h61 : C 15 ≤ 29)
    (h65 : C 16 ≤ 32) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65)
    (h115 : b 28 ≤ 17) (h117 : C 29 ≤ 71) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h153 : C 38 ≤ 102)
    (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128)
    (h298 : 7 ≤ b 7) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h389 : 6 ≤ b 6)
    (h12738 : C 5 ≤ 6) (h12768 : b 20 ≠ 17) (h12769 : b 20 ≠ 18) (h12770 : b 20 ≠ 19) (h12846 : b 18 ≠ 15) (h12870 : b 17 ≠ 15)
    (h12881 : b 19 ≠ 15) (h12882 : b 19 ≠ 16) (h12883 : b 19 ≠ 17) (h14953 : 8 ≤ C 6) (h14954 : C 6 ≤ 8) (h14978 : 8 ≤ b 14)
    (branchEq : C 7 = 10) : False := by
  have h16961 : 10 ≤ C 7 := branchEq.ge
  have h16969 : b 7 = 7 := le_antisymm h31 h298
  have h16970 : 27 ≤ C 14 := R.capLoRight (x:=7) (v:=7) h16969 h16961 h1
  have h16974 : b 14 ≠ 8 := R.capNe (x:=14) (v:=8) h14954 h89 h16970
  have h16975 : b 14 ≠ 9 := R.capNe (x:=14) (v:=9) h12738 h93 h16970
  have h16976 : b 14 ≠ 10 := R.capNe (x:=14) (v:=10) h17 h97 h16970
  have h16977 : b 14 ≠ 11 := R.capNe (x:=14) (v:=11) h13 h101 h16970
  have h16978 : b 14 ≠ 12 := R.capNe (x:=14) (v:=12) h9 h105 h16970
  have h16979 : b 14 ≠ 13 := R.capNe (x:=14) (v:=13) h5 h109 h16970
  have h16980 : 14 ≤ b 14 := a110 (b 14) h14978 h16974 h16975 h16976 h16977 h16978 h16979
  have h16981 : b 14 = 14 := le_antisymm h59 h16980
  have h16982 : 68 ≤ C 28 := R.capLoRight (x:=14) (v:=14) h16981 h16970 h1
  have h16987 : b 28 ≠ 7 := R.capNe (x:=28) (v:=7) h85 h141 h16982
  have h16988 : b 28 ≠ 8 := R.capNe (x:=28) (v:=8) h81 h145 h16982
  have h16989 : b 28 ≠ 9 := R.capNe (x:=28) (v:=9) h77 h149 h16982
  have h16990 : b 28 ≠ 10 := R.capNe (x:=28) (v:=10) h73 h153 h16982
  have h16991 : b 28 ≠ 11 := R.capNe (x:=28) (v:=11) h69 h157 h16982
  have h16992 : b 28 ≠ 12 := R.capNe (x:=28) (v:=12) h65 h161 h16982
  have h16993 : b 28 ≠ 13 := R.capNe (x:=28) (v:=13) h61 h165 h16982
  have h16994 : b 28 ≠ 14 := R.capNe (x:=28) (v:=14) h57 h169 h16982
  have h16995 : b 28 ≠ 15 := R.capNe (x:=28) (v:=15) h53 h173 h16982
  have h16996 : b 28 ≠ 16 := R.capNe (x:=28) (v:=16) h49 h177 h16982
  have h17002 : b 28 ≠ 17 := R.winNeY (x:=6) (y:=28) (v:=17) h389 h27 h117 h16982 h14953 h12738
  have h17003 : b 28 ≤ 6 := a96 (b 28) h115 h16987 h16988 h16989 h16990 h16991 h16992 h16993 h16994 h16995 h16996 h17002
  have h17021 : 13 ≤ b 15 := R.lipLoForward (x:=14) h16980
  have h17026 : 12 ≤ b 16 := R.lipLoForward (x:=15) h17021
  have h17028 : 16 ≤ b 16 := a37 (b 16) h17026 h342 h343 h344 h345
  have h17029 : 15 ≤ b 17 := R.lipLoForward (x:=16) h17028
  have h17032 : 16 ≤ b 17 := a69 (b 17) h17029 h12870
  have h17033 : 15 ≤ b 18 := R.lipLoForward (x:=17) h17032
  have h17037 : 16 ≤ b 18 := a69 (b 18) h17033 h12846
  have h17038 : 15 ≤ b 19 := R.lipLoForward (x:=18) h17037
  have h17041 : 18 ≤ b 19 := a122 (b 19) h17038 h12881 h12882 h12883
  have h17042 : 17 ≤ b 20 := R.lipLoForward (x:=19) h17041
  have h17045 : 20 ≤ b 20 := a121 (b 20) h17042 h12768 h12769 h12770
  have h17046 : 19 ≤ b 21 := R.lipLoForward (x:=20) h17045
  have h17065 : 18 ≤ b 22 := R.lipLoForward (x:=21) h17046
  have h17083 : 17 ≤ b 23 := R.lipLoForward (x:=22) h17065
  have h17100 : 16 ≤ b 24 := R.lipLoForward (x:=23) h17083
  have h17116 : 15 ≤ b 25 := R.lipLoForward (x:=24) h17100
  have h17131 : 14 ≤ b 26 := R.lipLoForward (x:=25) h17116
  have h17145 : 13 ≤ b 27 := R.lipLoForward (x:=26) h17131
  have h17158 : 12 ≤ b 28 := R.lipLoForward (x:=27) h17145
  have h17161 : False := a132 (b 28) h17158 h17003
  exact h17161

theorem N127 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h41 : C 10 ≤ 17) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48)
    (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65)
    (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11)
    (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h12755 : b 20 ≠ 4) (h12756 : b 20 ≠ 5)
    (h12862 : b 17 ≠ 7) (h12871 : b 19 ≠ 5) (h12872 : b 19 ≠ 6) (h12873 : b 19 ≠ 7) (h12874 : b 19 ≠ 8) (h14984 : 6 ≤ b 16)
    (branchEq : b 11 = 10) : False := by
  have h16790 : b 11 ≤ 10 := branchEq.le
  have h16791 : b 12 ≤ 11 := R.lipHiForward (x:=11) h16790
  have h16793 : b 13 ≤ 12 := R.lipHiForward (x:=12) h16791
  have h16795 : b 14 ≤ 13 := R.lipHiForward (x:=13) h16793
  have h16797 : b 15 ≤ 14 := R.lipHiForward (x:=14) h16795
  have h16799 : b 16 ≤ 15 := R.lipHiForward (x:=15) h16797
  have h16801 : b 16 ≤ 6 := a91 (b 16) h16799 h337 h338 h339 h340 h341 h342 h343 h344 h345
  have h16802 : b 17 ≤ 7 := R.lipHiForward (x:=16) h16801
  have h16805 : b 17 ≤ 6 := a11 (b 17) h16802 h12862
  have h16806 : b 18 ≤ 7 := R.lipHiForward (x:=17) h16805
  have h16810 : b 19 ≤ 8 := R.lipHiForward (x:=18) h16806
  have h16813 : b 19 ≤ 4 := a125 (b 19) h16810 h12871 h12872 h12873 h12874
  have h16814 : b 20 ≤ 5 := R.lipHiForward (x:=19) h16813
  have h16816 : b 20 ≤ 3 := a6 (b 20) h16814 h12755 h12756
  have h16817 : b 21 ≤ 4 := R.lipHiForward (x:=20) h16816
  have h16835 : b 22 ≤ 5 := R.lipHiForward (x:=21) h16817
  have h16946 : b 16 = 6 := le_antisymm h16801 h14984
  have h16947 : 53 ≤ C 22 := R.capLoRight (x:=16) (v:=6) h16946 h333 h41
  have h16955 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h16947
  have h16956 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h81 h97 h16947
  have h16957 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h16947
  have h16958 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h16947
  have h16959 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h16947
  have h16960 : False := a22 (b 22) h90 h16835 h16955 h16956 h16957 h16958 h16959
  exact h16960

theorem N126 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h27 : b 6 ≤ 6) (h49 : C 12 ≤ 22) (h59 : b 14 ≤ 14) (h65 : C 16 ≤ 32)
    (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h109 : C 27 ≤ 65) (h115 : b 28 ≤ 17) (h117 : C 29 ≤ 71) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95)
    (h149 : C 37 ≤ 98) (h153 : C 38 ≤ 102) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118)
    (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h389 : 6 ≤ b 6) (h12738 : C 5 ≤ 6)
    (h12768 : b 20 ≠ 17) (h12769 : b 20 ≠ 18) (h12770 : b 20 ≠ 19) (h12846 : b 18 ≠ 15) (h12870 : b 17 ≠ 15) (h12881 : b 19 ≠ 15)
    (h12882 : b 19 ≠ 16) (h12883 : b 19 ≠ 17) (h14953 : 8 ≤ C 6) (h14954 : C 6 ≤ 8) (h14978 : 8 ≤ b 14) (h15038 : b 22 ≠ 18)
    (h15039 : b 22 ≠ 19) (h15541 : C 13 ≤ 24) (h16145 : C 15 ≤ 29) (h16158 : b 14 ≠ 10) (h16159 : b 14 ≠ 11) (h16160 : b 14 ≠ 12)
    (h16164 : b 15 ≠ 13) (h16165 : b 15 ≠ 14) (branchEq : C 14 = 27) : False := by
  have h16613 : 27 ≤ C 14 := branchEq.ge
  have h16614 : C 14 ≤ 27 := branchEq.le
  have h16626 : b 14 ≠ 8 := R.capNe (x:=14) (v:=8) h14954 h89 h16613
  have h16627 : b 14 ≠ 9 := R.capNe (x:=14) (v:=9) h12738 h93 h16613
  have h16628 : b 14 ≠ 13 := R.capNe (x:=14) (v:=13) h5 h109 h16613
  have h16629 : 14 ≤ b 14 := a110 (b 14) h14978 h16626 h16627 h16158 h16159 h16160 h16628
  have h16630 : b 14 = 14 := le_antisymm h59 h16629
  have h16631 : 68 ≤ C 28 := R.capLoRight (x:=14) (v:=14) h16630 h16613 h1
  have h16636 : b 28 ≠ 7 := R.capNe (x:=28) (v:=7) h85 h141 h16631
  have h16637 : b 28 ≠ 8 := R.capNe (x:=28) (v:=8) h81 h145 h16631
  have h16638 : b 28 ≠ 9 := R.capNe (x:=28) (v:=9) h77 h149 h16631
  have h16639 : b 28 ≠ 10 := R.capNe (x:=28) (v:=10) h73 h153 h16631
  have h16640 : b 28 ≠ 11 := R.capNe (x:=28) (v:=11) h69 h157 h16631
  have h16641 : b 28 ≠ 12 := R.capNe (x:=28) (v:=12) h65 h161 h16631
  have h16642 : b 28 ≠ 13 := R.capNe (x:=28) (v:=13) h16145 h165 h16631
  have h16643 : b 28 ≠ 14 := R.capNe (x:=28) (v:=14) h16614 h169 h16631
  have h16644 : b 28 ≠ 15 := R.capNe (x:=28) (v:=15) h15541 h173 h16631
  have h16645 : b 28 ≠ 16 := R.capNe (x:=28) (v:=16) h49 h177 h16631
  have h16651 : b 28 ≠ 17 := R.winNeY (x:=6) (y:=28) (v:=17) h389 h27 h117 h16631 h14953 h12738
  have h16652 : b 28 ≤ 6 := a96 (b 28) h115 h16636 h16637 h16638 h16639 h16640 h16641 h16642 h16643 h16644 h16645 h16651
  have h16667 : 13 ≤ b 15 := R.lipLoForward (x:=14) h16629
  have h16669 : 15 ≤ b 15 := a111 (b 15) h16667 h16164 h16165
  have h16670 : 14 ≤ b 16 := R.lipLoForward (x:=15) h16669
  have h16672 : 16 ≤ b 16 := a87 (b 16) h16670 h344 h345
  have h16673 : 15 ≤ b 17 := R.lipLoForward (x:=16) h16672
  have h16676 : 16 ≤ b 17 := a69 (b 17) h16673 h12870
  have h16677 : 15 ≤ b 18 := R.lipLoForward (x:=17) h16676
  have h16681 : 16 ≤ b 18 := a69 (b 18) h16677 h12846
  have h16682 : 15 ≤ b 19 := R.lipLoForward (x:=18) h16681
  have h16685 : 18 ≤ b 19 := a122 (b 19) h16682 h12881 h12882 h12883
  have h16686 : 17 ≤ b 20 := R.lipLoForward (x:=19) h16685
  have h16689 : 20 ≤ b 20 := a121 (b 20) h16686 h12768 h12769 h12770
  have h16690 : 19 ≤ b 21 := R.lipLoForward (x:=20) h16689
  have h16695 : 18 ≤ b 22 := R.lipLoForward (x:=21) h16690
  have h16699 : 20 ≤ b 22 := a128 (b 22) h16695 h15038 h15039
  have h16700 : 19 ≤ b 23 := R.lipLoForward (x:=22) h16699
  have h16719 : 18 ≤ b 24 := R.lipLoForward (x:=23) h16700
  have h16737 : 17 ≤ b 25 := R.lipLoForward (x:=24) h16719
  have h16754 : 16 ≤ b 26 := R.lipLoForward (x:=25) h16737
  have h16770 : 15 ≤ b 27 := R.lipLoForward (x:=26) h16754
  have h16785 : 14 ≤ b 28 := R.lipLoForward (x:=27) h16770
  have h16788 : False := a130 (b 28) h16785 h16652
  exact h16788

end OddIntervalColoring.Replay45H134
