import Dec2026Bounds.OddIntervalColoring.Replay45H135Bounds


namespace OddIntervalColoring.Replay45H135

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N403 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h31 : b 7 ≤ 7)
    (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 14) (h61 : C 15 ≤ 30) (h63 : b 15 ≤ 15) (h65 : C 16 ≤ 33)
    (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60)
    (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 103) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 107)
    (h161 : C 40 ≤ 111) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124) (h296 : 99 ≤ C 37) (h331 : b 37 ≠ 7)
    (h37468 : C 5 ≤ 6) (h37604 : b 20 ≠ 16) (h37605 : b 20 ≠ 17) (h37606 : b 20 ≠ 18) (h37641 : b 18 ≠ 14) (h37642 : b 18 ≠ 15)
    (h37662 : 32 ≤ C 16) (h37667 : b 16 ≠ 12) (h37668 : b 16 ≠ 13) (h37669 : b 16 ≠ 14) (h37670 : b 16 ≠ 15) (h37680 : b 19 ≠ 15)
    (h37681 : b 19 ≠ 16) (h37695 : 7 ≤ b 7) (h43769 : C 6 ≤ 8) (h43793 : 8 ≤ b 14) (branchEq : C 7 = 10) : False := by
  have h45040 : 10 ≤ C 7 := branchEq.ge
  have h45048 : b 7 = 7 := le_antisymm h31 h37695
  have h45049 : 27 ≤ C 14 := R.capLoRight (x:=7) (v:=7) h45048 h45040 h1
  have h45053 : b 14 ≠ 8 := R.capNe (x:=14) (v:=8) h43769 h89 h45049
  have h45054 : b 14 ≠ 9 := R.capNe (x:=14) (v:=9) h37468 h93 h45049
  have h45055 : b 14 ≠ 10 := R.capNe (x:=14) (v:=10) h17 h97 h45049
  have h45056 : b 14 ≠ 11 := R.capNe (x:=14) (v:=11) h13 h101 h45049
  have h45057 : b 14 ≠ 12 := R.capNe (x:=14) (v:=12) h9 h105 h45049
  have h45058 : b 14 ≠ 13 := R.capNe (x:=14) (v:=13) h5 h109 h45049
  have h45059 : 14 ≤ b 14 := a172 (b 14) h43793 h45053 h45054 h45055 h45056 h45057 h45058
  have h45060 : b 14 = 14 := le_antisymm h59 h45059
  have h45061 : 68 ≤ C 28 := R.capLoRight (x:=14) (v:=14) h45060 h45049 h1
  have h45067 : b 28 ≠ 11 := R.capNe (x:=28) (v:=11) h69 h157 h45061
  have h45068 : b 28 ≠ 12 := R.capNe (x:=28) (v:=12) h65 h161 h45061
  have h45069 : b 28 ≠ 13 := R.capNe (x:=28) (v:=13) h61 h165 h45061
  have h45070 : b 28 ≠ 14 := R.capNe (x:=28) (v:=14) h57 h169 h45061
  have h45071 : b 28 ≠ 15 := R.capNe (x:=28) (v:=15) h53 h173 h45061
  have h45080 : 29 ≤ C 15 := R.curvLo (x:=15) h45049 h37662
  have h45093 : 13 ≤ b 15 := R.lipLoForward (x:=14) h45059
  have h45100 : 12 ≤ b 16 := R.lipLoForward (x:=15) h45093
  have h45103 : 16 ≤ b 16 := a35 (b 16) h45100 h37667 h37668 h37669 h37670
  have h45104 : 15 ≤ b 17 := R.lipLoForward (x:=16) h45103
  have h45108 : 14 ≤ b 18 := R.lipLoForward (x:=17) h45104
  have h45113 : 16 ≤ b 18 := a53 (b 18) h45108 h37641 h37642
  have h45114 : 15 ≤ b 19 := R.lipLoForward (x:=18) h45113
  have h45118 : 17 ≤ b 19 := a63 (b 19) h45114 h37680 h37681
  have h45119 : 16 ≤ b 20 := R.lipLoForward (x:=19) h45118
  have h45122 : 19 ≤ b 20 := a117 (b 20) h45119 h37604 h37605 h37606
  have h45123 : 18 ≤ b 21 := R.lipLoForward (x:=20) h45122
  have h45141 : 17 ≤ b 22 := R.lipLoForward (x:=21) h45123
  have h45158 : 16 ≤ b 23 := R.lipLoForward (x:=22) h45141
  have h45174 : 15 ≤ b 24 := R.lipLoForward (x:=23) h45158
  have h45189 : 14 ≤ b 25 := R.lipLoForward (x:=24) h45174
  have h45203 : 13 ≤ b 26 := R.lipLoForward (x:=25) h45189
  have h45216 : 12 ≤ b 27 := R.lipLoForward (x:=26) h45203
  have h45228 : 11 ≤ b 28 := R.lipLoForward (x:=27) h45216
  have h45234 : 16 ≤ b 28 := a65 (b 28) h45228 h45067 h45068 h45069 h45070 h45071
  have h45235 : 15 ≤ b 29 := R.lipLoForward (x:=28) h45234
  have h45250 : 14 ≤ b 30 := R.lipLoForward (x:=29) h45235
  have h45264 : 13 ≤ b 31 := R.lipLoForward (x:=30) h45250
  have h45277 : 12 ≤ b 32 := R.lipLoForward (x:=31) h45264
  have h45289 : 11 ≤ b 33 := R.lipLoForward (x:=32) h45277
  have h45300 : 10 ≤ b 34 := R.lipLoForward (x:=33) h45289
  have h45310 : 9 ≤ b 35 := R.lipLoForward (x:=34) h45300
  have h45319 : 8 ≤ b 36 := R.lipLoForward (x:=35) h45310
  have h45326 : 7 ≤ b 37 := R.lipLoForward (x:=36) h45319
  have h45328 : 8 ≤ b 37 := a78 (b 37) h45326 h331
  have h45329 : 7 ≤ b 38 := R.lipLoForward (x:=37) h45328
  have h45388 : 15 ≤ b 15 := R.lipLoBack (x:=15) h45103
  have h45420 : 103 ≤ C 38 := R.winLoNext (x:=15) (y:=37) h45388 h63 h45328 h151 h296 h45080 h57
  have h45421 : C 15 ≤ 29 := R.winHiX (x:=15) (y:=37) h45388 h63 h45328 h151 h153 h296 h57
  have h45422 : False := R.winFalse (x:=16) (y:=38) h45103 h67 h45329 h155 h157 h45420 h37662 h45421
  exact h45422

theorem N402 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h17 : C 4 ≤ 4) (h23 : b 5 ≤ 5) (h27 : b 6 ≤ 6)
    (h35 : b 8 ≤ 8) (h39 : b 9 ≤ 9) (h41 : C 10 ≤ 17) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25)
    (h57 : C 14 ≤ 27) (h75 : b 18 ≤ 18) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60)
    (h111 : b 27 ≤ 18) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 72) (h121 : C 30 ≤ 75) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 82)
    (h133 : C 33 ≤ 86) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h147 : b 36 ≤ 9) (h153 : C 38 ≤ 103) (h157 : C 39 ≤ 107)
    (h161 : C 40 ≤ 111) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129) (h181 : C 45 ≤ 135)
    (h206 : 12 ≤ C 8) (h357 : 2 ≤ b 36) (h37467 : 6 ≤ C 5) (h37468 : C 5 ≤ 6) (h37475 : 5 ≤ b 5) (h37604 : b 20 ≠ 16)
    (h37605 : b 20 ≠ 17) (h37606 : b 20 ≠ 18) (h37630 : 9 ≤ b 9) (h37635 : b 18 ≠ 8) (h37636 : b 18 ≠ 9) (h37637 : b 18 ≠ 10)
    (h37638 : b 18 ≠ 11) (h37639 : b 18 ≠ 12) (h37640 : b 18 ≠ 13) (h37641 : b 18 ≠ 14) (h37642 : b 18 ≠ 15) (h37659 : 8 ≤ b 8)
    (h37722 : 6 ≤ b 6) (h43768 : 8 ≤ C 6) (h43805 : 4 ≤ b 18) (h43816 : C 7 ≤ 9) (branchEq : C 9 = 15) : False := by
  have h44753 : 15 ≤ C 9 := branchEq.ge
  have h44763 : b 9 = 9 := le_antisymm h39 h37630
  have h44764 : 39 ≤ C 18 := R.capLoRight (x:=9) (v:=9) h44763 h44753 h1
  have h44766 : b 18 ≠ 16 := R.capNe (x:=18) (v:=16) h9 h137 h44764
  have h44767 : b 18 ≠ 17 := R.capNe (x:=18) (v:=17) h5 h141 h44764
  have h44768 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h44764
  have h44769 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h44764
  have h44770 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h44764
  have h44771 : b 18 ≠ 7 := R.capNe (x:=18) (v:=7) h45 h101 h44764
  have h44772 : 18 ≤ b 18 := a158 (b 18) h43805 h44768 h44769 h44770 h44771 h37635 h37636 h37637 h37638 h37639 h37640 h37641 h37642 h44766 h44767
  have h44773 : b 18 = 18 := le_antisymm h75 h44772
  have h44774 : 96 ≤ C 36 := R.capLoRight (x:=18) (v:=18) h44773 h44764 h1
  have h44775 : b 36 ≠ 2 := R.capNe (x:=36) (v:=2) h137 h153 h44774
  have h44776 : b 36 ≠ 3 := R.capNe (x:=36) (v:=3) h133 h157 h44774
  have h44777 : b 36 ≠ 4 := R.capNe (x:=36) (v:=4) h129 h161 h44774
  have h44778 : b 36 ≠ 5 := R.capNe (x:=36) (v:=5) h125 h165 h44774
  have h44779 : b 36 ≠ 6 := R.capNe (x:=36) (v:=6) h121 h169 h44774
  have h44780 : b 36 ≠ 7 := R.capNe (x:=36) (v:=7) h117 h173 h44774
  have h44781 : b 36 ≠ 8 := R.capNe (x:=36) (v:=8) h113 h177 h44774
  have h44782 : 9 ≤ b 36 := a183 (b 36) h357 h44775 h44776 h44777 h44778 h44779 h44780 h44781
  have h44783 : b 36 = 9 := le_antisymm h147 h44782
  have h44784 : 66 ≤ C 27 := R.capLoLeft (x:=36) (v:=9) h44783 h44774 h181
  have h44789 : b 27 ≠ 18 := R.winNeY (x:=5) (y:=27) (v:=18) h37475 h23 h113 h44784 h37467 h17
  have h44790 : b 27 ≤ 17 := a177 (b 27) h111 h44789
  have h44791 : b 27 ≠ 16 := R.winNeY (x:=6) (y:=27) (v:=16) h37722 h27 h113 h44784 h43768 h37468
  have h44792 : b 27 ≠ 12 := R.winNeY (x:=8) (y:=27) (v:=12) h37659 h35 h113 h44784 h206 h43816
  have h44793 : b 27 ≠ 13 := R.winNeY (x:=8) (y:=27) (v:=13) h37659 h35 h113 h44784 h206 h43816
  have h44824 : 17 ≤ b 19 := R.lipLoForward (x:=18) h44772
  have h44828 : 16 ≤ b 20 := R.lipLoForward (x:=19) h44824
  have h44831 : 19 ≤ b 20 := a117 (b 20) h44828 h37604 h37605 h37606
  have h44832 : 18 ≤ b 21 := R.lipLoForward (x:=20) h44831
  have h44850 : 17 ≤ b 22 := R.lipLoForward (x:=21) h44832
  have h44867 : 16 ≤ b 23 := R.lipLoForward (x:=22) h44850
  have h44883 : 15 ≤ b 24 := R.lipLoForward (x:=23) h44867
  have h44898 : 14 ≤ b 25 := R.lipLoForward (x:=24) h44883
  have h44912 : 13 ≤ b 26 := R.lipLoForward (x:=25) h44898
  have h44925 : 12 ≤ b 27 := R.lipLoForward (x:=26) h44912
  have h44932 : 14 ≤ b 27 := a191 (b 27) h44925 h44792 h44793
  have h45036 : b 27 ≠ 17 := R.capNe (x:=27) (v:=17) h41 h177 h44784
  have h45037 : b 27 ≠ 14 := R.capNe (x:=27) (v:=14) h53 h165 h44784
  have h45038 : b 27 ≠ 15 := R.capNe (x:=27) (v:=15) h49 h169 h44784
  have h45039 : False := a192 (b 27) h44932 h44790 h45037 h45038 h44791 h45036
  exact h45039

theorem N401 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h41 : C 10 ≤ 17) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49)
    (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66)
    (h37592 : b 20 ≠ 4) (h37593 : b 20 ≠ 5) (h37594 : b 20 ≠ 6) (h37635 : b 18 ≠ 8) (h37662 : 32 ≤ C 16) (h37663 : b 16 ≠ 8)
    (h37664 : b 16 ≠ 9) (h37665 : b 16 ≠ 10) (h37666 : b 16 ≠ 11) (h37667 : b 16 ≠ 12) (h37668 : b 16 ≠ 13) (h37669 : b 16 ≠ 14)
    (h37670 : b 16 ≠ 15) (h37671 : b 19 ≠ 6) (h37672 : b 19 ≠ 7) (h37673 : b 19 ≠ 8) (h43799 : 6 ≤ b 16) (h43843 : b 16 ≠ 7)
    (branchEq : b 11 = 10) : False := by
  have h44580 : b 11 ≤ 10 := branchEq.le
  have h44581 : b 12 ≤ 11 := R.lipHiForward (x:=11) h44580
  have h44583 : b 13 ≤ 12 := R.lipHiForward (x:=12) h44581
  have h44585 : b 14 ≤ 13 := R.lipHiForward (x:=13) h44583
  have h44587 : b 15 ≤ 14 := R.lipHiForward (x:=14) h44585
  have h44589 : b 16 ≤ 15 := R.lipHiForward (x:=15) h44587
  have h44591 : b 16 ≤ 6 := a70 (b 16) h44589 h43843 h37663 h37664 h37665 h37666 h37667 h37668 h37669 h37670
  have h44592 : b 17 ≤ 7 := R.lipHiForward (x:=16) h44591
  have h44596 : b 18 ≤ 8 := R.lipHiForward (x:=17) h44592
  have h44600 : b 18 ≤ 7 := a66 (b 18) h44596 h37635
  have h44601 : b 19 ≤ 8 := R.lipHiForward (x:=18) h44600
  have h44605 : b 19 ≤ 5 := a67 (b 19) h44601 h37671 h37672 h37673
  have h44606 : b 20 ≤ 6 := R.lipHiForward (x:=19) h44605
  have h44609 : b 20 ≤ 3 := a68 (b 20) h44606 h37592 h37593 h37594
  have h44610 : b 21 ≤ 4 := R.lipHiForward (x:=20) h44609
  have h44628 : b 22 ≤ 5 := R.lipHiForward (x:=21) h44610
  have h44739 : b 16 = 6 := le_antisymm h44591 h43799
  have h44741 : 53 ≤ C 22 := R.capLoRight (x:=16) (v:=6) h44739 h37662 h41
  have h44747 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h44741
  have h44748 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h81 h97 h44741
  have h44749 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h44741
  have h44750 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h44741
  have h44751 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h44741
  have h44752 : False := a43 (b 22) h90 h44628 h44747 h44748 h44749 h44750 h44751
  exact h44752

theorem N400 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h11 : b 2 ≤ 2) (h17 : C 4 ≤ 4) (h33 : C 8 ≤ 12)
    (h41 : C 10 ≤ 17) (h45 : C 11 ≤ 21) (h51 : b 12 ≤ 12) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30)
    (h65 : C 16 ≤ 33) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h98 : 1 ≤ b 24) (h99 : b 24 ≤ 21) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63)
    (h109 : C 27 ≤ 66) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 72) (h121 : C 30 ≤ 75) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 82)
    (h133 : C 33 ≤ 86) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99) (h153 : C 38 ≤ 103)
    (h157 : C 39 ≤ 107) (h161 : C 40 ≤ 111) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129)
    (h196 : 1 ≤ C 2) (h198 : 2 ≤ b 2) (h37468 : C 5 ≤ 6) (h43769 : C 6 ≤ 8) (h43783 : 10 ≤ b 12) (h43816 : C 7 ≤ 9)
    (h43832 : C 9 ≤ 14) (branchEq : C 12 = 23) : False := by
  have h44533 : 23 ≤ C 12 := branchEq.ge
  have h44534 : C 12 ≤ 23 := branchEq.le
  have h44546 : b 12 ≠ 10 := R.capNe (x:=12) (v:=10) h9 h89 h44533
  have h44547 : b 12 ≠ 11 := R.capNe (x:=12) (v:=11) h5 h93 h44533
  have h44548 : 12 ≤ b 12 := a131 (b 12) h43783 h44546 h44547
  have h44549 : b 12 = 12 := le_antisymm h51 h44548
  have h44550 : 58 ≤ C 24 := R.capLoRight (x:=12) (v:=12) h44549 h44533 h1
  have h44551 : b 24 ≠ 1 := R.capNe (x:=24) (v:=1) h93 h101 h44550
  have h44552 : b 24 ≠ 2 := R.capNe (x:=24) (v:=2) h89 h105 h44550
  have h44553 : b 24 ≠ 3 := R.capNe (x:=24) (v:=3) h85 h109 h44550
  have h44554 : b 24 ≠ 4 := R.capNe (x:=24) (v:=4) h81 h113 h44550
  have h44555 : b 24 ≠ 5 := R.capNe (x:=24) (v:=5) h77 h117 h44550
  have h44556 : b 24 ≠ 6 := R.capNe (x:=24) (v:=6) h73 h121 h44550
  have h44557 : b 24 ≠ 7 := R.capNe (x:=24) (v:=7) h69 h125 h44550
  have h44558 : b 24 ≠ 8 := R.capNe (x:=24) (v:=8) h65 h129 h44550
  have h44559 : b 24 ≠ 9 := R.capNe (x:=24) (v:=9) h61 h133 h44550
  have h44560 : b 24 ≠ 10 := R.capNe (x:=24) (v:=10) h57 h137 h44550
  have h44561 : b 24 ≠ 11 := R.capNe (x:=24) (v:=11) h53 h141 h44550
  have h44562 : b 24 ≠ 12 := R.capNe (x:=24) (v:=12) h44534 h145 h44550
  have h44563 : b 24 ≠ 13 := R.capNe (x:=24) (v:=13) h45 h149 h44550
  have h44564 : b 24 ≠ 14 := R.capNe (x:=24) (v:=14) h41 h153 h44550
  have h44565 : b 24 ≠ 15 := R.capNe (x:=24) (v:=15) h43832 h157 h44550
  have h44566 : b 24 ≠ 16 := R.capNe (x:=24) (v:=16) h33 h161 h44550
  have h44567 : b 24 ≠ 17 := R.capNe (x:=24) (v:=17) h43816 h165 h44550
  have h44568 : b 24 ≠ 18 := R.capNe (x:=24) (v:=18) h43769 h169 h44550
  have h44569 : b 24 ≠ 19 := R.capNe (x:=24) (v:=19) h37468 h173 h44550
  have h44570 : b 24 ≠ 20 := R.capNe (x:=24) (v:=20) h17 h177 h44550
  have h44571 : 21 ≤ b 24 := a170 (b 24) h98 h44551 h44552 h44553 h44554 h44555 h44556 h44557 h44558 h44559 h44560 h44561 h44562 h44563 h44564 h44565 h44566 h44567 h44568 h44569 h44570
  have h44578 : False := R.winFalse (x:=2) (y:=24) h198 h11 h44571 h99 h101 h44550 h196 h5
  exact h44578

theorem N399 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h41 : C 10 ≤ 17) (h43 : b 10 ≤ 10) (h67 : b 16 ≤ 16) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66)
    (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 72) (h121 : C 30 ≤ 75) (h125 : C 31 ≤ 78) (h130 : 1 ≤ b 32) (h131 : b 32 ≤ 13)
    (h133 : C 33 ≤ 86) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99) (h153 : C 38 ≤ 103)
    (h157 : C 39 ≤ 107) (h161 : C 40 ≤ 111) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129)
    (h37477 : 17 ≤ C 10) (h37545 : 10 ≤ b 10) (h37663 : b 16 ≠ 8) (h37664 : b 16 ≠ 9) (h37665 : b 16 ≠ 10) (h37666 : b 16 ≠ 11)
    (h37667 : b 16 ≠ 12) (h37668 : b 16 ≠ 13) (h37669 : b 16 ≠ 14) (h37670 : b 16 ≠ 15) (h43799 : 6 ≤ b 16) (h43832 : C 9 ≤ 14)
    (h43843 : b 16 ≠ 7) (branchEq : C 16 = 33) : False := by
  have h44494 : 33 ≤ C 16 := branchEq.ge
  have h44507 : b 16 ≠ 6 := R.capNe (x:=16) (v:=6) h41 h89 h44494
  have h44508 : 16 ≤ b 16 := a34 (b 16) h43799 h44507 h43843 h37663 h37664 h37665 h37666 h37667 h37668 h37669 h37670
  have h44509 : b 16 = 16 := le_antisymm h67 h44508
  have h44510 : 82 ≤ C 32 := R.capLoRight (x:=16) (v:=16) h44509 h44494 h1
  have h44511 : b 32 ≠ 1 := R.capNe (x:=32) (v:=1) h125 h133 h44510
  have h44512 : b 32 ≠ 2 := R.capNe (x:=32) (v:=2) h121 h137 h44510
  have h44513 : b 32 ≠ 3 := R.capNe (x:=32) (v:=3) h117 h141 h44510
  have h44514 : b 32 ≠ 4 := R.capNe (x:=32) (v:=4) h113 h145 h44510
  have h44515 : b 32 ≠ 5 := R.capNe (x:=32) (v:=5) h109 h149 h44510
  have h44516 : b 32 ≠ 6 := R.capNe (x:=32) (v:=6) h105 h153 h44510
  have h44517 : b 32 ≠ 7 := R.capNe (x:=32) (v:=7) h101 h157 h44510
  have h44518 : b 32 ≠ 8 := R.capNe (x:=32) (v:=8) h97 h161 h44510
  have h44519 : b 32 ≠ 9 := R.capNe (x:=32) (v:=9) h93 h165 h44510
  have h44520 : b 32 ≠ 10 := R.capNe (x:=32) (v:=10) h89 h169 h44510
  have h44521 : b 32 ≠ 11 := R.capNe (x:=32) (v:=11) h85 h173 h44510
  have h44522 : b 32 ≠ 12 := R.capNe (x:=32) (v:=12) h81 h177 h44510
  have h44523 : 13 ≤ b 32 := a145 (b 32) h130 h44511 h44512 h44513 h44514 h44515 h44516 h44517 h44518 h44519 h44520 h44521 h44522
  have h44532 : False := R.winFalse (x:=10) (y:=32) h37545 h43 h44523 h131 h133 h44510 h37477 h43832
  exact h44532

theorem N398 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h41 : C 10 ≤ 17) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h37592 : b 20 ≠ 4) (h37593 : b 20 ≠ 5)
    (h37594 : b 20 ≠ 6) (h37635 : b 18 ≠ 8) (h37671 : b 19 ≠ 6) (h37672 : b 19 ≠ 7) (h37673 : b 19 ≠ 8) (h43862 : b 22 ≠ 5)
    (h44027 : 32 ≤ C 16) (branchEq : b 16 = 6) : False := by
  have h44344 : 6 ≤ b 16 := branchEq.ge
  have h44345 : b 16 ≤ 6 := branchEq.le
  have h44355 : b 17 ≤ 7 := R.lipHiForward (x:=16) h44345
  have h44359 : b 18 ≤ 8 := R.lipHiForward (x:=17) h44355
  have h44363 : b 18 ≤ 7 := a66 (b 18) h44359 h37635
  have h44364 : b 19 ≤ 8 := R.lipHiForward (x:=18) h44363
  have h44368 : b 19 ≤ 5 := a67 (b 19) h44364 h37671 h37672 h37673
  have h44369 : b 20 ≤ 6 := R.lipHiForward (x:=19) h44368
  have h44372 : b 20 ≤ 3 := a68 (b 20) h44369 h37592 h37593 h37594
  have h44373 : b 21 ≤ 4 := R.lipHiForward (x:=20) h44372
  have h44377 : b 22 ≤ 5 := R.lipHiForward (x:=21) h44373
  have h44382 : b 22 ≤ 4 := a5 (b 22) h44377 h43862
  have h44487 : b 16 = 6 := le_antisymm h44345 h44344
  have h44488 : 53 ≤ C 22 := R.capLoRight (x:=16) (v:=6) h44487 h44027 h41
  have h44489 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h44488
  have h44490 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h81 h97 h44488
  have h44491 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h44488
  have h44492 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h44488
  have h44493 : False := a73 (b 22) h90 h44382 h44489 h44490 h44491 h44492
  exact h44493

theorem N397 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h57 : C 14 ≤ 27) (h63 : b 15 ≤ 15) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 103) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 107)
    (h296 : 99 ≤ C 37) (h328 : b 37 ≠ 4) (h329 : b 37 ≠ 5) (h330 : b 37 ≠ 6) (h331 : b 37 ≠ 7) (h356 : 102 ≤ C 38)
    (h37604 : b 20 ≠ 16) (h37605 : b 20 ≠ 17) (h37606 : b 20 ≠ 18) (h37641 : b 18 ≠ 14) (h37642 : b 18 ≠ 15) (h37680 : b 19 ≠ 15)
    (h37681 : b 19 ≠ 16) (h43875 : b 22 ≠ 18) (h43899 : b 21 ≠ 18) (h44027 : 32 ≤ C 16) (branchEq : b 16 = 16) : False := by
  have h44044 : 16 ≤ b 16 := branchEq.ge
  have h44045 : b 16 ≤ 16 := branchEq.le
  have h44046 : 15 ≤ b 15 := R.lipLoBack (x:=15) h44044
  have h44055 : 15 ≤ b 17 := R.lipLoForward (x:=16) h44044
  have h44059 : 14 ≤ b 18 := R.lipLoForward (x:=17) h44055
  have h44064 : 16 ≤ b 18 := a53 (b 18) h44059 h37641 h37642
  have h44065 : 15 ≤ b 19 := R.lipLoForward (x:=18) h44064
  have h44069 : 17 ≤ b 19 := a63 (b 19) h44065 h37680 h37681
  have h44070 : 16 ≤ b 20 := R.lipLoForward (x:=19) h44069
  have h44073 : 19 ≤ b 20 := a117 (b 20) h44070 h37604 h37605 h37606
  have h44074 : 18 ≤ b 21 := R.lipLoForward (x:=20) h44073
  have h44079 : 19 ≤ b 21 := a122 (b 21) h44074 h43899
  have h44080 : 18 ≤ b 22 := R.lipLoForward (x:=21) h44079
  have h44085 : 19 ≤ b 22 := a122 (b 22) h44080 h43875
  have h44086 : 18 ≤ b 23 := R.lipLoForward (x:=22) h44085
  have h44104 : 17 ≤ b 24 := R.lipLoForward (x:=23) h44086
  have h44121 : 16 ≤ b 25 := R.lipLoForward (x:=24) h44104
  have h44137 : 15 ≤ b 26 := R.lipLoForward (x:=25) h44121
  have h44152 : 14 ≤ b 27 := R.lipLoForward (x:=26) h44137
  have h44166 : 13 ≤ b 28 := R.lipLoForward (x:=27) h44152
  have h44179 : 12 ≤ b 29 := R.lipLoForward (x:=28) h44166
  have h44191 : 11 ≤ b 30 := R.lipLoForward (x:=29) h44179
  have h44202 : 10 ≤ b 31 := R.lipLoForward (x:=30) h44191
  have h44212 : 9 ≤ b 32 := R.lipLoForward (x:=31) h44202
  have h44221 : 8 ≤ b 33 := R.lipLoForward (x:=32) h44212
  have h44229 : 7 ≤ b 34 := R.lipLoForward (x:=33) h44221
  have h44236 : 6 ≤ b 35 := R.lipLoForward (x:=34) h44229
  have h44242 : 5 ≤ b 36 := R.lipLoForward (x:=35) h44236
  have h44246 : 4 ≤ b 37 := R.lipLoForward (x:=36) h44242
  have h44248 : 8 ≤ b 37 := a190 (b 37) h44246 h328 h329 h330 h331
  have h44249 : 7 ≤ b 38 := R.lipLoForward (x:=37) h44248
  have h44298 : C 15 ≤ 29 := R.winHiX (x:=15) (y:=37) h44046 h63 h44248 h151 h153 h296 h57
  have h44301 : C 38 ≤ 102 := R.winHiY (x:=16) (y:=38) h44044 h44045 h44249 h155 h157 h44027 h44298
  have h44302 : 29 ≤ C 15 := R.winLoPrev (x:=16) (y:=38) h44044 h44045 h44249 h155 h157 h356 h44027
  have h44343 : False := R.winFalse (x:=15) (y:=37) h44046 h63 h44248 h151 h44301 h296 h44302 h57
  exact h44343

theorem N396 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h41 : C 10 ≤ 17) (h57 : C 14 ≤ 27) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60)
    (h105 : C 26 ≤ 63) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 103) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 107) (h296 : 99 ≤ C 37)
    (h328 : b 37 ≠ 4) (h329 : b 37 ≠ 5) (h330 : b 37 ≠ 6) (h331 : b 37 ≠ 7) (h356 : 102 ≤ C 38) (h37592 : b 20 ≠ 4)
    (h37593 : b 20 ≠ 5) (h37594 : b 20 ≠ 6) (h37604 : b 20 ≠ 16) (h37605 : b 20 ≠ 17) (h37606 : b 20 ≠ 18) (h37635 : b 18 ≠ 8)
    (h37641 : b 18 ≠ 14) (h37642 : b 18 ≠ 15) (h37663 : b 16 ≠ 8) (h37664 : b 16 ≠ 9) (h37665 : b 16 ≠ 10) (h37666 : b 16 ≠ 11)
    (h37667 : b 16 ≠ 12) (h37668 : b 16 ≠ 13) (h37669 : b 16 ≠ 14) (h37670 : b 16 ≠ 15) (h37671 : b 19 ≠ 6) (h37672 : b 19 ≠ 7)
    (h37673 : b 19 ≠ 8) (h37680 : b 19 ≠ 15) (h37681 : b 19 ≠ 16) (h43799 : 6 ≤ b 16) (h43843 : b 16 ≠ 7) (h43862 : b 22 ≠ 5)
    (h43875 : b 22 ≠ 18) (h43899 : b 21 ≠ 18) (branchEq : C 16 = 32) : False := by
  have h44027 : 32 ≤ C 16 := branchEq.ge
  rcases a69 (b 16) h43799 h67 h43843 h37663 h37664 h37665 h37666 h37667 h37668 h37669 h37670 with hcase | hcase
  · exact N397 (R:=R) h57 h63 h151 h153 h155 h157 h296 h328 h329 h330 h331 h356 h37604 h37605 h37606 h37641 h37642 h37680 h37681 h43875 h43899 h44027 hcase
  · exact N398 (R:=R) h41 h73 h77 h81 h85 h90 h93 h97 h101 h105 h37592 h37593 h37594 h37635 h37671 h37672 h37673 h43862 h44027 hcase

end OddIntervalColoring.Replay45H135
