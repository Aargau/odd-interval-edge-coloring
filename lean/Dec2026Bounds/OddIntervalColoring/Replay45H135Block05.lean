import Dec2026Bounds.OddIntervalColoring.Replay45H135Bounds


namespace OddIntervalColoring.Replay45H135

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N107 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h41 : C 10 ≤ 17) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h61 : C 15 ≤ 30) (h70 : 1 ≤ b 17) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3587 : C 16 ≤ 32)
    (h8879 : 14 ≤ C 9) (h8891 : b 16 ≠ 7) (branchEq : b 9 = 8) : False := by
  have h13136 : 8 ≤ b 9 := branchEq.ge
  have h13137 : b 9 ≤ 8 := branchEq.le
  have h13138 : b 10 ≤ 9 := R.lipHiForward (x:=9) h13137
  have h13140 : b 11 ≤ 10 := R.lipHiForward (x:=10) h13138
  have h13142 : b 12 ≤ 11 := R.lipHiForward (x:=11) h13140
  have h13144 : b 13 ≤ 12 := R.lipHiForward (x:=12) h13142
  have h13146 : b 14 ≤ 13 := R.lipHiForward (x:=13) h13144
  have h13148 : b 15 ≤ 14 := R.lipHiForward (x:=14) h13146
  have h13150 : b 16 ≤ 15 := R.lipHiForward (x:=15) h13148
  have h13152 : b 16 ≤ 6 := a70 (b 16) h13150 h8891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h13153 : b 17 ≤ 7 := R.lipHiForward (x:=16) h13152
  have h13257 : b 9 = 8 := le_antisymm h13137 h13136
  have h13258 : 36 ≤ C 17 := R.capLoRight (x:=9) (v:=8) h13257 h8879 h5
  have h13259 : b 17 ≠ 1 := R.capNe (x:=17) (v:=1) h3587 h73 h13258
  have h13260 : b 17 ≠ 2 := R.capNe (x:=17) (v:=2) h61 h77 h13258
  have h13261 : b 17 ≠ 3 := R.capNe (x:=17) (v:=3) h57 h81 h13258
  have h13262 : b 17 ≠ 4 := R.capNe (x:=17) (v:=4) h53 h85 h13258
  have h13263 : b 17 ≠ 5 := R.capNe (x:=17) (v:=5) h49 h89 h13258
  have h13264 : b 17 ≠ 6 := R.capNe (x:=17) (v:=6) h45 h93 h13258
  have h13265 : b 17 ≠ 7 := R.capNe (x:=17) (v:=7) h41 h97 h13258
  have h13266 : False := a49 (b 17) h70 h13153 h13259 h13260 h13261 h13262 h13263 h13264 h13265
  exact h13266

theorem N106 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h12695 : 45 ≤ C 20) (h12696 : C 20 ≤ 45) (branchEq : b 20 = 2) : False := by
  have h12972 : 2 ≤ b 20 := branchEq.ge
  have h12973 : b 20 ≤ 2 := branchEq.le
  have h12980 : b 21 ≤ 3 := R.lipHiForward (x:=20) h12973
  have h12999 : b 22 ≤ 4 := R.lipHiForward (x:=21) h12980
  have h13128 : b 20 = 2 := le_antisymm h12973 h12972
  have h13130 : 53 ≤ C 22 := R.capLoRight (x:=20) (v:=2) h13128 h12695 h73
  have h13131 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h13130
  have h13132 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h12696 h97 h13130
  have h13133 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h13130
  have h13134 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h13130
  have h13135 : False := a73 (b 22) h90 h12999 h13131 h13132 h13133 h13134
  exact h13135

theorem N105 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h31 : b 7 ≤ 7) (h35 : b 8 ≤ 8) (h119 : b 29 ≤ 16) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h206 : 12 ≤ C 8)
    (h3010 : 8 ≤ b 8) (h3051 : 7 ≤ b 7) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9) (h3642 : b 29 ≠ 14)
    (h3677 : b 29 ≠ 11) (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13) (h3680 : b 29 ≠ 15) (h3881 : 71 ≤ C 29) (branchEq : b 20 = 20) : False := by
  have h12726 : 20 ≤ b 20 := branchEq.ge
  have h12736 : 19 ≤ b 21 := R.lipLoForward (x:=20) h12726
  have h12755 : 18 ≤ b 22 := R.lipLoForward (x:=21) h12736
  have h12773 : 17 ≤ b 23 := R.lipLoForward (x:=22) h12755
  have h12790 : 16 ≤ b 24 := R.lipLoForward (x:=23) h12773
  have h12806 : 15 ≤ b 25 := R.lipLoForward (x:=24) h12790
  have h12821 : 14 ≤ b 26 := R.lipLoForward (x:=25) h12806
  have h12835 : 13 ≤ b 27 := R.lipLoForward (x:=26) h12821
  have h12848 : 12 ≤ b 28 := R.lipLoForward (x:=27) h12835
  have h12860 : 11 ≤ b 29 := R.lipLoForward (x:=28) h12848
  have h12867 : 16 ≤ b 29 := a65 (b 29) h12860 h3677 h3678 h3679 h3642 h3680
  have h12868 : 15 ≤ b 30 := R.lipLoForward (x:=29) h12867
  have h12969 : 75 ≤ C 30 := R.winLoNext (x:=7) (y:=29) h3051 h31 h12867 h119 h3881 h3559 h3546
  have h12971 : False := R.winFalse (x:=8) (y:=30) h3010 h35 h12868 h123 h125 h12969 h206 h3560
  exact h12971

theorem N104 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h31 : b 7 ≤ 7) (h35 : b 8 ≤ 8) (h43 : b 10 ≤ 10) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42)
    (h82 : 1 ≤ b 20) (h83 : b 20 ≤ 20) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h119 : b 29 ≤ 16) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h206 : 12 ≤ C 8)
    (h3010 : 8 ≤ b 8) (h3051 : 7 ≤ b 7) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9) (h3642 : b 29 ≠ 14)
    (h3677 : b 29 ≠ 11) (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13) (h3680 : b 29 ≠ 15) (h3881 : 71 ≤ C 29) (h8880 : C 9 ≤ 14)
    (h11655 : 17 ≤ C 10) (h11669 : 10 ≤ b 10) (h11672 : b 20 ≠ 4) (h11673 : b 20 ≠ 5) (h11674 : b 20 ≠ 6) (h11675 : b 20 ≠ 7)
    (h11676 : b 20 ≠ 8) (h11677 : b 20 ≠ 9) (h11678 : b 20 ≠ 10) (h11679 : b 20 ≠ 11) (h11680 : b 20 ≠ 12) (h11681 : b 20 ≠ 13)
    (h11682 : b 20 ≠ 14) (h11683 : b 20 ≠ 15) (h11684 : b 20 ≠ 16) (h11685 : b 20 ≠ 17) (h11686 : b 20 ≠ 18) (h11687 : b 20 ≠ 19)
    (branchEq : C 20 = 45) : False := by
  have h12695 : 45 ≤ C 20 := branchEq.ge
  have h12696 : C 20 ≤ 45 := branchEq.le
  have h12715 : b 20 ≠ 3 := R.capNe (x:=20) (v:=3) h69 h93 h12695
  have h12724 : b 20 ≠ 1 := R.winNeY (x:=10) (y:=20) (v:=1) h11669 h43 h85 h12695 h11655 h8880
  have h12725 : 2 ≤ b 20 := a41 (b 20) h82 h12724
  rcases a74 (b 20) h12725 h83 h12715 h11672 h11673 h11674 h11675 h11676 h11677 h11678 h11679 h11680 h11681 h11682 h11683 h11684 h11685 h11686 h11687 with hcase | hcase
  · exact N105 (R:=R) h31 h35 h119 h123 h125 h206 h3010 h3051 h3546 h3559 h3560 h3642 h3677 h3678 h3679 h3680 h3881 hcase
  · exact N106 (R:=R) h73 h77 h85 h90 h93 h97 h101 h105 h12695 h12696 hcase

theorem N103 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h3013 : b 16 ≠ 8)
    (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14)
    (h3586 : 32 ≤ C 16) (h8891 : b 16 ≠ 7) (h8936 : b 18 ≠ 8) (h11656 : C 10 ≤ 17) (h11672 : b 20 ≠ 4) (h11673 : b 20 ≠ 5)
    (h11674 : b 20 ≠ 6) (h11729 : b 19 ≠ 6) (h11730 : b 19 ≠ 7) (h11731 : b 19 ≠ 8) (h11785 : C 20 ≤ 44) (h11797 : 5 ≤ b 16)
    (branchEq : b 11 = 9) : False := by
  have h12507 : 9 ≤ b 11 := branchEq.ge
  have h12508 : b 11 ≤ 9 := branchEq.le
  have h12509 : b 12 ≤ 10 := R.lipHiForward (x:=11) h12508
  have h12512 : b 13 ≤ 11 := R.lipHiForward (x:=12) h12509
  have h12515 : b 14 ≤ 12 := R.lipHiForward (x:=13) h12512
  have h12518 : b 15 ≤ 13 := R.lipHiForward (x:=14) h12515
  have h12521 : b 16 ≤ 14 := R.lipHiForward (x:=15) h12518
  have h12523 : b 16 ≤ 6 := a71 (b 16) h12521 h8891 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h12524 : b 17 ≤ 7 := R.lipHiForward (x:=16) h12523
  have h12528 : b 18 ≤ 8 := R.lipHiForward (x:=17) h12524
  have h12532 : b 18 ≤ 7 := a66 (b 18) h12528 h8936
  have h12533 : b 19 ≤ 8 := R.lipHiForward (x:=18) h12532
  have h12537 : b 19 ≤ 5 := a67 (b 19) h12533 h11729 h11730 h11731
  have h12538 : b 20 ≤ 6 := R.lipHiForward (x:=19) h12537
  have h12540 : b 20 ≤ 3 := a68 (b 20) h12538 h11672 h11673 h11674
  have h12541 : b 21 ≤ 4 := R.lipHiForward (x:=20) h12540
  have h12559 : b 22 ≤ 5 := R.lipHiForward (x:=21) h12541
  have h12681 : b 11 = 9 := le_antisymm h12508 h12507
  have h12682 : C 11 ≤ 18 := R.capHi (x:=11) (v:=9) h12681 h9 h11785
  have h12683 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h12682 h85 h3586
  have h12684 : 6 ≤ b 16 := a0 (b 16) h11797 h12683
  have h12685 : b 16 = 6 := le_antisymm h12523 h12684
  have h12686 : 53 ≤ C 22 := R.capLoRight (x:=16) (v:=6) h12685 h3586 h11656
  have h12689 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h12686
  have h12690 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h11785 h97 h12686
  have h12691 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h12686
  have h12692 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h12686
  have h12693 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h12686
  have h12694 : False := a43 (b 22) h90 h12559 h12689 h12690 h12691 h12692 h12693
  exact h12694

theorem N102 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h3013 : b 16 ≠ 8)
    (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14)
    (h3020 : b 16 ≠ 15) (h3586 : 32 ≤ C 16) (h8891 : b 16 ≠ 7) (h8936 : b 18 ≠ 8) (h11656 : C 10 ≤ 17) (h11672 : b 20 ≠ 4)
    (h11673 : b 20 ≠ 5) (h11674 : b 20 ≠ 6) (h11729 : b 19 ≠ 6) (h11730 : b 19 ≠ 7) (h11731 : b 19 ≠ 8) (h11785 : C 20 ≤ 44)
    (h11797 : 5 ≤ b 16) (branchEq : b 11 = 10) : False := by
  have h12314 : 10 ≤ b 11 := branchEq.ge
  have h12315 : b 11 ≤ 10 := branchEq.le
  have h12318 : b 12 ≤ 11 := R.lipHiForward (x:=11) h12315
  have h12322 : b 13 ≤ 12 := R.lipHiForward (x:=12) h12318
  have h12326 : b 14 ≤ 13 := R.lipHiForward (x:=13) h12322
  have h12330 : b 15 ≤ 14 := R.lipHiForward (x:=14) h12326
  have h12332 : b 16 ≤ 15 := R.lipHiForward (x:=15) h12330
  have h12334 : b 16 ≤ 6 := a70 (b 16) h12332 h8891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h12335 : b 17 ≤ 7 := R.lipHiForward (x:=16) h12334
  have h12339 : b 18 ≤ 8 := R.lipHiForward (x:=17) h12335
  have h12343 : b 18 ≤ 7 := a66 (b 18) h12339 h8936
  have h12344 : b 19 ≤ 8 := R.lipHiForward (x:=18) h12343
  have h12348 : b 19 ≤ 5 := a67 (b 19) h12344 h11729 h11730 h11731
  have h12349 : b 20 ≤ 6 := R.lipHiForward (x:=19) h12348
  have h12351 : b 20 ≤ 3 := a68 (b 20) h12349 h11672 h11673 h11674
  have h12352 : b 21 ≤ 4 := R.lipHiForward (x:=20) h12351
  have h12370 : b 22 ≤ 5 := R.lipHiForward (x:=21) h12352
  have h12492 : b 11 = 10 := le_antisymm h12315 h12314
  have h12493 : C 11 ≤ 19 := R.capHi (x:=11) (v:=10) h12492 h5 h85
  have h12495 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h12493 h85 h3586
  have h12496 : 6 ≤ b 16 := a0 (b 16) h11797 h12495
  have h12497 : b 16 = 6 := le_antisymm h12334 h12496
  have h12498 : 53 ≤ C 22 := R.capLoRight (x:=16) (v:=6) h12497 h3586 h11656
  have h12501 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h12498
  have h12502 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h11785 h97 h12498
  have h12503 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h12498
  have h12504 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h12498
  have h12505 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h12498
  have h12506 : False := a43 (b 22) h90 h12370 h12501 h12502 h12503 h12504 h12505
  exact h12506

theorem N101 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h3586 : 32 ≤ C 16) (h8936 : b 18 ≠ 8)
    (h11656 : C 10 ≤ 17) (h11672 : b 20 ≠ 4) (h11673 : b 20 ≠ 5) (h11674 : b 20 ≠ 6) (h11729 : b 19 ≠ 6) (h11730 : b 19 ≠ 7)
    (h11731 : b 19 ≠ 8) (h11785 : C 20 ≤ 44) (branchEq : b 16 = 6) : False := by
  have h12149 : 6 ≤ b 16 := branchEq.ge
  have h12150 : b 16 ≤ 6 := branchEq.le
  have h12159 : b 17 ≤ 7 := R.lipHiForward (x:=16) h12150
  have h12163 : b 18 ≤ 8 := R.lipHiForward (x:=17) h12159
  have h12167 : b 18 ≤ 7 := a66 (b 18) h12163 h8936
  have h12168 : b 19 ≤ 8 := R.lipHiForward (x:=18) h12167
  have h12172 : b 19 ≤ 5 := a67 (b 19) h12168 h11729 h11730 h11731
  have h12173 : b 20 ≤ 6 := R.lipHiForward (x:=19) h12172
  have h12175 : b 20 ≤ 3 := a68 (b 20) h12173 h11672 h11673 h11674
  have h12176 : b 21 ≤ 4 := R.lipHiForward (x:=20) h12175
  have h12183 : b 22 ≤ 5 := R.lipHiForward (x:=21) h12176
  have h12306 : b 16 = 6 := le_antisymm h12150 h12149
  have h12307 : 53 ≤ C 22 := R.capLoRight (x:=16) (v:=6) h12306 h3586 h11656
  have h12308 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h12307
  have h12309 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h11785 h97 h12307
  have h12310 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h12307
  have h12311 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h12307
  have h12312 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h12307
  have h12313 : False := a43 (b 22) h90 h12183 h12308 h12309 h12310 h12311 h12312
  exact h12313

theorem N100 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h31 : b 7 ≤ 7) (h35 : b 8 ≤ 8) (h119 : b 29 ≤ 16) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h206 : 12 ≤ C 8)
    (h3010 : 8 ≤ b 8) (h3051 : 7 ≤ b 7) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9) (h3642 : b 29 ≠ 14)
    (h3677 : b 29 ≠ 11) (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13) (h3680 : b 29 ≠ 15) (h3881 : 71 ≤ C 29) (h8942 : b 18 ≠ 14)
    (h8943 : b 18 ≠ 15) (h11684 : b 20 ≠ 16) (h11685 : b 20 ≠ 17) (h11686 : b 20 ≠ 18) (h11687 : b 20 ≠ 19) (h11738 : b 19 ≠ 15)
    (h11739 : b 19 ≠ 16) (branchEq : b 16 = 16) : False := by
  have h11902 : 16 ≤ b 16 := branchEq.ge
  have h11912 : 15 ≤ b 17 := R.lipLoForward (x:=16) h11902
  have h11916 : 14 ≤ b 18 := R.lipLoForward (x:=17) h11912
  have h11921 : 16 ≤ b 18 := a53 (b 18) h11916 h8942 h8943
  have h11922 : 15 ≤ b 19 := R.lipLoForward (x:=18) h11921
  have h11925 : 17 ≤ b 19 := a63 (b 19) h11922 h11738 h11739
  have h11926 : 16 ≤ b 20 := R.lipLoForward (x:=19) h11925
  have h11929 : 20 ≤ b 20 := a64 (b 20) h11926 h11684 h11685 h11686 h11687
  have h11930 : 19 ≤ b 21 := R.lipLoForward (x:=20) h11929
  have h11938 : 18 ≤ b 22 := R.lipLoForward (x:=21) h11930
  have h11953 : 17 ≤ b 23 := R.lipLoForward (x:=22) h11938
  have h11970 : 16 ≤ b 24 := R.lipLoForward (x:=23) h11953
  have h11986 : 15 ≤ b 25 := R.lipLoForward (x:=24) h11970
  have h12001 : 14 ≤ b 26 := R.lipLoForward (x:=25) h11986
  have h12015 : 13 ≤ b 27 := R.lipLoForward (x:=26) h12001
  have h12028 : 12 ≤ b 28 := R.lipLoForward (x:=27) h12015
  have h12040 : 11 ≤ b 29 := R.lipLoForward (x:=28) h12028
  have h12047 : 16 ≤ b 29 := a65 (b 29) h12040 h3677 h3678 h3679 h3642 h3680
  have h12048 : 15 ≤ b 30 := R.lipLoForward (x:=29) h12047
  have h12147 : 75 ≤ C 30 := R.winLoNext (x:=7) (y:=29) h3051 h31 h12047 h119 h3881 h3559 h3546
  have h12148 : False := R.winFalse (x:=8) (y:=30) h3010 h35 h12048 h123 h125 h12147 h206 h3560
  exact h12148

theorem N99 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h31 : b 7 ≤ 7) (h35 : b 8 ≤ 8) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42)
    (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63)
    (h109 : C 27 ≤ 66) (h119 : b 29 ≤ 16) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8)
    (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13)
    (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3051 : 7 ≤ b 7) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9)
    (h3586 : 32 ≤ C 16) (h3642 : b 29 ≠ 14) (h3677 : b 29 ≠ 11) (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13) (h3680 : b 29 ≠ 15)
    (h3881 : 71 ≤ C 29) (h8891 : b 16 ≠ 7) (h8936 : b 18 ≠ 8) (h8942 : b 18 ≠ 14) (h8943 : b 18 ≠ 15) (h11656 : C 10 ≤ 17)
    (h11672 : b 20 ≠ 4) (h11673 : b 20 ≠ 5) (h11674 : b 20 ≠ 6) (h11684 : b 20 ≠ 16) (h11685 : b 20 ≠ 17) (h11686 : b 20 ≠ 18)
    (h11687 : b 20 ≠ 19) (h11729 : b 19 ≠ 6) (h11730 : b 19 ≠ 7) (h11731 : b 19 ≠ 8) (h11738 : b 19 ≠ 15) (h11739 : b 19 ≠ 16)
    (h11785 : C 20 ≤ 44) (branchEq : b 11 = 11) : False := by
  have h11813 : 11 ≤ b 11 := branchEq.ge
  have h11815 : 10 ≤ b 12 := R.lipLoForward (x:=11) h11813
  have h11818 : 9 ≤ b 13 := R.lipLoForward (x:=12) h11815
  have h11821 : 8 ≤ b 14 := R.lipLoForward (x:=13) h11818
  have h11824 : 7 ≤ b 15 := R.lipLoForward (x:=14) h11821
  have h11827 : 6 ≤ b 16 := R.lipLoForward (x:=15) h11824
  rcases a69 (b 16) h11827 h67 h8891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 with hcase | hcase
  · exact N100 (R:=R) h31 h35 h119 h123 h125 h206 h3010 h3051 h3546 h3559 h3560 h3642 h3677 h3678 h3679 h3680 h3881 h8942 h8943 h11684 h11685 h11686 h11687 h11738 h11739 hcase
  · exact N101 (R:=R) h69 h73 h77 h85 h90 h93 h97 h101 h105 h109 h3586 h8936 h11656 h11672 h11673 h11674 h11729 h11730 h11731 h11785 hcase

theorem N98 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h31 : b 7 ≤ 7) (h35 : b 8 ≤ 8) (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 23)
    (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h119 : b 29 ≤ 16)
    (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15)
    (h3051 : 7 ≤ b 7) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3642 : b 29 ≠ 14)
    (h3677 : b 29 ≠ 11) (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13) (h3680 : b 29 ≠ 15) (h3881 : 71 ≤ C 29) (h8891 : b 16 ≠ 7)
    (h8936 : b 18 ≠ 8) (h8942 : b 18 ≠ 14) (h8943 : b 18 ≠ 15) (h11656 : C 10 ≤ 17) (h11672 : b 20 ≠ 4) (h11673 : b 20 ≠ 5)
    (h11674 : b 20 ≠ 6) (h11684 : b 20 ≠ 16) (h11685 : b 20 ≠ 17) (h11686 : b 20 ≠ 18) (h11687 : b 20 ≠ 19) (h11706 : 9 ≤ b 11)
    (h11721 : 4 ≤ b 16) (h11729 : b 19 ≠ 6) (h11730 : b 19 ≠ 7) (h11731 : b 19 ≠ 8) (h11738 : b 19 ≠ 15) (h11739 : b 19 ≠ 16)
    (branchEq : C 20 = 44) : False := by
  have h11785 : C 20 ≤ 44 := branchEq.le
  have h11796 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h49 h11785 h3586
  have h11797 : 5 ≤ b 16 := a72 (b 16) h11721 h11796
  rcases a40 (b 11) h11706 h47 with hcase | hcase | hcase
  · exact N99 (R:=R) h31 h35 h67 h69 h73 h77 h85 h90 h93 h97 h101 h105 h109 h119 h123 h125 h206 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3051 h3546 h3559 h3560 h3586 h3642 h3677 h3678 h3679 h3680 h3881 h8891 h8936 h8942 h8943 h11656 h11672 h11673 h11674 h11684 h11685 h11686 h11687 h11729 h11730 h11731 h11738 h11739 h11785 hcase
  · exact N102 (R:=R) h5 h69 h73 h77 h85 h90 h93 h97 h101 h105 h109 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3586 h8891 h8936 h11656 h11672 h11673 h11674 h11729 h11730 h11731 h11785 h11797 hcase
  · exact N103 (R:=R) h9 h69 h73 h77 h85 h90 h93 h97 h101 h105 h109 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3586 h8891 h8936 h11656 h11672 h11673 h11674 h11729 h11730 h11731 h11785 h11797 hcase

theorem N97 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h31 : b 7 ≤ 7)
    (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21) (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 23)
    (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39)
    (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h83 : b 20 ≤ 20) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h113 : C 28 ≤ 69)
    (h119 : b 29 ≤ 16) (h121 : C 30 ≤ 75) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 82) (h133 : C 33 ≤ 86)
    (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99) (h206 : 12 ≤ C 8) (h3004 : C 5 ≤ 5)
    (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12)
    (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3051 : 7 ≤ b 7) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7)
    (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3642 : b 29 ≠ 14) (h3677 : b 29 ≠ 11) (h3678 : b 29 ≠ 12)
    (h3679 : b 29 ≠ 13) (h3680 : b 29 ≠ 15) (h3881 : 71 ≤ C 29) (h3882 : C 29 ≤ 71) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106)
    (h8880 : C 9 ≤ 14) (h8891 : b 16 ≠ 7) (h8914 : 8 ≤ b 10) (h8935 : 37 ≤ C 18) (h8936 : b 18 ≠ 8) (h8942 : b 18 ≠ 14)
    (h8943 : b 18 ≠ 15) (branchEq : C 10 = 17) : False := by
  have h11655 : 17 ≤ C 10 := branchEq.ge
  have h11656 : C 10 ≤ 17 := branchEq.le
  have h11667 : b 10 ≠ 8 := R.capNe (x:=10) (v:=8) h9 h73 h11655
  have h11668 : b 10 ≠ 9 := R.capNe (x:=10) (v:=9) h5 h77 h11655
  have h11669 : 10 ≤ b 10 := a75 (b 10) h8914 h11667 h11668
  have h11670 : b 10 = 10 := le_antisymm h43 h11669
  have h11671 : 44 ≤ C 20 := R.capLoRight (x:=10) (v:=10) h11670 h11655 h1
  have h11672 : b 20 ≠ 4 := R.capNe (x:=20) (v:=4) h3587 h97 h11671
  have h11673 : b 20 ≠ 5 := R.capNe (x:=20) (v:=5) h61 h101 h11671
  have h11674 : b 20 ≠ 6 := R.capNe (x:=20) (v:=6) h57 h105 h11671
  have h11675 : b 20 ≠ 7 := R.capNe (x:=20) (v:=7) h53 h109 h11671
  have h11676 : b 20 ≠ 8 := R.capNe (x:=20) (v:=8) h49 h113 h11671
  have h11677 : b 20 ≠ 9 := R.capNe (x:=20) (v:=9) h45 h3882 h11671
  have h11678 : b 20 ≠ 10 := R.capNe (x:=20) (v:=10) h11656 h121 h11671
  have h11679 : b 20 ≠ 11 := R.capNe (x:=20) (v:=11) h8880 h125 h11671
  have h11680 : b 20 ≠ 12 := R.capNe (x:=20) (v:=12) h33 h129 h11671
  have h11681 : b 20 ≠ 13 := R.capNe (x:=20) (v:=13) h3560 h133 h11671
  have h11682 : b 20 ≠ 14 := R.capNe (x:=20) (v:=14) h3546 h137 h11671
  have h11683 : b 20 ≠ 15 := R.capNe (x:=20) (v:=15) h3004 h141 h11671
  have h11684 : b 20 ≠ 16 := R.capNe (x:=20) (v:=16) h17 h145 h11671
  have h11685 : b 20 ≠ 17 := R.capNe (x:=20) (v:=17) h13 h149 h11671
  have h11686 : b 20 ≠ 18 := R.capNe (x:=20) (v:=18) h9 h3900 h11671
  have h11687 : b 20 ≠ 19 := R.capNe (x:=20) (v:=19) h5 h3920 h11671
  have h11697 : 40 ≤ C 19 := R.curvLo (x:=19) h8935 h11671
  have h11706 : 9 ≤ b 11 := R.lipLoForward (x:=10) h11669
  have h11709 : 8 ≤ b 12 := R.lipLoForward (x:=11) h11706
  have h11712 : 7 ≤ b 13 := R.lipLoForward (x:=12) h11709
  have h11715 : 6 ≤ b 14 := R.lipLoForward (x:=13) h11712
  have h11718 : 5 ≤ b 15 := R.lipLoForward (x:=14) h11715
  have h11721 : 4 ≤ b 16 := R.lipLoForward (x:=15) h11718
  have h11729 : b 19 ≠ 6 := R.capNe (x:=19) (v:=6) h53 h101 h11697
  have h11730 : b 19 ≠ 7 := R.capNe (x:=19) (v:=7) h49 h105 h11697
  have h11731 : b 19 ≠ 8 := R.capNe (x:=19) (v:=8) h45 h109 h11697
  have h11738 : b 19 ≠ 15 := R.capNe (x:=19) (v:=15) h17 h137 h11697
  have h11739 : b 19 ≠ 16 := R.capNe (x:=19) (v:=16) h13 h141 h11697
  rcases a76 (C 20) h11671 h81 with hcase | hcase
  · exact N98 (R:=R) h5 h9 h31 h35 h47 h49 h67 h69 h73 h77 h85 h90 h93 h97 h101 h105 h109 h119 h123 h125 h206 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3051 h3546 h3559 h3560 h3586 h3642 h3677 h3678 h3679 h3680 h3881 h8891 h8936 h8942 h8943 h11656 h11672 h11673 h11674 h11684 h11685 h11686 h11687 h11706 h11721 h11729 h11730 h11731 h11738 h11739 hcase
  · exact N104 (R:=R) h31 h35 h43 h69 h73 h77 h82 h83 h85 h90 h93 h97 h101 h105 h119 h123 h125 h206 h3010 h3051 h3546 h3559 h3560 h3642 h3677 h3678 h3679 h3680 h3881 h8880 h11655 h11669 h11672 h11673 h11674 h11675 h11676 h11677 h11678 h11679 h11680 h11681 h11682 h11683 h11684 h11685 h11686 h11687 hcase

theorem N96 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12)
    (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3587 : C 16 ≤ 32) (h8891 : b 16 ≠ 7) (h10419 : 16 ≤ C 10) (h10431 : b 16 ≠ 6)
    (h10433 : b 18 ≠ 7) (branchEq : b 10 = 8) : False := by
  have h11514 : 8 ≤ b 10 := branchEq.ge
  have h11515 : b 10 ≤ 8 := branchEq.le
  have h11516 : b 11 ≤ 9 := R.lipHiForward (x:=10) h11515
  have h11519 : b 12 ≤ 10 := R.lipHiForward (x:=11) h11516
  have h11522 : b 13 ≤ 11 := R.lipHiForward (x:=12) h11519
  have h11525 : b 14 ≤ 12 := R.lipHiForward (x:=13) h11522
  have h11528 : b 15 ≤ 13 := R.lipHiForward (x:=14) h11525
  have h11531 : b 16 ≤ 14 := R.lipHiForward (x:=15) h11528
  have h11533 : b 16 ≤ 5 := a39 (b 16) h11531 h10431 h8891 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h11534 : b 17 ≤ 6 := R.lipHiForward (x:=16) h11533
  have h11538 : b 18 ≤ 7 := R.lipHiForward (x:=17) h11534
  have h11542 : b 18 ≤ 6 := a61 (b 18) h11538 h10433
  have h11646 : b 10 = 8 := le_antisymm h11515 h11514
  have h11647 : 39 ≤ C 18 := R.capLoRight (x:=10) (v:=8) h11646 h10419 h9
  have h11648 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h11647
  have h11649 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h11647
  have h11650 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h11647
  have h11651 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h11647
  have h11652 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h11647
  have h11653 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h11647
  have h11654 : False := a14 (b 18) h74 h11542 h11648 h11649 h11650 h11651 h11652 h11653
  exact h11654

theorem N95 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h3587 : C 16 ≤ 32) (h11225 : b 19 ≤ 3) (branchEq : C 19 = 42) : False := by
  have h11498 : 42 ≤ C 19 := branchEq.ge
  have h11510 : b 19 ≠ 1 := R.capNe (x:=19) (v:=1) h73 h81 h11498
  have h11511 : b 19 ≠ 2 := R.capNe (x:=19) (v:=2) h69 h85 h11498
  have h11512 : b 19 ≠ 3 := R.capNe (x:=19) (v:=3) h3587 h89 h11498
  have h11513 : False := a60 (b 19) h78 h11225 h11510 h11511 h11512
  exact h11513

theorem N94 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h49 : C 12 ≤ 23) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20)
    (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63)
    (h109 : C 27 ≤ 66) (h113 : C 28 ≤ 69) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h11094 : b 16 ≤ 5) (h11247 : b 20 ≤ 4)
    (h11257 : b 22 ≤ 6) (h11379 : C 19 ≤ 41) (h11395 : 4 ≤ b 16) (branchEq : b 11 = 9) : False := by
  have h11463 : 9 ≤ b 11 := branchEq.ge
  have h11464 : b 11 ≤ 9 := branchEq.le
  have h11475 : b 11 = 9 := le_antisymm h11464 h11463
  have h11476 : C 11 ≤ 18 := R.capHi (x:=11) (v:=9) h11475 h9 h81
  have h11478 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h11476 h85 h3586
  have h11479 : b 16 ≤ 4 := a5 (b 16) h11094 h11478
  have h11480 : b 16 = 4 := le_antisymm h11479 h11395
  have h11482 : 45 ≤ C 20 := R.capLoRight (x:=16) (v:=4) h11480 h3586 h49
  have h11483 : b 20 ≠ 1 := R.capNe (x:=20) (v:=1) h11379 h85 h11482
  have h11484 : b 20 ≠ 3 := R.capNe (x:=20) (v:=3) h69 h93 h11482
  have h11485 : b 20 ≠ 4 := R.capNe (x:=20) (v:=4) h3587 h97 h11482
  have h11486 : 2 ≤ b 20 := a41 (b 20) h82 h11483
  have h11487 : b 20 ≤ 2 := a59 (b 20) h11247 h11484 h11485
  have h11488 : b 20 = 2 := le_antisymm h11487 h11486
  have h11490 : 53 ≤ C 22 := R.capLoRight (x:=20) (v:=2) h11488 h11482 h73
  have h11491 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h11490
  have h11492 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h81 h97 h11490
  have h11493 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h11379 h101 h11490
  have h11494 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h11490
  have h11495 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h11490
  have h11496 : b 22 ≠ 6 := R.capNe (x:=22) (v:=6) h3587 h113 h11490
  have h11497 : False := a14 (b 22) h90 h11257 h11491 h11492 h11493 h11494 h11495 h11496
  exact h11497

theorem N93 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h85 : C 21 ≤ 49) (h3586 : 32 ≤ C 16) (h11094 : b 16 ≤ 5) (branchEq : b 11 = 10) : False := by
  have h11416 : 10 ≤ b 11 := branchEq.ge
  have h11417 : b 11 ≤ 10 := branchEq.le
  have h11418 : 9 ≤ b 12 := R.lipLoForward (x:=11) h11416
  have h11420 : 8 ≤ b 13 := R.lipLoForward (x:=12) h11418
  have h11422 : 7 ≤ b 14 := R.lipLoForward (x:=13) h11420
  have h11424 : 6 ≤ b 15 := R.lipLoForward (x:=14) h11422
  have h11426 : 5 ≤ b 16 := R.lipLoForward (x:=15) h11424
  have h11448 : b 11 = 10 := le_antisymm h11417 h11416
  have h11449 : C 11 ≤ 19 := R.capHi (x:=11) (v:=10) h11448 h5 h85
  have h11461 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h11449 h85 h3586
  have h11462 : False := a38 (b 16) h11426 h11094 h11461
  exact h11462

theorem N92 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h113 : C 28 ≤ 69) (h3586 : 32 ≤ C 16)
    (h3587 : C 16 ≤ 32) (h11070 : 8 ≤ b 11) (h11072 : b 11 ≤ 10) (h11092 : 3 ≤ b 16) (h11094 : b 16 ≤ 5) (h11223 : 18 ≤ C 11)
    (h11247 : b 20 ≤ 4) (h11257 : b 22 ≤ 6) (branchEq : C 19 = 41) : False := by
  have h11379 : C 19 ≤ 41 := branchEq.le
  have h11390 : b 11 ≠ 8 := R.capNe (x:=11) (v:=8) h13 h11379 h11223
  have h11391 : 9 ≤ b 11 := a44 (b 11) h11070 h11390
  have h11394 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h53 h11379 h3586
  have h11395 : 4 ≤ b 16 := a6 (b 16) h11092 h11394
  rcases a45 (b 11) h11391 h11072 with hcase | hcase
  · exact N93 (R:=R) h5 h85 h3586 h11094 hcase
  · exact N94 (R:=R) h9 h49 h69 h73 h81 h82 h85 h90 h93 h97 h101 h105 h109 h113 h3586 h3587 h11094 h11247 h11257 h11379 h11395 hcase

theorem N91 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h13 : C 3 ≤ 2) (h35 : b 8 ≤ 8) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63)
    (h109 : C 27 ≤ 66) (h113 : C 28 ≤ 69) (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15)
    (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h8891 : b 16 ≠ 7) (h10419 : 16 ≤ C 10) (h10431 : b 16 ≠ 6)
    (h10433 : b 18 ≠ 7) (branchEq : b 10 = 9) : False := by
  have h11068 : 9 ≤ b 10 := branchEq.ge
  have h11069 : b 10 ≤ 9 := branchEq.le
  have h11070 : 8 ≤ b 11 := R.lipLoForward (x:=10) h11068
  have h11072 : b 11 ≤ 10 := R.lipHiForward (x:=10) h11069
  have h11074 : 7 ≤ b 12 := R.lipLoForward (x:=11) h11070
  have h11076 : b 12 ≤ 11 := R.lipHiForward (x:=11) h11072
  have h11078 : 6 ≤ b 13 := R.lipLoForward (x:=12) h11074
  have h11080 : b 13 ≤ 12 := R.lipHiForward (x:=12) h11076
  have h11082 : 5 ≤ b 14 := R.lipLoForward (x:=13) h11078
  have h11084 : b 14 ≤ 13 := R.lipHiForward (x:=13) h11080
  have h11086 : 4 ≤ b 15 := R.lipLoForward (x:=14) h11082
  have h11088 : b 15 ≤ 14 := R.lipHiForward (x:=14) h11084
  have h11090 : b 16 ≤ 15 := R.lipHiForward (x:=15) h11088
  have h11092 : 3 ≤ b 16 := R.lipLoForward (x:=15) h11086
  have h11094 : b 16 ≤ 5 := a37 (b 16) h11090 h10431 h8891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h11097 : b 17 ≤ 6 := R.lipHiForward (x:=16) h11094
  have h11101 : b 18 ≤ 7 := R.lipHiForward (x:=17) h11097
  have h11105 : b 18 ≤ 6 := a61 (b 18) h11101 h10433
  have h11106 : b 19 ≤ 7 := R.lipHiForward (x:=18) h11105
  have h11209 : b 10 = 9 := le_antisymm h11069 h11068
  have h11210 : 41 ≤ C 19 := R.capLoRight (x:=10) (v:=9) h11209 h10419 h5
  have h11211 : b 19 ≠ 5 := R.capNe (x:=19) (v:=5) h57 h97 h11210
  have h11212 : b 19 ≠ 6 := R.capNe (x:=19) (v:=6) h53 h101 h11210
  have h11213 : b 19 ≠ 7 := R.capNe (x:=19) (v:=7) h49 h105 h11210
  have h11214 : b 19 ≤ 4 := a62 (b 19) h11106 h11211 h11212 h11213
  have h11223 : 18 ≤ C 11 := R.winLoNext (x:=1) (y:=10) h6 h7 h11068 h11069 h10419 h4 h1
  have h11224 : b 19 ≠ 4 := R.winNeY (x:=8) (y:=19) (v:=4) h3010 h35 h81 h11210 h206 h3560
  have h11225 : b 19 ≤ 3 := a10 (b 19) h11214 h11224
  have h11247 : b 20 ≤ 4 := R.lipHiForward (x:=19) h11225
  have h11252 : b 21 ≤ 5 := R.lipHiForward (x:=20) h11247
  have h11257 : b 22 ≤ 6 := R.lipHiForward (x:=21) h11252
  rcases a48 (C 19) h11210 h77 with hcase | hcase
  · exact N92 (R:=R) h5 h9 h13 h49 h53 h69 h73 h81 h82 h85 h90 h93 h97 h101 h105 h109 h113 h3586 h3587 h11070 h11072 h11092 h11094 h11223 h11247 h11257 hcase
  · exact N95 (R:=R) h69 h73 h78 h81 h85 h89 h3587 h11225 hcase

theorem N90 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3586 : 32 ≤ C 16) (h8891 : b 16 ≠ 7)
    (h10419 : 16 ≤ C 10) (h10431 : b 16 ≠ 6) (h10459 : 4 ≤ b 16) (branchEq : b 11 = 9) : False := by
  have h10904 : 9 ≤ b 11 := branchEq.ge
  have h10905 : b 11 ≤ 9 := branchEq.le
  have h10906 : b 12 ≤ 10 := R.lipHiForward (x:=11) h10905
  have h10909 : b 13 ≤ 11 := R.lipHiForward (x:=12) h10906
  have h10912 : b 14 ≤ 12 := R.lipHiForward (x:=13) h10909
  have h10915 : b 15 ≤ 13 := R.lipHiForward (x:=14) h10912
  have h10918 : b 16 ≤ 14 := R.lipHiForward (x:=15) h10915
  have h10920 : b 16 ≤ 5 := a39 (b 16) h10918 h10431 h8891 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h11021 : b 11 = 9 := le_antisymm h10905 h10904
  have h11022 : C 11 ≤ 18 := R.capHi (x:=11) (v:=9) h11021 h9 h81
  have h11023 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h11022 h85 h3586
  have h11024 : b 16 ≤ 4 := a5 (b 16) h10920 h11023
  have h11025 : b 16 = 4 := le_antisymm h11024 h10459
  have h11026 : 23 ≤ C 12 := R.capLoLeft (x:=16) (v:=4) h11025 h3586 h81
  have h11064 : 19 ≤ C 11 := R.curvLo (x:=11) h10419 h11026
  have h11067 : False := (by decide : ¬ (19:ℤ) ≤ 18) (le_trans h11064 h11022)
  exact h11067

end OddIntervalColoring.Replay45H135
