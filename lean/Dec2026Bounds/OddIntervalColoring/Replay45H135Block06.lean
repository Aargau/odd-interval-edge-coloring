import Dec2026Bounds.OddIntervalColoring.Replay45H135Bounds
import Dec2026Bounds.OddIntervalColoring.Replay45H135Block07
import Dec2026Bounds.OddIntervalColoring.Replay45H135Block08


namespace OddIntervalColoring.Replay45H135

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N125 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3586 : 32 ≤ C 16) (h13818 : b 16 ≠ 6)
    (h13819 : b 16 ≠ 7) (h15271 : 16 ≤ C 10) (h15384 : 4 ≤ b 16) (branchEq : b 11 = 9) : False := by
  have h15835 : 9 ≤ b 11 := branchEq.ge
  have h15836 : b 11 ≤ 9 := branchEq.le
  have h15837 : b 12 ≤ 10 := R.lipHiForward (x:=11) h15836
  have h15840 : b 13 ≤ 11 := R.lipHiForward (x:=12) h15837
  have h15843 : b 14 ≤ 12 := R.lipHiForward (x:=13) h15840
  have h15846 : b 15 ≤ 13 := R.lipHiForward (x:=14) h15843
  have h15849 : b 16 ≤ 14 := R.lipHiForward (x:=15) h15846
  have h15851 : b 16 ≤ 5 := a39 (b 16) h15849 h13818 h13819 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h15992 : b 11 = 9 := le_antisymm h15836 h15835
  have h15993 : C 11 ≤ 18 := R.capHi (x:=11) (v:=9) h15992 h9 h81
  have h15994 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h15993 h85 h3586
  have h15995 : b 16 ≤ 4 := a5 (b 16) h15851 h15994
  have h15996 : b 16 = 4 := le_antisymm h15995 h15384
  have h15997 : 23 ≤ C 12 := R.capLoLeft (x:=16) (v:=4) h15996 h3586 h81
  have h16052 : 19 ≤ C 11 := R.curvLo (x:=11) h15271 h15997
  have h16055 : False := (by decide : ¬ (19:ℤ) ≤ 18) (le_trans h16052 h15993)
  exact h16055

theorem N124 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h85 : C 21 ≤ 49) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3586 : 32 ≤ C 16) (h13818 : b 16 ≠ 6)
    (h13819 : b 16 ≠ 7) (branchEq : b 11 = 10) : False := by
  have h15661 : 10 ≤ b 11 := branchEq.ge
  have h15662 : b 11 ≤ 10 := branchEq.le
  have h15663 : 9 ≤ b 12 := R.lipLoForward (x:=11) h15661
  have h15665 : b 12 ≤ 11 := R.lipHiForward (x:=11) h15662
  have h15667 : 8 ≤ b 13 := R.lipLoForward (x:=12) h15663
  have h15669 : b 13 ≤ 12 := R.lipHiForward (x:=12) h15665
  have h15671 : 7 ≤ b 14 := R.lipLoForward (x:=13) h15667
  have h15673 : b 14 ≤ 13 := R.lipHiForward (x:=13) h15669
  have h15675 : 6 ≤ b 15 := R.lipLoForward (x:=14) h15671
  have h15677 : b 15 ≤ 14 := R.lipHiForward (x:=14) h15673
  have h15679 : b 16 ≤ 15 := R.lipHiForward (x:=15) h15677
  have h15681 : 5 ≤ b 16 := R.lipLoForward (x:=15) h15675
  have h15683 : b 16 ≤ 5 := a37 (b 16) h15679 h13818 h13819 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h15830 : b 11 = 10 := le_antisymm h15662 h15661
  have h15831 : C 11 ≤ 19 := R.capHi (x:=11) (v:=10) h15830 h5 h85
  have h15833 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h15831 h85 h3586
  have h15834 : False := a38 (b 16) h15681 h15683 h15833
  exact h15834

theorem N123 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h19 : b 4 ≤ 4) (h103 : b 25 ≤ 20) (h107 : b 26 ≤ 19)
    (h111 : b 27 ≤ 18) (h181 : C 45 ≤ 135) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h214 : 2 ≤ C 3) (h247 : 3 ≤ b 3)
    (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13)
    (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h13615 : b 25 ≠ 12) (h13616 : b 25 ≠ 13) (h13617 : b 25 ≠ 14) (h13618 : b 25 ≠ 15)
    (h13619 : b 25 ≠ 16) (h13620 : b 25 ≠ 17) (h13621 : b 25 ≠ 18) (h13622 : b 25 ≠ 19) (h13757 : 59 ≤ C 25) (h13808 : C 9 ≤ 13)
    (h13818 : b 16 ≠ 6) (h13819 : b 16 ≠ 7) (h15406 : b 20 ≠ 12) (h15407 : b 20 ≠ 13) (h15408 : b 20 ≠ 14) (h15409 : b 20 ≠ 15)
    (h15410 : b 20 ≠ 16) (branchEq : b 11 = 11) : False := by
  have h15439 : 11 ≤ b 11 := branchEq.ge
  have h15441 : 10 ≤ b 12 := R.lipLoForward (x:=11) h15439
  have h15444 : 9 ≤ b 13 := R.lipLoForward (x:=12) h15441
  have h15447 : 8 ≤ b 14 := R.lipLoForward (x:=13) h15444
  have h15450 : 7 ≤ b 15 := R.lipLoForward (x:=14) h15447
  have h15453 : 6 ≤ b 16 := R.lipLoForward (x:=15) h15450
  have h15456 : 16 ≤ b 16 := a34 (b 16) h15453 h13818 h13819 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h15457 : 15 ≤ b 17 := R.lipLoForward (x:=16) h15456
  have h15466 : 14 ≤ b 18 := R.lipLoForward (x:=17) h15457
  have h15478 : 13 ≤ b 19 := R.lipLoForward (x:=18) h15466
  have h15489 : 12 ≤ b 20 := R.lipLoForward (x:=19) h15478
  have h15498 : 17 ≤ b 20 := a91 (b 20) h15489 h15406 h15407 h15408 h15409 h15410
  have h15499 : 16 ≤ b 21 := R.lipLoForward (x:=20) h15498
  have h15515 : 15 ≤ b 22 := R.lipLoForward (x:=21) h15499
  have h15530 : 14 ≤ b 23 := R.lipLoForward (x:=22) h15515
  have h15544 : 13 ≤ b 24 := R.lipLoForward (x:=23) h15530
  have h15557 : 12 ≤ b 25 := R.lipLoForward (x:=24) h15544
  have h15561 : 20 ≤ b 25 := a92 (b 25) h15557 h13615 h13616 h13617 h13618 h13619 h13620 h13621 h13622
  have h15562 : 19 ≤ b 26 := R.lipLoForward (x:=25) h15561
  have h15567 : 18 ≤ b 27 := R.lipLoForward (x:=26) h15562
  have h15637 : b 27 = 18 := le_antisymm h111 h15567
  have h15638 : C 27 ≤ 65 := R.capHi (x:=27) (v:=18) h15637 h13808 h181
  have h15659 : 62 ≤ C 26 := R.winLoNext (x:=3) (y:=25) h247 h15 h15561 h103 h13757 h214 h9
  have h15660 : False := R.winFalse (x:=4) (y:=26) h204 h19 h15562 h107 h15638 h15659 h200 h13
  exact h15660

theorem N122 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4)
    (h19 : b 4 ≤ 4) (h33 : C 8 ≤ 12) (h47 : b 11 ≤ 11) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h103 : b 25 ≤ 20)
    (h107 : b 26 ≤ 19) (h111 : b 27 ≤ 18) (h129 : C 32 ≤ 82) (h133 : C 33 ≤ 86) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92)
    (h181 : C 45 ≤ 135) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h214 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h3004 : C 5 ≤ 5)
    (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13)
    (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h13615 : b 25 ≠ 12)
    (h13616 : b 25 ≠ 13) (h13617 : b 25 ≠ 14) (h13618 : b 25 ≠ 15) (h13619 : b 25 ≠ 16) (h13620 : b 25 ≠ 17) (h13621 : b 25 ≠ 18)
    (h13622 : b 25 ≠ 19) (h13757 : 59 ≤ C 25) (h13787 : C 36 ≤ 95) (h13808 : C 9 ≤ 13) (h13818 : b 16 ≠ 6) (h13819 : b 16 ≠ 7)
    (h15271 : 16 ≤ C 10) (branchEq : b 10 = 10) : False := by
  have h15367 : 10 ≤ b 10 := branchEq.ge
  have h15368 : b 10 ≤ 10 := branchEq.le
  have h15369 : 9 ≤ b 11 := R.lipLoForward (x:=10) h15367
  have h15372 : 8 ≤ b 12 := R.lipLoForward (x:=11) h15369
  have h15375 : 7 ≤ b 13 := R.lipLoForward (x:=12) h15372
  have h15378 : 6 ≤ b 14 := R.lipLoForward (x:=13) h15375
  have h15381 : 5 ≤ b 15 := R.lipLoForward (x:=14) h15378
  have h15384 : 4 ≤ b 16 := R.lipLoForward (x:=15) h15381
  have h15401 : b 10 = 10 := le_antisymm h15368 h15367
  have h15402 : 42 ≤ C 20 := R.capLoRight (x:=10) (v:=10) h15401 h15271 h1
  have h15406 : b 20 ≠ 12 := R.capNe (x:=20) (v:=12) h33 h129 h15402
  have h15407 : b 20 ≠ 13 := R.capNe (x:=20) (v:=13) h3560 h133 h15402
  have h15408 : b 20 ≠ 14 := R.capNe (x:=20) (v:=14) h3546 h137 h15402
  have h15409 : b 20 ≠ 15 := R.capNe (x:=20) (v:=15) h3004 h141 h15402
  have h15410 : b 20 ≠ 16 := R.capNe (x:=20) (v:=16) h17 h13787 h15402
  rcases a40 (b 11) h15369 h47 with hcase | hcase | hcase
  · exact N123 (R:=R) h9 h13 h15 h19 h103 h107 h111 h181 h200 h204 h214 h247 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h13615 h13616 h13617 h13618 h13619 h13620 h13621 h13622 h13757 h13808 h13818 h13819 h15406 h15407 h15408 h15409 h15410 hcase
  · exact N124 (R:=R) h5 h85 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3586 h13818 h13819 hcase
  · exact N125 (R:=R) h9 h81 h85 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3586 h13818 h13819 h15271 h15384 hcase

theorem N121 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4)
    (h19 : b 4 ≤ 4) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21) (h47 : b 11 ≤ 11)
    (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 58) (h98 : 1 ≤ b 24) (h102 : 1 ≤ b 25) (h103 : b 25 ≤ 20)
    (h105 : C 26 ≤ 63) (h107 : b 26 ≤ 19) (h109 : C 27 ≤ 66) (h111 : b 27 ≤ 18) (h129 : C 32 ≤ 82) (h133 : C 33 ≤ 86)
    (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h143 : b 35 ≤ 10) (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7)
    (h181 : C 45 ≤ 135) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h206 : 12 ≤ C 8) (h214 : 2 ≤ C 3) (h247 : 3 ≤ b 3)
    (h296 : 99 ≤ C 37) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3546 : C 6 ≤ 7)
    (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3600 : 8 ≤ b 37) (h3601 : b 37 ≤ 8) (h3608 : 7 ≤ b 38)
    (h3882 : C 29 ≤ 71) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h13574 : 92 ≤ C 35) (h13587 : 10 ≤ b 35)
    (h13592 : b 25 ≠ 10) (h13606 : 9 ≤ b 36) (h13608 : b 25 ≠ 4) (h13609 : b 25 ≠ 5) (h13610 : b 25 ≠ 6) (h13611 : b 25 ≠ 7)
    (h13612 : b 25 ≠ 8) (h13613 : b 25 ≠ 9) (h13614 : b 25 ≠ 11) (h13615 : b 25 ≠ 12) (h13616 : b 25 ≠ 13) (h13617 : b 25 ≠ 14)
    (h13618 : b 25 ≠ 15) (h13619 : b 25 ≠ 16) (h13620 : b 25 ≠ 17) (h13621 : b 25 ≠ 18) (h13622 : b 25 ≠ 19) (h13624 : 64 ≤ C 27)
    (h13757 : 59 ≤ C 25) (h13758 : C 25 ≤ 59) (h13779 : b 26 ≠ 4) (h13780 : 4 ≤ b 28) (h13782 : 3 ≤ b 27) (h13784 : 2 ≤ b 26)
    (h13786 : 95 ≤ C 36) (h13787 : C 36 ≤ 95) (h13807 : 13 ≤ C 9) (h13808 : C 9 ≤ 13) (h13818 : b 16 ≠ 6) (h13819 : b 16 ≠ 7)
    (h15271 : 16 ≤ C 10) (h15283 : 8 ≤ b 10) (branchEq : b 9 = 9) : False := by
  have h15309 : 9 ≤ b 9 := branchEq.ge
  have h15310 : b 9 ≤ 9 := branchEq.le
  rcases a18 (b 10) h15283 h43 with hcase | hcase | hcase
  · exact N122 (R:=R) h1 h5 h9 h13 h15 h17 h19 h33 h47 h81 h85 h103 h107 h111 h129 h133 h137 h141 h181 h200 h204 h214 h247 h3004 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3546 h3560 h3586 h13615 h13616 h13617 h13618 h13619 h13620 h13621 h13622 h13757 h13787 h13808 h13818 h13819 h15271 hcase
  · exact N126 (R:=R) h5 h33 h35 h45 h49 h53 h57 h73 h78 h81 h85 h89 h94 h97 h98 h102 h105 h109 h143 h147 h149 h155 h206 h296 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3560 h3600 h3601 h3608 h3882 h3899 h3900 h3920 h13574 h13587 h13592 h13606 h13608 h13609 h13610 h13611 h13612 h13613 h13614 h13615 h13616 h13617 h13624 h13757 h13758 h13779 h13780 h13782 h13784 h13786 h13787 h13807 h13808 h13818 h13819 h15271 h15309 h15310 hcase
  · exact N127 (R:=R) h9 h45 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3587 h13758 h13818 h13819 h15271 hcase

theorem N120 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4)
    (h19 : b 4 ≤ 4) (h27 : b 6 ≤ 6) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h39 : b 9 ≤ 9)
    (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21) (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 58)
    (h98 : 1 ≤ b 24) (h102 : 1 ≤ b 25) (h103 : b 25 ≤ 20) (h105 : C 26 ≤ 63) (h107 : b 26 ≤ 19) (h109 : C 27 ≤ 66)
    (h111 : b 27 ≤ 18) (h129 : C 32 ≤ 82) (h133 : C 33 ≤ 86) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h143 : b 35 ≤ 10)
    (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h181 : C 45 ≤ 135) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4)
    (h206 : 12 ≤ C 8) (h214 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h296 : 99 ≤ C 37) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8)
    (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13)
    (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3051 : 7 ≤ b 7) (h3057 : 7 ≤ b 9) (h3063 : 6 ≤ b 10) (h3105 : 6 ≤ b 6)
    (h3545 : 7 ≤ C 6) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32)
    (h3600 : 8 ≤ b 37) (h3601 : b 37 ≤ 8) (h3608 : 7 ≤ b 38) (h3882 : C 29 ≤ 71) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102)
    (h3920 : C 39 ≤ 106) (h13574 : 92 ≤ C 35) (h13587 : 10 ≤ b 35) (h13592 : b 25 ≠ 10) (h13606 : 9 ≤ b 36) (h13608 : b 25 ≠ 4)
    (h13609 : b 25 ≠ 5) (h13610 : b 25 ≠ 6) (h13611 : b 25 ≠ 7) (h13612 : b 25 ≠ 8) (h13613 : b 25 ≠ 9) (h13614 : b 25 ≠ 11)
    (h13615 : b 25 ≠ 12) (h13616 : b 25 ≠ 13) (h13617 : b 25 ≠ 14) (h13618 : b 25 ≠ 15) (h13619 : b 25 ≠ 16) (h13620 : b 25 ≠ 17)
    (h13621 : b 25 ≠ 18) (h13622 : b 25 ≠ 19) (h13624 : 64 ≤ C 27) (h13757 : 59 ≤ C 25) (h13758 : C 25 ≤ 59) (h13779 : b 26 ≠ 4)
    (h13780 : 4 ≤ b 28) (h13782 : 3 ≤ b 27) (h13784 : 2 ≤ b 26) (h13786 : 95 ≤ C 36) (h13787 : C 36 ≤ 95) (h13807 : 13 ≤ C 9)
    (h13808 : C 9 ≤ 13) (h13818 : b 16 ≠ 6) (h13819 : b 16 ≠ 7) (branchEq : C 10 = 16) : False := by
  have h15271 : 16 ≤ C 10 := branchEq.ge
  have h15281 : b 10 ≠ 6 := R.capNe (x:=10) (v:=6) h17 h3587 h15271
  have h15282 : b 10 ≠ 7 := R.capNe (x:=10) (v:=7) h13 h69 h15271
  have h15283 : 8 ≤ b 10 := a51 (b 10) h3063 h15281 h15282
  rcases a22 (b 9) h3057 h39 with hcase | hcase | hcase
  · exact N121 (R:=R) h1 h5 h9 h13 h15 h17 h19 h33 h35 h43 h45 h47 h49 h53 h57 h61 h69 h73 h74 h77 h78 h81 h85 h89 h93 h94 h97 h98 h102 h103 h105 h107 h109 h111 h129 h133 h137 h141 h143 h147 h149 h155 h181 h200 h204 h206 h214 h247 h296 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3546 h3560 h3586 h3587 h3600 h3601 h3608 h3882 h3899 h3900 h3920 h13574 h13587 h13592 h13606 h13608 h13609 h13610 h13611 h13612 h13613 h13614 h13615 h13616 h13617 h13618 h13619 h13620 h13621 h13622 h13624 h13757 h13758 h13779 h13780 h13782 h13784 h13786 h13787 h13807 h13808 h13818 h13819 h15271 h15283 hcase
  · exact N128 (R:=R) h27 h31 h33 h35 h81 h85 h89 h94 h97 h98 h102 h143 h147 h149 h155 h206 h296 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3051 h3105 h3545 h3546 h3559 h3560 h3600 h3601 h3608 h3882 h3899 h3900 h3920 h13574 h13587 h13592 h13606 h13608 h13609 h13610 h13611 h13612 h13613 h13614 h13615 h13616 h13617 h13624 h13757 h13758 h13779 h13780 h13782 h13784 h13786 h13787 h13807 h13808 h13818 h13819 h15271 h15283 hcase
  · exact N129 (R:=R) h9 h45 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3587 h13758 h13818 h13819 h15271 h15283 hcase

theorem N119 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h94 : 1 ≤ b 23) (h98 : 1 ≤ b 24) (h102 : 1 ≤ b 25)
    (h143 : b 35 ≤ 10) (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h296 : 99 ≤ C 37) (h3013 : b 16 ≠ 8)
    (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14)
    (h3600 : 8 ≤ b 37) (h3601 : b 37 ≤ 8) (h3608 : 7 ≤ b 38) (h3882 : C 29 ≤ 71) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102)
    (h3920 : C 39 ≤ 106) (h13574 : 92 ≤ C 35) (h13587 : 10 ≤ b 35) (h13592 : b 25 ≠ 10) (h13606 : 9 ≤ b 36) (h13608 : b 25 ≠ 4)
    (h13609 : b 25 ≠ 5) (h13610 : b 25 ≠ 6) (h13611 : b 25 ≠ 7) (h13612 : b 25 ≠ 8) (h13613 : b 25 ≠ 9) (h13614 : b 25 ≠ 11)
    (h13615 : b 25 ≠ 12) (h13616 : b 25 ≠ 13) (h13624 : 64 ≤ C 27) (h13757 : 59 ≤ C 25) (h13758 : C 25 ≤ 59) (h13779 : b 26 ≠ 4)
    (h13780 : 4 ≤ b 28) (h13782 : 3 ≤ b 27) (h13784 : 2 ≤ b 26) (h13786 : 95 ≤ C 36) (h13787 : C 36 ≤ 95) (h13818 : b 16 ≠ 6)
    (h13819 : b 16 ≠ 7) (h13843 : b 16 ≠ 5) (branchEq : b 9 = 7) : False := by
  have h14986 : b 9 ≤ 7 := branchEq.le
  have h14987 : b 10 ≤ 8 := R.lipHiForward (x:=9) h14986
  have h14990 : b 11 ≤ 9 := R.lipHiForward (x:=10) h14987
  have h14993 : b 12 ≤ 10 := R.lipHiForward (x:=11) h14990
  have h14996 : b 13 ≤ 11 := R.lipHiForward (x:=12) h14993
  have h14999 : b 14 ≤ 12 := R.lipHiForward (x:=13) h14996
  have h15002 : b 15 ≤ 13 := R.lipHiForward (x:=14) h14999
  have h15005 : b 16 ≤ 14 := R.lipHiForward (x:=15) h15002
  have h15007 : b 16 ≤ 4 := a16 (b 16) h15005 h13843 h13818 h13819 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h15008 : b 17 ≤ 5 := R.lipHiForward (x:=16) h15007
  have h15021 : b 18 ≤ 6 := R.lipHiForward (x:=17) h15008
  have h15034 : b 19 ≤ 7 := R.lipHiForward (x:=18) h15021
  have h15047 : b 20 ≤ 8 := R.lipHiForward (x:=19) h15034
  have h15060 : b 21 ≤ 9 := R.lipHiForward (x:=20) h15047
  have h15073 : b 22 ≤ 10 := R.lipHiForward (x:=21) h15060
  have h15086 : b 23 ≤ 11 := R.lipHiForward (x:=22) h15073
  have h15098 : b 24 ≤ 12 := R.lipHiForward (x:=23) h15086
  have h15108 : b 25 ≤ 13 := R.lipHiForward (x:=24) h15098
  have h15110 : b 25 ≤ 3 := a86 (b 25) h15108 h13608 h13609 h13610 h13611 h13612 h13613 h13592 h13614 h13615 h13616
  have h15111 : b 26 ≤ 4 := R.lipHiForward (x:=25) h15110
  have h15115 : b 26 ≤ 3 := a10 (b 26) h15111 h13779
  have h15116 : b 27 ≤ 4 := R.lipHiForward (x:=26) h15115
  have h15121 : b 28 ≤ 5 := R.lipHiForward (x:=27) h15116
  have h15177 : 56 ≤ C 24 := R.winLoPrev (x:=25) (y:=35) h102 h15110 h13587 h143 h13787 h13574 h13757
  have h15178 : C 26 ≤ 62 := R.winHiX (x:=26) (y:=36) h13784 h15115 h13606 h147 h149 h13786 h13758
  have h15179 : C 27 ≤ 64 := R.winHiX (x:=27) (y:=37) h13782 h15116 h3600 h3601 h3900 h296 h15178
  have h15180 : 62 ≤ C 26 := R.winLoPrev (x:=27) (y:=37) h13782 h15116 h3600 h3601 h3900 h296 h13624
  have h15181 : b 27 ≠ 3 := R.winNeX (x:=27) (y:=37) (v:=3) h3600 h3601 h3900 h296 h13624 h15178
  have h15182 : 4 ≤ b 27 := a6 (b 27) h13782 h15181
  have h15184 : C 28 ≤ 67 := R.winHiX (x:=28) (y:=38) h13780 h15121 h3608 h155 h3920 h3899 h15179
  have h15202 : b 24 ≤ 4 := R.lipHiBack (x:=24) h15110
  have h15211 : 3 ≤ b 26 := R.lipLoBack (x:=26) h15182
  have h15213 : b 24 ≠ 3 := R.capNe (x:=24) (v:=3) h85 h15179 h15177
  have h15214 : b 24 ≠ 4 := R.capNe (x:=24) (v:=4) h81 h15184 h15177
  have h15215 : b 24 ≤ 2 := a59 (b 24) h15202 h15213 h15214
  have h15216 : b 25 ≠ 3 := R.capNe (x:=25) (v:=3) h89 h15184 h13757
  have h15217 : b 25 ≤ 2 := a42 (b 25) h15110 h15216
  have h15218 : b 26 = 3 := le_antisymm h15115 h15211
  have h15219 : 56 ≤ C 23 := R.capLoLeft (x:=26) (v:=3) h15218 h15180 h3882
  have h15231 : b 23 ≠ 1 := R.winNeX (x:=23) (y:=24) (v:=1) h98 h15215 h13758 h15177 h15219 h89
  have h15232 : 2 ≤ b 23 := a41 (b 23) h94 h15231
  have h15234 : b 23 ≠ 2 := R.winNeX (x:=23) (y:=25) (v:=2) h102 h15217 h15178 h13757 h15219 h89
  have h15235 : 3 ≤ b 23 := a4 (b 23) h15232 h15234
  have h15237 : b 23 ≠ 3 := R.winNeX (x:=23) (y:=26) (v:=3) h15211 h15115 h15179 h15180 h15219 h89
  have h15238 : 4 ≤ b 23 := a6 (b 23) h15235 h15237
  have h15240 : b 23 ≠ 4 := R.winNeX (x:=23) (y:=35) (v:=4) h13587 h143 h13787 h13574 h15219 h89
  have h15241 : 5 ≤ b 23 := a72 (b 23) h15238 h15240
  have h15243 : b 23 ≠ 5 := R.winNeX (x:=23) (y:=36) (v:=5) h13606 h147 h149 h13786 h15219 h89
  have h15244 : 6 ≤ b 23 := a0 (b 23) h15241 h15243
  have h15267 : 5 ≤ b 24 := R.lipLoForward (x:=23) h15244
  have h15270 : False := a90 (b 24) h15267 h15215
  exact h15270

theorem N118 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h94 : 1 ≤ b 23) (h98 : 1 ≤ b 24) (h102 : 1 ≤ b 25)
    (h143 : b 35 ≤ 10) (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h296 : 99 ≤ C 37) (h3013 : b 16 ≠ 8)
    (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14)
    (h3020 : b 16 ≠ 15) (h3600 : 8 ≤ b 37) (h3601 : b 37 ≤ 8) (h3608 : 7 ≤ b 38) (h3882 : C 29 ≤ 71) (h3899 : 102 ≤ C 38)
    (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h13574 : 92 ≤ C 35) (h13587 : 10 ≤ b 35) (h13592 : b 25 ≠ 10) (h13606 : 9 ≤ b 36)
    (h13608 : b 25 ≠ 4) (h13609 : b 25 ≠ 5) (h13610 : b 25 ≠ 6) (h13611 : b 25 ≠ 7) (h13612 : b 25 ≠ 8) (h13613 : b 25 ≠ 9)
    (h13614 : b 25 ≠ 11) (h13615 : b 25 ≠ 12) (h13616 : b 25 ≠ 13) (h13624 : 64 ≤ C 27) (h13757 : 59 ≤ C 25) (h13758 : C 25 ≤ 59)
    (h13779 : b 26 ≠ 4) (h13780 : 4 ≤ b 28) (h13782 : 3 ≤ b 27) (h13784 : 2 ≤ b 26) (h13786 : 95 ≤ C 36) (h13787 : C 36 ≤ 95)
    (h13818 : b 16 ≠ 6) (h13819 : b 16 ≠ 7) (h13843 : b 16 ≠ 5) (branchEq : b 9 = 8) : False := by
  have h14692 : b 9 ≤ 8 := branchEq.le
  have h14695 : b 10 ≤ 9 := R.lipHiForward (x:=9) h14692
  have h14699 : b 11 ≤ 10 := R.lipHiForward (x:=10) h14695
  have h14703 : b 12 ≤ 11 := R.lipHiForward (x:=11) h14699
  have h14707 : b 13 ≤ 12 := R.lipHiForward (x:=12) h14703
  have h14711 : b 14 ≤ 13 := R.lipHiForward (x:=13) h14707
  have h14715 : b 15 ≤ 14 := R.lipHiForward (x:=14) h14711
  have h14717 : b 16 ≤ 15 := R.lipHiForward (x:=15) h14715
  have h14719 : b 16 ≤ 4 := a3 (b 16) h14717 h13843 h13818 h13819 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h14720 : b 17 ≤ 5 := R.lipHiForward (x:=16) h14719
  have h14733 : b 18 ≤ 6 := R.lipHiForward (x:=17) h14720
  have h14746 : b 19 ≤ 7 := R.lipHiForward (x:=18) h14733
  have h14759 : b 20 ≤ 8 := R.lipHiForward (x:=19) h14746
  have h14772 : b 21 ≤ 9 := R.lipHiForward (x:=20) h14759
  have h14785 : b 22 ≤ 10 := R.lipHiForward (x:=21) h14772
  have h14798 : b 23 ≤ 11 := R.lipHiForward (x:=22) h14785
  have h14810 : b 24 ≤ 12 := R.lipHiForward (x:=23) h14798
  have h14820 : b 25 ≤ 13 := R.lipHiForward (x:=24) h14810
  have h14822 : b 25 ≤ 3 := a86 (b 25) h14820 h13608 h13609 h13610 h13611 h13612 h13613 h13592 h13614 h13615 h13616
  have h14823 : b 26 ≤ 4 := R.lipHiForward (x:=25) h14822
  have h14827 : b 26 ≤ 3 := a10 (b 26) h14823 h13779
  have h14828 : b 27 ≤ 4 := R.lipHiForward (x:=26) h14827
  have h14833 : b 28 ≤ 5 := R.lipHiForward (x:=27) h14828
  have h14889 : 56 ≤ C 24 := R.winLoPrev (x:=25) (y:=35) h102 h14822 h13587 h143 h13787 h13574 h13757
  have h14890 : C 26 ≤ 62 := R.winHiX (x:=26) (y:=36) h13784 h14827 h13606 h147 h149 h13786 h13758
  have h14891 : C 27 ≤ 64 := R.winHiX (x:=27) (y:=37) h13782 h14828 h3600 h3601 h3900 h296 h14890
  have h14892 : 62 ≤ C 26 := R.winLoPrev (x:=27) (y:=37) h13782 h14828 h3600 h3601 h3900 h296 h13624
  have h14893 : b 27 ≠ 3 := R.winNeX (x:=27) (y:=37) (v:=3) h3600 h3601 h3900 h296 h13624 h14890
  have h14894 : 4 ≤ b 27 := a6 (b 27) h13782 h14893
  have h14896 : C 28 ≤ 67 := R.winHiX (x:=28) (y:=38) h13780 h14833 h3608 h155 h3920 h3899 h14891
  have h14915 : b 24 ≤ 4 := R.lipHiBack (x:=24) h14822
  have h14924 : 3 ≤ b 26 := R.lipLoBack (x:=26) h14894
  have h14926 : b 24 ≠ 3 := R.capNe (x:=24) (v:=3) h85 h14891 h14889
  have h14927 : b 24 ≠ 4 := R.capNe (x:=24) (v:=4) h81 h14896 h14889
  have h14928 : b 24 ≤ 2 := a59 (b 24) h14915 h14926 h14927
  have h14929 : b 25 ≠ 3 := R.capNe (x:=25) (v:=3) h89 h14896 h13757
  have h14930 : b 25 ≤ 2 := a42 (b 25) h14822 h14929
  have h14931 : b 26 = 3 := le_antisymm h14827 h14924
  have h14932 : 56 ≤ C 23 := R.capLoLeft (x:=26) (v:=3) h14931 h14892 h3882
  have h14946 : b 23 ≠ 1 := R.winNeX (x:=23) (y:=24) (v:=1) h98 h14928 h13758 h14889 h14932 h89
  have h14947 : 2 ≤ b 23 := a41 (b 23) h94 h14946
  have h14949 : b 23 ≠ 2 := R.winNeX (x:=23) (y:=25) (v:=2) h102 h14930 h14890 h13757 h14932 h89
  have h14950 : 3 ≤ b 23 := a4 (b 23) h14947 h14949
  have h14952 : b 23 ≠ 3 := R.winNeX (x:=23) (y:=26) (v:=3) h14924 h14827 h14891 h14892 h14932 h89
  have h14953 : 4 ≤ b 23 := a6 (b 23) h14950 h14952
  have h14955 : b 23 ≠ 4 := R.winNeX (x:=23) (y:=35) (v:=4) h13587 h143 h13787 h13574 h14932 h89
  have h14956 : 5 ≤ b 23 := a72 (b 23) h14953 h14955
  have h14958 : b 23 ≠ 5 := R.winNeX (x:=23) (y:=36) (v:=5) h13606 h147 h149 h13786 h14932 h89
  have h14959 : 6 ≤ b 23 := a0 (b 23) h14956 h14958
  have h14981 : 5 ≤ b 24 := R.lipLoForward (x:=23) h14959
  have h14984 : False := a90 (b 24) h14981 h14928
  exact h14984

theorem N117 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 58) (h98 : 1 ≤ b 24) (h102 : 1 ≤ b 25) (h143 : b 35 ≤ 10) (h147 : b 36 ≤ 9)
    (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h206 : 12 ≤ C 8) (h296 : 99 ≤ C 37) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8)
    (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14)
    (h3051 : 7 ≤ b 7) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9) (h3600 : 8 ≤ b 37) (h3601 : b 37 ≤ 8)
    (h3608 : 7 ≤ b 38) (h3882 : C 29 ≤ 71) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h13574 : 92 ≤ C 35)
    (h13587 : 10 ≤ b 35) (h13592 : b 25 ≠ 10) (h13606 : 9 ≤ b 36) (h13608 : b 25 ≠ 4) (h13609 : b 25 ≠ 5) (h13610 : b 25 ≠ 6)
    (h13611 : b 25 ≠ 7) (h13612 : b 25 ≠ 8) (h13613 : b 25 ≠ 9) (h13614 : b 25 ≠ 11) (h13615 : b 25 ≠ 12) (h13616 : b 25 ≠ 13)
    (h13624 : 64 ≤ C 27) (h13757 : 59 ≤ C 25) (h13758 : C 25 ≤ 59) (h13779 : b 26 ≠ 4) (h13780 : 4 ≤ b 28) (h13782 : 3 ≤ b 27)
    (h13784 : 2 ≤ b 26) (h13786 : 95 ≤ C 36) (h13787 : C 36 ≤ 95) (h13807 : 13 ≤ C 9) (h13808 : C 9 ≤ 13) (h13818 : b 16 ≠ 6)
    (h13819 : b 16 ≠ 7) (h13831 : 15 ≤ C 10) (h13843 : b 16 ≠ 5) (h13856 : 9 ≤ b 9) (h13857 : b 9 ≤ 9) (branchEq : b 10 = 8) : False := by
  have h14434 : 8 ≤ b 10 := branchEq.ge
  have h14435 : b 10 ≤ 8 := branchEq.le
  have h14436 : b 11 ≤ 9 := R.lipHiForward (x:=10) h14435
  have h14439 : b 12 ≤ 10 := R.lipHiForward (x:=11) h14436
  have h14442 : b 13 ≤ 11 := R.lipHiForward (x:=12) h14439
  have h14445 : b 14 ≤ 12 := R.lipHiForward (x:=13) h14442
  have h14448 : b 15 ≤ 13 := R.lipHiForward (x:=14) h14445
  have h14451 : b 16 ≤ 14 := R.lipHiForward (x:=15) h14448
  have h14453 : b 16 ≤ 4 := a16 (b 16) h14451 h13843 h13818 h13819 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h14454 : b 17 ≤ 5 := R.lipHiForward (x:=16) h14453
  have h14463 : b 18 ≤ 6 := R.lipHiForward (x:=17) h14454
  have h14475 : b 19 ≤ 7 := R.lipHiForward (x:=18) h14463
  have h14488 : b 20 ≤ 8 := R.lipHiForward (x:=19) h14475
  have h14501 : b 21 ≤ 9 := R.lipHiForward (x:=20) h14488
  have h14514 : b 22 ≤ 10 := R.lipHiForward (x:=21) h14501
  have h14527 : b 23 ≤ 11 := R.lipHiForward (x:=22) h14514
  have h14539 : b 24 ≤ 12 := R.lipHiForward (x:=23) h14527
  have h14549 : b 25 ≤ 13 := R.lipHiForward (x:=24) h14539
  have h14551 : b 25 ≤ 3 := a86 (b 25) h14549 h13608 h13609 h13610 h13611 h13612 h13613 h13592 h13614 h13615 h13616
  have h14552 : b 26 ≤ 4 := R.lipHiForward (x:=25) h14551
  have h14556 : b 26 ≤ 3 := a10 (b 26) h14552 h13779
  have h14557 : b 27 ≤ 4 := R.lipHiForward (x:=26) h14556
  have h14562 : b 28 ≤ 5 := R.lipHiForward (x:=27) h14557
  have h14620 : 56 ≤ C 24 := R.winLoPrev (x:=25) (y:=35) h102 h14551 h13587 h143 h13787 h13574 h13757
  have h14621 : C 26 ≤ 62 := R.winHiX (x:=26) (y:=36) h13784 h14556 h13606 h147 h149 h13786 h13758
  have h14622 : C 27 ≤ 64 := R.winHiX (x:=27) (y:=37) h13782 h14557 h3600 h3601 h3900 h296 h14621
  have h14623 : 62 ≤ C 26 := R.winLoPrev (x:=27) (y:=37) h13782 h14557 h3600 h3601 h3900 h296 h13624
  have h14624 : b 27 ≠ 3 := R.winNeX (x:=27) (y:=37) (v:=3) h3600 h3601 h3900 h296 h13624 h14621
  have h14625 : 4 ≤ b 27 := a6 (b 27) h13782 h14624
  have h14627 : C 28 ≤ 67 := R.winHiX (x:=28) (y:=38) h13780 h14562 h3608 h155 h3920 h3899 h14622
  have h14645 : b 24 ≤ 4 := R.lipHiBack (x:=24) h14551
  have h14654 : 3 ≤ b 26 := R.lipLoBack (x:=26) h14625
  have h14656 : b 24 ≠ 3 := R.capNe (x:=24) (v:=3) h85 h14622 h14620
  have h14657 : b 24 ≠ 4 := R.capNe (x:=24) (v:=4) h81 h14627 h14620
  have h14658 : b 24 ≤ 2 := a59 (b 24) h14645 h14656 h14657
  have h14659 : b 25 ≠ 3 := R.capNe (x:=25) (v:=3) h89 h14627 h13757
  have h14660 : b 25 ≤ 2 := a42 (b 25) h14551 h14659
  have h14661 : b 26 = 3 := le_antisymm h14556 h14654
  have h14662 : 56 ≤ C 23 := R.capLoLeft (x:=26) (v:=3) h14661 h14623 h3882
  have h14666 : b 23 ≠ 10 := R.winNeY (x:=7) (y:=23) (v:=10) h3051 h31 h97 h14662 h3559 h3546
  have h14667 : b 23 ≠ 11 := R.winNeY (x:=7) (y:=23) (v:=11) h3051 h31 h97 h14662 h3559 h3546
  have h14668 : b 23 ≤ 9 := a87 (b 23) h14527 h14666 h14667
  have h14669 : b 23 ≠ 8 := R.winNeY (x:=8) (y:=23) (v:=8) h3010 h35 h97 h14662 h206 h3560
  have h14670 : b 23 ≠ 9 := R.winNeY (x:=8) (y:=23) (v:=9) h3010 h35 h97 h14662 h206 h3560
  have h14671 : b 23 ≤ 7 := a88 (b 23) h14668 h14669 h14670
  have h14672 : b 23 ≠ 6 := R.winNeY (x:=9) (y:=23) (v:=6) h13856 h13857 h97 h14662 h13807 h33
  have h14673 : b 23 ≠ 7 := R.winNeY (x:=10) (y:=23) (v:=7) h14434 h14435 h97 h14662 h13831 h13808
  have h14674 : b 23 ≤ 5 := a89 (b 23) h14671 h14672 h14673
  have h14679 : b 23 ≠ 1 := R.winNeX (x:=23) (y:=24) (v:=1) h98 h14658 h13758 h14620 h14662 h89
  have h14680 : 2 ≤ b 23 := a41 (b 23) h94 h14679
  have h14682 : b 23 ≠ 2 := R.winNeX (x:=23) (y:=25) (v:=2) h102 h14660 h14621 h13757 h14662 h89
  have h14683 : 3 ≤ b 23 := a4 (b 23) h14680 h14682
  have h14685 : b 23 ≠ 3 := R.winNeX (x:=23) (y:=26) (v:=3) h14654 h14556 h14622 h14623 h14662 h89
  have h14686 : 4 ≤ b 23 := a6 (b 23) h14683 h14685
  have h14688 : b 23 ≠ 4 := R.winNeX (x:=23) (y:=35) (v:=4) h13587 h143 h13787 h13574 h14662 h89
  have h14689 : 5 ≤ b 23 := a72 (b 23) h14686 h14688
  have h14690 : False := R.winFalse (x:=23) (y:=36) h14689 h14674 h13606 h147 h149 h13786 h14662 h89
  exact h14690

theorem N116 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h57 : C 14 ≤ 27) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 58) (h98 : 1 ≤ b 24)
    (h102 : 1 ≤ b 25) (h143 : b 35 ≤ 10) (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h206 : 12 ≤ C 8)
    (h296 : 99 ≤ C 37) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3051 : 7 ≤ b 7) (h3546 : C 6 ≤ 7)
    (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3600 : 8 ≤ b 37) (h3601 : b 37 ≤ 8)
    (h3608 : 7 ≤ b 38) (h3882 : C 29 ≤ 71) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h13574 : 92 ≤ C 35)
    (h13587 : 10 ≤ b 35) (h13592 : b 25 ≠ 10) (h13606 : 9 ≤ b 36) (h13608 : b 25 ≠ 4) (h13609 : b 25 ≠ 5) (h13610 : b 25 ≠ 6)
    (h13611 : b 25 ≠ 7) (h13612 : b 25 ≠ 8) (h13613 : b 25 ≠ 9) (h13614 : b 25 ≠ 11) (h13615 : b 25 ≠ 12) (h13616 : b 25 ≠ 13)
    (h13624 : 64 ≤ C 27) (h13757 : 59 ≤ C 25) (h13758 : C 25 ≤ 59) (h13779 : b 26 ≠ 4) (h13780 : 4 ≤ b 28) (h13782 : 3 ≤ b 27)
    (h13784 : 2 ≤ b 26) (h13786 : 95 ≤ C 36) (h13787 : C 36 ≤ 95) (h13807 : 13 ≤ C 9) (h13808 : C 9 ≤ 13) (h13818 : b 16 ≠ 6)
    (h13819 : b 16 ≠ 7) (h13831 : 15 ≤ C 10) (h13833 : C 11 ≤ 19) (h13842 : b 15 ≠ 5) (h13843 : b 16 ≠ 5) (h13856 : 9 ≤ b 9)
    (h13857 : b 9 ≤ 9) (branchEq : b 10 = 9) : False := by
  have h14145 : 9 ≤ b 10 := branchEq.ge
  have h14146 : b 10 ≤ 9 := branchEq.le
  have h14147 : 8 ≤ b 11 := R.lipLoForward (x:=10) h14145
  have h14149 : b 11 ≤ 10 := R.lipHiForward (x:=10) h14146
  have h14151 : 7 ≤ b 12 := R.lipLoForward (x:=11) h14147
  have h14153 : b 12 ≤ 11 := R.lipHiForward (x:=11) h14149
  have h14155 : 6 ≤ b 13 := R.lipLoForward (x:=12) h14151
  have h14157 : b 13 ≤ 12 := R.lipHiForward (x:=12) h14153
  have h14159 : 5 ≤ b 14 := R.lipLoForward (x:=13) h14155
  have h14161 : b 14 ≤ 13 := R.lipHiForward (x:=13) h14157
  have h14163 : 4 ≤ b 15 := R.lipLoForward (x:=14) h14159
  have h14165 : b 15 ≤ 14 := R.lipHiForward (x:=14) h14161
  have h14167 : b 16 ≤ 15 := R.lipHiForward (x:=15) h14165
  have h14169 : 3 ≤ b 16 := R.lipLoForward (x:=15) h14163
  have h14171 : b 16 ≤ 4 := a3 (b 16) h14167 h13843 h13818 h13819 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h14172 : 2 ≤ b 17 := R.lipLoForward (x:=16) h14169
  have h14174 : b 17 ≤ 5 := R.lipHiForward (x:=16) h14171
  have h14183 : b 18 ≤ 6 := R.lipHiForward (x:=17) h14174
  have h14195 : b 19 ≤ 7 := R.lipHiForward (x:=18) h14183
  have h14208 : b 20 ≤ 8 := R.lipHiForward (x:=19) h14195
  have h14221 : b 21 ≤ 9 := R.lipHiForward (x:=20) h14208
  have h14234 : b 22 ≤ 10 := R.lipHiForward (x:=21) h14221
  have h14247 : b 23 ≤ 11 := R.lipHiForward (x:=22) h14234
  have h14259 : b 24 ≤ 12 := R.lipHiForward (x:=23) h14247
  have h14269 : b 25 ≤ 13 := R.lipHiForward (x:=24) h14259
  have h14271 : b 25 ≤ 3 := a86 (b 25) h14269 h13608 h13609 h13610 h13611 h13612 h13613 h13592 h13614 h13615 h13616
  have h14272 : b 26 ≤ 4 := R.lipHiForward (x:=25) h14271
  have h14276 : b 26 ≤ 3 := a10 (b 26) h14272 h13779
  have h14277 : b 27 ≤ 4 := R.lipHiForward (x:=26) h14276
  have h14282 : b 28 ≤ 5 := R.lipHiForward (x:=27) h14277
  have h14335 : 35 ≤ C 17 := R.winLoNext (x:=7) (y:=16) h3051 h31 h14169 h14171 h3586 h3559 h3546
  have h14337 : b 17 ≠ 2 := R.winNeY (x:=8) (y:=17) (v:=2) h3010 h35 h73 h14335 h206 h3560
  have h14338 : 3 ≤ b 17 := a4 (b 17) h14172 h14337
  have h14342 : 56 ≤ C 24 := R.winLoPrev (x:=25) (y:=35) h102 h14271 h13587 h143 h13787 h13574 h13757
  have h14343 : C 26 ≤ 62 := R.winHiX (x:=26) (y:=36) h13784 h14276 h13606 h147 h149 h13786 h13758
  have h14344 : C 27 ≤ 64 := R.winHiX (x:=27) (y:=37) h13782 h14277 h3600 h3601 h3900 h296 h14343
  have h14345 : 62 ≤ C 26 := R.winLoPrev (x:=27) (y:=37) h13782 h14277 h3600 h3601 h3900 h296 h13624
  have h14346 : b 27 ≠ 3 := R.winNeX (x:=27) (y:=37) (v:=3) h3600 h3601 h3900 h296 h13624 h14343
  have h14347 : 4 ≤ b 27 := a6 (b 27) h13782 h14346
  have h14349 : C 28 ≤ 67 := R.winHiX (x:=28) (y:=38) h13780 h14282 h3608 h155 h3920 h3899 h14344
  have h14357 : b 15 ≤ 5 := R.lipHiBack (x:=15) h14171
  have h14366 : b 15 ≤ 4 := a5 (b 15) h14357 h13842
  have h14369 : b 24 ≤ 4 := R.lipHiBack (x:=24) h14271
  have h14378 : 3 ≤ b 26 := R.lipLoBack (x:=26) h14347
  have h14380 : b 15 = 4 := le_antisymm h14366 h14163
  have h14381 : C 15 ≤ 28 := R.capHi (x:=15) (v:=4) h14380 h13833 h77
  have h14384 : b 17 ≠ 3 := R.capNe (x:=17) (v:=3) h57 h81 h14335
  have h14385 : 4 ≤ b 17 := a6 (b 17) h14338 h14384
  have h14391 : b 24 ≠ 3 := R.capNe (x:=24) (v:=3) h85 h14344 h14342
  have h14392 : b 24 ≠ 4 := R.capNe (x:=24) (v:=4) h81 h14349 h14342
  have h14393 : b 24 ≤ 2 := a59 (b 24) h14369 h14391 h14392
  have h14396 : b 26 = 3 := le_antisymm h14276 h14378
  have h14397 : 56 ≤ C 23 := R.capLoLeft (x:=26) (v:=3) h14396 h14345 h3882
  have h14403 : b 23 ≠ 10 := R.winNeY (x:=7) (y:=23) (v:=10) h3051 h31 h97 h14397 h3559 h3546
  have h14404 : b 23 ≠ 11 := R.winNeY (x:=7) (y:=23) (v:=11) h3051 h31 h97 h14397 h3559 h3546
  have h14405 : b 23 ≤ 9 := a87 (b 23) h14247 h14403 h14404
  have h14407 : b 23 ≠ 8 := R.winNeY (x:=8) (y:=23) (v:=8) h3010 h35 h97 h14397 h206 h3560
  have h14408 : b 23 ≠ 9 := R.winNeY (x:=8) (y:=23) (v:=9) h3010 h35 h97 h14397 h206 h3560
  have h14409 : b 23 ≤ 7 := a88 (b 23) h14405 h14407 h14408
  have h14410 : b 23 ≠ 6 := R.winNeY (x:=9) (y:=23) (v:=6) h13856 h13857 h97 h14397 h13807 h33
  have h14412 : b 23 ≠ 5 := R.winNeY (x:=10) (y:=23) (v:=5) h14145 h14146 h97 h14397 h13831 h13808
  have h14416 : b 23 ≠ 7 := R.winNeY (x:=16) (y:=23) (v:=7) h14169 h14171 h97 h14397 h3586 h14381
  have h14417 : b 23 ≤ 4 := a62 (b 23) h14409 h14412 h14410 h14416
  have h14419 : b 23 ≠ 3 := R.winNeY (x:=17) (y:=23) (v:=3) h14385 h14174 h97 h14397 h14335 h3587
  have h14420 : b 23 ≠ 4 := R.winNeY (x:=17) (y:=23) (v:=4) h14385 h14174 h97 h14397 h14335 h3587
  have h14421 : b 23 ≤ 2 := a59 (b 23) h14417 h14419 h14420
  have h14429 : 58 ≤ C 24 := R.winLoNext (x:=23) (y:=23) h94 h14421 h94 h14421 h14397 h14397 h89
  have h14431 : b 23 ≠ 1 := R.winNeX (x:=23) (y:=23) (v:=1) h94 h14421 h97 h14397 h14397 h89
  have h14432 : 2 ≤ b 23 := a41 (b 23) h94 h14431
  have h14433 : False := R.winFalse (x:=23) (y:=24) h14432 h14421 h98 h14393 h13758 h14429 h14397 h89
  exact h14433

theorem N115 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h19 : b 4 ≤ 4) (h103 : b 25 ≤ 20) (h107 : b 26 ≤ 19)
    (h111 : b 27 ≤ 18) (h181 : C 45 ≤ 135) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h214 : 2 ≤ C 3) (h247 : 3 ≤ b 3)
    (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13)
    (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h13592 : b 25 ≠ 10) (h13611 : b 25 ≠ 7) (h13612 : b 25 ≠ 8) (h13613 : b 25 ≠ 9)
    (h13614 : b 25 ≠ 11) (h13615 : b 25 ≠ 12) (h13616 : b 25 ≠ 13) (h13617 : b 25 ≠ 14) (h13618 : b 25 ≠ 15) (h13619 : b 25 ≠ 16)
    (h13620 : b 25 ≠ 17) (h13621 : b 25 ≠ 18) (h13622 : b 25 ≠ 19) (h13757 : 59 ≤ C 25) (h13808 : C 9 ≤ 13) (h13818 : b 16 ≠ 6)
    (h13819 : b 16 ≠ 7) (h13842 : b 15 ≠ 5) (h13843 : b 16 ≠ 5) (branchEq : b 10 = 10) : False := by
  have h13932 : 10 ≤ b 10 := branchEq.ge
  have h13934 : 9 ≤ b 11 := R.lipLoForward (x:=10) h13932
  have h13937 : 8 ≤ b 12 := R.lipLoForward (x:=11) h13934
  have h13940 : 7 ≤ b 13 := R.lipLoForward (x:=12) h13937
  have h13943 : 6 ≤ b 14 := R.lipLoForward (x:=13) h13940
  have h13946 : 5 ≤ b 15 := R.lipLoForward (x:=14) h13943
  have h13949 : 6 ≤ b 15 := a0 (b 15) h13946 h13842
  have h13950 : 5 ≤ b 16 := R.lipLoForward (x:=15) h13949
  have h13954 : 16 ≤ b 16 := a1 (b 16) h13950 h13843 h13818 h13819 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h13955 : 15 ≤ b 17 := R.lipLoForward (x:=16) h13954
  have h13966 : 14 ≤ b 18 := R.lipLoForward (x:=17) h13955
  have h13979 : 13 ≤ b 19 := R.lipLoForward (x:=18) h13966
  have h13992 : 12 ≤ b 20 := R.lipLoForward (x:=19) h13979
  have h14004 : 11 ≤ b 21 := R.lipLoForward (x:=20) h13992
  have h14015 : 10 ≤ b 22 := R.lipLoForward (x:=21) h14004
  have h14025 : 9 ≤ b 23 := R.lipLoForward (x:=22) h14015
  have h14034 : 8 ≤ b 24 := R.lipLoForward (x:=23) h14025
  have h14042 : 7 ≤ b 25 := R.lipLoForward (x:=24) h14034
  have h14046 : 20 ≤ b 25 := a85 (b 25) h14042 h13611 h13612 h13613 h13592 h13614 h13615 h13616 h13617 h13618 h13619 h13620 h13621 h13622
  have h14047 : 19 ≤ b 26 := R.lipLoForward (x:=25) h14046
  have h14052 : 18 ≤ b 27 := R.lipLoForward (x:=26) h14047
  have h14119 : b 27 = 18 := le_antisymm h111 h14052
  have h14120 : C 27 ≤ 65 := R.capHi (x:=27) (v:=18) h14119 h13808 h181
  have h14143 : 62 ≤ C 26 := R.winLoNext (x:=3) (y:=25) h247 h15 h14046 h103 h13757 h214 h9
  have h14144 : False := R.winFalse (x:=4) (y:=26) h204 h19 h14047 h107 h14120 h14143 h200 h13
  exact h14144

theorem N114 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h19 : b 4 ≤ 4) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12)
    (h35 : b 8 ≤ 8) (h43 : b 10 ≤ 10) (h57 : C 14 ≤ 27) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45)
    (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 58) (h98 : 1 ≤ b 24) (h102 : 1 ≤ b 25)
    (h103 : b 25 ≤ 20) (h107 : b 26 ≤ 19) (h111 : b 27 ≤ 18) (h143 : b 35 ≤ 10) (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 99)
    (h155 : b 38 ≤ 7) (h181 : C 45 ≤ 135) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h206 : 12 ≤ C 8) (h214 : 2 ≤ C 3)
    (h247 : 3 ≤ b 3) (h296 : 99 ≤ C 37) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3051 : 7 ≤ b 7)
    (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3600 : 8 ≤ b 37)
    (h3601 : b 37 ≤ 8) (h3608 : 7 ≤ b 38) (h3882 : C 29 ≤ 71) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106)
    (h13574 : 92 ≤ C 35) (h13587 : 10 ≤ b 35) (h13592 : b 25 ≠ 10) (h13606 : 9 ≤ b 36) (h13608 : b 25 ≠ 4) (h13609 : b 25 ≠ 5)
    (h13610 : b 25 ≠ 6) (h13611 : b 25 ≠ 7) (h13612 : b 25 ≠ 8) (h13613 : b 25 ≠ 9) (h13614 : b 25 ≠ 11) (h13615 : b 25 ≠ 12)
    (h13616 : b 25 ≠ 13) (h13617 : b 25 ≠ 14) (h13618 : b 25 ≠ 15) (h13619 : b 25 ≠ 16) (h13620 : b 25 ≠ 17) (h13621 : b 25 ≠ 18)
    (h13622 : b 25 ≠ 19) (h13624 : 64 ≤ C 27) (h13757 : 59 ≤ C 25) (h13758 : C 25 ≤ 59) (h13779 : b 26 ≠ 4) (h13780 : 4 ≤ b 28)
    (h13782 : 3 ≤ b 27) (h13784 : 2 ≤ b 26) (h13786 : 95 ≤ C 36) (h13787 : C 36 ≤ 95) (h13807 : 13 ≤ C 9) (h13808 : C 9 ≤ 13)
    (h13818 : b 16 ≠ 6) (h13819 : b 16 ≠ 7) (h13831 : 15 ≤ C 10) (h13833 : C 11 ≤ 19) (h13842 : b 15 ≠ 5) (h13843 : b 16 ≠ 5)
    (branchEq : b 9 = 9) : False := by
  have h13856 : 9 ≤ b 9 := branchEq.ge
  have h13857 : b 9 ≤ 9 := branchEq.le
  have h13858 : 8 ≤ b 10 := R.lipLoForward (x:=9) h13856
  rcases a18 (b 10) h13858 h43 with hcase | hcase | hcase
  · exact N115 (R:=R) h9 h13 h15 h19 h103 h107 h111 h181 h200 h204 h214 h247 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h13592 h13611 h13612 h13613 h13614 h13615 h13616 h13617 h13618 h13619 h13620 h13621 h13622 h13757 h13808 h13818 h13819 h13842 h13843 hcase
  · exact N116 (R:=R) h31 h33 h35 h57 h73 h77 h81 h85 h89 h94 h97 h98 h102 h143 h147 h149 h155 h206 h296 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3051 h3546 h3559 h3560 h3586 h3587 h3600 h3601 h3608 h3882 h3899 h3900 h3920 h13574 h13587 h13592 h13606 h13608 h13609 h13610 h13611 h13612 h13613 h13614 h13615 h13616 h13624 h13757 h13758 h13779 h13780 h13782 h13784 h13786 h13787 h13807 h13808 h13818 h13819 h13831 h13833 h13842 h13843 h13856 h13857 hcase
  · exact N117 (R:=R) h31 h33 h35 h81 h85 h89 h94 h97 h98 h102 h143 h147 h149 h155 h206 h296 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3051 h3546 h3559 h3560 h3600 h3601 h3608 h3882 h3899 h3900 h3920 h13574 h13587 h13592 h13606 h13608 h13609 h13610 h13611 h13612 h13613 h13614 h13615 h13616 h13624 h13757 h13758 h13779 h13780 h13782 h13784 h13786 h13787 h13807 h13808 h13818 h13819 h13831 h13843 h13856 h13857 hcase

theorem N113 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h19 : b 4 ≤ 4) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12)
    (h35 : b 8 ≤ 8) (h39 : b 9 ≤ 9) (h43 : b 10 ≤ 10) (h57 : C 14 ≤ 27) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 58) (h98 : 1 ≤ b 24)
    (h102 : 1 ≤ b 25) (h103 : b 25 ≤ 20) (h107 : b 26 ≤ 19) (h111 : b 27 ≤ 18) (h143 : b 35 ≤ 10) (h147 : b 36 ≤ 9)
    (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h181 : C 45 ≤ 135) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h206 : 12 ≤ C 8)
    (h214 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h296 : 99 ≤ C 37) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15)
    (h3051 : 7 ≤ b 7) (h3057 : 7 ≤ b 9) (h3091 : 28 ≤ C 15) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3600 : 8 ≤ b 37) (h3601 : b 37 ≤ 8) (h3608 : 7 ≤ b 38) (h3882 : C 29 ≤ 71)
    (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h13574 : 92 ≤ C 35) (h13587 : 10 ≤ b 35) (h13592 : b 25 ≠ 10)
    (h13606 : 9 ≤ b 36) (h13608 : b 25 ≠ 4) (h13609 : b 25 ≠ 5) (h13610 : b 25 ≠ 6) (h13611 : b 25 ≠ 7) (h13612 : b 25 ≠ 8)
    (h13613 : b 25 ≠ 9) (h13614 : b 25 ≠ 11) (h13615 : b 25 ≠ 12) (h13616 : b 25 ≠ 13) (h13617 : b 25 ≠ 14) (h13618 : b 25 ≠ 15)
    (h13619 : b 25 ≠ 16) (h13620 : b 25 ≠ 17) (h13621 : b 25 ≠ 18) (h13622 : b 25 ≠ 19) (h13624 : 64 ≤ C 27) (h13757 : 59 ≤ C 25)
    (h13758 : C 25 ≤ 59) (h13779 : b 26 ≠ 4) (h13780 : 4 ≤ b 28) (h13782 : 3 ≤ b 27) (h13784 : 2 ≤ b 26) (h13786 : 95 ≤ C 36)
    (h13787 : C 36 ≤ 95) (h13807 : 13 ≤ C 9) (h13808 : C 9 ≤ 13) (h13818 : b 16 ≠ 6) (h13819 : b 16 ≠ 7) (branchEq : C 10 = 15) : False := by
  have h13831 : 15 ≤ C 10 := branchEq.ge
  have h13832 : C 10 ≤ 15 := branchEq.le
  have h13833 : C 11 ≤ 19 := R.curvHiRight (x:=10) h13832 h13807
  have h13842 : b 15 ≠ 5 := R.capNe (x:=15) (v:=5) h13832 h81 h3091
  have h13843 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h13833 h85 h3586
  rcases a22 (b 9) h3057 h39 with hcase | hcase | hcase
  · exact N114 (R:=R) h9 h13 h15 h19 h31 h33 h35 h43 h57 h73 h77 h81 h85 h89 h94 h97 h98 h102 h103 h107 h111 h143 h147 h149 h155 h181 h200 h204 h206 h214 h247 h296 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3051 h3546 h3559 h3560 h3586 h3587 h3600 h3601 h3608 h3882 h3899 h3900 h3920 h13574 h13587 h13592 h13606 h13608 h13609 h13610 h13611 h13612 h13613 h13614 h13615 h13616 h13617 h13618 h13619 h13620 h13621 h13622 h13624 h13757 h13758 h13779 h13780 h13782 h13784 h13786 h13787 h13807 h13808 h13818 h13819 h13831 h13833 h13842 h13843 hcase
  · exact N118 (R:=R) h81 h85 h89 h94 h98 h102 h143 h147 h149 h155 h296 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3600 h3601 h3608 h3882 h3899 h3900 h3920 h13574 h13587 h13592 h13606 h13608 h13609 h13610 h13611 h13612 h13613 h13614 h13615 h13616 h13624 h13757 h13758 h13779 h13780 h13782 h13784 h13786 h13787 h13818 h13819 h13843 hcase
  · exact N119 (R:=R) h81 h85 h89 h94 h98 h102 h143 h147 h149 h155 h296 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3600 h3601 h3608 h3882 h3899 h3900 h3920 h13574 h13587 h13592 h13606 h13608 h13609 h13610 h13611 h13612 h13613 h13614 h13615 h13616 h13624 h13757 h13758 h13779 h13780 h13782 h13784 h13786 h13787 h13818 h13819 h13843 hcase

theorem N112 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4)
    (h19 : b 4 ≤ 4) (h27 : b 6 ≤ 6) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h39 : b 9 ≤ 9)
    (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21) (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 58)
    (h98 : 1 ≤ b 24) (h102 : 1 ≤ b 25) (h103 : b 25 ≤ 20) (h105 : C 26 ≤ 63) (h107 : b 26 ≤ 19) (h109 : C 27 ≤ 66)
    (h111 : b 27 ≤ 18) (h129 : C 32 ≤ 82) (h133 : C 33 ≤ 86) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h143 : b 35 ≤ 10)
    (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h181 : C 45 ≤ 135) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4)
    (h206 : 12 ≤ C 8) (h214 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h296 : 99 ≤ C 37) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8)
    (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13)
    (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3051 : 7 ≤ b 7) (h3057 : 7 ≤ b 9) (h3063 : 6 ≤ b 10) (h3091 : 28 ≤ C 15)
    (h3105 : 6 ≤ b 6) (h3131 : 15 ≤ C 10) (h3545 : 7 ≤ C 6) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3600 : 8 ≤ b 37) (h3601 : b 37 ≤ 8) (h3608 : 7 ≤ b 38) (h3882 : C 29 ≤ 71)
    (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h13574 : 92 ≤ C 35) (h13587 : 10 ≤ b 35) (h13592 : b 25 ≠ 10)
    (h13606 : 9 ≤ b 36) (h13608 : b 25 ≠ 4) (h13609 : b 25 ≠ 5) (h13610 : b 25 ≠ 6) (h13611 : b 25 ≠ 7) (h13612 : b 25 ≠ 8)
    (h13613 : b 25 ≠ 9) (h13614 : b 25 ≠ 11) (h13615 : b 25 ≠ 12) (h13616 : b 25 ≠ 13) (h13617 : b 25 ≠ 14) (h13618 : b 25 ≠ 15)
    (h13619 : b 25 ≠ 16) (h13620 : b 25 ≠ 17) (h13621 : b 25 ≠ 18) (h13622 : b 25 ≠ 19) (h13624 : 64 ≤ C 27) (h13757 : 59 ≤ C 25)
    (h13758 : C 25 ≤ 59) (h13779 : b 26 ≠ 4) (h13780 : 4 ≤ b 28) (h13782 : 3 ≤ b 27) (h13784 : 2 ≤ b 26) (h13786 : 95 ≤ C 36)
    (h13787 : C 36 ≤ 95) (branchEq : C 9 = 13) : False := by
  have h13807 : 13 ≤ C 9 := branchEq.ge
  have h13808 : C 9 ≤ 13 := branchEq.le
  have h13809 : C 10 ≤ 16 := R.curvHiRight (x:=9) h13808 h206
  have h13818 : b 16 ≠ 6 := R.capNe (x:=16) (v:=6) h13809 h89 h3586
  have h13819 : b 16 ≠ 7 := R.capNe (x:=16) (v:=7) h13808 h93 h3586
  rcases a52 (C 10) h3131 h13809 with hcase | hcase
  · exact N113 (R:=R) h9 h13 h15 h19 h31 h33 h35 h39 h43 h57 h73 h77 h81 h85 h89 h94 h97 h98 h102 h103 h107 h111 h143 h147 h149 h155 h181 h200 h204 h206 h214 h247 h296 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3051 h3057 h3091 h3546 h3559 h3560 h3586 h3587 h3600 h3601 h3608 h3882 h3899 h3900 h3920 h13574 h13587 h13592 h13606 h13608 h13609 h13610 h13611 h13612 h13613 h13614 h13615 h13616 h13617 h13618 h13619 h13620 h13621 h13622 h13624 h13757 h13758 h13779 h13780 h13782 h13784 h13786 h13787 h13807 h13808 h13818 h13819 hcase
  · exact N120 (R:=R) h1 h5 h9 h13 h15 h17 h19 h27 h31 h33 h35 h39 h43 h45 h47 h49 h53 h57 h61 h69 h73 h74 h77 h78 h81 h85 h89 h93 h94 h97 h98 h102 h103 h105 h107 h109 h111 h129 h133 h137 h141 h143 h147 h149 h155 h181 h200 h204 h206 h214 h247 h296 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3051 h3057 h3063 h3105 h3545 h3546 h3559 h3560 h3586 h3587 h3600 h3601 h3608 h3882 h3899 h3900 h3920 h13574 h13587 h13592 h13606 h13608 h13609 h13610 h13611 h13612 h13613 h13614 h13615 h13616 h13617 h13618 h13619 h13620 h13621 h13622 h13624 h13757 h13758 h13779 h13780 h13782 h13784 h13786 h13787 h13807 h13808 h13818 h13819 hcase

theorem N111 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4)
    (h19 : b 4 ≤ 4) (h27 : b 6 ≤ 6) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h37 : C 9 ≤ 15)
    (h39 : b 9 ≤ 9) (h41 : C 10 ≤ 17) (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21) (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 23)
    (h53 : C 13 ≤ 25) (h55 : b 13 ≤ 13) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36)
    (h70 : 1 ≤ b 17) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h75 : b 18 ≤ 18) (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19)
    (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h83 : b 20 ≤ 20) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 58) (h98 : 1 ≤ b 24) (h102 : 1 ≤ b 25) (h103 : b 25 ≤ 20)
    (h105 : C 26 ≤ 63) (h107 : b 26 ≤ 19) (h109 : C 27 ≤ 66) (h111 : b 27 ≤ 18) (h113 : C 28 ≤ 69) (h121 : C 30 ≤ 75)
    (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 82) (h133 : C 33 ≤ 86) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h143 : b 35 ≤ 10)
    (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h181 : C 45 ≤ 135) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4)
    (h206 : 12 ≤ C 8) (h214 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h296 : 99 ≤ C 37) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8)
    (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13)
    (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3025 : 13 ≤ C 9) (h3051 : 7 ≤ b 7) (h3057 : 7 ≤ b 9) (h3063 : 6 ≤ b 10)
    (h3091 : 28 ≤ C 15) (h3105 : 6 ≤ b 6) (h3111 : 20 ≤ C 12) (h3114 : 22 ≤ C 13) (h3131 : 15 ≤ C 10) (h3132 : 17 ≤ C 11)
    (h3545 : 7 ≤ C 6) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32)
    (h3600 : 8 ≤ b 37) (h3601 : b 37 ≤ 8) (h3608 : 7 ≤ b 38) (h3882 : C 29 ≤ 71) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102)
    (h3920 : C 39 ≤ 106) (h13574 : 92 ≤ C 35) (h13587 : 10 ≤ b 35) (h13592 : b 25 ≠ 10) (h13606 : 9 ≤ b 36) (h13608 : b 25 ≠ 4)
    (h13609 : b 25 ≠ 5) (h13610 : b 25 ≠ 6) (h13611 : b 25 ≠ 7) (h13612 : b 25 ≠ 8) (h13613 : b 25 ≠ 9) (h13614 : b 25 ≠ 11)
    (h13615 : b 25 ≠ 12) (h13616 : b 25 ≠ 13) (h13617 : b 25 ≠ 14) (h13618 : b 25 ≠ 15) (h13619 : b 25 ≠ 16) (h13620 : b 25 ≠ 17)
    (h13621 : b 25 ≠ 18) (h13622 : b 25 ≠ 19) (h13624 : 64 ≤ C 27) (h13757 : 59 ≤ C 25) (h13758 : C 25 ≤ 59) (h13779 : b 26 ≠ 4)
    (h13780 : 4 ≤ b 28) (h13782 : 3 ≤ b 27) (h13784 : 2 ≤ b 26) (branchEq : C 36 = 95) : False := by
  have h13786 : 95 ≤ C 36 := branchEq.ge
  have h13787 : C 36 ≤ 95 := branchEq.le
  rcases a84 (C 9) h3025 h37 with hcase | hcase | hcase
  · exact N112 (R:=R) h1 h5 h9 h13 h15 h17 h19 h27 h31 h33 h35 h39 h43 h45 h47 h49 h53 h57 h61 h69 h73 h74 h77 h78 h81 h85 h89 h93 h94 h97 h98 h102 h103 h105 h107 h109 h111 h129 h133 h137 h141 h143 h147 h149 h155 h181 h200 h204 h206 h214 h247 h296 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3051 h3057 h3063 h3091 h3105 h3131 h3545 h3546 h3559 h3560 h3586 h3587 h3600 h3601 h3608 h3882 h3899 h3900 h3920 h13574 h13587 h13592 h13606 h13608 h13609 h13610 h13611 h13612 h13613 h13614 h13615 h13616 h13617 h13618 h13619 h13620 h13621 h13622 h13624 h13757 h13758 h13779 h13780 h13782 h13784 h13786 h13787 hcase
  · exact N130 (R:=R) h1 h5 h9 h13 h15 h17 h19 h31 h33 h35 h39 h41 h43 h45 h47 h49 h53 h55 h57 h61 h67 h69 h70 h73 h74 h77 h78 h81 h82 h83 h85 h89 h90 h93 h94 h97 h98 h102 h103 h105 h107 h109 h111 h113 h121 h125 h129 h133 h137 h141 h143 h147 h149 h155 h181 h200 h204 h206 h214 h247 h296 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3051 h3057 h3091 h3111 h3114 h3131 h3132 h3546 h3559 h3560 h3586 h3587 h3600 h3601 h3608 h3882 h3899 h3900 h3920 h13574 h13587 h13592 h13606 h13608 h13609 h13610 h13611 h13612 h13613 h13614 h13615 h13616 h13617 h13618 h13619 h13620 h13621 h13622 h13624 h13757 h13758 h13779 h13780 h13782 h13784 h13786 h13787 hcase
  · exact N158 (R:=R) h1 h5 h9 h13 h17 h33 h39 h41 h45 h49 h53 h57 h61 h69 h74 h75 h77 h81 h85 h89 h93 h97 h105 h109 h113 h121 h125 h129 h133 h137 h141 h3004 h3057 h3546 h3560 h3587 h3882 h13758 h13787 hcase

theorem N110 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4)
    (h19 : b 4 ≤ 4) (h23 : b 5 ≤ 5) (h27 : b 6 ≤ 6) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8)
    (h37 : C 9 ≤ 15) (h39 : b 9 ≤ 9) (h41 : C 10 ≤ 17) (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21) (h47 : b 11 ≤ 11)
    (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h55 : b 13 ≤ 13) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h67 : b 16 ≤ 16)
    (h69 : C 17 ≤ 36) (h70 : 1 ≤ b 17) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h75 : b 18 ≤ 18) (h77 : C 19 ≤ 42)
    (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h83 : b 20 ≤ 20) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 58) (h98 : 1 ≤ b 24) (h102 : 1 ≤ b 25)
    (h103 : b 25 ≤ 20) (h105 : C 26 ≤ 63) (h107 : b 26 ≤ 19) (h109 : C 27 ≤ 66) (h111 : b 27 ≤ 18) (h113 : C 28 ≤ 69)
    (h115 : b 28 ≤ 17) (h121 : C 30 ≤ 75) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 82) (h133 : C 33 ≤ 86) (h137 : C 34 ≤ 90)
    (h141 : C 35 ≤ 92) (h143 : b 35 ≤ 10) (h145 : C 36 ≤ 96) (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7)
    (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129) (h181 : C 45 ≤ 135) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h206 : 12 ≤ C 8)
    (h214 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h296 : 99 ≤ C 37) (h3003 : 5 ≤ C 5) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8)
    (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13)
    (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3025 : 13 ≤ C 9) (h3051 : 7 ≤ b 7) (h3057 : 7 ≤ b 9) (h3063 : 6 ≤ b 10)
    (h3091 : 28 ≤ C 15) (h3105 : 6 ≤ b 6) (h3111 : 20 ≤ C 12) (h3114 : 22 ≤ C 13) (h3127 : 5 ≤ b 5) (h3131 : 15 ≤ C 10)
    (h3132 : 17 ≤ C 11) (h3545 : 7 ≤ C 6) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16)
    (h3587 : C 16 ≤ 32) (h3600 : 8 ≤ b 37) (h3601 : b 37 ≤ 8) (h3608 : 7 ≤ b 38) (h3881 : 71 ≤ C 29) (h3882 : C 29 ≤ 71)
    (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h13574 : 92 ≤ C 35) (h13580 : 95 ≤ C 36) (h13587 : 10 ≤ b 35)
    (h13592 : b 25 ≠ 10) (h13606 : 9 ≤ b 36) (h13608 : b 25 ≠ 4) (h13609 : b 25 ≠ 5) (h13610 : b 25 ≠ 6) (h13611 : b 25 ≠ 7)
    (h13612 : b 25 ≠ 8) (h13613 : b 25 ≠ 9) (h13614 : b 25 ≠ 11) (h13615 : b 25 ≠ 12) (h13616 : b 25 ≠ 13) (h13617 : b 25 ≠ 14)
    (h13618 : b 25 ≠ 15) (h13619 : b 25 ≠ 16) (h13620 : b 25 ≠ 17) (h13621 : b 25 ≠ 18) (h13622 : b 25 ≠ 19) (h13624 : 64 ≤ C 27)
    (h13628 : 61 ≤ C 26) (h13647 : b 27 ≠ 8) (h13648 : b 27 ≠ 9) (h13649 : b 27 ≠ 10) (h13650 : b 27 ≠ 11) (h13651 : b 27 ≠ 12)
    (h13652 : b 27 ≠ 13) (h13653 : b 27 ≠ 14) (h13654 : b 27 ≠ 15) (h13655 : b 28 ≠ 8) (h13656 : b 28 ≠ 9) (h13657 : b 28 ≠ 10)
    (h13658 : b 28 ≠ 11) (h13659 : b 28 ≠ 12) (h13660 : b 28 ≠ 13) (h13661 : b 28 ≠ 14) (h13700 : 4 ≤ b 29) (branchEq : C 25 = 59) : False := by
  have h13757 : 59 ≤ C 25 := branchEq.ge
  have h13758 : C 25 ≤ 59 := branchEq.le
  have h13767 : b 29 ≠ 4 := R.capNe (x:=29) (v:=4) h13758 h133 h3881
  have h13768 : 5 ≤ b 29 := a72 (b 29) h13700 h13767
  have h13779 : b 26 ≠ 4 := R.winNeX (x:=26) (y:=37) (v:=4) h3600 h3601 h3900 h296 h13628 h13758
  have h13780 : 4 ≤ b 28 := R.lipLoBack (x:=28) h13768
  have h13782 : 3 ≤ b 27 := R.lipLoBack (x:=27) h13780
  have h13784 : 2 ≤ b 26 := R.lipLoBack (x:=26) h13782
  rcases a107 (C 36) h13580 h145 with hcase | hcase
  · exact N111 (R:=R) h1 h5 h9 h13 h15 h17 h19 h27 h31 h33 h35 h37 h39 h41 h43 h45 h47 h49 h53 h55 h57 h61 h67 h69 h70 h73 h74 h75 h77 h78 h81 h82 h83 h85 h89 h90 h93 h94 h97 h98 h102 h103 h105 h107 h109 h111 h113 h121 h125 h129 h133 h137 h141 h143 h147 h149 h155 h181 h200 h204 h206 h214 h247 h296 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3025 h3051 h3057 h3063 h3091 h3105 h3111 h3114 h3131 h3132 h3545 h3546 h3559 h3560 h3586 h3587 h3600 h3601 h3608 h3882 h3899 h3900 h3920 h13574 h13587 h13592 h13606 h13608 h13609 h13610 h13611 h13612 h13613 h13614 h13615 h13616 h13617 h13618 h13619 h13620 h13621 h13622 h13624 h13757 h13758 h13779 h13780 h13782 h13784 hcase
  · exact N159 (R:=R) h17 h23 h27 h31 h41 h53 h81 h85 h105 h111 h113 h115 h133 h137 h141 h147 h155 h173 h177 h181 h296 h3003 h3004 h3051 h3105 h3127 h3545 h3546 h3559 h3600 h3601 h3608 h3881 h3882 h3899 h3900 h3920 h13606 h13647 h13648 h13649 h13650 h13651 h13652 h13653 h13654 h13655 h13656 h13657 h13658 h13659 h13660 h13661 h13782 hcase

theorem N109 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4)
    (h19 : b 4 ≤ 4) (h23 : b 5 ≤ 5) (h27 : b 6 ≤ 6) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8)
    (h37 : C 9 ≤ 15) (h39 : b 9 ≤ 9) (h41 : C 10 ≤ 17) (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21) (h47 : b 11 ≤ 11)
    (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h55 : b 13 ≤ 13) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h67 : b 16 ≤ 16)
    (h69 : C 17 ≤ 36) (h70 : 1 ≤ b 17) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h75 : b 18 ≤ 18) (h77 : C 19 ≤ 42)
    (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h83 : b 20 ≤ 20) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h94 : 1 ≤ b 23) (h97 : C 24 ≤ 58) (h98 : 1 ≤ b 24) (h101 : C 25 ≤ 60)
    (h102 : 1 ≤ b 25) (h103 : b 25 ≤ 20) (h105 : C 26 ≤ 63) (h107 : b 26 ≤ 19) (h109 : C 27 ≤ 66) (h111 : b 27 ≤ 18)
    (h113 : C 28 ≤ 69) (h115 : b 28 ≤ 17) (h121 : C 30 ≤ 75) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 82) (h133 : C 33 ≤ 86)
    (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h143 : b 35 ≤ 10) (h145 : C 36 ≤ 96) (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 99)
    (h155 : b 38 ≤ 7) (h163 : b 40 ≤ 5) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129)
    (h181 : C 45 ≤ 135) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h206 : 12 ≤ C 8) (h214 : 2 ≤ C 3) (h247 : 3 ≤ b 3)
    (h296 : 99 ≤ C 37) (h3003 : 5 ≤ C 5) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15)
    (h3025 : 13 ≤ C 9) (h3051 : 7 ≤ b 7) (h3057 : 7 ≤ b 9) (h3063 : 6 ≤ b 10) (h3091 : 28 ≤ C 15) (h3105 : 6 ≤ b 6)
    (h3111 : 20 ≤ C 12) (h3114 : 22 ≤ C 13) (h3127 : 5 ≤ b 5) (h3131 : 15 ≤ C 10) (h3132 : 17 ≤ C 11) (h3545 : 7 ≤ C 6)
    (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3600 : 8 ≤ b 37)
    (h3601 : b 37 ≤ 8) (h3608 : 7 ≤ b 38) (h3619 : 5 ≤ b 40) (h3668 : 6 ≤ b 35) (h3881 : 71 ≤ C 29) (h3882 : C 29 ≤ 71)
    (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (branchEq : C 40 = 111) : False := by
  have h13560 : 111 ≤ C 40 := branchEq.ge
  have h13561 : C 40 ≤ 111 := branchEq.le
  have h13573 : b 40 = 5 := le_antisymm h163 h3619
  have h13574 : 92 ≤ C 35 := R.capLoLeft (x:=40) (v:=5) h13573 h13560 h181
  have h13580 : 95 ≤ C 36 := R.curvLo (x:=36) h13574 h296
  have h13583 : b 35 ≠ 6 := R.capNe (x:=35) (v:=6) h3882 h165 h13574
  have h13584 : b 35 ≠ 7 := R.capNe (x:=35) (v:=7) h113 h169 h13574
  have h13585 : b 35 ≠ 8 := R.capNe (x:=35) (v:=8) h109 h173 h13574
  have h13586 : b 35 ≠ 9 := R.capNe (x:=35) (v:=9) h105 h177 h13574
  have h13587 : 10 ≤ b 35 := a112 (b 35) h3668 h13583 h13584 h13585 h13586
  have h13588 : b 35 = 10 := le_antisymm h143 h13587
  have h13589 : 59 ≤ C 25 := R.capLoLeft (x:=35) (v:=10) h13588 h13574 h181
  have h13592 : b 25 ≠ 10 := R.winNeY (x:=8) (y:=25) (v:=10) h3010 h35 h105 h13589 h206 h3560
  have h13602 : 9 ≤ b 34 := R.lipLoBack (x:=34) h13587
  have h13606 : 9 ≤ b 36 := R.lipLoForward (x:=35) h13587
  have h13608 : b 25 ≠ 4 := R.capNe (x:=25) (v:=4) h85 h3882 h13589
  have h13609 : b 25 ≠ 5 := R.capNe (x:=25) (v:=5) h81 h121 h13589
  have h13610 : b 25 ≠ 6 := R.capNe (x:=25) (v:=6) h77 h125 h13589
  have h13611 : b 25 ≠ 7 := R.capNe (x:=25) (v:=7) h73 h129 h13589
  have h13612 : b 25 ≠ 8 := R.capNe (x:=25) (v:=8) h69 h133 h13589
  have h13613 : b 25 ≠ 9 := R.capNe (x:=25) (v:=9) h3587 h137 h13589
  have h13614 : b 25 ≠ 11 := R.capNe (x:=25) (v:=11) h57 h145 h13589
  have h13615 : b 25 ≠ 12 := R.capNe (x:=25) (v:=12) h53 h149 h13589
  have h13616 : b 25 ≠ 13 := R.capNe (x:=25) (v:=13) h49 h3900 h13589
  have h13617 : b 25 ≠ 14 := R.capNe (x:=25) (v:=14) h45 h3920 h13589
  have h13618 : b 25 ≠ 15 := R.capNe (x:=25) (v:=15) h41 h13561 h13589
  have h13619 : b 25 ≠ 16 := R.capNe (x:=25) (v:=16) h37 h165 h13589
  have h13620 : b 25 ≠ 17 := R.capNe (x:=25) (v:=17) h33 h169 h13589
  have h13621 : b 25 ≠ 18 := R.capNe (x:=25) (v:=18) h3560 h173 h13589
  have h13622 : b 25 ≠ 19 := R.capNe (x:=25) (v:=19) h3546 h177 h13589
  have h13623 : b 36 = 9 := le_antisymm h147 h13606
  have h13624 : 64 ≤ C 27 := R.capLoLeft (x:=36) (v:=9) h13623 h13580 h181
  have h13628 : 61 ≤ C 26 := R.curvLo (x:=26) h13589 h13624
  have h13629 : 67 ≤ C 28 := R.curvLo (x:=28) h13624 h3881
  have h13632 : 8 ≤ b 33 := R.lipLoBack (x:=33) h13602
  have h13636 : b 26 ≠ 6 := R.capNe (x:=26) (v:=6) h81 h129 h13628
  have h13637 : b 26 ≠ 7 := R.capNe (x:=26) (v:=7) h77 h133 h13628
  have h13638 : b 26 ≠ 8 := R.capNe (x:=26) (v:=8) h73 h137 h13628
  have h13639 : b 26 ≠ 9 := R.capNe (x:=26) (v:=9) h69 h141 h13628
  have h13640 : b 26 ≠ 10 := R.capNe (x:=26) (v:=10) h3587 h145 h13628
  have h13641 : b 26 ≠ 11 := R.capNe (x:=26) (v:=11) h61 h149 h13628
  have h13642 : b 26 ≠ 12 := R.capNe (x:=26) (v:=12) h57 h3900 h13628
  have h13643 : b 26 ≠ 13 := R.capNe (x:=26) (v:=13) h53 h3920 h13628
  have h13644 : b 26 ≠ 14 := R.capNe (x:=26) (v:=14) h49 h13561 h13628
  have h13645 : b 26 ≠ 15 := R.capNe (x:=26) (v:=15) h45 h165 h13628
  have h13646 : b 26 ≠ 16 := R.capNe (x:=26) (v:=16) h41 h169 h13628
  have h13647 : b 27 ≠ 8 := R.capNe (x:=27) (v:=8) h77 h141 h13624
  have h13648 : b 27 ≠ 9 := R.capNe (x:=27) (v:=9) h73 h145 h13624
  have h13649 : b 27 ≠ 10 := R.capNe (x:=27) (v:=10) h69 h149 h13624
  have h13650 : b 27 ≠ 11 := R.capNe (x:=27) (v:=11) h3587 h3900 h13624
  have h13651 : b 27 ≠ 12 := R.capNe (x:=27) (v:=12) h61 h3920 h13624
  have h13652 : b 27 ≠ 13 := R.capNe (x:=27) (v:=13) h57 h13561 h13624
  have h13653 : b 27 ≠ 14 := R.capNe (x:=27) (v:=14) h53 h165 h13624
  have h13654 : b 27 ≠ 15 := R.capNe (x:=27) (v:=15) h49 h169 h13624
  have h13655 : b 28 ≠ 8 := R.capNe (x:=28) (v:=8) h81 h145 h13629
  have h13656 : b 28 ≠ 9 := R.capNe (x:=28) (v:=9) h77 h149 h13629
  have h13657 : b 28 ≠ 10 := R.capNe (x:=28) (v:=10) h73 h3900 h13629
  have h13658 : b 28 ≠ 11 := R.capNe (x:=28) (v:=11) h69 h3920 h13629
  have h13659 : b 28 ≠ 12 := R.capNe (x:=28) (v:=12) h3587 h13561 h13629
  have h13660 : b 28 ≠ 13 := R.capNe (x:=28) (v:=13) h61 h165 h13629
  have h13661 : b 28 ≠ 14 := R.capNe (x:=28) (v:=14) h57 h169 h13629
  have h13668 : 7 ≤ b 32 := R.lipLoBack (x:=32) h13632
  have h13679 : 6 ≤ b 31 := R.lipLoBack (x:=31) h13668
  have h13689 : 5 ≤ b 30 := R.lipLoBack (x:=30) h13679
  have h13700 : 4 ≤ b 29 := R.lipLoBack (x:=29) h13689
  have h13710 : 3 ≤ b 28 := R.lipLoBack (x:=28) h13700
  have h13720 : 2 ≤ b 27 := R.lipLoBack (x:=27) h13710
  rcases a113 (C 25) h13589 h101 with hcase | hcase
  · exact N110 (R:=R) h1 h5 h9 h13 h15 h17 h19 h23 h27 h31 h33 h35 h37 h39 h41 h43 h45 h47 h49 h53 h55 h57 h61 h67 h69 h70 h73 h74 h75 h77 h78 h81 h82 h83 h85 h89 h90 h93 h94 h97 h98 h102 h103 h105 h107 h109 h111 h113 h115 h121 h125 h129 h133 h137 h141 h143 h145 h147 h149 h155 h173 h177 h181 h200 h204 h206 h214 h247 h296 h3003 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3025 h3051 h3057 h3063 h3091 h3105 h3111 h3114 h3127 h3131 h3132 h3545 h3546 h3559 h3560 h3586 h3587 h3600 h3601 h3608 h3881 h3882 h3899 h3900 h3920 h13574 h13580 h13587 h13592 h13606 h13608 h13609 h13610 h13611 h13612 h13613 h13614 h13615 h13616 h13617 h13618 h13619 h13620 h13621 h13622 h13624 h13628 h13647 h13648 h13649 h13650 h13651 h13652 h13653 h13654 h13655 h13656 h13657 h13658 h13659 h13660 h13661 h13700 hcase
  · exact N160 (R:=R) h9 h15 h33 h37 h85 h89 h93 h97 h102 h103 h105 h107 h113 h121 h125 h143 h145 h147 h149 h155 h173 h177 h181 h214 h247 h296 h3560 h3600 h3601 h3608 h3882 h3899 h3900 h3920 h13574 h13580 h13587 h13592 h13606 h13608 h13609 h13610 h13611 h13612 h13613 h13614 h13615 h13616 h13617 h13618 h13619 h13620 h13621 h13622 h13636 h13637 h13638 h13639 h13640 h13641 h13642 h13643 h13644 h13645 h13646 h13720 hcase

theorem N108 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h23 : b 5 ≤ 5)
    (h27 : b 6 ≤ 6) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h39 : b 9 ≤ 9) (h41 : C 10 ≤ 17)
    (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h75 : b 18 ≤ 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66)
    (h111 : b 27 ≤ 18) (h113 : C 28 ≤ 69) (h115 : b 28 ≤ 17) (h121 : C 30 ≤ 75) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 82)
    (h133 : C 33 ≤ 86) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h147 : b 36 ≤ 9) (h149 : C 37 ≤ 99)
    (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129) (h181 : C 45 ≤ 135) (h206 : 12 ≤ C 8)
    (h3003 : 5 ≤ C 5) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8) (h3051 : 7 ≤ b 7) (h3057 : 7 ≤ b 9) (h3105 : 6 ≤ b 6)
    (h3127 : 5 ≤ b 5) (h3545 : 7 ≤ C 6) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9) (h3587 : C 16 ≤ 32)
    (h3602 : 7 ≤ b 36) (h3881 : 71 ≤ C 29) (h3882 : C 29 ≤ 71) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h3938 : C 40 ≤ 110)
    (branchEq : C 9 = 15) : False := by
  have h13267 : 15 ≤ C 9 := branchEq.ge
  have h13268 : C 9 ≤ 15 := branchEq.le
  have h13277 : b 9 ≠ 8 := R.capNe (x:=9) (v:=8) h5 h69 h13267
  have h13278 : b 9 ≠ 7 := R.capNe (x:=9) (v:=7) h9 h3587 h13267
  have h13279 : 9 ≤ b 9 := a79 (b 9) h3057 h13278 h13277
  have h13280 : b 9 = 9 := le_antisymm h39 h13279
  have h13281 : 39 ≤ C 18 := R.capLoRight (x:=9) (v:=9) h13280 h13267 h1
  have h13282 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h13281
  have h13283 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h13281
  have h13284 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h13281
  have h13285 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h13281
  have h13286 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h13281
  have h13287 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h13281
  have h13288 : b 18 ≠ 7 := R.capNe (x:=18) (v:=7) h45 h101 h13281
  have h13289 : b 18 ≠ 8 := R.capNe (x:=18) (v:=8) h41 h105 h13281
  have h13290 : b 18 ≠ 9 := R.capNe (x:=18) (v:=9) h13268 h109 h13281
  have h13291 : b 18 ≠ 10 := R.capNe (x:=18) (v:=10) h33 h113 h13281
  have h13292 : b 18 ≠ 11 := R.capNe (x:=18) (v:=11) h3560 h3882 h13281
  have h13293 : b 18 ≠ 12 := R.capNe (x:=18) (v:=12) h3546 h121 h13281
  have h13294 : b 18 ≠ 13 := R.capNe (x:=18) (v:=13) h3004 h125 h13281
  have h13295 : b 18 ≠ 14 := R.capNe (x:=18) (v:=14) h17 h129 h13281
  have h13296 : b 18 ≠ 15 := R.capNe (x:=18) (v:=15) h13 h133 h13281
  have h13297 : b 18 ≠ 16 := R.capNe (x:=18) (v:=16) h9 h137 h13281
  have h13298 : b 18 ≠ 17 := R.capNe (x:=18) (v:=17) h5 h141 h13281
  have h13299 : 18 ≤ b 18 := a80 (b 18) h74 h13282 h13283 h13284 h13285 h13286 h13287 h13288 h13289 h13290 h13291 h13292 h13293 h13294 h13295 h13296 h13297 h13298
  have h13300 : b 18 = 18 := le_antisymm h75 h13299
  have h13301 : 96 ≤ C 36 := R.capLoRight (x:=18) (v:=18) h13300 h13281 h1
  have h13302 : b 36 ≠ 8 := R.capNe (x:=36) (v:=8) h113 h177 h13301
  have h13303 : b 36 ≠ 7 := R.capNe (x:=36) (v:=7) h3882 h173 h13301
  have h13304 : 9 ≤ b 36 := a79 (b 36) h3602 h13303 h13302
  have h13305 : b 36 = 9 := le_antisymm h147 h13304
  have h13306 : 66 ≤ C 27 := R.capLoLeft (x:=36) (v:=9) h13305 h13301 h181
  have h13317 : b 27 ≠ 16 := R.winNeY (x:=6) (y:=27) (v:=16) h3105 h27 h113 h13306 h3545 h3004
  have h13318 : b 27 ≠ 14 := R.winNeY (x:=7) (y:=27) (v:=14) h3051 h31 h113 h13306 h3559 h3546
  have h13319 : b 27 ≠ 12 := R.winNeY (x:=8) (y:=27) (v:=12) h3010 h35 h113 h13306 h206 h3560
  have h13320 : b 27 ≠ 13 := R.winNeY (x:=8) (y:=27) (v:=13) h3010 h35 h113 h13306 h206 h3560
  have h13321 : b 27 ≠ 10 := R.winNeY (x:=9) (y:=27) (v:=10) h13279 h39 h113 h13306 h13267 h33
  have h13322 : b 27 ≠ 11 := R.winNeY (x:=9) (y:=27) (v:=11) h13279 h39 h113 h13306 h13267 h33
  have h13350 : 68 ≤ C 28 := R.curvLo (x:=28) h13306 h3881
  have h13386 : 17 ≤ b 19 := R.lipLoForward (x:=18) h13299
  have h13403 : 16 ≤ b 20 := R.lipLoForward (x:=19) h13386
  have h13419 : 15 ≤ b 21 := R.lipLoForward (x:=20) h13403
  have h13434 : 14 ≤ b 22 := R.lipLoForward (x:=21) h13419
  have h13448 : 13 ≤ b 23 := R.lipLoForward (x:=22) h13434
  have h13461 : 12 ≤ b 24 := R.lipLoForward (x:=23) h13448
  have h13473 : 11 ≤ b 25 := R.lipLoForward (x:=24) h13461
  have h13484 : 10 ≤ b 26 := R.lipLoForward (x:=25) h13473
  have h13494 : 9 ≤ b 27 := R.lipLoForward (x:=26) h13484
  have h13497 : 8 ≤ b 28 := R.lipLoForward (x:=27) h13494
  have h13528 : b 27 ≠ 17 := R.capNe (x:=27) (v:=17) h41 h177 h13306
  have h13529 : b 27 ≠ 9 := R.capNe (x:=27) (v:=9) h73 h145 h13306
  have h13530 : b 27 ≠ 15 := R.capNe (x:=27) (v:=15) h49 h169 h13306
  have h13531 : 18 ≤ b 27 := a81 (b 27) h13494 h13529 h13321 h13322 h13319 h13320 h13318 h13530 h13317 h13528
  have h13533 : b 28 ≠ 8 := R.capNe (x:=28) (v:=8) h81 h145 h13350
  have h13534 : b 28 ≠ 9 := R.capNe (x:=28) (v:=9) h77 h149 h13350
  have h13535 : b 28 ≠ 10 := R.capNe (x:=28) (v:=10) h73 h3900 h13350
  have h13536 : b 28 ≠ 11 := R.capNe (x:=28) (v:=11) h69 h3920 h13350
  have h13537 : b 28 ≠ 12 := R.capNe (x:=28) (v:=12) h3587 h3938 h13350
  have h13538 : b 28 ≠ 13 := R.capNe (x:=28) (v:=13) h61 h165 h13350
  have h13539 : b 28 ≠ 14 := R.capNe (x:=28) (v:=14) h57 h169 h13350
  have h13540 : b 28 ≠ 15 := R.capNe (x:=28) (v:=15) h53 h173 h13350
  have h13541 : 16 ≤ b 28 := a82 (b 28) h13497 h13533 h13534 h13535 h13536 h13537 h13538 h13539 h13540
  have h13554 : 69 ≤ C 28 := R.winLoNext (x:=5) (y:=27) h3127 h23 h13531 h111 h13306 h3003 h17
  have h13556 : b 28 ≠ 17 := R.winNeY (x:=6) (y:=28) (v:=17) h3105 h27 h3882 h13554 h3545 h3004
  have h13557 : b 28 ≤ 16 := a83 (b 28) h115 h13556
  have h13559 : False := R.winFalse (x:=7) (y:=28) h3051 h31 h13541 h13557 h3882 h13554 h3559 h3546
  exact h13559

end OddIntervalColoring.Replay45H135
