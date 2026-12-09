import Dec2026Bounds.OddIntervalColoring.Replay21H52Bounds


namespace OddIntervalColoring.Replay21H52

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N14 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h5 : C 1 ≤ 0) (h29 : C 7 ≤ 10) (h42 : 1 ≤ b 10) (h45 : C 11 ≤ 21) (h46 : 1 ≤ b 11) (h49 : C 12 ≤ 22)
    (h53 : C 13 ≤ 25) (h109 : b 8 ≠ 4) (h110 : b 8 ≠ 5) (h111 : b 8 ≠ 6) (h112 : b 8 ≠ 7) (h406 : b 10 ≠ 2)
    (h407 : b 10 ≠ 3) (h426 : b 9 ≠ 3) (h427 : b 9 ≠ 4) (h728 : 8 ≤ C 6) (h743 : 2 ≤ b 9) (branchEq : b 6 = 5) : False := by
  have h820 : 5 ≤ b 6 := branchEq.ge
  have h821 : b 6 ≤ 5 := branchEq.le
  have h822 : b 7 ≤ 6 := R.lipHiForward (x:=6) h821
  have h824 : b 8 ≤ 7 := R.lipHiForward (x:=7) h822
  have h826 : b 8 ≤ 3 := a30 (b 8) h824 h109 h110 h111 h112
  have h827 : b 9 ≤ 4 := R.lipHiForward (x:=8) h826
  have h831 : b 9 ≤ 2 := a13 (b 9) h827 h426 h427
  have h832 : b 10 ≤ 3 := R.lipHiForward (x:=9) h831
  have h835 : b 10 ≤ 1 := a14 (b 10) h832 h406 h407
  have h836 : b 11 ≤ 2 := R.lipHiForward (x:=10) h835
  have h865 : b 6 = 5 := le_antisymm h821 h820
  have h866 : 21 ≤ C 11 := R.capLoRight (x:=6) (v:=5) h865 h728 h5
  have h869 : b 9 = 2 := le_antisymm h831 h743
  have h870 : C 9 ≤ 14 := R.capHi (x:=9) (v:=2) h869 h29 h45
  have h871 : b 10 = 1 := le_antisymm h835 h42
  have h872 : C 10 ≤ 17 := R.capHi (x:=10) (v:=1) h871 h870 h45
  have h873 : b 11 ≠ 1 := R.capNe (x:=11) (v:=1) h872 h49 h866
  have h874 : b 11 ≠ 2 := R.capNe (x:=11) (v:=2) h870 h53 h866
  have h875 : False := a15 (b 11) h46 h836 h873 h874
  exact h875

theorem N13 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3)
    (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h51 : b 12 ≤ 9) (h55 : b 13 ≤ 8) (h57 : C 14 ≤ 27) (h77 : C 19 ≤ 43)
    (h81 : C 20 ≤ 47) (h98 : 1 ≤ C 2) (h100 : 2 ≤ b 2) (h102 : 4 ≤ C 4) (h106 : 4 ≤ b 4) (h109 : b 8 ≠ 4)
    (h110 : b 8 ≠ 5) (h111 : b 8 ≠ 6) (h112 : b 8 ≠ 7) (h115 : 2 ≤ C 3) (h136 : 3 ≤ b 3) (h396 : C 5 ≤ 6)
    (h410 : b 10 ≠ 6) (h411 : b 10 ≠ 7) (h412 : b 10 ≠ 8) (h728 : 8 ≤ C 6) (branchEq : b 6 = 6) : False := by
  have h745 : 6 ≤ b 6 := branchEq.ge
  have h746 : b 6 ≤ 6 := branchEq.le
  have h747 : 5 ≤ b 7 := R.lipLoForward (x:=6) h745
  have h749 : 4 ≤ b 8 := R.lipLoForward (x:=7) h747
  have h751 : 8 ≤ b 8 := a28 (b 8) h749 h109 h110 h111 h112
  have h752 : 7 ≤ b 9 := R.lipLoForward (x:=8) h751
  have h754 : 6 ≤ b 10 := R.lipLoForward (x:=9) h752
  have h756 : 9 ≤ b 10 := a11 (b 10) h754 h410 h411 h412
  have h757 : 8 ≤ b 11 := R.lipLoForward (x:=10) h756
  have h765 : 7 ≤ b 12 := R.lipLoForward (x:=11) h757
  have h772 : 6 ≤ b 13 := R.lipLoForward (x:=12) h765
  have h801 : b 6 = 6 := le_antisymm h746 h745
  have h802 : 22 ≤ C 12 := R.capLoRight (x:=6) (v:=6) h801 h728 h1
  have h805 : b 12 ≠ 8 := R.capNe (x:=12) (v:=8) h17 h81 h802
  have h806 : b 12 ≠ 7 := R.capNe (x:=12) (v:=7) h396 h77 h802
  have h807 : 9 ≤ b 12 := a29 (b 12) h765 h806 h805
  have h816 : 25 ≤ C 13 := R.winLoNext (x:=2) (y:=12) h100 h11 h807 h51 h802 h98 h5
  have h817 : b 13 ≠ 8 := R.winNeY (x:=3) (y:=13) (v:=8) h136 h15 h57 h816 h115 h9
  have h818 : b 13 ≤ 7 := a7 (b 13) h55 h817
  have h819 : False := R.winFalse (x:=4) (y:=13) h106 h19 h772 h818 h57 h816 h102 h13
  exact h819

theorem N12 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3)
    (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h27 : b 6 ≤ 6) (h29 : C 7 ≤ 10) (h41 : C 10 ≤ 18) (h42 : 1 ≤ b 10)
    (h45 : C 11 ≤ 21) (h46 : 1 ≤ b 11) (h49 : C 12 ≤ 22) (h51 : b 12 ≤ 9) (h53 : C 13 ≤ 25) (h55 : b 13 ≤ 8)
    (h57 : C 14 ≤ 27) (h77 : C 19 ≤ 43) (h81 : C 20 ≤ 47) (h98 : 1 ≤ C 2) (h100 : 2 ≤ b 2) (h102 : 4 ≤ C 4)
    (h106 : 4 ≤ b 4) (h109 : b 8 ≠ 4) (h110 : b 8 ≠ 5) (h111 : b 8 ≠ 6) (h112 : b 8 ≠ 7) (h115 : 2 ≤ C 3)
    (h136 : 3 ≤ b 3) (h396 : C 5 ≤ 6) (h406 : b 10 ≠ 2) (h407 : b 10 ≠ 3) (h410 : b 10 ≠ 6) (h411 : b 10 ≠ 7)
    (h412 : b 10 ≠ 8) (h420 : 4 ≤ b 6) (h426 : b 9 ≠ 3) (h427 : b 9 ≠ 4) (branchEq : C 6 = 8) : False := by
  have h728 : 8 ≤ C 6 := branchEq.ge
  have h735 : b 6 ≠ 4 := R.capNe (x:=6) (v:=4) h9 h41 h728
  have h736 : 5 ≤ b 6 := a31 (b 6) h420 h735
  have h739 : 4 ≤ b 7 := R.lipLoForward (x:=6) h736
  have h741 : 3 ≤ b 8 := R.lipLoForward (x:=7) h739
  have h743 : 2 ≤ b 9 := R.lipLoForward (x:=8) h741
  rcases a32 (b 6) h736 h27 with hcase | hcase
  · exact N13 (R:=R) h1 h5 h9 h11 h13 h15 h17 h19 h51 h55 h57 h77 h81 h98 h100 h102 h106 h109 h110 h111 h112 h115 h136 h396 h410 h411 h412 h728 hcase
  · exact N14 (R:=R) h5 h29 h42 h45 h46 h49 h53 h109 h110 h111 h112 h406 h407 h426 h427 h728 h743 hcase

theorem N11 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h31 : b 7 ≤ 7)
    (h37 : C 9 ≤ 15) (h41 : C 10 ≤ 18) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 25) (h58 : 1 ≤ b 14)
    (h61 : C 15 ≤ 30) (h70 : 1 ≤ b 17) (h71 : b 17 ≤ 4) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 43) (h147 : 36 ≤ C 17)
    (h153 : b 17 ≠ 2) (h154 : b 17 ≠ 3) (h423 : 3 ≤ b 7) (h444 : C 6 ≤ 7) (branchEq : C 7 = 10) : False := by
  have h649 : 10 ≤ C 7 := branchEq.ge
  have h656 : b 7 ≠ 3 := R.capNe (x:=7) (v:=3) h17 h41 h649
  have h657 : b 7 ≠ 4 := R.capNe (x:=7) (v:=4) h13 h45 h649
  have h658 : b 7 ≠ 5 := R.capNe (x:=7) (v:=5) h9 h49 h649
  have h659 : b 7 ≠ 6 := R.capNe (x:=7) (v:=6) h5 h53 h649
  have h660 : 7 ≤ b 7 := a22 (b 7) h423 h656 h657 h658 h659
  have h661 : b 7 = 7 := le_antisymm h31 h660
  have h662 : 27 ≤ C 14 := R.capLoRight (x:=7) (v:=7) h661 h649 h1
  have h663 : b 14 ≠ 4 := R.capNe (x:=14) (v:=4) h41 h73 h662
  have h664 : b 14 ≠ 5 := R.capNe (x:=14) (v:=5) h37 h77 h662
  have h670 : b 14 ≠ 1 := R.winNeY (x:=7) (y:=14) (v:=1) h660 h31 h61 h662 h649 h444
  have h671 : b 14 ≠ 2 := R.winNeY (x:=7) (y:=14) (v:=2) h660 h31 h61 h662 h649 h444
  have h672 : 3 ≤ b 14 := a23 (b 14) h58 h670 h671
  have h673 : b 17 ≠ 4 := R.winNeY (x:=7) (y:=17) (v:=4) h660 h31 h73 h147 h649 h444
  have h674 : b 17 ≤ 1 := a1 (b 17) h71 h153 h154 h673
  have h676 : b 14 ≠ 3 := R.winNeX (x:=14) (y:=17) (v:=3) h70 h674 h73 h147 h662 h53
  have h677 : 6 ≤ b 14 := a24 (b 14) h672 h676 h663 h664
  have h716 : 5 ≤ b 15 := R.lipLoForward (x:=14) h677
  have h721 : 4 ≤ b 16 := R.lipLoForward (x:=15) h716
  have h725 : 3 ≤ b 17 := R.lipLoForward (x:=16) h721
  have h727 : False := a25 (b 17) h725 h674
  exact h727

theorem N10 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h23 : b 5 ≤ 5)
    (h35 : b 8 ≤ 8) (h41 : C 10 ≤ 18) (h45 : C 11 ≤ 21) (h46 : 1 ≤ b 11) (h47 : b 11 ≤ 10) (h49 : C 12 ≤ 22)
    (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h66 : 1 ≤ b 16) (h67 : b 16 ≤ 5) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 43) (h81 : C 20 ≤ 47) (h85 : C 21 ≤ 52) (h98 : 1 ≤ C 2) (h100 : 2 ≤ b 2)
    (h102 : 4 ≤ C 4) (h106 : 4 ≤ b 4) (h109 : b 8 ≠ 4) (h110 : b 8 ≠ 5) (h111 : b 8 ≠ 6) (h112 : b 8 ≠ 7)
    (h115 : 2 ≤ C 3) (h136 : 3 ≤ b 3) (h395 : 6 ≤ C 5) (h396 : C 5 ≤ 6) (h403 : 5 ≤ b 5) (h451 : 3 ≤ b 8)
    (branchEq : C 8 = 13) : False := by
  have h599 : 13 ≤ C 8 := branchEq.ge
  have h606 : b 8 ≠ 3 := R.capNe (x:=8) (v:=3) h396 h45 h599
  have h607 : 8 ≤ b 8 := a5 (b 8) h451 h606 h109 h110 h111 h112
  have h608 : b 8 = 8 := le_antisymm h35 h607
  have h609 : 34 ≤ C 16 := R.capLoRight (x:=8) (v:=8) h608 h599 h1
  have h610 : b 16 ≠ 1 := R.capNe (x:=16) (v:=1) h61 h69 h609
  have h611 : b 16 ≠ 2 := R.capNe (x:=16) (v:=2) h57 h73 h609
  have h612 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h53 h77 h609
  have h613 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h49 h81 h609
  have h614 : 5 ≤ b 16 := a17 (b 16) h66 h610 h611 h612 h613
  have h615 : b 16 = 5 := le_antisymm h67 h614
  have h616 : 21 ≤ C 11 := R.capLoLeft (x:=16) (v:=5) h615 h609 h85
  have h619 : b 11 ≠ 10 := R.winNeY (x:=1) (y:=11) (v:=10) h6 h7 h49 h616 h4 h1
  have h620 : b 11 ≤ 9 := a18 (b 11) h47 h619
  have h621 : b 11 ≠ 8 := R.winNeY (x:=2) (y:=11) (v:=8) h100 h11 h49 h616 h98 h5
  have h622 : b 11 ≠ 9 := R.winNeY (x:=2) (y:=11) (v:=9) h100 h11 h49 h616 h98 h5
  have h623 : b 11 ≤ 7 := a19 (b 11) h620 h621 h622
  have h624 : b 11 ≠ 6 := R.winNeY (x:=3) (y:=11) (v:=6) h136 h15 h49 h616 h115 h9
  have h625 : b 11 ≠ 7 := R.winNeY (x:=3) (y:=11) (v:=7) h136 h15 h49 h616 h115 h9
  have h626 : b 11 ≤ 5 := a8 (b 11) h623 h624 h625
  have h627 : b 11 ≠ 4 := R.winNeY (x:=4) (y:=11) (v:=4) h106 h19 h49 h616 h102 h13
  have h628 : b 11 ≠ 5 := R.winNeY (x:=4) (y:=11) (v:=5) h106 h19 h49 h616 h102 h13
  have h629 : b 11 ≤ 3 := a20 (b 11) h626 h627 h628
  have h630 : b 11 ≠ 2 := R.winNeY (x:=5) (y:=11) (v:=2) h403 h23 h49 h616 h395 h17
  have h631 : b 11 ≠ 3 := R.winNeY (x:=5) (y:=11) (v:=3) h403 h23 h49 h616 h395 h17
  have h632 : b 11 ≤ 1 := a14 (b 11) h629 h630 h631
  have h648 : False := R.winFalse (x:=11) (y:=11) h46 h632 h46 h632 h49 h616 h616 h41
  exact h648

theorem N9 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h42 : 1 ≤ b 10) (h45 : C 11 ≤ 21) (h46 : 1 ≤ b 11) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 25) (h396 : C 5 ≤ 6)
    (h406 : b 10 ≠ 2) (h407 : b 10 ≠ 3) (h426 : b 9 ≠ 3) (h427 : b 9 ≠ 4) (h454 : 2 ≤ b 9) (h457 : C 7 ≤ 9)
    (h465 : 12 ≤ C 8) (branchEq : b 8 = 3) : False := by
  have h546 : 3 ≤ b 8 := branchEq.ge
  have h547 : b 8 ≤ 3 := branchEq.le
  have h552 : b 9 ≤ 4 := R.lipHiForward (x:=8) h547
  have h556 : b 9 ≤ 2 := a13 (b 9) h552 h426 h427
  have h557 : b 10 ≤ 3 := R.lipHiForward (x:=9) h556
  have h560 : b 10 ≤ 1 := a14 (b 10) h557 h406 h407
  have h561 : b 11 ≤ 2 := R.lipHiForward (x:=10) h560
  have h590 : b 8 = 3 := le_antisymm h547 h546
  have h591 : 21 ≤ C 11 := R.capLoRight (x:=8) (v:=3) h590 h465 h396
  have h592 : b 9 = 2 := le_antisymm h556 h454
  have h593 : C 9 ≤ 14 := R.capHi (x:=9) (v:=2) h592 h457 h45
  have h594 : b 10 = 1 := le_antisymm h560 h42
  have h595 : C 10 ≤ 17 := R.capHi (x:=10) (v:=1) h594 h593 h45
  have h596 : b 11 ≠ 1 := R.capNe (x:=11) (v:=1) h595 h49 h591
  have h597 : b 11 ≠ 2 := R.capNe (x:=11) (v:=2) h593 h53 h591
  have h598 : False := a15 (b 11) h46 h561 h596 h597
  exact h598

theorem N8 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h31 : b 7 ≤ 7) (h71 : b 17 ≤ 4) (h73 : C 18 ≤ 39) (h147 : 36 ≤ C 17) (h153 : b 17 ≠ 2) (h154 : b 17 ≠ 3)
    (h410 : b 10 ≠ 6) (h411 : b 10 ≠ 7) (h412 : b 10 ≠ 8) (h444 : C 6 ≤ 7) (h456 : 9 ≤ C 7) (branchEq : b 8 = 8) : False := by
  have h474 : 8 ≤ b 8 := branchEq.ge
  have h476 : 7 ≤ b 7 := R.lipLoBack (x:=7) h474
  have h481 : 7 ≤ b 9 := R.lipLoForward (x:=8) h474
  have h483 : 6 ≤ b 10 := R.lipLoForward (x:=9) h481
  have h485 : 9 ≤ b 10 := a11 (b 10) h483 h410 h411 h412
  have h486 : 8 ≤ b 11 := R.lipLoForward (x:=10) h485
  have h494 : 7 ≤ b 12 := R.lipLoForward (x:=11) h486
  have h501 : 6 ≤ b 13 := R.lipLoForward (x:=12) h494
  have h507 : 5 ≤ b 14 := R.lipLoForward (x:=13) h501
  have h512 : 4 ≤ b 15 := R.lipLoForward (x:=14) h507
  have h516 : 3 ≤ b 16 := R.lipLoForward (x:=15) h512
  have h519 : 2 ≤ b 17 := R.lipLoForward (x:=16) h516
  have h521 : 4 ≤ b 17 := a12 (b 17) h519 h153 h154
  have h545 : False := R.winFalse (x:=7) (y:=17) h476 h31 h521 h71 h73 h147 h456 h444
  exact h545

theorem N7 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h31 : b 7 ≤ 7) (h35 : b 8 ≤ 8) (h42 : 1 ≤ b 10) (h45 : C 11 ≤ 21) (h46 : 1 ≤ b 11) (h49 : C 12 ≤ 22)
    (h53 : C 13 ≤ 25) (h71 : b 17 ≤ 4) (h73 : C 18 ≤ 39) (h109 : b 8 ≠ 4) (h110 : b 8 ≠ 5) (h111 : b 8 ≠ 6)
    (h112 : b 8 ≠ 7) (h147 : 36 ≤ C 17) (h153 : b 17 ≠ 2) (h154 : b 17 ≠ 3) (h396 : C 5 ≤ 6) (h406 : b 10 ≠ 2)
    (h407 : b 10 ≠ 3) (h410 : b 10 ≠ 6) (h411 : b 10 ≠ 7) (h412 : b 10 ≠ 8) (h426 : b 9 ≠ 3) (h427 : b 9 ≠ 4)
    (h444 : C 6 ≤ 7) (h451 : 3 ≤ b 8) (h454 : 2 ≤ b 9) (h456 : 9 ≤ C 7) (h457 : C 7 ≤ 9) (branchEq : C 8 = 12) : False := by
  have h465 : 12 ≤ C 8 := branchEq.ge
  rcases a16 (b 8) h451 h35 h109 h110 h111 h112 with hcase | hcase
  · exact N8 (R:=R) h31 h71 h73 h147 h153 h154 h410 h411 h412 h444 h456 hcase
  · exact N9 (R:=R) h42 h45 h46 h49 h53 h396 h406 h407 h426 h427 h454 h457 h465 hcase

theorem N6 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h23 : b 5 ≤ 5)
    (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 13) (h35 : b 8 ≤ 8) (h41 : C 10 ≤ 18) (h42 : 1 ≤ b 10) (h45 : C 11 ≤ 21)
    (h46 : 1 ≤ b 11) (h47 : b 11 ≤ 10) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30)
    (h66 : 1 ≤ b 16) (h67 : b 16 ≤ 5) (h69 : C 17 ≤ 36) (h71 : b 17 ≤ 4) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 43)
    (h81 : C 20 ≤ 47) (h85 : C 21 ≤ 52) (h98 : 1 ≤ C 2) (h100 : 2 ≤ b 2) (h102 : 4 ≤ C 4) (h106 : 4 ≤ b 4)
    (h108 : 12 ≤ C 8) (h109 : b 8 ≠ 4) (h110 : b 8 ≠ 5) (h111 : b 8 ≠ 6) (h112 : b 8 ≠ 7) (h115 : 2 ≤ C 3)
    (h136 : 3 ≤ b 3) (h147 : 36 ≤ C 17) (h153 : b 17 ≠ 2) (h154 : b 17 ≠ 3) (h395 : 6 ≤ C 5) (h396 : C 5 ≤ 6)
    (h403 : 5 ≤ b 5) (h406 : b 10 ≠ 2) (h407 : b 10 ≠ 3) (h410 : b 10 ≠ 6) (h411 : b 10 ≠ 7) (h412 : b 10 ≠ 8)
    (h426 : b 9 ≠ 3) (h427 : b 9 ≠ 4) (h444 : C 6 ≤ 7) (h451 : 3 ≤ b 8) (h454 : 2 ≤ b 9) (branchEq : C 7 = 9) : False := by
  have h456 : 9 ≤ C 7 := branchEq.ge
  have h457 : C 7 ≤ 9 := branchEq.le
  rcases a21 (C 8) h108 h33 with hcase | hcase
  · exact N7 (R:=R) h31 h35 h42 h45 h46 h49 h53 h71 h73 h109 h110 h111 h112 h147 h153 h154 h396 h406 h407 h410 h411 h412 h426 h427 h444 h451 h454 h456 h457 hcase
  · exact N10 (R:=R) h1 h4 h5 h6 h7 h9 h11 h13 h15 h17 h19 h23 h35 h41 h45 h46 h47 h49 h53 h57 h61 h66 h67 h69 h73 h77 h81 h85 h98 h100 h102 h106 h109 h110 h111 h112 h115 h136 h395 h396 h403 h451 hcase

theorem N5 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h23 : b 5 ≤ 5)
    (h29 : C 7 ≤ 10) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 13) (h35 : b 8 ≤ 8) (h37 : C 9 ≤ 15) (h41 : C 10 ≤ 18)
    (h42 : 1 ≤ b 10) (h45 : C 11 ≤ 21) (h46 : 1 ≤ b 11) (h47 : b 11 ≤ 10) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 25)
    (h57 : C 14 ≤ 27) (h58 : 1 ≤ b 14) (h61 : C 15 ≤ 30) (h66 : 1 ≤ b 16) (h67 : b 16 ≤ 5) (h69 : C 17 ≤ 36)
    (h70 : 1 ≤ b 17) (h71 : b 17 ≤ 4) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 43) (h81 : C 20 ≤ 47) (h85 : C 21 ≤ 52)
    (h98 : 1 ≤ C 2) (h100 : 2 ≤ b 2) (h102 : 4 ≤ C 4) (h106 : 4 ≤ b 4) (h108 : 12 ≤ C 8) (h109 : b 8 ≠ 4)
    (h110 : b 8 ≠ 5) (h111 : b 8 ≠ 6) (h112 : b 8 ≠ 7) (h115 : 2 ≤ C 3) (h121 : 2 ≤ b 8) (h136 : 3 ≤ b 3)
    (h147 : 36 ≤ C 17) (h151 : 9 ≤ C 7) (h153 : b 17 ≠ 2) (h154 : b 17 ≠ 3) (h395 : 6 ≤ C 5) (h396 : C 5 ≤ 6)
    (h403 : 5 ≤ b 5) (h406 : b 10 ≠ 2) (h407 : b 10 ≠ 3) (h410 : b 10 ≠ 6) (h411 : b 10 ≠ 7) (h412 : b 10 ≠ 8)
    (h423 : 3 ≤ b 7) (h426 : b 9 ≠ 3) (h427 : b 9 ≠ 4) (branchEq : C 6 = 7) : False := by
  have h444 : C 6 ≤ 7 := branchEq.le
  have h450 : b 8 ≠ 2 := R.capNe (x:=8) (v:=2) h444 h41 h108
  have h451 : 3 ≤ b 8 := a26 (b 8) h121 h450
  have h454 : 2 ≤ b 9 := R.lipLoForward (x:=8) h451
  rcases a27 (C 7) h151 h29 with hcase | hcase
  · exact N6 (R:=R) h1 h4 h5 h6 h7 h9 h11 h13 h15 h17 h19 h23 h31 h33 h35 h41 h42 h45 h46 h47 h49 h53 h57 h61 h66 h67 h69 h71 h73 h77 h81 h85 h98 h100 h102 h106 h108 h109 h110 h111 h112 h115 h136 h147 h153 h154 h395 h396 h403 h406 h407 h410 h411 h412 h426 h427 h444 h451 h454 hcase
  · exact N11 (R:=R) h1 h5 h9 h13 h17 h31 h37 h41 h45 h49 h53 h58 h61 h70 h71 h73 h77 h147 h153 h154 h423 h444 hcase

theorem N4 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h23 : b 5 ≤ 5)
    (h25 : C 6 ≤ 8) (h27 : b 6 ≤ 6) (h29 : C 7 ≤ 10) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 13) (h35 : b 8 ≤ 8)
    (h37 : C 9 ≤ 15) (h41 : C 10 ≤ 18) (h42 : 1 ≤ b 10) (h45 : C 11 ≤ 21) (h46 : 1 ≤ b 11) (h47 : b 11 ≤ 10)
    (h49 : C 12 ≤ 22) (h51 : b 12 ≤ 9) (h53 : C 13 ≤ 25) (h55 : b 13 ≤ 8) (h57 : C 14 ≤ 27) (h58 : 1 ≤ b 14)
    (h61 : C 15 ≤ 30) (h65 : C 16 ≤ 34) (h66 : 1 ≤ b 16) (h67 : b 16 ≤ 5) (h69 : C 17 ≤ 36) (h70 : 1 ≤ b 17)
    (h71 : b 17 ≤ 4) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 43) (h81 : C 20 ≤ 47) (h85 : C 21 ≤ 52) (h98 : 1 ≤ C 2)
    (h100 : 2 ≤ b 2) (h102 : 4 ≤ C 4) (h106 : 4 ≤ b 4) (h108 : 12 ≤ C 8) (h109 : b 8 ≠ 4) (h110 : b 8 ≠ 5)
    (h111 : b 8 ≠ 6) (h112 : b 8 ≠ 7) (h115 : 2 ≤ C 3) (h121 : 2 ≤ b 8) (h136 : 3 ≤ b 3) (h139 : 3 ≤ b 5)
    (h145 : 7 ≤ C 6) (h147 : 36 ≤ C 17) (h151 : 9 ≤ C 7) (h153 : b 17 ≠ 2) (h154 : b 17 ≠ 3) (branchEq : C 5 = 6) : False := by
  have h395 : 6 ≤ C 5 := branchEq.ge
  have h396 : C 5 ≤ 6 := branchEq.le
  have h401 : b 5 ≠ 3 := R.capNe (x:=5) (v:=3) h9 h33 h395
  have h402 : b 5 ≠ 4 := R.capNe (x:=5) (v:=4) h5 h37 h395
  have h403 : 5 ≤ b 5 := a9 (b 5) h139 h401 h402
  have h404 : b 5 = 5 := le_antisymm h23 h403
  have h405 : 17 ≤ C 10 := R.capLoRight (x:=5) (v:=5) h404 h395 h1
  have h406 : b 10 ≠ 2 := R.capNe (x:=10) (v:=2) h33 h49 h405
  have h407 : b 10 ≠ 3 := R.capNe (x:=10) (v:=3) h29 h53 h405
  have h410 : b 10 ≠ 6 := R.capNe (x:=10) (v:=6) h17 h65 h405
  have h411 : b 10 ≠ 7 := R.capNe (x:=10) (v:=7) h13 h69 h405
  have h412 : b 10 ≠ 8 := R.capNe (x:=10) (v:=8) h9 h73 h405
  have h416 : 14 ≤ C 9 := R.curvLo (x:=9) h108 h405
  have h420 : 4 ≤ b 6 := R.lipLoForward (x:=5) h403
  have h423 : 3 ≤ b 7 := R.lipLoForward (x:=6) h420
  have h426 : b 9 ≠ 3 := R.capNe (x:=9) (v:=3) h25 h49 h416
  have h427 : b 9 ≠ 4 := R.capNe (x:=9) (v:=4) h396 h53 h416
  rcases a10 (C 6) h145 h25 with hcase | hcase
  · exact N5 (R:=R) h1 h4 h5 h6 h7 h9 h11 h13 h15 h17 h19 h23 h29 h31 h33 h35 h37 h41 h42 h45 h46 h47 h49 h53 h57 h58 h61 h66 h67 h69 h70 h71 h73 h77 h81 h85 h98 h100 h102 h106 h108 h109 h110 h111 h112 h115 h121 h136 h147 h151 h153 h154 h395 h396 h403 h406 h407 h410 h411 h412 h423 h426 h427 hcase
  · exact N12 (R:=R) h1 h5 h9 h11 h13 h15 h17 h19 h27 h29 h41 h42 h45 h46 h49 h51 h53 h55 h57 h77 h81 h98 h100 h102 h106 h109 h110 h111 h112 h115 h136 h396 h406 h407 h410 h411 h412 h420 h426 h427 hcase

theorem N3 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3)
    (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h27 : b 6 ≤ 6) (h29 : C 7 ≤ 10) (h33 : C 8 ≤ 13) (h37 : C 9 ≤ 15)
    (h41 : C 10 ≤ 18) (h49 : C 12 ≤ 22) (h51 : b 12 ≤ 9) (h55 : b 13 ≤ 8) (h57 : C 14 ≤ 27) (h65 : C 16 ≤ 34)
    (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 43) (h79 : b 19 ≤ 2) (h81 : C 20 ≤ 47) (h98 : 1 ≤ C 2)
    (h100 : 2 ≤ b 2) (h102 : 4 ≤ C 4) (h106 : 4 ≤ b 4) (h109 : b 8 ≠ 4) (h110 : b 8 ≠ 5) (h111 : b 8 ≠ 6)
    (h112 : b 8 ≠ 7) (h114 : 43 ≤ C 19) (h115 : 2 ≤ C 3) (h132 : 2 ≤ b 19) (h136 : 3 ≤ b 3) (h142 : 2 ≤ b 6)
    (h202 : C 5 ≤ 5) (h207 : b 8 ≠ 3) (branchEq : C 6 = 8) : False := by
  have h292 : 8 ≤ C 6 := branchEq.ge
  have h293 : C 6 ≤ 8 := branchEq.le
  have h298 : b 6 ≠ 2 := R.capNe (x:=6) (v:=2) h17 h33 h292
  have h299 : b 6 ≠ 3 := R.capNe (x:=6) (v:=3) h13 h37 h292
  have h300 : b 6 ≠ 4 := R.capNe (x:=6) (v:=4) h9 h41 h292
  have h301 : 5 ≤ b 6 := a4 (b 6) h142 h298 h299 h300
  have h306 : 4 ≤ b 7 := R.lipLoForward (x:=6) h301
  have h310 : 3 ≤ b 8 := R.lipLoForward (x:=7) h306
  have h312 : 8 ≤ b 8 := a5 (b 8) h310 h207 h109 h110 h111 h112
  have h313 : 7 ≤ b 9 := R.lipLoForward (x:=8) h312
  have h320 : 6 ≤ b 10 := R.lipLoForward (x:=9) h313
  have h326 : 5 ≤ b 11 := R.lipLoForward (x:=10) h320
  have h331 : 4 ≤ b 12 := R.lipLoForward (x:=11) h326
  have h335 : 3 ≤ b 13 := R.lipLoForward (x:=12) h331
  have h350 : 7 ≤ b 7 := R.lipLoBack (x:=7) h312
  have h360 : 6 ≤ b 6 := R.lipLoBack (x:=6) h350
  have h362 : b 6 = 6 := le_antisymm h27 h360
  have h363 : 22 ≤ C 12 := R.capLoRight (x:=6) (v:=6) h362 h292 h1
  have h364 : b 12 ≠ 4 := R.capNe (x:=12) (v:=4) h33 h65 h363
  have h365 : b 12 ≠ 5 := R.capNe (x:=12) (v:=5) h29 h69 h363
  have h366 : b 12 ≠ 6 := R.capNe (x:=12) (v:=6) h293 h73 h363
  have h367 : b 12 ≠ 7 := R.capNe (x:=12) (v:=7) h202 h77 h363
  have h368 : b 12 ≠ 8 := R.capNe (x:=12) (v:=8) h17 h81 h363
  have h369 : 9 ≤ b 12 := a6 (b 12) h331 h364 h365 h366 h367 h368
  have h371 : 25 ≤ C 13 := R.winLoNext (x:=2) (y:=12) h100 h11 h369 h51 h363 h98 h5
  have h372 : b 13 ≠ 8 := R.winNeY (x:=3) (y:=13) (v:=8) h136 h15 h57 h371 h115 h9
  have h373 : b 13 ≤ 7 := a7 (b 13) h55 h372
  have h374 : b 13 ≠ 6 := R.winNeY (x:=4) (y:=13) (v:=6) h106 h19 h57 h371 h102 h13
  have h375 : b 13 ≠ 7 := R.winNeY (x:=4) (y:=13) (v:=7) h106 h19 h57 h371 h102 h13
  have h376 : b 13 ≤ 5 := a8 (b 13) h373 h374 h375
  have h378 : b 13 ≠ 3 := R.winNeY (x:=6) (y:=13) (v:=3) h360 h27 h57 h371 h292 h202
  have h379 : b 13 ≠ 4 := R.winNeY (x:=6) (y:=13) (v:=4) h360 h27 h57 h371 h292 h202
  have h380 : 5 ≤ b 13 := a9 (b 13) h335 h378 h379
  have h394 : False := R.winFalse (x:=13) (y:=19) h380 h376 h132 h79 h81 h114 h371 h49
  exact h394

theorem N2 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h31 : b 7 ≤ 7) (h35 : b 8 ≤ 8) (h41 : C 10 ≤ 18) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30)
    (h66 : 1 ≤ b 16) (h70 : 1 ≤ b 17) (h71 : b 17 ≤ 4) (h73 : C 18 ≤ 39) (h108 : 12 ≤ C 8) (h109 : b 8 ≠ 4)
    (h110 : b 8 ≠ 5) (h111 : b 8 ≠ 6) (h112 : b 8 ≠ 7) (h121 : 2 ≤ b 8) (h147 : 36 ≤ C 17) (h151 : 9 ≤ C 7)
    (h153 : b 17 ≠ 2) (h154 : b 17 ≠ 3) (h207 : b 8 ≠ 3) (branchEq : C 6 = 7) : False := by
  have h211 : C 6 ≤ 7 := branchEq.le
  have h216 : b 8 ≠ 2 := R.capNe (x:=8) (v:=2) h211 h41 h108
  have h217 : 8 ≤ b 8 := a0 (b 8) h121 h216 h207 h109 h110 h111 h112
  have h218 : b 8 = 8 := le_antisymm h35 h217
  have h219 : 32 ≤ C 16 := R.capLoRight (x:=8) (v:=8) h218 h108 h1
  have h229 : 7 ≤ b 7 := R.lipLoBack (x:=7) h217
  have h267 : b 17 ≠ 4 := R.winNeY (x:=7) (y:=17) (v:=4) h229 h31 h73 h147 h151 h211
  have h268 : b 17 ≤ 1 := a1 (b 17) h71 h153 h154 h267
  have h271 : b 16 ≠ 1 := R.winNeX (x:=16) (y:=17) (v:=1) h70 h268 h73 h147 h219 h61
  have h272 : 2 ≤ b 16 := a2 (b 16) h66 h271
  have h273 : 34 ≤ C 16 := R.winLoPrev (x:=17) (y:=17) h70 h268 h70 h268 h73 h147 h147
  have h282 : b 16 ≤ 2 := R.lipHiBack (x:=16) h268
  have h290 : b 16 ≠ 2 := R.capNe (x:=16) (v:=2) h57 h73 h273
  have h291 : False := a3 (b 16) h272 h282 h290
  exact h291

theorem N1 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3)
    (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4) (h25 : C 6 ≤ 8) (h27 : b 6 ≤ 6) (h29 : C 7 ≤ 10) (h31 : b 7 ≤ 7)
    (h33 : C 8 ≤ 13) (h35 : b 8 ≤ 8) (h37 : C 9 ≤ 15) (h41 : C 10 ≤ 18) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22)
    (h51 : b 12 ≤ 9) (h55 : b 13 ≤ 8) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h65 : C 16 ≤ 34) (h66 : 1 ≤ b 16)
    (h69 : C 17 ≤ 36) (h70 : 1 ≤ b 17) (h71 : b 17 ≤ 4) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 43) (h79 : b 19 ≤ 2)
    (h81 : C 20 ≤ 47) (h98 : 1 ≤ C 2) (h100 : 2 ≤ b 2) (h102 : 4 ≤ C 4) (h106 : 4 ≤ b 4) (h108 : 12 ≤ C 8)
    (h109 : b 8 ≠ 4) (h110 : b 8 ≠ 5) (h111 : b 8 ≠ 6) (h112 : b 8 ≠ 7) (h114 : 43 ≤ C 19) (h115 : 2 ≤ C 3)
    (h121 : 2 ≤ b 8) (h132 : 2 ≤ b 19) (h136 : 3 ≤ b 3) (h142 : 2 ≤ b 6) (h145 : 7 ≤ C 6) (h147 : 36 ≤ C 17)
    (h151 : 9 ≤ C 7) (h153 : b 17 ≠ 2) (h154 : b 17 ≠ 3) (branchEq : C 5 = 5) : False := by
  have h202 : C 5 ≤ 5 := branchEq.le
  have h207 : b 8 ≠ 3 := R.capNe (x:=8) (v:=3) h202 h45 h108
  rcases a10 (C 6) h145 h25 with hcase | hcase
  · exact N2 (R:=R) h1 h31 h35 h41 h57 h61 h66 h70 h71 h73 h108 h109 h110 h111 h112 h121 h147 h151 h153 h154 h207 hcase
  · exact N3 (R:=R) h1 h5 h9 h11 h13 h15 h17 h19 h27 h29 h33 h37 h41 h49 h51 h55 h57 h65 h69 h73 h77 h79 h81 h98 h100 h102 h106 h109 h110 h111 h112 h114 h115 h132 h136 h142 h202 h207 hcase

theorem N0 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h10 : 1 ≤ b 2) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h18 : 1 ≤ b 4)
    (h19 : b 4 ≤ 4) (h21 : C 5 ≤ 6) (h23 : b 5 ≤ 5) (h25 : C 6 ≤ 8) (h27 : b 6 ≤ 6) (h29 : C 7 ≤ 10)
    (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 13) (h34 : 1 ≤ b 8) (h35 : b 8 ≤ 8) (h37 : C 9 ≤ 15) (h41 : C 10 ≤ 18)
    (h42 : 1 ≤ b 10) (h45 : C 11 ≤ 21) (h46 : 1 ≤ b 11) (h47 : b 11 ≤ 10) (h49 : C 12 ≤ 22) (h51 : b 12 ≤ 9)
    (h53 : C 13 ≤ 25) (h55 : b 13 ≤ 8) (h57 : C 14 ≤ 27) (h58 : 1 ≤ b 14) (h61 : C 15 ≤ 30) (h65 : C 16 ≤ 34)
    (h66 : 1 ≤ b 16) (h67 : b 16 ≤ 5) (h69 : C 17 ≤ 36) (h70 : 1 ≤ b 17) (h71 : b 17 ≤ 4) (h73 : C 18 ≤ 39)
    (h77 : C 19 ≤ 43) (h78 : 1 ≤ b 19) (h79 : b 19 ≤ 2) (h80 : 47 ≤ C 20) (h81 : C 20 ≤ 47) (h82 : 1 ≤ b 20)
    (h83 : b 20 ≤ 1) (h85 : C 21 ≤ 52) : False := by
  have h97 : b 1 = 1 := le_antisymm h7 h6
  have h98 : 1 ≤ C 2 := R.capLoRight (x:=1) (v:=1) h97 h4 h1
  have h99 : b 2 ≠ 1 := R.capNe (x:=2) (v:=1) h5 h13 h98
  have h100 : 2 ≤ b 2 := a2 (b 2) h10 h99
  have h101 : b 2 = 2 := le_antisymm h11 h100
  have h102 : 4 ≤ C 4 := R.capLoRight (x:=2) (v:=2) h101 h98 h1
  have h103 : b 4 ≠ 1 := R.capNe (x:=4) (v:=1) h13 h21 h102
  have h104 : b 4 ≠ 2 := R.capNe (x:=4) (v:=2) h9 h25 h102
  have h105 : b 4 ≠ 3 := R.capNe (x:=4) (v:=3) h5 h29 h102
  have h106 : 4 ≤ b 4 := a33 (b 4) h18 h103 h104 h105
  have h107 : b 4 = 4 := le_antisymm h19 h106
  have h108 : 12 ≤ C 8 := R.capLoRight (x:=4) (v:=4) h107 h102 h1
  have h109 : b 8 ≠ 4 := R.capNe (x:=8) (v:=4) h17 h49 h108
  have h110 : b 8 ≠ 5 := R.capNe (x:=8) (v:=5) h13 h53 h108
  have h111 : b 8 ≠ 6 := R.capNe (x:=8) (v:=6) h9 h57 h108
  have h112 : b 8 ≠ 7 := R.capNe (x:=8) (v:=7) h5 h61 h108
  have h113 : b 20 = 1 := le_antisymm h83 h82
  have h114 : 43 ≤ C 19 := R.capLoLeft (x:=20) (v:=1) h113 h80 h85
  have h115 : 2 ≤ C 3 := R.winLoNext (x:=1) (y:=2) h6 h7 h100 h11 h98 h4 h1
  have h116 : 5 ≤ C 5 := R.winLoNext (x:=1) (y:=4) h6 h7 h106 h19 h102 h4 h1
  have h120 : b 8 ≠ 1 := R.winNeY (x:=4) (y:=8) (v:=1) h106 h19 h37 h108 h102 h13
  have h121 : 2 ≤ b 8 := a2 (b 8) h34 h120
  have h131 : b 19 ≠ 1 := R.winNeX (x:=19) (y:=20) (v:=1) h82 h83 h85 h80 h114 h73
  have h132 : 2 ≤ b 19 := a2 (b 19) h78 h131
  have h136 : 3 ≤ b 3 := R.lipLoBack (x:=3) h106
  have h139 : 3 ≤ b 5 := R.lipLoForward (x:=4) h106
  have h142 : 2 ≤ b 6 := R.lipLoForward (x:=5) h139
  have h144 : b 3 = 3 := le_antisymm h15 h136
  have h145 : 7 ≤ C 6 := R.capLoRight (x:=3) (v:=3) h144 h115 h1
  have h146 : b 19 = 2 := le_antisymm h79 h132
  have h147 : 36 ≤ C 17 := R.capLoLeft (x:=19) (v:=2) h146 h114 h85
  have h151 : 9 ≤ C 7 := R.curvLo (x:=7) h145 h108
  have h153 : b 17 ≠ 2 := R.capNe (x:=17) (v:=2) h61 h77 h147
  have h154 : b 17 ≠ 3 := R.capNe (x:=17) (v:=3) h57 h81 h147
  rcases a34 (C 5) h116 h21 with hcase | hcase
  · exact N1 (R:=R) h1 h5 h9 h11 h13 h15 h17 h19 h25 h27 h29 h31 h33 h35 h37 h41 h45 h49 h51 h55 h57 h61 h65 h66 h69 h70 h71 h73 h77 h79 h81 h98 h100 h102 h106 h108 h109 h110 h111 h112 h114 h115 h121 h132 h136 h142 h145 h147 h151 h153 h154 hcase
  · exact N4 (R:=R) h1 h4 h5 h6 h7 h9 h11 h13 h15 h17 h19 h23 h25 h27 h29 h31 h33 h35 h37 h41 h42 h45 h46 h47 h49 h51 h53 h55 h57 h58 h61 h65 h66 h67 h69 h70 h71 h73 h77 h81 h85 h98 h100 h102 h106 h108 h109 h110 h111 h112 h115 h121 h136 h139 h145 h147 h151 h153 h154 hcase

end OddIntervalColoring.Replay21H52
