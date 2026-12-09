import Dec2026Bounds.OddIntervalColoring.Replay45H135Bounds
import Dec2026Bounds.OddIntervalColoring.Replay45H135Block05


namespace OddIntervalColoring.Replay45H135

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N89 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h85 : C 21 ≤ 49) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3586 : 32 ≤ C 16) (h8891 : b 16 ≠ 7)
    (h10431 : b 16 ≠ 6) (branchEq : b 11 = 10) : False := by
  have h10770 : 10 ≤ b 11 := branchEq.ge
  have h10771 : b 11 ≤ 10 := branchEq.le
  have h10772 : 9 ≤ b 12 := R.lipLoForward (x:=11) h10770
  have h10774 : b 12 ≤ 11 := R.lipHiForward (x:=11) h10771
  have h10776 : 8 ≤ b 13 := R.lipLoForward (x:=12) h10772
  have h10778 : b 13 ≤ 12 := R.lipHiForward (x:=12) h10774
  have h10780 : 7 ≤ b 14 := R.lipLoForward (x:=13) h10776
  have h10782 : b 14 ≤ 13 := R.lipHiForward (x:=13) h10778
  have h10784 : 6 ≤ b 15 := R.lipLoForward (x:=14) h10780
  have h10786 : b 15 ≤ 14 := R.lipHiForward (x:=14) h10782
  have h10788 : b 16 ≤ 15 := R.lipHiForward (x:=15) h10786
  have h10790 : 5 ≤ b 16 := R.lipLoForward (x:=15) h10784
  have h10792 : b 16 ≤ 5 := a37 (b 16) h10788 h10431 h8891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h10899 : b 11 = 10 := le_antisymm h10771 h10770
  have h10900 : C 11 ≤ 19 := R.capHi (x:=11) (v:=10) h10899 h5 h85
  have h10902 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h10900 h85 h3586
  have h10903 : False := a38 (b 16) h10790 h10792 h10902
  exact h10903

theorem N88 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h35 : b 8 ≤ 8) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39)
    (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h123 : b 30 ≤ 15)
    (h125 : C 31 ≤ 78) (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119)
    (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129) (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15)
    (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3608 : 7 ≤ b 38) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102)
    (h3920 : C 39 ≤ 106) (h3947 : b 30 ≠ 10) (h8891 : b 16 ≠ 7) (h8942 : b 18 ≠ 14) (h8943 : b 18 ≠ 15) (h10431 : b 16 ≠ 6)
    (h10483 : b 20 ≠ 14) (h10484 : b 20 ≠ 15) (branchEq : b 11 = 11) : False := by
  have h10555 : 11 ≤ b 11 := branchEq.ge
  have h10557 : 10 ≤ b 12 := R.lipLoForward (x:=11) h10555
  have h10560 : 9 ≤ b 13 := R.lipLoForward (x:=12) h10557
  have h10563 : 8 ≤ b 14 := R.lipLoForward (x:=13) h10560
  have h10566 : 7 ≤ b 15 := R.lipLoForward (x:=14) h10563
  have h10569 : 6 ≤ b 16 := R.lipLoForward (x:=15) h10566
  have h10572 : 16 ≤ b 16 := a34 (b 16) h10569 h10431 h8891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h10573 : 15 ≤ b 17 := R.lipLoForward (x:=16) h10572
  have h10578 : 14 ≤ b 18 := R.lipLoForward (x:=17) h10573
  have h10584 : 16 ≤ b 18 := a53 (b 18) h10578 h8942 h8943
  have h10585 : 15 ≤ b 19 := R.lipLoForward (x:=18) h10584
  have h10594 : 14 ≤ b 20 := R.lipLoForward (x:=19) h10585
  have h10603 : 16 ≤ b 20 := a53 (b 20) h10594 h10483 h10484
  have h10604 : 15 ≤ b 21 := R.lipLoForward (x:=20) h10603
  have h10619 : 14 ≤ b 22 := R.lipLoForward (x:=21) h10604
  have h10633 : 13 ≤ b 23 := R.lipLoForward (x:=22) h10619
  have h10646 : 12 ≤ b 24 := R.lipLoForward (x:=23) h10633
  have h10658 : 11 ≤ b 25 := R.lipLoForward (x:=24) h10646
  have h10669 : 10 ≤ b 26 := R.lipLoForward (x:=25) h10658
  have h10679 : 9 ≤ b 27 := R.lipLoForward (x:=26) h10669
  have h10688 : 8 ≤ b 28 := R.lipLoForward (x:=27) h10679
  have h10696 : 7 ≤ b 29 := R.lipLoForward (x:=28) h10688
  have h10702 : 6 ≤ b 30 := R.lipLoForward (x:=29) h10696
  have h10741 : 30 ≤ C 15 := R.winLoPrev (x:=16) (y:=38) h10572 h67 h3608 h155 h3920 h3899 h3586
  have h10749 : 15 ≤ b 15 := R.lipLoBack (x:=15) h10572
  have h10757 : b 15 = 15 := le_antisymm h63 h10749
  have h10758 : 75 ≤ C 30 := R.capLoRight (x:=15) (v:=15) h10757 h10741 h1
  have h10759 : b 30 ≠ 6 := R.capNe (x:=30) (v:=6) h97 h145 h10758
  have h10760 : b 30 ≠ 7 := R.capNe (x:=30) (v:=7) h93 h149 h10758
  have h10761 : b 30 ≠ 8 := R.capNe (x:=30) (v:=8) h89 h3900 h10758
  have h10762 : b 30 ≠ 9 := R.capNe (x:=30) (v:=9) h85 h3920 h10758
  have h10763 : b 30 ≠ 11 := R.capNe (x:=30) (v:=11) h77 h165 h10758
  have h10764 : b 30 ≠ 12 := R.capNe (x:=30) (v:=12) h73 h169 h10758
  have h10765 : b 30 ≠ 13 := R.capNe (x:=30) (v:=13) h69 h173 h10758
  have h10766 : b 30 ≠ 14 := R.capNe (x:=30) (v:=14) h3587 h177 h10758
  have h10767 : 15 ≤ b 30 := a36 (b 30) h10702 h10759 h10760 h10761 h10762 h3947 h10763 h10764 h10765 h10766
  have h10769 : False := R.winFalse (x:=8) (y:=30) h3010 h35 h10767 h123 h125 h10758 h206 h3560
  exact h10769

theorem N87 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h35 : b 8 ≤ 8) (h47 : b 11 ≤ 11) (h63 : b 15 ≤ 15)
    (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h137 : C 34 ≤ 90)
    (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119)
    (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129) (h206 : 12 ≤ C 8) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8)
    (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14)
    (h3020 : b 16 ≠ 15) (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3608 : 7 ≤ b 38)
    (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h3947 : b 30 ≠ 10) (h8891 : b 16 ≠ 7) (h8942 : b 18 ≠ 14)
    (h8943 : b 18 ≠ 15) (h10419 : 16 ≤ C 10) (h10431 : b 16 ≠ 6) (branchEq : b 10 = 10) : False := by
  have h10442 : 10 ≤ b 10 := branchEq.ge
  have h10443 : b 10 ≤ 10 := branchEq.le
  have h10444 : 9 ≤ b 11 := R.lipLoForward (x:=10) h10442
  have h10447 : 8 ≤ b 12 := R.lipLoForward (x:=11) h10444
  have h10450 : 7 ≤ b 13 := R.lipLoForward (x:=12) h10447
  have h10453 : 6 ≤ b 14 := R.lipLoForward (x:=13) h10450
  have h10456 : 5 ≤ b 15 := R.lipLoForward (x:=14) h10453
  have h10459 : 4 ≤ b 16 := R.lipLoForward (x:=15) h10456
  have h10476 : b 10 = 10 := le_antisymm h10443 h10442
  have h10477 : 42 ≤ C 20 := R.capLoRight (x:=10) (v:=10) h10476 h10419 h1
  have h10483 : b 20 ≠ 14 := R.capNe (x:=20) (v:=14) h3546 h137 h10477
  have h10484 : b 20 ≠ 15 := R.capNe (x:=20) (v:=15) h3004 h141 h10477
  rcases a40 (b 11) h10444 h47 with hcase | hcase | hcase
  · exact N88 (R:=R) h1 h35 h63 h67 h69 h73 h77 h85 h89 h93 h97 h123 h125 h145 h149 h155 h165 h169 h173 h177 h206 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3560 h3586 h3587 h3608 h3899 h3900 h3920 h3947 h8891 h8942 h8943 h10431 h10483 h10484 hcase
  · exact N89 (R:=R) h5 h85 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3586 h8891 h10431 hcase
  · exact N90 (R:=R) h9 h81 h85 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3586 h8891 h10419 h10431 h10459 hcase

theorem N86 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h13 : C 3 ≤ 2) (h35 : b 8 ≤ 8) (h43 : b 10 ≤ 10) (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25)
    (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63)
    (h109 : C 27 ≤ 66) (h113 : C 28 ≤ 69) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92)
    (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124)
    (h177 : C 44 ≤ 129) (h206 : 12 ≤ C 8) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15)
    (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3608 : 7 ≤ b 38) (h3899 : 102 ≤ C 38)
    (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h3947 : b 30 ≠ 10) (h8879 : 14 ≤ C 9) (h8891 : b 16 ≠ 7) (h8914 : 8 ≤ b 10)
    (h8935 : 37 ≤ C 18) (h8942 : b 18 ≠ 14) (h8943 : b 18 ≠ 15) (branchEq : C 10 = 16) : False := by
  have h10419 : 16 ≤ C 10 := branchEq.ge
  have h10420 : C 10 ≤ 16 := branchEq.le
  have h10421 : C 11 ≤ 20 := R.curvHiRight (x:=10) h10420 h8879
  have h10431 : b 16 ≠ 6 := R.capNe (x:=16) (v:=6) h10420 h89 h3586
  have h10433 : b 18 ≠ 7 := R.capNe (x:=18) (v:=7) h10421 h101 h8935
  rcases a18 (b 10) h8914 h43 with hcase | hcase | hcase
  · exact N87 (R:=R) h1 h5 h9 h35 h47 h63 h67 h69 h73 h77 h81 h85 h89 h93 h97 h123 h125 h137 h141 h145 h149 h155 h165 h169 h173 h177 h206 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3546 h3560 h3586 h3587 h3608 h3899 h3900 h3920 h3947 h8891 h8942 h8943 h10419 h10431 hcase
  · exact N91 (R:=R) h1 h4 h5 h6 h7 h9 h13 h35 h49 h53 h57 h69 h73 h77 h78 h81 h82 h85 h89 h90 h93 h97 h101 h105 h109 h113 h206 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3560 h3586 h3587 h8891 h10419 h10431 h10433 hcase
  · exact N96 (R:=R) h9 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3587 h8891 h10419 h10431 h10433 hcase

theorem N85 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3587 : C 16 ≤ 32) (h9737 : 18 ≤ C 11) (h10182 : b 18 ≤ 6) (branchEq : b 11 = 7) : False := by
  have h10398 : 7 ≤ b 11 := branchEq.ge
  have h10399 : b 11 ≤ 7 := branchEq.le
  have h10410 : b 11 = 7 := le_antisymm h10399 h10398
  have h10411 : 39 ≤ C 18 := R.capLoRight (x:=11) (v:=7) h10410 h9737 h17
  have h10412 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h10411
  have h10413 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h10411
  have h10414 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h10411
  have h10415 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h10411
  have h10416 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h10411
  have h10417 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h10411
  have h10418 : False := a14 (b 18) h74 h10182 h10412 h10413 h10414 h10415 h10416 h10417
  exact h10418

theorem N84 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h10176 : b 16 ≤ 4)
    (h10339 : b 13 ≤ 6) (h10350 : b 12 ≤ 7) (branchEq : b 11 = 8) : False := by
  have h10361 : 8 ≤ b 11 := branchEq.ge
  have h10363 : 7 ≤ b 12 := R.lipLoForward (x:=11) h10361
  have h10365 : 6 ≤ b 13 := R.lipLoForward (x:=12) h10363
  have h10367 : 5 ≤ b 14 := R.lipLoForward (x:=13) h10365
  have h10369 : 4 ≤ b 15 := R.lipLoForward (x:=14) h10367
  have h10371 : 3 ≤ b 16 := R.lipLoForward (x:=15) h10369
  have h10387 : b 12 = 7 := le_antisymm h10350 h10363
  have h10388 : C 12 ≤ 20 := R.capHi (x:=12) (v:=7) h10387 h3004 h77
  have h10389 : b 13 = 6 := le_antisymm h10339 h10365
  have h10390 : C 13 ≤ 22 := R.capHi (x:=13) (v:=6) h10389 h3560 h77
  have h10395 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h10390 h77 h3586
  have h10396 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h10388 h81 h3586
  have h10397 : False := a9 (b 16) h10371 h10176 h10395 h10396
  exact h10397

theorem N83 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3004 : C 5 ≤ 5) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32)
    (h8891 : b 16 ≠ 7) (h8916 : 7 ≤ b 11) (h9053 : b 15 ≠ 5) (h9054 : b 16 ≠ 5) (h9055 : b 16 ≠ 6) (h9737 : 18 ≤ C 11)
    (branchEq : b 10 = 8) : False := by
  have h10158 : b 10 ≤ 8 := branchEq.le
  have h10159 : b 11 ≤ 9 := R.lipHiForward (x:=10) h10158
  have h10162 : b 12 ≤ 10 := R.lipHiForward (x:=11) h10159
  have h10165 : b 13 ≤ 11 := R.lipHiForward (x:=12) h10162
  have h10168 : b 14 ≤ 12 := R.lipHiForward (x:=13) h10165
  have h10171 : b 15 ≤ 13 := R.lipHiForward (x:=14) h10168
  have h10174 : b 16 ≤ 14 := R.lipHiForward (x:=15) h10171
  have h10176 : b 16 ≤ 4 := a16 (b 16) h10174 h9054 h9055 h8891 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h10177 : b 17 ≤ 5 := R.lipHiForward (x:=16) h10176
  have h10182 : b 18 ≤ 6 := R.lipHiForward (x:=17) h10177
  have h10309 : b 15 ≤ 5 := R.lipHiBack (x:=15) h10176
  have h10317 : b 15 ≤ 4 := a5 (b 15) h10309 h9053
  have h10326 : b 14 ≤ 5 := R.lipHiBack (x:=14) h10317
  have h10339 : b 13 ≤ 6 := R.lipHiBack (x:=13) h10326
  have h10350 : b 12 ≤ 7 := R.lipHiBack (x:=12) h10339
  have h10359 : b 11 ≤ 8 := R.lipHiBack (x:=11) h10350
  rcases a17 (b 11) h8916 h10359 with hcase | hcase
  · exact N84 (R:=R) h77 h81 h3004 h3560 h3586 h10176 h10339 h10350 hcase
  · exact N85 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3587 h9737 h10182 hcase

theorem N82 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42)
    (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3091 : 28 ≤ C 15) (h3587 : C 16 ≤ 32)
    (h8891 : b 16 ≠ 7) (h9053 : b 15 ≠ 5) (h9054 : b 16 ≠ 5) (h9055 : b 16 ≠ 6) (h9738 : C 11 ≤ 18) (branchEq : b 10 = 9) : False := by
  have h9969 : 9 ≤ b 10 := branchEq.ge
  have h9970 : b 10 ≤ 9 := branchEq.le
  have h9971 : 8 ≤ b 11 := R.lipLoForward (x:=10) h9969
  have h9973 : b 11 ≤ 10 := R.lipHiForward (x:=10) h9970
  have h9975 : 7 ≤ b 12 := R.lipLoForward (x:=11) h9971
  have h9977 : b 12 ≤ 11 := R.lipHiForward (x:=11) h9973
  have h9979 : 6 ≤ b 13 := R.lipLoForward (x:=12) h9975
  have h9981 : b 13 ≤ 12 := R.lipHiForward (x:=12) h9977
  have h9983 : 5 ≤ b 14 := R.lipLoForward (x:=13) h9979
  have h9985 : b 14 ≤ 13 := R.lipHiForward (x:=13) h9981
  have h9987 : 4 ≤ b 15 := R.lipLoForward (x:=14) h9983
  have h9989 : b 15 ≤ 14 := R.lipHiForward (x:=14) h9985
  have h9991 : b 16 ≤ 15 := R.lipHiForward (x:=15) h9989
  have h9995 : b 16 ≤ 4 := a3 (b 16) h9991 h9054 h9055 h8891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h9998 : b 17 ≤ 5 := R.lipHiForward (x:=16) h9995
  have h10003 : b 18 ≤ 6 := R.lipHiForward (x:=17) h9998
  have h10007 : b 19 ≤ 7 := R.lipHiForward (x:=18) h10003
  have h10132 : b 15 ≤ 5 := R.lipHiBack (x:=15) h9995
  have h10141 : b 15 ≤ 4 := a5 (b 15) h10132 h9053
  have h10144 : b 15 = 4 := le_antisymm h10141 h9987
  have h10145 : C 15 ≤ 28 := R.capHi (x:=15) (v:=4) h10144 h9738 h77
  have h10146 : 42 ≤ C 19 := R.capLoRight (x:=15) (v:=4) h10144 h3091 h9738
  have h10149 : b 19 ≠ 1 := R.capNe (x:=19) (v:=1) h73 h81 h10146
  have h10150 : b 19 ≠ 2 := R.capNe (x:=19) (v:=2) h69 h85 h10146
  have h10151 : b 19 ≠ 3 := R.capNe (x:=19) (v:=3) h3587 h89 h10146
  have h10152 : b 19 ≠ 4 := R.capNe (x:=19) (v:=4) h10145 h93 h10146
  have h10153 : b 19 ≠ 5 := R.capNe (x:=19) (v:=5) h57 h97 h10146
  have h10154 : b 19 ≠ 6 := R.capNe (x:=19) (v:=6) h53 h101 h10146
  have h10155 : b 19 ≠ 7 := R.capNe (x:=19) (v:=7) h49 h105 h10146
  have h10156 : False := a49 (b 19) h78 h10007 h10149 h10150 h10151 h10152 h10153 h10154 h10155
  exact h10156

theorem N81 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h35 : b 8 ≤ 8) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39)
    (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60)
    (h105 : C 26 ≤ 63) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96)
    (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129)
    (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16)
    (h3587 : C 16 ≤ 32) (h3608 : 7 ≤ b 38) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h3947 : b 30 ≠ 10)
    (h8891 : b 16 ≠ 7) (h8942 : b 18 ≠ 14) (h8943 : b 18 ≠ 15) (h9053 : b 15 ≠ 5) (h9054 : b 16 ≠ 5) (h9055 : b 16 ≠ 6)
    (branchEq : b 10 = 10) : False := by
  have h9756 : 10 ≤ b 10 := branchEq.ge
  have h9758 : 9 ≤ b 11 := R.lipLoForward (x:=10) h9756
  have h9761 : 8 ≤ b 12 := R.lipLoForward (x:=11) h9758
  have h9764 : 7 ≤ b 13 := R.lipLoForward (x:=12) h9761
  have h9767 : 6 ≤ b 14 := R.lipLoForward (x:=13) h9764
  have h9770 : 5 ≤ b 15 := R.lipLoForward (x:=14) h9767
  have h9773 : 6 ≤ b 15 := a0 (b 15) h9770 h9053
  have h9774 : 5 ≤ b 16 := R.lipLoForward (x:=15) h9773
  have h9778 : 16 ≤ b 16 := a1 (b 16) h9774 h9054 h9055 h8891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h9779 : 15 ≤ b 17 := R.lipLoForward (x:=16) h9778
  have h9786 : 14 ≤ b 18 := R.lipLoForward (x:=17) h9779
  have h9793 : 16 ≤ b 18 := a53 (b 18) h9786 h8942 h8943
  have h9794 : 15 ≤ b 19 := R.lipLoForward (x:=18) h9793
  have h9809 : 14 ≤ b 20 := R.lipLoForward (x:=19) h9794
  have h9823 : 13 ≤ b 21 := R.lipLoForward (x:=20) h9809
  have h9836 : 12 ≤ b 22 := R.lipLoForward (x:=21) h9823
  have h9848 : 11 ≤ b 23 := R.lipLoForward (x:=22) h9836
  have h9859 : 10 ≤ b 24 := R.lipLoForward (x:=23) h9848
  have h9869 : 9 ≤ b 25 := R.lipLoForward (x:=24) h9859
  have h9878 : 8 ≤ b 26 := R.lipLoForward (x:=25) h9869
  have h9886 : 7 ≤ b 27 := R.lipLoForward (x:=26) h9878
  have h9893 : 6 ≤ b 28 := R.lipLoForward (x:=27) h9886
  have h9899 : 5 ≤ b 29 := R.lipLoForward (x:=28) h9893
  have h9903 : 4 ≤ b 30 := R.lipLoForward (x:=29) h9899
  have h9937 : 30 ≤ C 15 := R.winLoPrev (x:=16) (y:=38) h9778 h67 h3608 h155 h3920 h3899 h3586
  have h9945 : 15 ≤ b 15 := R.lipLoBack (x:=15) h9778
  have h9954 : b 15 = 15 := le_antisymm h63 h9945
  have h9955 : 75 ≤ C 30 := R.capLoRight (x:=15) (v:=15) h9954 h9937 h1
  have h9956 : b 30 ≠ 4 := R.capNe (x:=30) (v:=4) h105 h137 h9955
  have h9957 : b 30 ≠ 5 := R.capNe (x:=30) (v:=5) h101 h141 h9955
  have h9958 : b 30 ≠ 6 := R.capNe (x:=30) (v:=6) h97 h145 h9955
  have h9959 : b 30 ≠ 7 := R.capNe (x:=30) (v:=7) h93 h149 h9955
  have h9960 : b 30 ≠ 8 := R.capNe (x:=30) (v:=8) h89 h3900 h9955
  have h9961 : b 30 ≠ 9 := R.capNe (x:=30) (v:=9) h85 h3920 h9955
  have h9962 : b 30 ≠ 11 := R.capNe (x:=30) (v:=11) h77 h165 h9955
  have h9963 : b 30 ≠ 12 := R.capNe (x:=30) (v:=12) h73 h169 h9955
  have h9964 : b 30 ≠ 13 := R.capNe (x:=30) (v:=13) h69 h173 h9955
  have h9965 : b 30 ≠ 14 := R.capNe (x:=30) (v:=14) h3587 h177 h9955
  have h9966 : 15 ≤ b 30 := a54 (b 30) h9903 h9956 h9957 h9958 h9959 h9960 h9961 h3947 h9962 h9963 h9964 h9965
  have h9968 : False := R.winFalse (x:=8) (y:=30) h3010 h35 h9966 h123 h125 h9955 h206 h3560
  exact h9968

theorem N80 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h17 : C 4 ≤ 4) (h35 : b 8 ≤ 8) (h43 : b 10 ≤ 10) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25)
    (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78)
    (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h165 : C 41 ≤ 115)
    (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129) (h206 : 12 ≤ C 8) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8)
    (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13)
    (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3091 : 28 ≤ C 15) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32)
    (h3608 : 7 ≤ b 38) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h3947 : b 30 ≠ 10) (h8891 : b 16 ≠ 7)
    (h8914 : 8 ≤ b 10) (h8916 : 7 ≤ b 11) (h8942 : b 18 ≠ 14) (h8943 : b 18 ≠ 15) (h9053 : b 15 ≠ 5) (h9054 : b 16 ≠ 5)
    (h9055 : b 16 ≠ 6) (branchEq : C 11 = 18) : False := by
  have h9737 : 18 ≤ C 11 := branchEq.ge
  have h9738 : C 11 ≤ 18 := branchEq.le
  rcases a18 (b 10) h8914 h43 with hcase | hcase | hcase
  · exact N81 (R:=R) h1 h35 h63 h67 h69 h73 h77 h85 h89 h93 h97 h101 h105 h123 h125 h137 h141 h145 h149 h155 h165 h169 h173 h177 h206 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3560 h3586 h3587 h3608 h3899 h3900 h3920 h3947 h8891 h8942 h8943 h9053 h9054 h9055 hcase
  · exact N82 (R:=R) h49 h53 h57 h69 h73 h77 h78 h81 h85 h89 h93 h97 h101 h105 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3091 h3587 h8891 h9053 h9054 h9055 h9738 hcase
  · exact N83 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3004 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3560 h3586 h3587 h8891 h8916 h9053 h9054 h9055 h9737 hcase

theorem N79 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h17 : C 4 ≤ 4) (h35 : b 8 ≤ 8) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h137 : C 34 ≤ 90)
    (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119)
    (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129) (h206 : 12 ≤ C 8) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8)
    (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14)
    (h3020 : b 16 ≠ 15) (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3608 : 7 ≤ b 38)
    (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h3947 : b 30 ≠ 10) (h8891 : b 16 ≠ 7) (h8918 : 6 ≤ b 12)
    (h8942 : b 18 ≠ 14) (h8943 : b 18 ≠ 15) (h9054 : b 16 ≠ 5) (h9055 : b 16 ≠ 6) (branchEq : C 12 = 21) : False := by
  have h9529 : 21 ≤ C 12 := branchEq.ge
  have h9540 : b 12 ≠ 6 := R.capNe (x:=12) (v:=6) h3546 h73 h9529
  have h9541 : b 12 ≠ 7 := R.capNe (x:=12) (v:=7) h3004 h77 h9529
  have h9542 : b 12 ≠ 8 := R.capNe (x:=12) (v:=8) h17 h81 h9529
  have h9543 : 9 ≤ b 12 := a58 (b 12) h8918 h9540 h9541 h9542
  have h9554 : 8 ≤ b 13 := R.lipLoForward (x:=12) h9543
  have h9558 : 7 ≤ b 14 := R.lipLoForward (x:=13) h9554
  have h9562 : 6 ≤ b 15 := R.lipLoForward (x:=14) h9558
  have h9564 : 5 ≤ b 16 := R.lipLoForward (x:=15) h9562
  have h9567 : 16 ≤ b 16 := a1 (b 16) h9564 h9054 h9055 h8891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h9568 : 15 ≤ b 17 := R.lipLoForward (x:=16) h9567
  have h9574 : 14 ≤ b 18 := R.lipLoForward (x:=17) h9568
  have h9580 : 16 ≤ b 18 := a53 (b 18) h9574 h8942 h8943
  have h9581 : 15 ≤ b 19 := R.lipLoForward (x:=18) h9580
  have h9596 : 14 ≤ b 20 := R.lipLoForward (x:=19) h9581
  have h9610 : 13 ≤ b 21 := R.lipLoForward (x:=20) h9596
  have h9623 : 12 ≤ b 22 := R.lipLoForward (x:=21) h9610
  have h9635 : 11 ≤ b 23 := R.lipLoForward (x:=22) h9623
  have h9646 : 10 ≤ b 24 := R.lipLoForward (x:=23) h9635
  have h9656 : 9 ≤ b 25 := R.lipLoForward (x:=24) h9646
  have h9665 : 8 ≤ b 26 := R.lipLoForward (x:=25) h9656
  have h9673 : 7 ≤ b 27 := R.lipLoForward (x:=26) h9665
  have h9680 : 6 ≤ b 28 := R.lipLoForward (x:=27) h9673
  have h9686 : 5 ≤ b 29 := R.lipLoForward (x:=28) h9680
  have h9690 : 4 ≤ b 30 := R.lipLoForward (x:=29) h9686
  have h9705 : 30 ≤ C 15 := R.winLoPrev (x:=16) (y:=38) h9567 h67 h3608 h155 h3920 h3899 h3586
  have h9713 : 15 ≤ b 15 := R.lipLoBack (x:=15) h9567
  have h9722 : b 15 = 15 := le_antisymm h63 h9713
  have h9723 : 75 ≤ C 30 := R.capLoRight (x:=15) (v:=15) h9722 h9705 h1
  have h9724 : b 30 ≠ 4 := R.capNe (x:=30) (v:=4) h105 h137 h9723
  have h9725 : b 30 ≠ 5 := R.capNe (x:=30) (v:=5) h101 h141 h9723
  have h9726 : b 30 ≠ 6 := R.capNe (x:=30) (v:=6) h97 h145 h9723
  have h9727 : b 30 ≠ 7 := R.capNe (x:=30) (v:=7) h93 h149 h9723
  have h9728 : b 30 ≠ 8 := R.capNe (x:=30) (v:=8) h89 h3900 h9723
  have h9729 : b 30 ≠ 9 := R.capNe (x:=30) (v:=9) h85 h3920 h9723
  have h9730 : b 30 ≠ 11 := R.capNe (x:=30) (v:=11) h77 h165 h9723
  have h9731 : b 30 ≠ 12 := R.capNe (x:=30) (v:=12) h73 h169 h9723
  have h9732 : b 30 ≠ 13 := R.capNe (x:=30) (v:=13) h69 h173 h9723
  have h9733 : b 30 ≠ 14 := R.capNe (x:=30) (v:=14) h3587 h177 h9723
  have h9734 : 15 ≤ b 30 := a54 (b 30) h9690 h9724 h9725 h9726 h9727 h9728 h9729 h3947 h9730 h9731 h9732 h9733
  have h9736 : False := R.winFalse (x:=8) (y:=30) h3010 h35 h9734 h123 h125 h9723 h206 h3560
  exact h9736

theorem N78 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3091 : 28 ≤ C 15)
    (h3587 : C 16 ≤ 32) (h8891 : b 16 ≠ 7) (h8924 : 3 ≤ b 15) (h9054 : b 16 ≠ 5) (h9055 : b 16 ≠ 6) (h9078 : b 15 ≠ 4)
    (h9079 : b 16 ≠ 4) (h9091 : C 12 ≤ 20) (branchEq : b 10 = 8) : False := by
  have h9348 : b 10 ≤ 8 := branchEq.le
  have h9349 : b 11 ≤ 9 := R.lipHiForward (x:=10) h9348
  have h9352 : b 12 ≤ 10 := R.lipHiForward (x:=11) h9349
  have h9355 : b 13 ≤ 11 := R.lipHiForward (x:=12) h9352
  have h9358 : b 14 ≤ 12 := R.lipHiForward (x:=13) h9355
  have h9361 : b 15 ≤ 13 := R.lipHiForward (x:=14) h9358
  have h9364 : b 16 ≤ 14 := R.lipHiForward (x:=15) h9361
  have h9366 : b 16 ≤ 3 := a57 (b 16) h9364 h9079 h9054 h9055 h8891 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h9367 : b 17 ≤ 4 := R.lipHiForward (x:=16) h9366
  have h9372 : b 18 ≤ 5 := R.lipHiForward (x:=17) h9367
  have h9510 : b 15 ≤ 4 := R.lipHiBack (x:=15) h9366
  have h9518 : b 15 ≤ 3 := a10 (b 15) h9510 h9078
  have h9519 : b 15 = 3 := le_antisymm h9518 h8924
  have h9520 : C 15 ≤ 28 := R.capHi (x:=15) (v:=3) h9519 h9091 h73
  have h9521 : 39 ≤ C 18 := R.capLoRight (x:=15) (v:=3) h9519 h3091 h9091
  have h9523 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h9521
  have h9524 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h9521
  have h9525 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h9520 h85 h9521
  have h9526 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h9521
  have h9527 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h9521
  have h9528 : False := a43 (b 18) h74 h9372 h9523 h9524 h9525 h9526 h9527
  exact h9528

theorem N77 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13)
    (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h8891 : b 16 ≠ 7) (h9053 : b 15 ≠ 5) (h9054 : b 16 ≠ 5) (h9055 : b 16 ≠ 6)
    (h9078 : b 15 ≠ 4) (branchEq : b 10 = 9) : False := by
  have h9318 : 9 ≤ b 10 := branchEq.ge
  have h9319 : b 10 ≤ 9 := branchEq.le
  have h9320 : 8 ≤ b 11 := R.lipLoForward (x:=10) h9318
  have h9322 : b 11 ≤ 10 := R.lipHiForward (x:=10) h9319
  have h9324 : 7 ≤ b 12 := R.lipLoForward (x:=11) h9320
  have h9326 : b 12 ≤ 11 := R.lipHiForward (x:=11) h9322
  have h9328 : 6 ≤ b 13 := R.lipLoForward (x:=12) h9324
  have h9330 : b 13 ≤ 12 := R.lipHiForward (x:=12) h9326
  have h9332 : 5 ≤ b 14 := R.lipLoForward (x:=13) h9328
  have h9334 : b 14 ≤ 13 := R.lipHiForward (x:=13) h9330
  have h9336 : 4 ≤ b 15 := R.lipLoForward (x:=14) h9332
  have h9338 : b 15 ≤ 14 := R.lipHiForward (x:=14) h9334
  have h9340 : 6 ≤ b 15 := a55 (b 15) h9336 h9078 h9053
  have h9341 : b 16 ≤ 15 := R.lipHiForward (x:=15) h9338
  have h9343 : 5 ≤ b 16 := R.lipLoForward (x:=15) h9340
  have h9346 : False := a56 (b 16) h9343 h9341 h9054 h9055 h8891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  exact h9346

theorem N76 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h35 : b 8 ≤ 8) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39)
    (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60)
    (h105 : C 26 ≤ 63) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96)
    (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129)
    (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16)
    (h3587 : C 16 ≤ 32) (h3608 : 7 ≤ b 38) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h3947 : b 30 ≠ 10)
    (h8891 : b 16 ≠ 7) (h8942 : b 18 ≠ 14) (h8943 : b 18 ≠ 15) (h9053 : b 15 ≠ 5) (h9054 : b 16 ≠ 5) (h9055 : b 16 ≠ 6)
    (branchEq : b 10 = 10) : False := by
  have h9109 : 10 ≤ b 10 := branchEq.ge
  have h9111 : 9 ≤ b 11 := R.lipLoForward (x:=10) h9109
  have h9114 : 8 ≤ b 12 := R.lipLoForward (x:=11) h9111
  have h9117 : 7 ≤ b 13 := R.lipLoForward (x:=12) h9114
  have h9120 : 6 ≤ b 14 := R.lipLoForward (x:=13) h9117
  have h9123 : 5 ≤ b 15 := R.lipLoForward (x:=14) h9120
  have h9125 : 6 ≤ b 15 := a0 (b 15) h9123 h9053
  have h9126 : 5 ≤ b 16 := R.lipLoForward (x:=15) h9125
  have h9129 : 16 ≤ b 16 := a1 (b 16) h9126 h9054 h9055 h8891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h9130 : 15 ≤ b 17 := R.lipLoForward (x:=16) h9129
  have h9136 : 14 ≤ b 18 := R.lipLoForward (x:=17) h9130
  have h9142 : 16 ≤ b 18 := a53 (b 18) h9136 h8942 h8943
  have h9143 : 15 ≤ b 19 := R.lipLoForward (x:=18) h9142
  have h9158 : 14 ≤ b 20 := R.lipLoForward (x:=19) h9143
  have h9172 : 13 ≤ b 21 := R.lipLoForward (x:=20) h9158
  have h9185 : 12 ≤ b 22 := R.lipLoForward (x:=21) h9172
  have h9197 : 11 ≤ b 23 := R.lipLoForward (x:=22) h9185
  have h9208 : 10 ≤ b 24 := R.lipLoForward (x:=23) h9197
  have h9218 : 9 ≤ b 25 := R.lipLoForward (x:=24) h9208
  have h9227 : 8 ≤ b 26 := R.lipLoForward (x:=25) h9218
  have h9235 : 7 ≤ b 27 := R.lipLoForward (x:=26) h9227
  have h9242 : 6 ≤ b 28 := R.lipLoForward (x:=27) h9235
  have h9248 : 5 ≤ b 29 := R.lipLoForward (x:=28) h9242
  have h9252 : 4 ≤ b 30 := R.lipLoForward (x:=29) h9248
  have h9286 : 30 ≤ C 15 := R.winLoPrev (x:=16) (y:=38) h9129 h67 h3608 h155 h3920 h3899 h3586
  have h9294 : 15 ≤ b 15 := R.lipLoBack (x:=15) h9129
  have h9303 : b 15 = 15 := le_antisymm h63 h9294
  have h9304 : 75 ≤ C 30 := R.capLoRight (x:=15) (v:=15) h9303 h9286 h1
  have h9305 : b 30 ≠ 4 := R.capNe (x:=30) (v:=4) h105 h137 h9304
  have h9306 : b 30 ≠ 5 := R.capNe (x:=30) (v:=5) h101 h141 h9304
  have h9307 : b 30 ≠ 6 := R.capNe (x:=30) (v:=6) h97 h145 h9304
  have h9308 : b 30 ≠ 7 := R.capNe (x:=30) (v:=7) h93 h149 h9304
  have h9309 : b 30 ≠ 8 := R.capNe (x:=30) (v:=8) h89 h3900 h9304
  have h9310 : b 30 ≠ 9 := R.capNe (x:=30) (v:=9) h85 h3920 h9304
  have h9311 : b 30 ≠ 11 := R.capNe (x:=30) (v:=11) h77 h165 h9304
  have h9312 : b 30 ≠ 12 := R.capNe (x:=30) (v:=12) h73 h169 h9304
  have h9313 : b 30 ≠ 13 := R.capNe (x:=30) (v:=13) h69 h173 h9304
  have h9314 : b 30 ≠ 14 := R.capNe (x:=30) (v:=14) h3587 h177 h9304
  have h9315 : 15 ≤ b 30 := a54 (b 30) h9252 h9305 h9306 h9307 h9308 h9309 h9310 h3947 h9311 h9312 h9313 h9314
  have h9317 : False := R.winFalse (x:=8) (y:=30) h3010 h35 h9315 h123 h125 h9304 h206 h3560
  exact h9317

theorem N75 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h35 : b 8 ≤ 8) (h43 : b 10 ≤ 10) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h63 : b 15 ≤ 15)
    (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45)
    (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63)
    (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99)
    (h155 : b 38 ≤ 7) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129) (h206 : 12 ≤ C 8)
    (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12)
    (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3091 : 28 ≤ C 15) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16)
    (h3587 : C 16 ≤ 32) (h3608 : 7 ≤ b 38) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h3947 : b 30 ≠ 10)
    (h8891 : b 16 ≠ 7) (h8914 : 8 ≤ b 10) (h8924 : 3 ≤ b 15) (h8942 : b 18 ≠ 14) (h8943 : b 18 ≠ 15) (h9053 : b 15 ≠ 5)
    (h9054 : b 16 ≠ 5) (h9055 : b 16 ≠ 6) (h9078 : b 15 ≠ 4) (h9079 : b 16 ≠ 4) (branchEq : C 12 = 20) : False := by
  have h9091 : C 12 ≤ 20 := branchEq.le
  rcases a18 (b 10) h8914 h43 with hcase | hcase | hcase
  · exact N76 (R:=R) h1 h35 h63 h67 h69 h73 h77 h85 h89 h93 h97 h101 h105 h123 h125 h137 h141 h145 h149 h155 h165 h169 h173 h177 h206 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3560 h3586 h3587 h3608 h3899 h3900 h3920 h3947 h8891 h8942 h8943 h9053 h9054 h9055 hcase
  · exact N77 (R:=R) h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h8891 h9053 h9054 h9055 h9078 hcase
  · exact N78 (R:=R) h53 h57 h69 h73 h74 h77 h81 h85 h89 h93 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3091 h3587 h8891 h8924 h9054 h9055 h9078 h9079 h9091 hcase

theorem N74 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h17 : C 4 ≤ 4) (h35 : b 8 ≤ 8) (h43 : b 10 ≤ 10) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60)
    (h105 : C 26 ≤ 63) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96)
    (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129)
    (h206 : 12 ≤ C 8) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3091 : 28 ≤ C 15)
    (h3111 : 20 ≤ C 12) (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3608 : 7 ≤ b 38)
    (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102) (h3920 : C 39 ≤ 106) (h3947 : b 30 ≠ 10) (h8891 : b 16 ≠ 7) (h8914 : 8 ≤ b 10)
    (h8918 : 6 ≤ b 12) (h8924 : 3 ≤ b 15) (h8942 : b 18 ≠ 14) (h8943 : b 18 ≠ 15) (h9041 : 15 ≤ C 10) (h9053 : b 15 ≠ 5)
    (h9054 : b 16 ≠ 5) (h9055 : b 16 ≠ 6) (branchEq : C 11 = 17) : False := by
  have h9067 : C 11 ≤ 17 := branchEq.le
  have h9068 : C 12 ≤ 21 := R.curvHiRight (x:=11) h9067 h9041
  have h9078 : b 15 ≠ 4 := R.capNe (x:=15) (v:=4) h9067 h77 h3091
  have h9079 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h9068 h81 h3586
  rcases a29 (C 12) h3111 h9068 with hcase | hcase
  · exact N75 (R:=R) h1 h35 h43 h53 h57 h63 h67 h69 h73 h74 h77 h81 h85 h89 h93 h97 h101 h105 h123 h125 h137 h141 h145 h149 h155 h165 h169 h173 h177 h206 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3091 h3560 h3586 h3587 h3608 h3899 h3900 h3920 h3947 h8891 h8914 h8924 h8942 h8943 h9053 h9054 h9055 h9078 h9079 hcase
  · exact N79 (R:=R) h1 h17 h35 h63 h67 h69 h73 h77 h81 h85 h89 h93 h97 h101 h105 h123 h125 h137 h141 h145 h149 h155 h165 h169 h173 h177 h206 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3546 h3560 h3586 h3587 h3608 h3899 h3900 h3920 h3947 h8891 h8918 h8942 h8943 h9054 h9055 hcase

theorem N73 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h17 : C 4 ≤ 4) (h35 : b 8 ≤ 8) (h43 : b 10 ≤ 10) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25)
    (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78)
    (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99) (h155 : b 38 ≤ 7) (h165 : C 41 ≤ 115)
    (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129) (h206 : 12 ≤ C 8) (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8)
    (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13)
    (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3091 : 28 ≤ C 15) (h3111 : 20 ≤ C 12) (h3132 : 17 ≤ C 11) (h3546 : C 6 ≤ 7)
    (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3608 : 7 ≤ b 38) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102)
    (h3920 : C 39 ≤ 106) (h3947 : b 30 ≠ 10) (h8879 : 14 ≤ C 9) (h8891 : b 16 ≠ 7) (h8914 : 8 ≤ b 10) (h8916 : 7 ≤ b 11)
    (h8918 : 6 ≤ b 12) (h8924 : 3 ≤ b 15) (h8942 : b 18 ≠ 14) (h8943 : b 18 ≠ 15) (branchEq : C 10 = 15) : False := by
  have h9041 : 15 ≤ C 10 := branchEq.ge
  have h9042 : C 10 ≤ 15 := branchEq.le
  have h9043 : C 11 ≤ 18 := R.curvHiRight (x:=10) h9042 h8879
  have h9053 : b 15 ≠ 5 := R.capNe (x:=15) (v:=5) h9042 h81 h3091
  have h9054 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h9043 h85 h3586
  have h9055 : b 16 ≠ 6 := R.capNe (x:=16) (v:=6) h9042 h89 h3586
  rcases a15 (C 11) h3132 h9043 with hcase | hcase
  · exact N74 (R:=R) h1 h17 h35 h43 h53 h57 h63 h67 h69 h73 h74 h77 h81 h85 h89 h93 h97 h101 h105 h123 h125 h137 h141 h145 h149 h155 h165 h169 h173 h177 h206 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3091 h3111 h3546 h3560 h3586 h3587 h3608 h3899 h3900 h3920 h3947 h8891 h8914 h8918 h8924 h8942 h8943 h9041 h9053 h9054 h9055 hcase
  · exact N80 (R:=R) h1 h17 h35 h43 h49 h53 h57 h61 h63 h67 h69 h73 h74 h77 h78 h81 h85 h89 h93 h97 h101 h105 h123 h125 h137 h141 h145 h149 h155 h165 h169 h173 h177 h206 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3091 h3560 h3586 h3587 h3608 h3899 h3900 h3920 h3947 h8891 h8914 h8916 h8942 h8943 h9053 h9054 h9055 hcase

theorem N72 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h41 : C 10 ≤ 17)
    (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21) (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h61 : C 15 ≤ 30) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18)
    (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h83 : b 20 ≤ 20) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63)
    (h109 : C 27 ≤ 66) (h113 : C 28 ≤ 69) (h119 : b 29 ≤ 16) (h121 : C 30 ≤ 75) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78)
    (h129 : C 32 ≤ 82) (h133 : C 33 ≤ 86) (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99)
    (h155 : b 38 ≤ 7) (h165 : C 41 ≤ 115) (h169 : C 42 ≤ 119) (h173 : C 43 ≤ 124) (h177 : C 44 ≤ 129) (h206 : 12 ≤ C 8)
    (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3051 : 7 ≤ b 7) (h3091 : 28 ≤ C 15)
    (h3111 : 20 ≤ C 12) (h3131 : 15 ≤ C 10) (h3132 : 17 ≤ C 11) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3608 : 7 ≤ b 38) (h3642 : b 29 ≠ 14) (h3677 : b 29 ≠ 11) (h3678 : b 29 ≠ 12)
    (h3679 : b 29 ≠ 13) (h3680 : b 29 ≠ 15) (h3881 : 71 ≤ C 29) (h3882 : C 29 ≤ 71) (h3899 : 102 ≤ C 38) (h3900 : C 38 ≤ 102)
    (h3920 : C 39 ≤ 106) (h3947 : b 30 ≠ 10) (h8879 : 14 ≤ C 9) (h8880 : C 9 ≤ 14) (h8891 : b 16 ≠ 7) (branchEq : b 9 = 9) : False := by
  have h8912 : 9 ≤ b 9 := branchEq.ge
  have h8913 : b 9 ≤ 9 := branchEq.le
  have h8914 : 8 ≤ b 10 := R.lipLoForward (x:=9) h8912
  have h8916 : 7 ≤ b 11 := R.lipLoForward (x:=10) h8914
  have h8918 : 6 ≤ b 12 := R.lipLoForward (x:=11) h8916
  have h8920 : 5 ≤ b 13 := R.lipLoForward (x:=12) h8918
  have h8922 : 4 ≤ b 14 := R.lipLoForward (x:=13) h8920
  have h8924 : 3 ≤ b 15 := R.lipLoForward (x:=14) h8922
  have h8934 : b 9 = 9 := le_antisymm h8913 h8912
  have h8935 : 37 ≤ C 18 := R.capLoRight (x:=9) (v:=9) h8934 h8879 h1
  have h8936 : b 18 ≠ 8 := R.capNe (x:=18) (v:=8) h41 h105 h8935
  have h8942 : b 18 ≠ 14 := R.capNe (x:=18) (v:=14) h17 h129 h8935
  have h8943 : b 18 ≠ 15 := R.capNe (x:=18) (v:=15) h13 h133 h8935
  rcases a77 (C 10) h3131 h41 with hcase | hcase | hcase
  · exact N73 (R:=R) h1 h17 h35 h43 h49 h53 h57 h61 h63 h67 h69 h73 h74 h77 h78 h81 h85 h89 h93 h97 h101 h105 h123 h125 h137 h141 h145 h149 h155 h165 h169 h173 h177 h206 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3091 h3111 h3132 h3546 h3560 h3586 h3587 h3608 h3899 h3900 h3920 h3947 h8879 h8891 h8914 h8916 h8918 h8924 h8942 h8943 hcase
  · exact N86 (R:=R) h1 h4 h5 h6 h7 h9 h13 h35 h43 h47 h49 h53 h57 h61 h63 h67 h69 h73 h74 h77 h78 h81 h82 h85 h89 h90 h93 h97 h101 h105 h109 h113 h123 h125 h137 h141 h145 h149 h155 h165 h169 h173 h177 h206 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3546 h3560 h3586 h3587 h3608 h3899 h3900 h3920 h3947 h8879 h8891 h8914 h8935 h8942 h8943 hcase
  · exact N97 (R:=R) h1 h5 h9 h13 h17 h31 h33 h35 h43 h45 h47 h49 h53 h57 h61 h67 h69 h73 h77 h81 h82 h83 h85 h90 h93 h97 h101 h105 h109 h113 h119 h121 h123 h125 h129 h133 h137 h141 h145 h149 h206 h3004 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3051 h3546 h3559 h3560 h3586 h3587 h3642 h3677 h3678 h3679 h3680 h3881 h3882 h3900 h3920 h8880 h8891 h8914 h8935 h8936 h8942 h8943 hcase

end OddIntervalColoring.Replay45H135
