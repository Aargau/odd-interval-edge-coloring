import Dec2026Bounds.OddIntervalColoring.Replay45H135Bounds


namespace OddIntervalColoring.Replay45H135

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N251 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h41 : C 10 ≤ 17) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27)
    (h61 : C 15 ≤ 30) (h70 : 1 ≤ b 17) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3587 : C 16 ≤ 32)
    (h25879 : 14 ≤ C 9) (h25891 : b 16 ≠ 7) (branchEq : b 9 = 8) : False := by
  have h29506 : 8 ≤ b 9 := branchEq.ge
  have h29507 : b 9 ≤ 8 := branchEq.le
  have h29508 : b 10 ≤ 9 := R.lipHiForward (x:=9) h29507
  have h29510 : b 11 ≤ 10 := R.lipHiForward (x:=10) h29508
  have h29512 : b 12 ≤ 11 := R.lipHiForward (x:=11) h29510
  have h29514 : b 13 ≤ 12 := R.lipHiForward (x:=12) h29512
  have h29516 : b 14 ≤ 13 := R.lipHiForward (x:=13) h29514
  have h29518 : b 15 ≤ 14 := R.lipHiForward (x:=14) h29516
  have h29520 : b 16 ≤ 15 := R.lipHiForward (x:=15) h29518
  have h29522 : b 16 ≤ 6 := a70 (b 16) h29520 h25891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h29523 : b 17 ≤ 7 := R.lipHiForward (x:=16) h29522
  have h29627 : b 9 = 8 := le_antisymm h29507 h29506
  have h29628 : 36 ≤ C 17 := R.capLoRight (x:=9) (v:=8) h29627 h25879 h5
  have h29629 : b 17 ≠ 1 := R.capNe (x:=17) (v:=1) h3587 h73 h29628
  have h29630 : b 17 ≠ 2 := R.capNe (x:=17) (v:=2) h61 h77 h29628
  have h29631 : b 17 ≠ 3 := R.capNe (x:=17) (v:=3) h57 h81 h29628
  have h29632 : b 17 ≠ 4 := R.capNe (x:=17) (v:=4) h53 h85 h29628
  have h29633 : b 17 ≠ 5 := R.capNe (x:=17) (v:=5) h49 h89 h29628
  have h29634 : b 17 ≠ 6 := R.capNe (x:=17) (v:=6) h45 h93 h29628
  have h29635 : b 17 ≠ 7 := R.capNe (x:=17) (v:=7) h41 h97 h29628
  have h29636 : False := a49 (b 17) h70 h29523 h29629 h29630 h29631 h29632 h29633 h29634 h29635
  exact h29636

theorem N250 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h43 : b 10 ≤ 10) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h82 : 1 ≤ b 20) (h86 : 1 ≤ b 21)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h21202 : C 39 ≤ 107) (h25880 : C 9 ≤ 14) (h25983 : b 20 ≤ 19)
    (h28352 : 17 ≤ C 10) (h28366 : 10 ≤ b 10) (h28369 : b 20 ≠ 4) (h28370 : b 20 ≠ 5) (h28371 : b 20 ≠ 6) (h28372 : b 20 ≠ 7)
    (h28373 : b 20 ≠ 8) (h28374 : b 20 ≠ 9) (h28375 : b 20 ≠ 10) (h28376 : b 20 ≠ 11) (h28377 : b 20 ≠ 12) (h28378 : b 20 ≠ 13)
    (h28379 : b 20 ≠ 14) (h28380 : b 20 ≠ 15) (h28381 : b 20 ≠ 16) (h28382 : b 20 ≠ 17) (h28383 : b 20 ≠ 18) (branchEq : C 20 = 45) : False := by
  have h29318 : 45 ≤ C 20 := branchEq.ge
  have h29319 : C 20 ≤ 45 := branchEq.le
  have h29338 : b 20 ≠ 19 := R.capNe (x:=20) (v:=19) h5 h21202 h29318
  have h29339 : b 20 ≠ 3 := R.capNe (x:=20) (v:=3) h69 h93 h29318
  have h29340 : b 20 ≤ 2 := a119 (b 20) h25983 h29339 h28369 h28370 h28371 h28372 h28373 h28374 h28375 h28376 h28377 h28378 h28379 h28380 h28381 h28382 h28383 h29338
  have h29349 : 49 ≤ C 21 := R.winLoNext (x:=10) (y:=20) h28366 h43 h82 h29340 h29318 h28352 h25880
  have h29352 : b 21 ≠ 2 := R.winNeY (x:=10) (y:=21) (v:=2) h28366 h43 h89 h29349 h28352 h25880
  have h29373 : b 21 ≤ 3 := R.lipHiForward (x:=20) h29340
  have h29503 : b 21 ≠ 1 := R.capNe (x:=21) (v:=1) h29319 h89 h29349
  have h29504 : b 21 ≠ 3 := R.capNe (x:=21) (v:=3) h73 h97 h29349
  have h29505 : False := a60 (b 21) h86 h29373 h29503 h29352 h29504
  exact h29505

theorem N249 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h3013 : b 16 ≠ 8)
    (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14)
    (h3586 : 32 ≤ C 16) (h25891 : b 16 ≠ 7) (h25936 : b 18 ≠ 8) (h28353 : C 10 ≤ 17) (h28369 : b 20 ≠ 4) (h28370 : b 20 ≠ 5)
    (h28371 : b 20 ≠ 6) (h28424 : b 19 ≠ 6) (h28425 : b 19 ≠ 7) (h28426 : b 19 ≠ 8) (h28474 : C 20 ≤ 44) (h28486 : 5 ≤ b 16)
    (branchEq : b 11 = 9) : False := by
  have h29135 : 9 ≤ b 11 := branchEq.ge
  have h29136 : b 11 ≤ 9 := branchEq.le
  have h29137 : b 12 ≤ 10 := R.lipHiForward (x:=11) h29136
  have h29140 : b 13 ≤ 11 := R.lipHiForward (x:=12) h29137
  have h29143 : b 14 ≤ 12 := R.lipHiForward (x:=13) h29140
  have h29146 : b 15 ≤ 13 := R.lipHiForward (x:=14) h29143
  have h29149 : b 16 ≤ 14 := R.lipHiForward (x:=15) h29146
  have h29151 : b 16 ≤ 6 := a71 (b 16) h29149 h25891 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h29152 : b 17 ≤ 7 := R.lipHiForward (x:=16) h29151
  have h29155 : b 18 ≤ 8 := R.lipHiForward (x:=17) h29152
  have h29158 : b 18 ≤ 7 := a66 (b 18) h29155 h25936
  have h29159 : b 19 ≤ 8 := R.lipHiForward (x:=18) h29158
  have h29162 : b 19 ≤ 5 := a67 (b 19) h29159 h28424 h28425 h28426
  have h29163 : b 20 ≤ 6 := R.lipHiForward (x:=19) h29162
  have h29165 : b 20 ≤ 3 := a68 (b 20) h29163 h28369 h28370 h28371
  have h29166 : b 21 ≤ 4 := R.lipHiForward (x:=20) h29165
  have h29183 : b 22 ≤ 5 := R.lipHiForward (x:=21) h29166
  have h29304 : b 11 = 9 := le_antisymm h29136 h29135
  have h29305 : C 11 ≤ 18 := R.capHi (x:=11) (v:=9) h29304 h9 h28474
  have h29306 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h29305 h85 h3586
  have h29307 : 6 ≤ b 16 := a0 (b 16) h28486 h29306
  have h29308 : b 16 = 6 := le_antisymm h29151 h29307
  have h29309 : 53 ≤ C 22 := R.capLoRight (x:=16) (v:=6) h29308 h3586 h28353
  have h29312 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h29309
  have h29313 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h28474 h97 h29309
  have h29314 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h29309
  have h29315 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h29309
  have h29316 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h29309
  have h29317 : False := a43 (b 22) h90 h29183 h29312 h29313 h29314 h29315 h29316
  exact h29317

theorem N248 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h3013 : b 16 ≠ 8)
    (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14)
    (h3020 : b 16 ≠ 15) (h3586 : 32 ≤ C 16) (h25891 : b 16 ≠ 7) (h25936 : b 18 ≠ 8) (h28353 : C 10 ≤ 17) (h28369 : b 20 ≠ 4)
    (h28370 : b 20 ≠ 5) (h28371 : b 20 ≠ 6) (h28424 : b 19 ≠ 6) (h28425 : b 19 ≠ 7) (h28426 : b 19 ≠ 8) (h28474 : C 20 ≤ 44)
    (h28486 : 5 ≤ b 16) (branchEq : b 11 = 10) : False := by
  have h28947 : 10 ≤ b 11 := branchEq.ge
  have h28948 : b 11 ≤ 10 := branchEq.le
  have h28951 : b 12 ≤ 11 := R.lipHiForward (x:=11) h28948
  have h28955 : b 13 ≤ 12 := R.lipHiForward (x:=12) h28951
  have h28959 : b 14 ≤ 13 := R.lipHiForward (x:=13) h28955
  have h28963 : b 15 ≤ 14 := R.lipHiForward (x:=14) h28959
  have h28965 : b 16 ≤ 15 := R.lipHiForward (x:=15) h28963
  have h28967 : b 16 ≤ 6 := a70 (b 16) h28965 h25891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h28968 : b 17 ≤ 7 := R.lipHiForward (x:=16) h28967
  have h28971 : b 18 ≤ 8 := R.lipHiForward (x:=17) h28968
  have h28974 : b 18 ≤ 7 := a66 (b 18) h28971 h25936
  have h28975 : b 19 ≤ 8 := R.lipHiForward (x:=18) h28974
  have h28978 : b 19 ≤ 5 := a67 (b 19) h28975 h28424 h28425 h28426
  have h28979 : b 20 ≤ 6 := R.lipHiForward (x:=19) h28978
  have h28981 : b 20 ≤ 3 := a68 (b 20) h28979 h28369 h28370 h28371
  have h28982 : b 21 ≤ 4 := R.lipHiForward (x:=20) h28981
  have h28999 : b 22 ≤ 5 := R.lipHiForward (x:=21) h28982
  have h29120 : b 11 = 10 := le_antisymm h28948 h28947
  have h29121 : C 11 ≤ 19 := R.capHi (x:=11) (v:=10) h29120 h5 h85
  have h29123 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h29121 h85 h3586
  have h29124 : 6 ≤ b 16 := a0 (b 16) h28486 h29123
  have h29125 : b 16 = 6 := le_antisymm h28967 h29124
  have h29126 : 53 ≤ C 22 := R.capLoRight (x:=16) (v:=6) h29125 h3586 h28353
  have h29129 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h29126
  have h29130 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h28474 h97 h29126
  have h29131 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h29126
  have h29132 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h29126
  have h29133 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h29126
  have h29134 : False := a43 (b 22) h90 h28999 h29129 h29130 h29131 h29132 h29133
  exact h29134

theorem N247 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h3586 : 32 ≤ C 16) (h25936 : b 18 ≠ 8)
    (h28353 : C 10 ≤ 17) (h28369 : b 20 ≠ 4) (h28370 : b 20 ≠ 5) (h28371 : b 20 ≠ 6) (h28424 : b 19 ≠ 6) (h28425 : b 19 ≠ 7)
    (h28426 : b 19 ≠ 8) (h28474 : C 20 ≤ 44) (branchEq : b 16 = 6) : False := by
  have h28787 : 6 ≤ b 16 := branchEq.ge
  have h28788 : b 16 ≤ 6 := branchEq.le
  have h28797 : b 17 ≤ 7 := R.lipHiForward (x:=16) h28788
  have h28800 : b 18 ≤ 8 := R.lipHiForward (x:=17) h28797
  have h28803 : b 18 ≤ 7 := a66 (b 18) h28800 h25936
  have h28804 : b 19 ≤ 8 := R.lipHiForward (x:=18) h28803
  have h28807 : b 19 ≤ 5 := a67 (b 19) h28804 h28424 h28425 h28426
  have h28808 : b 20 ≤ 6 := R.lipHiForward (x:=19) h28807
  have h28810 : b 20 ≤ 3 := a68 (b 20) h28808 h28369 h28370 h28371
  have h28811 : b 21 ≤ 4 := R.lipHiForward (x:=20) h28810
  have h28817 : b 22 ≤ 5 := R.lipHiForward (x:=21) h28811
  have h28939 : b 16 = 6 := le_antisymm h28788 h28787
  have h28940 : 53 ≤ C 22 := R.capLoRight (x:=16) (v:=6) h28939 h3586 h28353
  have h28941 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h28940
  have h28942 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h28474 h97 h28940
  have h28943 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h28940
  have h28944 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h28940
  have h28945 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h28940
  have h28946 : False := a43 (b 22) h90 h28817 h28941 h28942 h28943 h28944 h28945
  exact h28946

theorem N246 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h31 : b 7 ≤ 7) (h35 : b 8 ≤ 8) (h119 : b 29 ≤ 16) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h206 : 12 ≤ C 8)
    (h3010 : 8 ≤ b 8) (h3051 : 7 ≤ b 7) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9) (h3642 : b 29 ≠ 14)
    (h3676 : b 29 ≠ 10) (h3677 : b 29 ≠ 11) (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13) (h3680 : b 29 ≠ 15) (h3881 : 71 ≤ C 29)
    (h25942 : b 18 ≠ 14) (h25943 : b 18 ≠ 15) (h28381 : b 20 ≠ 16) (h28382 : b 20 ≠ 17) (h28383 : b 20 ≠ 18) (h28433 : b 19 ≠ 15)
    (h28434 : b 19 ≠ 16) (branchEq : b 16 = 16) : False := by
  have h28591 : 16 ≤ b 16 := branchEq.ge
  have h28601 : 15 ≤ b 17 := R.lipLoForward (x:=16) h28591
  have h28605 : 14 ≤ b 18 := R.lipLoForward (x:=17) h28601
  have h28610 : 16 ≤ b 18 := a53 (b 18) h28605 h25942 h25943
  have h28611 : 15 ≤ b 19 := R.lipLoForward (x:=18) h28610
  have h28614 : 17 ≤ b 19 := a63 (b 19) h28611 h28433 h28434
  have h28615 : 16 ≤ b 20 := R.lipLoForward (x:=19) h28614
  have h28618 : 19 ≤ b 20 := a117 (b 20) h28615 h28381 h28382 h28383
  have h28619 : 18 ≤ b 21 := R.lipLoForward (x:=20) h28618
  have h28626 : 17 ≤ b 22 := R.lipLoForward (x:=21) h28619
  have h28640 : 16 ≤ b 23 := R.lipLoForward (x:=22) h28626
  have h28656 : 15 ≤ b 24 := R.lipLoForward (x:=23) h28640
  have h28671 : 14 ≤ b 25 := R.lipLoForward (x:=24) h28656
  have h28684 : 13 ≤ b 26 := R.lipLoForward (x:=25) h28671
  have h28695 : 12 ≤ b 27 := R.lipLoForward (x:=26) h28684
  have h28704 : 11 ≤ b 28 := R.lipLoForward (x:=27) h28695
  have h28711 : 10 ≤ b 29 := R.lipLoForward (x:=28) h28704
  have h28714 : 16 ≤ b 29 := a118 (b 29) h28711 h3676 h3677 h3678 h3679 h3642 h3680
  have h28715 : 15 ≤ b 30 := R.lipLoForward (x:=29) h28714
  have h28785 : 75 ≤ C 30 := R.winLoNext (x:=7) (y:=29) h3051 h31 h28714 h119 h3881 h3559 h3546
  have h28786 : False := R.winFalse (x:=8) (y:=30) h3010 h35 h28715 h123 h125 h28785 h206 h3560
  exact h28786

theorem N245 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h31 : b 7 ≤ 7) (h35 : b 8 ≤ 8) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42)
    (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63)
    (h109 : C 27 ≤ 66) (h119 : b 29 ≤ 16) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8)
    (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13)
    (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3051 : 7 ≤ b 7) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9)
    (h3586 : 32 ≤ C 16) (h3642 : b 29 ≠ 14) (h3676 : b 29 ≠ 10) (h3677 : b 29 ≠ 11) (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13)
    (h3680 : b 29 ≠ 15) (h3881 : 71 ≤ C 29) (h25891 : b 16 ≠ 7) (h25936 : b 18 ≠ 8) (h25942 : b 18 ≠ 14) (h25943 : b 18 ≠ 15)
    (h28353 : C 10 ≤ 17) (h28369 : b 20 ≠ 4) (h28370 : b 20 ≠ 5) (h28371 : b 20 ≠ 6) (h28381 : b 20 ≠ 16) (h28382 : b 20 ≠ 17)
    (h28383 : b 20 ≠ 18) (h28424 : b 19 ≠ 6) (h28425 : b 19 ≠ 7) (h28426 : b 19 ≠ 8) (h28433 : b 19 ≠ 15) (h28434 : b 19 ≠ 16)
    (h28474 : C 20 ≤ 44) (branchEq : b 11 = 11) : False := by
  have h28502 : 11 ≤ b 11 := branchEq.ge
  have h28504 : 10 ≤ b 12 := R.lipLoForward (x:=11) h28502
  have h28507 : 9 ≤ b 13 := R.lipLoForward (x:=12) h28504
  have h28510 : 8 ≤ b 14 := R.lipLoForward (x:=13) h28507
  have h28513 : 7 ≤ b 15 := R.lipLoForward (x:=14) h28510
  have h28516 : 6 ≤ b 16 := R.lipLoForward (x:=15) h28513
  rcases a69 (b 16) h28516 h67 h25891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 with hcase | hcase
  · exact N246 (R:=R) h31 h35 h119 h123 h125 h206 h3010 h3051 h3546 h3559 h3560 h3642 h3676 h3677 h3678 h3679 h3680 h3881 h25942 h25943 h28381 h28382 h28383 h28433 h28434 hcase
  · exact N247 (R:=R) h69 h73 h77 h85 h90 h93 h97 h101 h105 h109 h3586 h25936 h28353 h28369 h28370 h28371 h28424 h28425 h28426 h28474 hcase

theorem N244 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h31 : b 7 ≤ 7) (h35 : b 8 ≤ 8) (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 23)
    (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h85 : C 21 ≤ 49) (h90 : 1 ≤ b 22)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h119 : b 29 ≤ 16)
    (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15)
    (h3051 : 7 ≤ b 7) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3642 : b 29 ≠ 14)
    (h3676 : b 29 ≠ 10) (h3677 : b 29 ≠ 11) (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13) (h3680 : b 29 ≠ 15) (h3881 : 71 ≤ C 29)
    (h25891 : b 16 ≠ 7) (h25936 : b 18 ≠ 8) (h25942 : b 18 ≠ 14) (h25943 : b 18 ≠ 15) (h28353 : C 10 ≤ 17) (h28369 : b 20 ≠ 4)
    (h28370 : b 20 ≠ 5) (h28371 : b 20 ≠ 6) (h28381 : b 20 ≠ 16) (h28382 : b 20 ≠ 17) (h28383 : b 20 ≠ 18) (h28401 : 9 ≤ b 11)
    (h28416 : 4 ≤ b 16) (h28424 : b 19 ≠ 6) (h28425 : b 19 ≠ 7) (h28426 : b 19 ≠ 8) (h28433 : b 19 ≠ 15) (h28434 : b 19 ≠ 16)
    (branchEq : C 20 = 44) : False := by
  have h28474 : C 20 ≤ 44 := branchEq.le
  have h28485 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h49 h28474 h3586
  have h28486 : 5 ≤ b 16 := a72 (b 16) h28416 h28485
  rcases a40 (b 11) h28401 h47 with hcase | hcase | hcase
  · exact N245 (R:=R) h31 h35 h67 h69 h73 h77 h85 h90 h93 h97 h101 h105 h109 h119 h123 h125 h206 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3051 h3546 h3559 h3560 h3586 h3642 h3676 h3677 h3678 h3679 h3680 h3881 h25891 h25936 h25942 h25943 h28353 h28369 h28370 h28371 h28381 h28382 h28383 h28424 h28425 h28426 h28433 h28434 h28474 hcase
  · exact N248 (R:=R) h5 h69 h73 h77 h85 h90 h93 h97 h101 h105 h109 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3586 h25891 h25936 h28353 h28369 h28370 h28371 h28424 h28425 h28426 h28474 h28486 hcase
  · exact N249 (R:=R) h9 h69 h73 h77 h85 h90 h93 h97 h101 h105 h109 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3586 h25891 h25936 h28353 h28369 h28370 h28371 h28424 h28425 h28426 h28474 h28486 hcase

theorem N243 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h31 : b 7 ≤ 7)
    (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21) (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 23)
    (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39)
    (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h85 : C 21 ≤ 49) (h86 : 1 ≤ b 21) (h89 : C 22 ≤ 53)
    (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66)
    (h113 : C 28 ≤ 69) (h119 : b 29 ≤ 16) (h121 : C 30 ≤ 75) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 82)
    (h137 : C 34 ≤ 90) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h149 : C 37 ≤ 99) (h206 : 12 ≤ C 8) (h3004 : C 5 ≤ 5)
    (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12)
    (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3051 : 7 ≤ b 7) (h3546 : C 6 ≤ 7) (h3559 : 9 ≤ C 7)
    (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h3642 : b 29 ≠ 14) (h3676 : b 29 ≠ 10) (h3677 : b 29 ≠ 11)
    (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13) (h3680 : b 29 ≠ 15) (h3881 : 71 ≤ C 29) (h3882 : C 29 ≤ 71) (h3900 : C 38 ≤ 102)
    (h21202 : C 39 ≤ 107) (h21301 : C 33 ≤ 85) (h25880 : C 9 ≤ 14) (h25891 : b 16 ≠ 7) (h25914 : 8 ≤ b 10) (h25935 : 37 ≤ C 18)
    (h25936 : b 18 ≠ 8) (h25942 : b 18 ≠ 14) (h25943 : b 18 ≠ 15) (h25983 : b 20 ≤ 19) (branchEq : C 10 = 17) : False := by
  have h28352 : 17 ≤ C 10 := branchEq.ge
  have h28353 : C 10 ≤ 17 := branchEq.le
  have h28364 : b 10 ≠ 8 := R.capNe (x:=10) (v:=8) h9 h73 h28352
  have h28365 : b 10 ≠ 9 := R.capNe (x:=10) (v:=9) h5 h77 h28352
  have h28366 : 10 ≤ b 10 := a75 (b 10) h25914 h28364 h28365
  have h28367 : b 10 = 10 := le_antisymm h43 h28366
  have h28368 : 44 ≤ C 20 := R.capLoRight (x:=10) (v:=10) h28367 h28352 h1
  have h28369 : b 20 ≠ 4 := R.capNe (x:=20) (v:=4) h3587 h97 h28368
  have h28370 : b 20 ≠ 5 := R.capNe (x:=20) (v:=5) h61 h101 h28368
  have h28371 : b 20 ≠ 6 := R.capNe (x:=20) (v:=6) h57 h105 h28368
  have h28372 : b 20 ≠ 7 := R.capNe (x:=20) (v:=7) h53 h109 h28368
  have h28373 : b 20 ≠ 8 := R.capNe (x:=20) (v:=8) h49 h113 h28368
  have h28374 : b 20 ≠ 9 := R.capNe (x:=20) (v:=9) h45 h3882 h28368
  have h28375 : b 20 ≠ 10 := R.capNe (x:=20) (v:=10) h28353 h121 h28368
  have h28376 : b 20 ≠ 11 := R.capNe (x:=20) (v:=11) h25880 h125 h28368
  have h28377 : b 20 ≠ 12 := R.capNe (x:=20) (v:=12) h33 h129 h28368
  have h28378 : b 20 ≠ 13 := R.capNe (x:=20) (v:=13) h3560 h21301 h28368
  have h28379 : b 20 ≠ 14 := R.capNe (x:=20) (v:=14) h3546 h137 h28368
  have h28380 : b 20 ≠ 15 := R.capNe (x:=20) (v:=15) h3004 h141 h28368
  have h28381 : b 20 ≠ 16 := R.capNe (x:=20) (v:=16) h17 h145 h28368
  have h28382 : b 20 ≠ 17 := R.capNe (x:=20) (v:=17) h13 h149 h28368
  have h28383 : b 20 ≠ 18 := R.capNe (x:=20) (v:=18) h9 h3900 h28368
  have h28393 : 40 ≤ C 19 := R.curvLo (x:=19) h25935 h28368
  have h28401 : 9 ≤ b 11 := R.lipLoForward (x:=10) h28366
  have h28404 : 8 ≤ b 12 := R.lipLoForward (x:=11) h28401
  have h28407 : 7 ≤ b 13 := R.lipLoForward (x:=12) h28404
  have h28410 : 6 ≤ b 14 := R.lipLoForward (x:=13) h28407
  have h28413 : 5 ≤ b 15 := R.lipLoForward (x:=14) h28410
  have h28416 : 4 ≤ b 16 := R.lipLoForward (x:=15) h28413
  have h28424 : b 19 ≠ 6 := R.capNe (x:=19) (v:=6) h53 h101 h28393
  have h28425 : b 19 ≠ 7 := R.capNe (x:=19) (v:=7) h49 h105 h28393
  have h28426 : b 19 ≠ 8 := R.capNe (x:=19) (v:=8) h45 h109 h28393
  have h28433 : b 19 ≠ 15 := R.capNe (x:=19) (v:=15) h17 h137 h28393
  have h28434 : b 19 ≠ 16 := R.capNe (x:=19) (v:=16) h13 h141 h28393
  rcases a76 (C 20) h28368 h81 with hcase | hcase
  · exact N244 (R:=R) h5 h9 h31 h35 h47 h49 h67 h69 h73 h77 h85 h90 h93 h97 h101 h105 h109 h119 h123 h125 h206 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3051 h3546 h3559 h3560 h3586 h3642 h3676 h3677 h3678 h3679 h3680 h3881 h25891 h25936 h25942 h25943 h28353 h28369 h28370 h28371 h28381 h28382 h28383 h28401 h28416 h28424 h28425 h28426 h28433 h28434 hcase
  · exact N250 (R:=R) h5 h43 h69 h73 h82 h86 h89 h93 h97 h21202 h25880 h25983 h28352 h28366 h28369 h28370 h28371 h28372 h28373 h28374 h28375 h28376 h28377 h28378 h28379 h28380 h28381 h28382 h28383 hcase

theorem N242 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12)
    (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3587 : C 16 ≤ 32) (h25891 : b 16 ≠ 7) (h27287 : 16 ≤ C 10) (h27299 : b 16 ≠ 6)
    (h27301 : b 18 ≠ 7) (branchEq : b 10 = 8) : False := by
  have h28217 : 8 ≤ b 10 := branchEq.ge
  have h28218 : b 10 ≤ 8 := branchEq.le
  have h28219 : b 11 ≤ 9 := R.lipHiForward (x:=10) h28218
  have h28222 : b 12 ≤ 10 := R.lipHiForward (x:=11) h28219
  have h28225 : b 13 ≤ 11 := R.lipHiForward (x:=12) h28222
  have h28228 : b 14 ≤ 12 := R.lipHiForward (x:=13) h28225
  have h28231 : b 15 ≤ 13 := R.lipHiForward (x:=14) h28228
  have h28234 : b 16 ≤ 14 := R.lipHiForward (x:=15) h28231
  have h28236 : b 16 ≤ 5 := a39 (b 16) h28234 h27299 h25891 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h28237 : b 17 ≤ 6 := R.lipHiForward (x:=16) h28236
  have h28240 : b 18 ≤ 7 := R.lipHiForward (x:=17) h28237
  have h28243 : b 18 ≤ 6 := a61 (b 18) h28240 h27301
  have h28343 : b 10 = 8 := le_antisymm h28218 h28217
  have h28344 : 39 ≤ C 18 := R.capLoRight (x:=10) (v:=8) h28343 h27287 h9
  have h28345 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h28344
  have h28346 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h28344
  have h28347 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h28344
  have h28348 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h28344
  have h28349 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h28344
  have h28350 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h28344
  have h28351 : False := a14 (b 18) h74 h28243 h28345 h28346 h28347 h28348 h28349 h28350
  exact h28351

theorem N241 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h35 : b 8 ≤ 8) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h81 : C 20 ≤ 45)
    (h85 : C 21 ≤ 49) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66)
    (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h159 : b 39 ≤ 6) (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8)
    (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14)
    (h3020 : b 16 ≠ 15) (h3560 : C 7 ≤ 9) (h3614 : 6 ≤ b 39) (h3674 : b 29 ≠ 8) (h3675 : b 29 ≠ 9) (h3676 : b 29 ≠ 10)
    (h3677 : b 29 ≠ 11) (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13) (h3881 : 71 ≤ C 29) (h21201 : 107 ≤ C 39) (h21259 : 6 ≤ b 29)
    (h21266 : 5 ≤ b 28) (h21301 : C 33 ≤ 85) (h21319 : C 40 ≤ 110) (h25891 : b 16 ≠ 7) (h27287 : 16 ≤ C 10) (h27299 : b 16 ≠ 6)
    (h27301 : b 18 ≠ 7) (branchEq : b 10 = 9) : False := by
  have h27882 : 9 ≤ b 10 := branchEq.ge
  have h27883 : b 10 ≤ 9 := branchEq.le
  have h27886 : b 11 ≤ 10 := R.lipHiForward (x:=10) h27883
  have h27890 : b 12 ≤ 11 := R.lipHiForward (x:=11) h27886
  have h27894 : b 13 ≤ 12 := R.lipHiForward (x:=12) h27890
  have h27898 : b 14 ≤ 13 := R.lipHiForward (x:=13) h27894
  have h27902 : b 15 ≤ 14 := R.lipHiForward (x:=14) h27898
  have h27904 : b 16 ≤ 15 := R.lipHiForward (x:=15) h27902
  have h27908 : b 16 ≤ 5 := a37 (b 16) h27904 h27299 h25891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h27911 : b 17 ≤ 6 := R.lipHiForward (x:=16) h27908
  have h27914 : b 18 ≤ 7 := R.lipHiForward (x:=17) h27911
  have h27917 : b 18 ≤ 6 := a61 (b 18) h27914 h27301
  have h27918 : b 19 ≤ 7 := R.lipHiForward (x:=18) h27917
  have h28017 : b 10 = 9 := le_antisymm h27883 h27882
  have h28018 : 41 ≤ C 19 := R.capLoRight (x:=10) (v:=9) h28017 h27287 h5
  have h28019 : b 19 ≠ 5 := R.capNe (x:=19) (v:=5) h57 h97 h28018
  have h28020 : b 19 ≠ 6 := R.capNe (x:=19) (v:=6) h53 h101 h28018
  have h28021 : b 19 ≠ 7 := R.capNe (x:=19) (v:=7) h49 h105 h28018
  have h28022 : b 19 ≤ 4 := a62 (b 19) h27918 h28019 h28020 h28021
  have h28032 : b 19 ≠ 4 := R.winNeY (x:=8) (y:=19) (v:=4) h3010 h35 h81 h28018 h206 h3560
  have h28033 : b 19 ≤ 3 := a10 (b 19) h28022 h28032
  have h28054 : b 20 ≤ 4 := R.lipHiForward (x:=19) h28033
  have h28059 : b 21 ≤ 5 := R.lipHiForward (x:=20) h28054
  have h28064 : b 22 ≤ 6 := R.lipHiForward (x:=21) h28059
  have h28069 : b 23 ≤ 7 := R.lipHiForward (x:=22) h28064
  have h28074 : b 24 ≤ 8 := R.lipHiForward (x:=23) h28069
  have h28079 : b 25 ≤ 9 := R.lipHiForward (x:=24) h28074
  have h28084 : b 26 ≤ 10 := R.lipHiForward (x:=25) h28079
  have h28089 : b 27 ≤ 11 := R.lipHiForward (x:=26) h28084
  have h28094 : b 28 ≤ 12 := R.lipHiForward (x:=27) h28089
  have h28099 : b 29 ≤ 13 := R.lipHiForward (x:=28) h28094
  have h28101 : b 29 ≤ 7 := a115 (b 29) h28099 h3674 h3675 h3676 h3677 h3678 h3679
  have h28125 : 68 ≤ C 28 := R.winLoPrev (x:=29) (y:=39) h21259 h28101 h3614 h159 h21319 h21201 h3881
  have h28140 : b 28 ≤ 8 := R.lipHiBack (x:=28) h28101
  have h28145 : b 28 ≠ 8 := R.capNe (x:=28) (v:=8) h81 h145 h28125
  have h28146 : b 28 ≠ 7 := R.capNe (x:=28) (v:=7) h85 h141 h28125
  have h28147 : b 28 ≤ 6 := a101 (b 28) h28140 h28146 h28145
  have h28152 : b 28 ≠ 6 := R.winNeX (x:=28) (y:=39) (v:=6) h3614 h159 h21319 h21201 h28125 h109
  have h28153 : b 28 ≤ 5 := a11 (b 28) h28147 h28152
  have h28169 : b 29 ≤ 6 := R.lipHiForward (x:=28) h28153
  have h28179 : b 28 = 5 := le_antisymm h28153 h21266
  have h28180 : C 28 ≤ 68 := R.capHi (x:=28) (v:=5) h28179 h93 h21301
  have h28216 : False := R.winFalse (x:=29) (y:=39) h21259 h28169 h3614 h159 h21319 h21201 h3881 h28180
  exact h28216

theorem N240 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h9 : C 2 ≤ 1) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10)
    (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3586 : 32 ≤ C 16) (h25891 : b 16 ≠ 7)
    (h27287 : 16 ≤ C 10) (h27299 : b 16 ≠ 6) (h27327 : 4 ≤ b 16) (branchEq : b 11 = 9) : False := by
  have h27720 : 9 ≤ b 11 := branchEq.ge
  have h27721 : b 11 ≤ 9 := branchEq.le
  have h27722 : b 12 ≤ 10 := R.lipHiForward (x:=11) h27721
  have h27725 : b 13 ≤ 11 := R.lipHiForward (x:=12) h27722
  have h27728 : b 14 ≤ 12 := R.lipHiForward (x:=13) h27725
  have h27731 : b 15 ≤ 13 := R.lipHiForward (x:=14) h27728
  have h27734 : b 16 ≤ 14 := R.lipHiForward (x:=15) h27731
  have h27736 : b 16 ≤ 5 := a39 (b 16) h27734 h27299 h25891 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h27831 : b 11 = 9 := le_antisymm h27721 h27720
  have h27832 : C 11 ≤ 18 := R.capHi (x:=11) (v:=9) h27831 h9 h81
  have h27833 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h27832 h85 h3586
  have h27834 : b 16 ≤ 4 := a5 (b 16) h27736 h27833
  have h27835 : b 16 = 4 := le_antisymm h27834 h27327
  have h27836 : 23 ≤ C 12 := R.capLoLeft (x:=16) (v:=4) h27835 h3586 h81
  have h27878 : 19 ≤ C 11 := R.curvLo (x:=11) h27287 h27836
  have h27881 : False := (by decide : ¬ (19:ℤ) ≤ 18) (le_trans h27878 h27832)
  exact h27881

theorem N239 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h85 : C 21 ≤ 49) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3586 : 32 ≤ C 16) (h25891 : b 16 ≠ 7)
    (h27299 : b 16 ≠ 6) (branchEq : b 11 = 10) : False := by
  have h27592 : 10 ≤ b 11 := branchEq.ge
  have h27593 : b 11 ≤ 10 := branchEq.le
  have h27594 : 9 ≤ b 12 := R.lipLoForward (x:=11) h27592
  have h27596 : b 12 ≤ 11 := R.lipHiForward (x:=11) h27593
  have h27598 : 8 ≤ b 13 := R.lipLoForward (x:=12) h27594
  have h27600 : b 13 ≤ 12 := R.lipHiForward (x:=12) h27596
  have h27602 : 7 ≤ b 14 := R.lipLoForward (x:=13) h27598
  have h27604 : b 14 ≤ 13 := R.lipHiForward (x:=13) h27600
  have h27606 : 6 ≤ b 15 := R.lipLoForward (x:=14) h27602
  have h27608 : b 15 ≤ 14 := R.lipHiForward (x:=14) h27604
  have h27610 : b 16 ≤ 15 := R.lipHiForward (x:=15) h27608
  have h27612 : 5 ≤ b 16 := R.lipLoForward (x:=15) h27606
  have h27614 : b 16 ≤ 5 := a37 (b 16) h27610 h27299 h25891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h27715 : b 11 = 10 := le_antisymm h27593 h27592
  have h27716 : C 11 ≤ 19 := R.capHi (x:=11) (v:=10) h27715 h5 h85
  have h27718 : b 16 ≠ 5 := R.capNe (x:=16) (v:=5) h27716 h85 h3586
  have h27719 : False := a38 (b 16) h27612 h27614 h27718
  exact h27719

theorem N238 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h129 : C 32 ≤ 82) (h159 : b 39 ≤ 6) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9)
    (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15)
    (h3614 : 6 ≤ b 39) (h21201 : 107 ≤ C 39) (h21301 : C 33 ≤ 85) (h21319 : C 40 ≤ 110) (h25891 : b 16 ≠ 7) (h25935 : 37 ≤ C 18)
    (h25942 : b 18 ≠ 14) (h25943 : b 18 ≠ 15) (h25970 : b 17 ≤ 16) (h25979 : b 18 ≤ 17) (h27299 : b 16 ≠ 6) (branchEq : b 11 = 11) : False := by
  have h27415 : 11 ≤ b 11 := branchEq.ge
  have h27417 : 10 ≤ b 12 := R.lipLoForward (x:=11) h27415
  have h27420 : 9 ≤ b 13 := R.lipLoForward (x:=12) h27417
  have h27423 : 8 ≤ b 14 := R.lipLoForward (x:=13) h27420
  have h27426 : 7 ≤ b 15 := R.lipLoForward (x:=14) h27423
  have h27429 : 6 ≤ b 16 := R.lipLoForward (x:=15) h27426
  have h27432 : 16 ≤ b 16 := a34 (b 16) h27429 h27299 h25891 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020
  have h27433 : 15 ≤ b 17 := R.lipLoForward (x:=16) h27432
  have h27438 : 14 ≤ b 18 := R.lipLoForward (x:=17) h27433
  have h27444 : 16 ≤ b 18 := a53 (b 18) h27438 h25942 h25943
  have h27573 : 35 ≤ C 17 := R.winLoPrev (x:=18) (y:=39) h27444 h25979 h3614 h159 h21319 h21201 h25935
  have h27589 : b 17 ≠ 16 := R.capNe (x:=17) (v:=16) h5 h21301 h27573
  have h27590 : b 17 ≠ 15 := R.capNe (x:=17) (v:=15) h9 h129 h27573
  have h27591 : False := a116 (b 17) h27433 h25970 h27590 h27589
  exact h27591

theorem N237 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h47 : b 11 ≤ 11) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h129 : C 32 ≤ 82)
    (h159 : b 39 ≤ 6) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11) (h3017 : b 16 ≠ 12)
    (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3586 : 32 ≤ C 16) (h3614 : 6 ≤ b 39) (h21201 : 107 ≤ C 39)
    (h21301 : C 33 ≤ 85) (h21319 : C 40 ≤ 110) (h25891 : b 16 ≠ 7) (h25935 : 37 ≤ C 18) (h25942 : b 18 ≠ 14) (h25943 : b 18 ≠ 15)
    (h25970 : b 17 ≤ 16) (h25979 : b 18 ≤ 17) (h27287 : 16 ≤ C 10) (h27299 : b 16 ≠ 6) (branchEq : b 10 = 10) : False := by
  have h27310 : 10 ≤ b 10 := branchEq.ge
  have h27312 : 9 ≤ b 11 := R.lipLoForward (x:=10) h27310
  have h27315 : 8 ≤ b 12 := R.lipLoForward (x:=11) h27312
  have h27318 : 7 ≤ b 13 := R.lipLoForward (x:=12) h27315
  have h27321 : 6 ≤ b 14 := R.lipLoForward (x:=13) h27318
  have h27324 : 5 ≤ b 15 := R.lipLoForward (x:=14) h27321
  have h27327 : 4 ≤ b 16 := R.lipLoForward (x:=15) h27324
  rcases a40 (b 11) h27312 h47 with hcase | hcase | hcase
  · exact N238 (R:=R) h5 h9 h129 h159 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3614 h21201 h21301 h21319 h25891 h25935 h25942 h25943 h25970 h25979 h27299 hcase
  · exact N239 (R:=R) h5 h85 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3586 h25891 h27299 hcase
  · exact N240 (R:=R) h9 h81 h85 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3586 h25891 h27287 h27299 h27327 hcase

theorem N236 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h35 : b 8 ≤ 8) (h43 : b 10 ≤ 10) (h47 : b 11 ≤ 11) (h49 : C 12 ≤ 23)
    (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60)
    (h105 : C 26 ≤ 63) (h109 : C 27 ≤ 66) (h129 : C 32 ≤ 82) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 96) (h159 : b 39 ≤ 6)
    (h206 : 12 ≤ C 8) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3020 : b 16 ≠ 15) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16)
    (h3587 : C 16 ≤ 32) (h3614 : 6 ≤ b 39) (h3674 : b 29 ≠ 8) (h3675 : b 29 ≠ 9) (h3676 : b 29 ≠ 10) (h3677 : b 29 ≠ 11)
    (h3678 : b 29 ≠ 12) (h3679 : b 29 ≠ 13) (h3881 : 71 ≤ C 29) (h21201 : 107 ≤ C 39) (h21259 : 6 ≤ b 29) (h21266 : 5 ≤ b 28)
    (h21301 : C 33 ≤ 85) (h21319 : C 40 ≤ 110) (h25879 : 14 ≤ C 9) (h25891 : b 16 ≠ 7) (h25914 : 8 ≤ b 10) (h25935 : 37 ≤ C 18)
    (h25942 : b 18 ≠ 14) (h25943 : b 18 ≠ 15) (h25970 : b 17 ≤ 16) (h25979 : b 18 ≤ 17) (branchEq : C 10 = 16) : False := by
  have h27287 : 16 ≤ C 10 := branchEq.ge
  have h27288 : C 10 ≤ 16 := branchEq.le
  have h27289 : C 11 ≤ 20 := R.curvHiRight (x:=10) h27288 h25879
  have h27299 : b 16 ≠ 6 := R.capNe (x:=16) (v:=6) h27288 h89 h3586
  have h27301 : b 18 ≠ 7 := R.capNe (x:=18) (v:=7) h27289 h101 h25935
  rcases a18 (b 10) h25914 h43 with hcase | hcase | hcase
  · exact N237 (R:=R) h5 h9 h47 h81 h85 h129 h159 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3586 h3614 h21201 h21301 h21319 h25891 h25935 h25942 h25943 h25970 h25979 h27287 h27299 hcase
  · exact N241 (R:=R) h5 h35 h49 h53 h57 h81 h85 h93 h97 h101 h105 h109 h141 h145 h159 h206 h3010 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3020 h3560 h3614 h3674 h3675 h3676 h3677 h3678 h3679 h3881 h21201 h21259 h21266 h21301 h21319 h25891 h27287 h27299 h27301 hcase
  · exact N242 (R:=R) h9 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3013 h3014 h3015 h3016 h3017 h3018 h3019 h3587 h25891 h27287 h27299 h27301 hcase

theorem N235 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3587 : C 16 ≤ 32) (h26660 : 18 ≤ C 11) (h27062 : b 18 ≤ 6) (branchEq : b 11 = 7) : False := by
  have h27266 : 7 ≤ b 11 := branchEq.ge
  have h27267 : b 11 ≤ 7 := branchEq.le
  have h27278 : b 11 = 7 := le_antisymm h27267 h27266
  have h27279 : 39 ≤ C 18 := R.capLoRight (x:=11) (v:=7) h27278 h26660 h17
  have h27280 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h27279
  have h27281 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h27279
  have h27282 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h27279
  have h27283 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h27279
  have h27284 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h27279
  have h27285 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h27279
  have h27286 : False := a14 (b 18) h74 h27062 h27280 h27281 h27282 h27283 h27284 h27285
  exact h27286

theorem N234 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h27057 : b 16 ≤ 4)
    (h27212 : b 13 ≤ 6) (h27223 : b 12 ≤ 7) (branchEq : b 11 = 8) : False := by
  have h27229 : 8 ≤ b 11 := branchEq.ge
  have h27231 : 7 ≤ b 12 := R.lipLoForward (x:=11) h27229
  have h27233 : 6 ≤ b 13 := R.lipLoForward (x:=12) h27231
  have h27235 : 5 ≤ b 14 := R.lipLoForward (x:=13) h27233
  have h27237 : 4 ≤ b 15 := R.lipLoForward (x:=14) h27235
  have h27239 : 3 ≤ b 16 := R.lipLoForward (x:=15) h27237
  have h27255 : b 12 = 7 := le_antisymm h27223 h27231
  have h27256 : C 12 ≤ 20 := R.capHi (x:=12) (v:=7) h27255 h3004 h77
  have h27257 : b 13 = 6 := le_antisymm h27212 h27233
  have h27258 : C 13 ≤ 22 := R.capHi (x:=13) (v:=6) h27257 h3560 h77
  have h27263 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h27258 h77 h3586
  have h27264 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h27256 h81 h3586
  have h27265 : False := a9 (b 16) h27239 h27057 h27263 h27264
  exact h27265

end OddIntervalColoring.Replay45H135
