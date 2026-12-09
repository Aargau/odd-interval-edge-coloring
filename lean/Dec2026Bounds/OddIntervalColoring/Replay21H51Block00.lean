import Dec2026Bounds.OddIntervalColoring.Replay21H51Bounds


namespace OddIntervalColoring.Replay21H51

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N10 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h11 : b 2 ≤ 2) (h17 : C 4 ≤ 4) (h27 : b 6 ≤ 6) (h51 : b 12 ≤ 9)
    (h53 : C 13 ≤ 24) (h81 : C 20 ≤ 46) (h98 : 1 ≤ C 2) (h100 : 2 ≤ b 2) (h454 : 8 ≤ b 12) (h515 : 6 ≤ b 6)
    (branchEq : C 6 = 8) : False := by
  have h584 : 8 ≤ C 6 := branchEq.ge
  have h591 : b 6 = 6 := le_antisymm h27 h515
  have h592 : 22 ≤ C 12 := R.capLoRight (x:=6) (v:=6) h591 h584 h1
  have h597 : b 12 ≠ 8 := R.capNe (x:=12) (v:=8) h17 h81 h592
  have h598 : 9 ≤ b 12 := a11 (b 12) h454 h597
  have h601 : False := R.winFalse (x:=2) (y:=12) h100 h11 h598 h51 h53 h592 h98 h5
  exact h601

theorem N9 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h13 : C 3 ≤ 2) (h19 : b 4 ≤ 4) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h59 : b 14 ≤ 7)
    (h61 : C 15 ≤ 30) (h81 : C 20 ≤ 46) (h102 : 4 ≤ C 4) (h106 : 4 ≤ b 4) (h469 : 6 ≤ b 14) (h507 : 7 ≤ b 7)
    (branchEq : C 7 = 10) : False := by
  have h566 : 10 ≤ C 7 := branchEq.ge
  have h574 : b 7 = 7 := le_antisymm h31 h507
  have h575 : 27 ≤ C 14 := R.capLoRight (x:=7) (v:=7) h574 h566 h1
  have h579 : b 14 ≠ 6 := R.capNe (x:=14) (v:=6) h33 h81 h575
  have h580 : 7 ≤ b 14 := a10 (b 14) h469 h579
  have h583 : False := R.winFalse (x:=4) (y:=14) h106 h19 h580 h59 h61 h575 h102 h13
  exact h583

theorem N8 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h35 : b 8 ≤ 8) (h69 : C 17 ≤ 35) (h75 : b 18 ≤ 3) (h77 : C 19 ≤ 42) (h80 : 46 ≤ C 20) (h82 : 1 ≤ b 20)
    (h83 : b 20 ≤ 1) (h85 : C 21 ≤ 51) (h108 : 12 ≤ C 8) (h131 : 38 ≤ C 18) (h484 : 3 ≤ b 17) (h487 : 2 ≤ b 18)
    (h500 : 8 ≤ b 8) (branchEq : C 7 = 9) : False := by
  have h535 : C 7 ≤ 9 := branchEq.le
  have h547 : b 18 ≠ 3 := R.winNeY (x:=8) (y:=18) (v:=3) h500 h35 h77 h131 h108 h535
  have h548 : b 18 ≤ 2 := a1 (b 18) h75 h547
  have h549 : C 18 ≤ 38 := R.winHiX (x:=18) (y:=20) h487 h548 h82 h83 h85 h80 h69
  have h550 : 35 ≤ C 17 := R.winLoPrev (x:=18) (y:=20) h487 h548 h82 h83 h85 h80 h131
  have h553 : b 17 ≤ 3 := R.lipHiBack (x:=17) h548
  have h565 : False := R.winFalse (x:=8) (y:=17) h500 h35 h484 h553 h549 h550 h108 h535
  exact h565

theorem N7 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h13 : C 3 ≤ 2) (h19 : b 4 ≤ 4) (h29 : C 7 ≤ 10) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12)
    (h35 : b 8 ≤ 8) (h59 : b 14 ≤ 7) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 35) (h75 : b 18 ≤ 3) (h77 : C 19 ≤ 42)
    (h80 : 46 ≤ C 20) (h81 : C 20 ≤ 46) (h82 : 1 ≤ b 20) (h83 : b 20 ≤ 1) (h85 : C 21 ≤ 51) (h102 : 4 ≤ C 4)
    (h106 : 4 ≤ b 4) (h108 : 12 ≤ C 8) (h131 : 38 ≤ C 18) (h148 : 9 ≤ C 7) (h469 : 6 ≤ b 14) (h484 : 3 ≤ b 17)
    (h487 : 2 ≤ b 18) (h500 : 8 ≤ b 8) (h507 : 7 ≤ b 7) : False := by
  rcases a6 (C 7) h148 h29 with hcase | hcase
  · exact N8 (R:=R) h35 h69 h75 h77 h80 h82 h83 h85 h108 h131 h484 h487 h500 hcase
  · exact N9 (R:=R) h1 h13 h19 h31 h33 h59 h61 h81 h102 h106 h469 h507 hcase

theorem N6 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4)
    (h19 : b 4 ≤ 4) (h23 : b 5 ≤ 5) (h25 : C 6 ≤ 8) (h27 : b 6 ≤ 6) (h29 : C 7 ≤ 10) (h31 : b 7 ≤ 7)
    (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8) (h37 : C 9 ≤ 15) (h42 : 1 ≤ b 10) (h45 : C 11 ≤ 20) (h49 : C 12 ≤ 22)
    (h51 : b 12 ≤ 9) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 7) (h61 : C 15 ≤ 30) (h65 : C 16 ≤ 33)
    (h69 : C 17 ≤ 35) (h73 : C 18 ≤ 39) (h75 : b 18 ≤ 3) (h77 : C 19 ≤ 42) (h80 : 46 ≤ C 20) (h81 : C 20 ≤ 46)
    (h82 : 1 ≤ b 20) (h83 : b 20 ≤ 1) (h85 : C 21 ≤ 51) (h98 : 1 ≤ C 2) (h100 : 2 ≤ b 2) (h102 : 4 ≤ C 4)
    (h106 : 4 ≤ b 4) (h108 : 12 ≤ C 8) (h131 : 38 ≤ C 18) (h138 : 3 ≤ b 5) (h144 : 7 ≤ C 6) (h148 : 9 ≤ C 7)
    (branchEq : C 5 = 6) : False := by
  have h400 : 6 ≤ C 5 := branchEq.ge
  have h401 : C 5 ≤ 6 := branchEq.le
  have h406 : b 5 ≠ 3 := R.capNe (x:=5) (v:=3) h9 h33 h400
  have h407 : b 5 ≠ 4 := R.capNe (x:=5) (v:=4) h5 h37 h400
  have h408 : 5 ≤ b 5 := a12 (b 5) h138 h406 h407
  have h409 : b 5 = 5 := le_antisymm h23 h408
  have h410 : 17 ≤ C 10 := R.capLoRight (x:=5) (v:=5) h409 h400 h1
  have h411 : b 10 ≠ 2 := R.capNe (x:=10) (v:=2) h33 h49 h410
  have h412 : b 10 ≠ 3 := R.capNe (x:=10) (v:=3) h29 h53 h410
  have h413 : b 10 ≠ 4 := R.capNe (x:=10) (v:=4) h25 h57 h410
  have h414 : b 10 ≠ 5 := R.capNe (x:=10) (v:=5) h401 h61 h410
  have h415 : b 10 ≠ 6 := R.capNe (x:=10) (v:=6) h17 h65 h410
  have h416 : b 10 ≠ 7 := R.capNe (x:=10) (v:=7) h13 h69 h410
  have h417 : b 10 ≠ 8 := R.capNe (x:=10) (v:=8) h9 h73 h410
  have h418 : b 10 ≠ 9 := R.capNe (x:=10) (v:=9) h5 h77 h410
  have h421 : b 10 ≠ 1 := R.winNeY (x:=5) (y:=10) (v:=1) h408 h23 h45 h410 h400 h17
  have h422 : 10 ≤ b 10 := a13 (b 10) h42 h421 h411 h412 h413 h414 h415 h416 h417 h418
  have h436 : 9 ≤ b 9 := R.lipLoBack (x:=9) h422
  have h445 : 9 ≤ b 11 := R.lipLoForward (x:=10) h422
  have h454 : 8 ≤ b 12 := R.lipLoForward (x:=11) h445
  have h462 : 7 ≤ b 13 := R.lipLoForward (x:=12) h454
  have h469 : 6 ≤ b 14 := R.lipLoForward (x:=13) h462
  have h475 : 5 ≤ b 15 := R.lipLoForward (x:=14) h469
  have h480 : 4 ≤ b 16 := R.lipLoForward (x:=15) h475
  have h484 : 3 ≤ b 17 := R.lipLoForward (x:=16) h480
  have h487 : 2 ≤ b 18 := R.lipLoForward (x:=17) h484
  have h500 : 8 ≤ b 8 := R.lipLoBack (x:=8) h436
  have h507 : 7 ≤ b 7 := R.lipLoBack (x:=7) h500
  have h515 : 6 ≤ b 6 := R.lipLoBack (x:=6) h507
  rcases a9 (C 6) h144 h25 with hcase | hcase
  · exact N7 (R:=R) h1 h13 h19 h29 h31 h33 h35 h59 h61 h69 h75 h77 h80 h81 h82 h83 h85 h102 h106 h108 h131 h148 h469 h484 h487 h500 h507
  · exact N10 (R:=R) h1 h5 h11 h17 h27 h51 h53 h81 h98 h100 h454 h515 hcase

theorem N5 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4)
    (h27 : b 6 ≤ 6) (h29 : C 7 ≤ 10) (h33 : C 8 ≤ 12) (h37 : C 9 ≤ 15) (h41 : C 10 ≤ 18) (h45 : C 11 ≤ 20)
    (h50 : 1 ≤ b 12) (h51 : b 12 ≤ 9) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h65 : C 16 ≤ 33)
    (h69 : C 17 ≤ 35) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 46) (h98 : 1 ≤ C 2) (h100 : 2 ≤ b 2)
    (h141 : 2 ≤ b 6) (h219 : C 5 ≤ 5) (branchEq : C 6 = 8) : False := by
  have h375 : 8 ≤ C 6 := branchEq.ge
  have h376 : C 6 ≤ 8 := branchEq.le
  have h381 : b 6 ≠ 2 := R.capNe (x:=6) (v:=2) h17 h33 h375
  have h382 : b 6 ≠ 3 := R.capNe (x:=6) (v:=3) h13 h37 h375
  have h383 : b 6 ≠ 4 := R.capNe (x:=6) (v:=4) h9 h41 h375
  have h384 : b 6 ≠ 5 := R.capNe (x:=6) (v:=5) h5 h45 h375
  have h385 : 6 ≤ b 6 := a7 (b 6) h141 h381 h382 h383 h384
  have h386 : b 6 = 6 := le_antisymm h27 h385
  have h387 : 22 ≤ C 12 := R.capLoRight (x:=6) (v:=6) h386 h375 h1
  have h388 : b 12 ≠ 1 := R.capNe (x:=12) (v:=1) h45 h53 h387
  have h389 : b 12 ≠ 2 := R.capNe (x:=12) (v:=2) h41 h57 h387
  have h390 : b 12 ≠ 3 := R.capNe (x:=12) (v:=3) h37 h61 h387
  have h391 : b 12 ≠ 4 := R.capNe (x:=12) (v:=4) h33 h65 h387
  have h392 : b 12 ≠ 5 := R.capNe (x:=12) (v:=5) h29 h69 h387
  have h393 : b 12 ≠ 6 := R.capNe (x:=12) (v:=6) h376 h73 h387
  have h394 : b 12 ≠ 7 := R.capNe (x:=12) (v:=7) h219 h77 h387
  have h395 : b 12 ≠ 8 := R.capNe (x:=12) (v:=8) h17 h81 h387
  have h396 : 9 ≤ b 12 := a8 (b 12) h50 h388 h389 h390 h391 h392 h393 h394 h395
  have h399 : False := R.winFalse (x:=2) (y:=12) h100 h11 h396 h51 h53 h387 h98 h5
  exact h399

theorem N4 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h37 : C 9 ≤ 15) (h41 : C 10 ≤ 18) (h45 : C 11 ≤ 20)
    (h49 : C 12 ≤ 22) (h65 : C 16 ≤ 33) (h69 : C 17 ≤ 35) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 46)
    (h246 : 7 ≤ b 7) (h278 : 2 ≤ b 14) (h309 : b 14 ≤ 6) (branchEq : C 7 = 10) : False := by
  have h358 : 10 ≤ C 7 := branchEq.ge
  have h366 : b 7 = 7 := le_antisymm h31 h246
  have h367 : 27 ≤ C 14 := R.capLoRight (x:=7) (v:=7) h366 h358 h1
  have h369 : b 14 ≠ 2 := R.capNe (x:=14) (v:=2) h49 h65 h367
  have h370 : b 14 ≠ 3 := R.capNe (x:=14) (v:=3) h45 h69 h367
  have h371 : b 14 ≠ 4 := R.capNe (x:=14) (v:=4) h41 h73 h367
  have h372 : b 14 ≠ 5 := R.capNe (x:=14) (v:=5) h37 h77 h367
  have h373 : b 14 ≠ 6 := R.capNe (x:=14) (v:=6) h33 h81 h367
  have h374 : False := a3 (b 14) h278 h309 h369 h370 h371 h372 h373
  exact h374

theorem N3 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h35 : b 8 ≤ 8) (h49 : C 12 ≤ 22) (h69 : C 17 ≤ 35) (h75 : b 18 ≤ 3) (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19)
    (h79 : b 19 ≤ 2) (h81 : C 20 ≤ 46) (h85 : C 21 ≤ 51) (h108 : 12 ≤ C 8) (h115 : 42 ≤ C 19) (h131 : 38 ≤ C 18)
    (h232 : 8 ≤ b 8) (h234 : 32 ≤ C 16) (h235 : b 16 ≠ 3) (h239 : 2 ≤ b 16) (h298 : b 16 ≤ 4) (branchEq : C 7 = 9) : False := by
  have h318 : C 7 ≤ 9 := branchEq.le
  have h329 : b 16 ≠ 2 := R.winNeY (x:=8) (y:=16) (v:=2) h232 h35 h69 h234 h108 h318
  have h330 : 4 ≤ b 16 := a0 (b 16) h239 h329 h235
  have h331 : b 18 ≠ 3 := R.winNeY (x:=8) (y:=18) (v:=3) h232 h35 h77 h131 h108 h318
  have h332 : b 18 ≤ 2 := a1 (b 18) h75 h331
  have h337 : 3 ≤ b 17 := R.lipLoForward (x:=16) h330
  have h340 : 2 ≤ b 18 := R.lipLoForward (x:=17) h337
  have h342 : b 17 ≤ 3 := R.lipHiBack (x:=17) h332
  have h344 : b 16 = 4 := le_antisymm h298 h330
  have h345 : C 16 ≤ 32 := R.capHi (x:=16) (v:=4) h344 h49 h81
  have h348 : b 18 = 2 := le_antisymm h332 h340
  have h349 : C 18 ≤ 38 := R.capHi (x:=18) (v:=2) h348 h345 h81
  have h350 : b 19 ≠ 1 := R.capNe (x:=19) (v:=1) h349 h81 h115
  have h351 : 2 ≤ b 19 := a2 (b 19) h78 h350
  have h352 : b 19 = 2 := le_antisymm h79 h351
  have h353 : 35 ≤ C 17 := R.capLoLeft (x:=19) (v:=2) h352 h115 h85
  have h357 : False := R.winFalse (x:=8) (y:=17) h232 h35 h337 h342 h349 h353 h108 h318
  exact h357

theorem N2 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h27 : b 6 ≤ 6) (h29 : C 7 ≤ 10) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8)
    (h37 : C 9 ≤ 15) (h41 : C 10 ≤ 18) (h45 : C 11 ≤ 20) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h65 : C 16 ≤ 33)
    (h66 : 1 ≤ b 16) (h67 : b 16 ≤ 5) (h69 : C 17 ≤ 35) (h73 : C 18 ≤ 39) (h75 : b 18 ≤ 3) (h77 : C 19 ≤ 42)
    (h78 : 1 ≤ b 19) (h79 : b 19 ≤ 2) (h81 : C 20 ≤ 46) (h85 : C 21 ≤ 51) (h108 : 12 ≤ C 8) (h109 : b 8 ≠ 3)
    (h110 : b 8 ≠ 4) (h111 : b 8 ≠ 5) (h112 : b 8 ≠ 6) (h113 : b 8 ≠ 7) (h115 : 42 ≤ C 19) (h122 : 2 ≤ b 8)
    (h131 : 38 ≤ C 18) (h148 : 9 ≤ C 7) (h219 : C 5 ≤ 5) (branchEq : C 6 = 7) : False := by
  have h225 : 7 ≤ C 6 := branchEq.ge
  have h226 : C 6 ≤ 7 := branchEq.le
  have h231 : b 8 ≠ 2 := R.capNe (x:=8) (v:=2) h226 h41 h108
  have h232 : 8 ≤ b 8 := a4 (b 8) h122 h231 h109 h110 h111 h112 h113
  have h233 : b 8 = 8 := le_antisymm h35 h232
  have h234 : 32 ≤ C 16 := R.capLoRight (x:=8) (v:=8) h233 h108 h1
  have h235 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h53 h77 h234
  have h238 : b 16 ≠ 1 := R.winNeY (x:=8) (y:=16) (v:=1) h232 h35 h69 h234 h108 h29
  have h239 : 2 ≤ b 16 := a2 (b 16) h66 h238
  have h246 : 7 ≤ b 7 := R.lipLoBack (x:=7) h232
  have h253 : 7 ≤ b 9 := R.lipLoForward (x:=8) h232
  have h260 : 6 ≤ b 10 := R.lipLoForward (x:=9) h253
  have h266 : 5 ≤ b 11 := R.lipLoForward (x:=10) h260
  have h271 : 4 ≤ b 12 := R.lipLoForward (x:=11) h266
  have h275 : 3 ≤ b 13 := R.lipLoForward (x:=12) h271
  have h278 : 2 ≤ b 14 := R.lipLoForward (x:=13) h275
  have h290 : 6 ≤ b 6 := R.lipLoBack (x:=6) h246
  have h297 : b 16 ≠ 5 := R.winNeY (x:=6) (y:=16) (v:=5) h290 h27 h69 h234 h225 h219
  have h298 : b 16 ≤ 4 := a5 (b 16) h67 h297
  have h304 : b 15 ≤ 5 := R.lipHiBack (x:=15) h298
  have h309 : b 14 ≤ 6 := R.lipHiBack (x:=14) h304
  rcases a6 (C 7) h148 h29 with hcase | hcase
  · exact N3 (R:=R) h35 h49 h69 h75 h77 h78 h79 h81 h85 h108 h115 h131 h232 h234 h235 h239 h298 hcase
  · exact N4 (R:=R) h1 h31 h33 h37 h41 h45 h49 h65 h69 h73 h77 h81 h246 h278 h309 hcase

theorem N1 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h5 : C 1 ≤ 0) (h9 : C 2 ≤ 1) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4)
    (h25 : C 6 ≤ 8) (h27 : b 6 ≤ 6) (h29 : C 7 ≤ 10) (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8)
    (h37 : C 9 ≤ 15) (h41 : C 10 ≤ 18) (h45 : C 11 ≤ 20) (h49 : C 12 ≤ 22) (h50 : 1 ≤ b 12) (h51 : b 12 ≤ 9)
    (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h65 : C 16 ≤ 33) (h66 : 1 ≤ b 16) (h67 : b 16 ≤ 5)
    (h69 : C 17 ≤ 35) (h73 : C 18 ≤ 39) (h75 : b 18 ≤ 3) (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19) (h79 : b 19 ≤ 2)
    (h81 : C 20 ≤ 46) (h85 : C 21 ≤ 51) (h98 : 1 ≤ C 2) (h100 : 2 ≤ b 2) (h108 : 12 ≤ C 8) (h109 : b 8 ≠ 3)
    (h110 : b 8 ≠ 4) (h111 : b 8 ≠ 5) (h112 : b 8 ≠ 6) (h113 : b 8 ≠ 7) (h115 : 42 ≤ C 19) (h122 : 2 ≤ b 8)
    (h131 : 38 ≤ C 18) (h141 : 2 ≤ b 6) (h144 : 7 ≤ C 6) (h148 : 9 ≤ C 7) (branchEq : C 5 = 5) : False := by
  have h219 : C 5 ≤ 5 := branchEq.le
  rcases a9 (C 6) h144 h25 with hcase | hcase
  · exact N2 (R:=R) h1 h27 h29 h31 h33 h35 h37 h41 h45 h49 h53 h65 h66 h67 h69 h73 h75 h77 h78 h79 h81 h85 h108 h109 h110 h111 h112 h113 h115 h122 h131 h148 h219 hcase
  · exact N5 (R:=R) h1 h5 h9 h11 h13 h17 h27 h29 h33 h37 h41 h45 h50 h51 h53 h57 h61 h65 h69 h73 h77 h81 h98 h100 h141 h219 hcase

theorem N0 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 21 C b)
    (h1 : C 0 ≤ 0) (h4 : 0 ≤ C 1) (h5 : C 1 ≤ 0) (h6 : 1 ≤ b 1) (h7 : b 1 ≤ 1) (h9 : C 2 ≤ 1)
    (h10 : 1 ≤ b 2) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h18 : 1 ≤ b 4)
    (h19 : b 4 ≤ 4) (h21 : C 5 ≤ 6) (h23 : b 5 ≤ 5) (h25 : C 6 ≤ 8) (h27 : b 6 ≤ 6) (h29 : C 7 ≤ 10)
    (h31 : b 7 ≤ 7) (h33 : C 8 ≤ 12) (h34 : 1 ≤ b 8) (h35 : b 8 ≤ 8) (h37 : C 9 ≤ 15) (h41 : C 10 ≤ 18)
    (h42 : 1 ≤ b 10) (h45 : C 11 ≤ 20) (h49 : C 12 ≤ 22) (h50 : 1 ≤ b 12) (h51 : b 12 ≤ 9) (h53 : C 13 ≤ 24)
    (h57 : C 14 ≤ 27) (h59 : b 14 ≤ 7) (h61 : C 15 ≤ 30) (h65 : C 16 ≤ 33) (h66 : 1 ≤ b 16) (h67 : b 16 ≤ 5)
    (h69 : C 17 ≤ 35) (h73 : C 18 ≤ 39) (h75 : b 18 ≤ 3) (h77 : C 19 ≤ 42) (h78 : 1 ≤ b 19) (h79 : b 19 ≤ 2)
    (h80 : 46 ≤ C 20) (h81 : C 20 ≤ 46) (h82 : 1 ≤ b 20) (h83 : b 20 ≤ 1) (h85 : C 21 ≤ 51) : False := by
  have h97 : b 1 = 1 := le_antisymm h7 h6
  have h98 : 1 ≤ C 2 := R.capLoRight (x:=1) (v:=1) h97 h4 h1
  have h99 : b 2 ≠ 1 := R.capNe (x:=2) (v:=1) h5 h13 h98
  have h100 : 2 ≤ b 2 := a2 (b 2) h10 h99
  have h101 : b 2 = 2 := le_antisymm h11 h100
  have h102 : 4 ≤ C 4 := R.capLoRight (x:=2) (v:=2) h101 h98 h1
  have h103 : b 4 ≠ 1 := R.capNe (x:=4) (v:=1) h13 h21 h102
  have h104 : b 4 ≠ 2 := R.capNe (x:=4) (v:=2) h9 h25 h102
  have h105 : b 4 ≠ 3 := R.capNe (x:=4) (v:=3) h5 h29 h102
  have h106 : 4 ≤ b 4 := a14 (b 4) h18 h103 h104 h105
  have h107 : b 4 = 4 := le_antisymm h19 h106
  have h108 : 12 ≤ C 8 := R.capLoRight (x:=4) (v:=4) h107 h102 h1
  have h109 : b 8 ≠ 3 := R.capNe (x:=8) (v:=3) h21 h45 h108
  have h110 : b 8 ≠ 4 := R.capNe (x:=8) (v:=4) h17 h49 h108
  have h111 : b 8 ≠ 5 := R.capNe (x:=8) (v:=5) h13 h53 h108
  have h112 : b 8 ≠ 6 := R.capNe (x:=8) (v:=6) h9 h57 h108
  have h113 : b 8 ≠ 7 := R.capNe (x:=8) (v:=7) h5 h61 h108
  have h114 : b 20 = 1 := le_antisymm h83 h82
  have h115 : 42 ≤ C 19 := R.capLoLeft (x:=20) (v:=1) h114 h80 h85
  have h116 : 2 ≤ C 3 := R.winLoNext (x:=1) (y:=2) h6 h7 h100 h11 h98 h4 h1
  have h117 : 5 ≤ C 5 := R.winLoNext (x:=1) (y:=4) h6 h7 h106 h19 h102 h4 h1
  have h121 : b 8 ≠ 1 := R.winNeY (x:=4) (y:=8) (v:=1) h106 h19 h37 h108 h102 h13
  have h122 : 2 ≤ b 8 := a2 (b 8) h34 h121
  have h131 : 38 ≤ C 18 := R.winLoPrev (x:=19) (y:=20) h78 h79 h82 h83 h85 h80 h115
  have h135 : 3 ≤ b 3 := R.lipLoBack (x:=3) h106
  have h138 : 3 ≤ b 5 := R.lipLoForward (x:=4) h106
  have h141 : 2 ≤ b 6 := R.lipLoForward (x:=5) h138
  have h143 : b 3 = 3 := le_antisymm h15 h135
  have h144 : 7 ≤ C 6 := R.capLoRight (x:=3) (v:=3) h143 h116 h1
  have h148 : 9 ≤ C 7 := R.curvLo (x:=7) h144 h108
  rcases a15 (C 5) h117 h21 with hcase | hcase
  · exact N1 (R:=R) h1 h5 h9 h11 h13 h17 h25 h27 h29 h31 h33 h35 h37 h41 h45 h49 h50 h51 h53 h57 h61 h65 h66 h67 h69 h73 h75 h77 h78 h79 h81 h85 h98 h100 h108 h109 h110 h111 h112 h113 h115 h122 h131 h141 h144 h148 hcase
  · exact N6 (R:=R) h1 h5 h9 h11 h13 h17 h19 h23 h25 h27 h29 h31 h33 h35 h37 h42 h45 h49 h51 h53 h57 h59 h61 h65 h69 h73 h75 h77 h80 h81 h82 h83 h85 h98 h100 h102 h106 h108 h131 h138 h144 h148 hcase

end OddIntervalColoring.Replay21H51
