import Dec2026Bounds.OddIntervalColoring.Replay45H135Bounds
import Dec2026Bounds.OddIntervalColoring.Replay45H135Block11


namespace OddIntervalColoring.Replay45H135

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N197 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h23067 : b 16 ≤ 4)
    (h23081 : b 18 ≤ 6) (h23247 : b 13 ≤ 6) (h23258 : b 12 ≤ 7) (h23269 : b 11 ≤ 8) (h23569 : 7 ≤ b 11) (branchEq : C 11 = 18) : False := by
  have h23594 : 18 ≤ C 11 := branchEq.ge
  rcases a17 (b 11) h23569 h23269 with hcase | hcase
  · exact N198 (R:=R) h77 h81 h3004 h3560 h3586 h23067 h23247 h23258 hcase
  · exact N199 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3587 h23081 h23594 hcase

theorem N196 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25)
    (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h196 : 1 ≤ C 2)
    (h198 : 2 ≤ b 2) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h21368 : 15 ≤ C 10)
    (h21370 : C 11 ≤ 19) (h23067 : b 16 ≤ 4) (h23081 : b 18 ≤ 6) (h23247 : b 13 ≤ 6) (h23258 : b 12 ≤ 7) (h23269 : b 11 ≤ 8)
    (branchEq : b 10 = 7) : False := by
  have h23529 : 7 ≤ b 10 := branchEq.ge
  have h23530 : b 10 ≤ 7 := branchEq.le
  have h23531 : 6 ≤ b 11 := R.lipLoForward (x:=10) h23529
  have h23561 : 18 ≤ C 11 := R.winLoNext (x:=2) (y:=10) h198 h11 h23529 h23530 h21368 h196 h5
  have h23568 : b 11 ≠ 6 := R.capNe (x:=11) (v:=6) h3004 h69 h23561
  have h23569 : 7 ≤ b 11 := a20 (b 11) h23531 h23568
  rcases a21 (C 11) h23561 h21370 with hcase | hcase
  · exact N197 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3004 h3560 h3586 h3587 h23067 h23081 h23247 h23258 h23269 h23569 hcase
  · exact N200 (R:=R) h13 h17 h73 h77 h23269 h23569 hcase

theorem N195 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3587 : C 16 ≤ 32) (h23081 : b 18 ≤ 6) (h23395 : 7 ≤ b 11) (h23396 : b 11 ≤ 7) (branchEq : C 11 = 18) : False := by
  have h23508 : 18 ≤ C 11 := branchEq.ge
  have h23520 : b 11 = 7 := le_antisymm h23396 h23395
  have h23521 : 39 ≤ C 18 := R.capLoRight (x:=11) (v:=7) h23520 h23508 h17
  have h23522 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h23521
  have h23523 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h23521
  have h23524 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h23521
  have h23525 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h23521
  have h23526 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h23521
  have h23527 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h23521
  have h23528 : False := a14 (b 18) h74 h23081 h23522 h23523 h23524 h23525 h23526 h23527
  exact h23528

theorem N194 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h53 : C 13 ≤ 25) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h3084 : 25 ≤ C 14) (h3091 : 28 ≤ C 15) (h3575 : 2 ≤ b 16)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h21368 : 15 ≤ C 10) (h21369 : C 10 ≤ 15) (h23067 : b 16 ≤ 4) (h23081 : b 18 ≤ 6)
    (h23225 : b 15 ≤ 4) (h23301 : 4 ≤ b 14) (h23304 : 3 ≤ b 15) (branchEq : C 11 = 17) : False := by
  have h23418 : C 11 ≤ 17 := branchEq.le
  have h23419 : C 12 ≤ 21 := R.curvHiRight (x:=11) h23418 h21368
  have h23431 : b 15 ≠ 4 := R.capNe (x:=15) (v:=4) h23418 h77 h3091
  have h23432 : b 15 ≤ 3 := a10 (b 15) h23225 h23431
  have h23433 : b 15 = 3 := le_antisymm h23432 h23304
  have h23434 : C 15 ≤ 28 := R.capHi (x:=15) (v:=3) h23433 h23419 h73
  have h23435 : 38 ≤ C 18 := R.capLoRight (x:=15) (v:=3) h23433 h3091 h23419
  have h23436 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h23419 h81 h3586
  have h23437 : b 16 ≤ 3 := a10 (b 16) h23067 h23436
  have h23438 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h23435
  have h23439 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h23434 h85 h23435
  have h23440 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h23419 h97 h23435
  have h23441 : b 18 ≤ 5 := a11 (b 18) h23081 h23440
  have h23455 : b 18 ≠ 1 := R.winNeY (x:=16) (y:=18) (v:=1) h3575 h23437 h77 h23435 h3586 h23434
  have h23456 : 4 ≤ b 18 := a12 (b 18) h74 h23455 h23438 h23439
  have h23461 : b 14 ≤ 4 := R.lipHiBack (x:=14) h23432
  have h23492 : b 14 = 4 := le_antisymm h23461 h23301
  have h23493 : C 14 ≤ 25 := R.capHi (x:=14) (v:=4) h23492 h21369 h73
  have h23494 : 39 ≤ C 18 := R.capLoRight (x:=14) (v:=4) h23492 h3084 h21369
  have h23505 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h23493 h89 h23494
  have h23506 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h23494
  have h23507 : False := a13 (b 18) h23456 h23441 h23505 h23506
  exact h23507

theorem N193 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h3084 : 25 ≤ C 14) (h3091 : 28 ≤ C 15) (h3132 : 17 ≤ C 11) (h3575 : 2 ≤ b 16)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h21368 : 15 ≤ C 10) (h21369 : C 10 ≤ 15) (h23067 : b 16 ≤ 4) (h23081 : b 18 ≤ 6)
    (h23225 : b 15 ≤ 4) (h23301 : 4 ≤ b 14) (h23304 : 3 ≤ b 15) (branchEq : b 11 = 7) : False := by
  have h23395 : 7 ≤ b 11 := branchEq.ge
  have h23396 : b 11 ≤ 7 := branchEq.le
  have h23407 : b 11 = 7 := le_antisymm h23396 h23395
  have h23408 : C 11 ≤ 18 := R.capHi (x:=11) (v:=7) h23407 h17 h73
  rcases a15 (C 11) h3132 h23408 with hcase | hcase
  · exact N194 (R:=R) h53 h73 h74 h77 h81 h85 h89 h93 h97 h3084 h3091 h3575 h3586 h3587 h21368 h21369 h23067 h23081 h23225 h23301 h23304 hcase
  · exact N195 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3587 h23081 h23395 h23396 hcase

theorem N192 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h23067 : b 16 ≤ 4)
    (h23247 : b 13 ≤ 6) (h23258 : b 12 ≤ 7) (branchEq : b 11 = 8) : False := by
  have h23355 : 8 ≤ b 11 := branchEq.ge
  have h23357 : 7 ≤ b 12 := R.lipLoForward (x:=11) h23355
  have h23359 : 6 ≤ b 13 := R.lipLoForward (x:=12) h23357
  have h23361 : 5 ≤ b 14 := R.lipLoForward (x:=13) h23359
  have h23363 : 4 ≤ b 15 := R.lipLoForward (x:=14) h23361
  have h23365 : 3 ≤ b 16 := R.lipLoForward (x:=15) h23363
  have h23382 : b 12 = 7 := le_antisymm h23258 h23357
  have h23383 : C 12 ≤ 20 := R.capHi (x:=12) (v:=7) h23382 h3004 h77
  have h23385 : b 13 = 6 := le_antisymm h23247 h23359
  have h23386 : C 13 ≤ 22 := R.capHi (x:=13) (v:=6) h23385 h3560 h77
  have h23392 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h23386 h77 h3586
  have h23393 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h23383 h81 h3586
  have h23394 : False := a9 (b 16) h23365 h23067 h23392 h23393
  exact h23394

theorem N191 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h3004 : C 5 ≤ 5) (h3084 : 25 ≤ C 14) (h3091 : 28 ≤ C 15) (h3132 : 17 ≤ C 11)
    (h3560 : C 7 ≤ 9) (h3575 : 2 ≤ b 16) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h21368 : 15 ≤ C 10) (h21369 : C 10 ≤ 15)
    (h23067 : b 16 ≤ 4) (h23081 : b 18 ≤ 6) (h23225 : b 15 ≤ 4) (h23247 : b 13 ≤ 6) (h23258 : b 12 ≤ 7) (h23269 : b 11 ≤ 8)
    (branchEq : b 10 = 8) : False := by
  have h23290 : 8 ≤ b 10 := branchEq.ge
  have h23292 : 7 ≤ b 11 := R.lipLoForward (x:=10) h23290
  have h23295 : 6 ≤ b 12 := R.lipLoForward (x:=11) h23292
  have h23298 : 5 ≤ b 13 := R.lipLoForward (x:=12) h23295
  have h23301 : 4 ≤ b 14 := R.lipLoForward (x:=13) h23298
  have h23304 : 3 ≤ b 15 := R.lipLoForward (x:=14) h23301
  rcases a17 (b 11) h23292 h23269 with hcase | hcase
  · exact N192 (R:=R) h77 h81 h3004 h3560 h3586 h23067 h23247 h23258 hcase
  · exact N193 (R:=R) h17 h49 h53 h57 h61 h69 h73 h74 h77 h81 h85 h89 h93 h97 h3084 h3091 h3132 h3575 h3586 h3587 h21368 h21369 h23067 h23081 h23225 h23301 h23304 hcase

theorem N190 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h33 : C 8 ≤ 12) (h35 : b 8 ≤ 8)
    (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h70 : 1 ≤ b 17)
    (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h101 : C 25 ≤ 60) (h196 : 1 ≤ C 2) (h198 : 2 ≤ b 2) (h206 : 12 ≤ C 8)
    (h3004 : C 5 ≤ 5) (h3010 : 8 ≤ b 8) (h3013 : b 16 ≠ 8) (h3014 : b 16 ≠ 9) (h3015 : b 16 ≠ 10) (h3016 : b 16 ≠ 11)
    (h3017 : b 16 ≠ 12) (h3018 : b 16 ≠ 13) (h3019 : b 16 ≠ 14) (h3063 : 6 ≤ b 10) (h3069 : 5 ≤ b 11) (h3074 : 4 ≤ b 12)
    (h3084 : 25 ≤ C 14) (h3091 : 28 ≤ C 15) (h3111 : 20 ≤ C 12) (h3132 : 17 ≤ C 11) (h3546 : C 6 ≤ 7) (h3560 : C 7 ≤ 9)
    (h3575 : 2 ≤ b 16) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h21358 : b 16 ≠ 6) (h21359 : b 16 ≠ 7) (h21368 : 15 ≤ C 10)
    (h21369 : C 10 ≤ 15) (h21370 : C 11 ≤ 19) (h21379 : b 15 ≠ 5) (h21380 : b 16 ≠ 5) (branchEq : b 9 = 7) : False := by
  have h23046 : b 9 ≤ 7 := branchEq.le
  have h23047 : b 10 ≤ 8 := R.lipHiForward (x:=9) h23046
  have h23050 : b 11 ≤ 9 := R.lipHiForward (x:=10) h23047
  have h23053 : b 12 ≤ 10 := R.lipHiForward (x:=11) h23050
  have h23056 : b 13 ≤ 11 := R.lipHiForward (x:=12) h23053
  have h23059 : b 14 ≤ 12 := R.lipHiForward (x:=13) h23056
  have h23062 : b 15 ≤ 13 := R.lipHiForward (x:=14) h23059
  have h23065 : b 16 ≤ 14 := R.lipHiForward (x:=15) h23062
  have h23067 : b 16 ≤ 4 := a16 (b 16) h23065 h21380 h21358 h21359 h3013 h3014 h3015 h3016 h3017 h3018 h3019
  have h23068 : b 17 ≤ 5 := R.lipHiForward (x:=16) h23067
  have h23081 : b 18 ≤ 6 := R.lipHiForward (x:=17) h23068
  have h23217 : b 15 ≤ 5 := R.lipHiBack (x:=15) h23067
  have h23225 : b 15 ≤ 4 := a5 (b 15) h23217 h21379
  have h23233 : b 14 ≤ 5 := R.lipHiBack (x:=14) h23225
  have h23247 : b 13 ≤ 6 := R.lipHiBack (x:=13) h23233
  have h23258 : b 12 ≤ 7 := R.lipHiBack (x:=12) h23247
  have h23269 : b 11 ≤ 8 := R.lipHiBack (x:=11) h23258
  rcases a33 (b 10) h3063 h23047 with hcase | hcase | hcase
  · exact N191 (R:=R) h17 h49 h53 h57 h61 h69 h73 h74 h77 h81 h85 h89 h93 h97 h3004 h3084 h3091 h3132 h3560 h3575 h3586 h3587 h21368 h21369 h23067 h23081 h23225 h23247 h23258 h23269 hcase
  · exact N196 (R:=R) h5 h11 h13 h17 h49 h53 h57 h61 h69 h73 h74 h77 h81 h85 h89 h93 h97 h196 h198 h3004 h3560 h3586 h3587 h21368 h21370 h23067 h23081 h23247 h23258 h23269 hcase
  · exact N201 (R:=R) h17 h33 h35 h49 h53 h57 h61 h69 h70 h73 h74 h77 h81 h85 h89 h93 h97 h101 h206 h3004 h3010 h3069 h3074 h3091 h3111 h3132 h3546 h3560 h3575 h3586 h3587 h21368 h21370 h23067 h23081 h23225 hcase

theorem N189 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h73 : C 18 ≤ 39) (h77 : C 19 ≤ 42) (h22589 : b 11 ≤ 8) (h22921 : 7 ≤ b 11)
    (branchEq : C 11 = 19) : False := by
  have h23030 : 19 ≤ C 11 := branchEq.ge
  have h23042 : b 11 ≠ 8 := R.capNe (x:=11) (v:=8) h13 h77 h23030
  have h23043 : b 11 ≠ 7 := R.capNe (x:=11) (v:=7) h17 h73 h23030
  have h23044 : False := a19 (b 11) h22921 h22589 h23043 h23042
  exact h23044

theorem N188 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3587 : C 16 ≤ 32) (h22396 : b 18 ≤ 6) (h22946 : 18 ≤ C 11) (branchEq : b 11 = 7) : False := by
  have h23009 : 7 ≤ b 11 := branchEq.ge
  have h23010 : b 11 ≤ 7 := branchEq.le
  have h23021 : b 11 = 7 := le_antisymm h23010 h23009
  have h23022 : 39 ≤ C 18 := R.capLoRight (x:=11) (v:=7) h23021 h22946 h17
  have h23023 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h23022
  have h23024 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h23022
  have h23025 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h23022
  have h23026 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h23022
  have h23027 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h23022
  have h23028 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h23022
  have h23029 : False := a14 (b 18) h74 h22396 h23023 h23024 h23025 h23026 h23027 h23028
  exact h23029

theorem N187 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h22382 : b 16 ≤ 4)
    (h22564 : b 13 ≤ 6) (h22576 : b 12 ≤ 7) (branchEq : b 11 = 8) : False := by
  have h22966 : 8 ≤ b 11 := branchEq.ge
  have h22968 : 7 ≤ b 12 := R.lipLoForward (x:=11) h22966
  have h22970 : 6 ≤ b 13 := R.lipLoForward (x:=12) h22968
  have h22972 : 5 ≤ b 14 := R.lipLoForward (x:=13) h22970
  have h22974 : 4 ≤ b 15 := R.lipLoForward (x:=14) h22972
  have h22976 : 3 ≤ b 16 := R.lipLoForward (x:=15) h22974
  have h22998 : b 12 = 7 := le_antisymm h22576 h22968
  have h22999 : C 12 ≤ 20 := R.capHi (x:=12) (v:=7) h22998 h3004 h77
  have h23000 : b 13 = 6 := le_antisymm h22564 h22970
  have h23001 : C 13 ≤ 22 := R.capHi (x:=13) (v:=6) h23000 h3560 h77
  have h23006 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h23001 h77 h3586
  have h23007 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h22999 h81 h3586
  have h23008 : False := a9 (b 16) h22976 h22382 h23006 h23007
  exact h23008

theorem N186 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h22382 : b 16 ≤ 4)
    (h22396 : b 18 ≤ 6) (h22564 : b 13 ≤ 6) (h22576 : b 12 ≤ 7) (h22589 : b 11 ≤ 8) (h22921 : 7 ≤ b 11) (branchEq : C 11 = 18) : False := by
  have h22946 : 18 ≤ C 11 := branchEq.ge
  rcases a17 (b 11) h22921 h22589 with hcase | hcase
  · exact N187 (R:=R) h77 h81 h3004 h3560 h3586 h22382 h22564 h22576 hcase
  · exact N188 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3587 h22396 h22946 hcase

theorem N185 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h5 : C 1 ≤ 0) (h11 : b 2 ≤ 2) (h13 : C 3 ≤ 2) (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25)
    (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h196 : 1 ≤ C 2)
    (h198 : 2 ≤ b 2) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h21368 : 15 ≤ C 10)
    (h21370 : C 11 ≤ 19) (h22360 : 6 ≤ b 11) (h22382 : b 16 ≤ 4) (h22396 : b 18 ≤ 6) (h22564 : b 13 ≤ 6) (h22576 : b 12 ≤ 7)
    (h22589 : b 11 ≤ 8) (branchEq : b 10 = 7) : False := by
  have h22892 : 7 ≤ b 10 := branchEq.ge
  have h22893 : b 10 ≤ 7 := branchEq.le
  have h22914 : 18 ≤ C 11 := R.winLoNext (x:=2) (y:=10) h198 h11 h22892 h22893 h21368 h196 h5
  have h22920 : b 11 ≠ 6 := R.capNe (x:=11) (v:=6) h3004 h69 h22914
  have h22921 : 7 ≤ b 11 := a20 (b 11) h22360 h22920
  rcases a21 (C 11) h22914 h21370 with hcase | hcase
  · exact N186 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3004 h3560 h3586 h3587 h22382 h22396 h22564 h22576 h22589 h22921 hcase
  · exact N189 (R:=R) h13 h17 h73 h77 h22589 h22921 hcase

theorem N184 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 58) (h3587 : C 16 ≤ 32) (h22396 : b 18 ≤ 6) (h22758 : 7 ≤ b 11) (h22759 : b 11 ≤ 7) (branchEq : C 11 = 18) : False := by
  have h22871 : 18 ≤ C 11 := branchEq.ge
  have h22883 : b 11 = 7 := le_antisymm h22759 h22758
  have h22884 : 39 ≤ C 18 := R.capLoRight (x:=11) (v:=7) h22883 h22871 h17
  have h22885 : b 18 ≠ 1 := R.capNe (x:=18) (v:=1) h69 h77 h22884
  have h22886 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h22884
  have h22887 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h61 h85 h22884
  have h22888 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h57 h89 h22884
  have h22889 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h22884
  have h22890 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h49 h97 h22884
  have h22891 : False := a14 (b 18) h74 h22396 h22885 h22886 h22887 h22888 h22889 h22890
  exact h22891

theorem N183 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h53 : C 13 ≤ 25) (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h3084 : 25 ≤ C 14) (h3091 : 28 ≤ C 15) (h3575 : 2 ≤ b 16)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h21368 : 15 ≤ C 10) (h21369 : C 10 ≤ 15) (h22382 : b 16 ≤ 4) (h22396 : b 18 ≤ 6)
    (h22541 : b 15 ≤ 4) (h22668 : 4 ≤ b 14) (h22670 : 3 ≤ b 15) (branchEq : C 11 = 17) : False := by
  have h22781 : C 11 ≤ 17 := branchEq.le
  have h22782 : C 12 ≤ 21 := R.curvHiRight (x:=11) h22781 h21368
  have h22794 : b 15 ≠ 4 := R.capNe (x:=15) (v:=4) h22781 h77 h3091
  have h22795 : b 15 ≤ 3 := a10 (b 15) h22541 h22794
  have h22796 : b 15 = 3 := le_antisymm h22795 h22670
  have h22797 : C 15 ≤ 28 := R.capHi (x:=15) (v:=3) h22796 h22782 h73
  have h22798 : 38 ≤ C 18 := R.capLoRight (x:=15) (v:=3) h22796 h3091 h22782
  have h22799 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h22782 h81 h3586
  have h22800 : b 16 ≤ 3 := a10 (b 16) h22382 h22799
  have h22801 : b 18 ≠ 2 := R.capNe (x:=18) (v:=2) h3587 h81 h22798
  have h22802 : b 18 ≠ 3 := R.capNe (x:=18) (v:=3) h22797 h85 h22798
  have h22803 : b 18 ≠ 6 := R.capNe (x:=18) (v:=6) h22782 h97 h22798
  have h22804 : b 18 ≤ 5 := a11 (b 18) h22396 h22803
  have h22818 : b 18 ≠ 1 := R.winNeY (x:=16) (y:=18) (v:=1) h3575 h22800 h77 h22798 h3586 h22797
  have h22819 : 4 ≤ b 18 := a12 (b 18) h74 h22818 h22801 h22802
  have h22824 : b 14 ≤ 4 := R.lipHiBack (x:=14) h22795
  have h22855 : b 14 = 4 := le_antisymm h22824 h22668
  have h22856 : C 14 ≤ 25 := R.capHi (x:=14) (v:=4) h22855 h21369 h73
  have h22857 : 39 ≤ C 18 := R.capLoRight (x:=14) (v:=4) h22855 h3084 h21369
  have h22868 : b 18 ≠ 4 := R.capNe (x:=18) (v:=4) h22856 h89 h22857
  have h22869 : b 18 ≠ 5 := R.capNe (x:=18) (v:=5) h53 h93 h22857
  have h22870 : False := a13 (b 18) h22819 h22804 h22868 h22869
  exact h22870

theorem N182 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h3084 : 25 ≤ C 14) (h3091 : 28 ≤ C 15) (h3132 : 17 ≤ C 11) (h3575 : 2 ≤ b 16)
    (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h21368 : 15 ≤ C 10) (h21369 : C 10 ≤ 15) (h22382 : b 16 ≤ 4) (h22396 : b 18 ≤ 6)
    (h22541 : b 15 ≤ 4) (h22668 : 4 ≤ b 14) (h22670 : 3 ≤ b 15) (branchEq : b 11 = 7) : False := by
  have h22758 : 7 ≤ b 11 := branchEq.ge
  have h22759 : b 11 ≤ 7 := branchEq.le
  have h22770 : b 11 = 7 := le_antisymm h22759 h22758
  have h22771 : C 11 ≤ 18 := R.capHi (x:=11) (v:=7) h22770 h17 h73
  rcases a15 (C 11) h3132 h22771 with hcase | hcase
  · exact N183 (R:=R) h53 h73 h74 h77 h81 h85 h89 h93 h97 h3084 h3091 h3575 h3586 h3587 h21368 h21369 h22382 h22396 h22541 h22668 h22670 hcase
  · exact N184 (R:=R) h17 h49 h53 h57 h61 h69 h74 h77 h81 h85 h89 h93 h97 h3587 h22396 h22758 h22759 hcase

theorem N181 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h3004 : C 5 ≤ 5) (h3560 : C 7 ≤ 9) (h3586 : 32 ≤ C 16) (h22382 : b 16 ≤ 4)
    (h22564 : b 13 ≤ 6) (h22576 : b 12 ≤ 7) (branchEq : b 11 = 8) : False := by
  have h22718 : 8 ≤ b 11 := branchEq.ge
  have h22720 : 7 ≤ b 12 := R.lipLoForward (x:=11) h22718
  have h22722 : 6 ≤ b 13 := R.lipLoForward (x:=12) h22720
  have h22724 : 5 ≤ b 14 := R.lipLoForward (x:=13) h22722
  have h22726 : 4 ≤ b 15 := R.lipLoForward (x:=14) h22724
  have h22728 : 3 ≤ b 16 := R.lipLoForward (x:=15) h22726
  have h22745 : b 12 = 7 := le_antisymm h22576 h22720
  have h22746 : C 12 ≤ 20 := R.capHi (x:=12) (v:=7) h22745 h3004 h77
  have h22748 : b 13 = 6 := le_antisymm h22564 h22722
  have h22749 : C 13 ≤ 22 := R.capHi (x:=13) (v:=6) h22748 h3560 h77
  have h22755 : b 16 ≠ 3 := R.capNe (x:=16) (v:=3) h22749 h77 h3586
  have h22756 : b 16 ≠ 4 := R.capNe (x:=16) (v:=4) h22746 h81 h3586
  have h22757 : False := a9 (b 16) h22728 h22382 h22755 h22756
  exact h22757

theorem N180 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h17 : C 4 ≤ 4) (h49 : C 12 ≤ 23) (h53 : C 13 ≤ 25) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 30) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 39) (h74 : 1 ≤ b 18) (h77 : C 19 ≤ 42) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 49) (h89 : C 22 ≤ 53)
    (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 58) (h3004 : C 5 ≤ 5) (h3084 : 25 ≤ C 14) (h3091 : 28 ≤ C 15) (h3132 : 17 ≤ C 11)
    (h3560 : C 7 ≤ 9) (h3575 : 2 ≤ b 16) (h3586 : 32 ≤ C 16) (h3587 : C 16 ≤ 32) (h21368 : 15 ≤ C 10) (h21369 : C 10 ≤ 15)
    (h22382 : b 16 ≤ 4) (h22396 : b 18 ≤ 6) (h22541 : b 15 ≤ 4) (h22564 : b 13 ≤ 6) (h22576 : b 12 ≤ 7) (h22589 : b 11 ≤ 8)
    (branchEq : b 10 = 8) : False := by
  have h22660 : 8 ≤ b 10 := branchEq.ge
  have h22662 : 7 ≤ b 11 := R.lipLoForward (x:=10) h22660
  have h22664 : 6 ≤ b 12 := R.lipLoForward (x:=11) h22662
  have h22666 : 5 ≤ b 13 := R.lipLoForward (x:=12) h22664
  have h22668 : 4 ≤ b 14 := R.lipLoForward (x:=13) h22666
  have h22670 : 3 ≤ b 15 := R.lipLoForward (x:=14) h22668
  rcases a17 (b 11) h22662 h22589 with hcase | hcase
  · exact N181 (R:=R) h77 h81 h3004 h3560 h3586 h22382 h22564 h22576 hcase
  · exact N182 (R:=R) h17 h49 h53 h57 h61 h69 h73 h74 h77 h81 h85 h89 h93 h97 h3084 h3091 h3132 h3575 h3586 h3587 h21368 h21369 h22382 h22396 h22541 h22668 h22670 hcase

end OddIntervalColoring.Replay45H135
