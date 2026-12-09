import Dec2026Bounds.OddIntervalColoring.Replay45H134Bounds
import Dec2026Bounds.OddIntervalColoring.Replay45H134Block02


namespace OddIntervalColoring.Replay45H134

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

theorem N35 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 29) (h65 : C 16 ≤ 32)
    (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h86 : 1 ≤ b 21)
    (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65)
    (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85)
    (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11)
    (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h1745 : 5 ≤ b 16) (h1869 : b 16 ≠ 6)
    (branchEq : b 10 = 9) : False := by
  have h4641 : b 10 ≤ 9 := branchEq.le
  have h4642 : b 11 ≤ 10 := R.lipHiForward (x:=10) h4641
  have h4644 : b 12 ≤ 11 := R.lipHiForward (x:=11) h4642
  have h4646 : b 13 ≤ 12 := R.lipHiForward (x:=12) h4644
  have h4648 : b 14 ≤ 13 := R.lipHiForward (x:=13) h4646
  have h4650 : b 15 ≤ 14 := R.lipHiForward (x:=14) h4648
  have h4652 : b 16 ≤ 15 := R.lipHiForward (x:=15) h4650
  have h4654 : b 16 ≤ 5 := a42 (b 16) h4652 h1869 h337 h338 h339 h340 h341 h342 h343 h344 h345
  have h4655 : b 17 ≤ 6 := R.lipHiForward (x:=16) h4654
  have h4661 : b 18 ≤ 7 := R.lipHiForward (x:=17) h4655
  have h4670 : b 19 ≤ 8 := R.lipHiForward (x:=18) h4661
  have h4682 : b 20 ≤ 9 := R.lipHiForward (x:=19) h4670
  have h4694 : b 21 ≤ 10 := R.lipHiForward (x:=20) h4682
  have h4706 : b 22 ≤ 11 := R.lipHiForward (x:=21) h4694
  have h4764 : b 16 = 5 := le_antisymm h4654 h1745
  have h4766 : 48 ≤ C 21 := R.capLoRight (x:=16) (v:=5) h4764 h333 h45
  have h4773 : b 21 ≠ 2 := R.capNe (x:=21) (v:=2) h77 h93 h4766
  have h4774 : b 21 ≠ 3 := R.capNe (x:=21) (v:=3) h73 h97 h4766
  have h4775 : b 21 ≠ 4 := R.capNe (x:=21) (v:=4) h69 h101 h4766
  have h4776 : b 21 ≠ 5 := R.capNe (x:=21) (v:=5) h65 h105 h4766
  have h4777 : b 21 ≠ 6 := R.capNe (x:=21) (v:=6) h61 h109 h4766
  have h4778 : b 21 ≠ 7 := R.capNe (x:=21) (v:=7) h57 h113 h4766
  have h4779 : b 21 ≠ 8 := R.capNe (x:=21) (v:=8) h53 h117 h4766
  have h4780 : b 21 ≠ 9 := R.capNe (x:=21) (v:=9) h49 h121 h4766
  have h4781 : b 21 ≠ 10 := R.capNe (x:=21) (v:=10) h45 h125 h4766
  have h4782 : b 21 ≤ 1 := a43 (b 21) h4694 h4773 h4774 h4775 h4776 h4777 h4778 h4779 h4780 h4781
  have h4783 : b 21 = 1 := le_antisymm h4782 h86
  have h4785 : 52 ≤ C 22 := R.capLoRight (x:=21) (v:=1) h4783 h4766 h81
  have h4786 : b 22 ≠ 1 := R.capNe (x:=22) (v:=1) h85 h93 h4785
  have h4787 : b 22 ≠ 2 := R.capNe (x:=22) (v:=2) h81 h97 h4785
  have h4788 : b 22 ≠ 3 := R.capNe (x:=22) (v:=3) h77 h101 h4785
  have h4789 : b 22 ≠ 4 := R.capNe (x:=22) (v:=4) h73 h105 h4785
  have h4790 : b 22 ≠ 5 := R.capNe (x:=22) (v:=5) h69 h109 h4785
  have h4791 : b 22 ≠ 6 := R.capNe (x:=22) (v:=6) h65 h113 h4785
  have h4792 : b 22 ≠ 7 := R.capNe (x:=22) (v:=7) h61 h117 h4785
  have h4793 : b 22 ≠ 8 := R.capNe (x:=22) (v:=8) h57 h121 h4785
  have h4794 : b 22 ≠ 9 := R.capNe (x:=22) (v:=9) h53 h125 h4785
  have h4795 : b 22 ≠ 10 := R.capNe (x:=22) (v:=10) h49 h129 h4785
  have h4796 : b 22 ≠ 11 := R.capNe (x:=22) (v:=11) h45 h133 h4785
  have h4797 : False := a44 (b 22) h90 h4706 h4786 h4787 h4788 h4789 h4790 h4791 h4792 h4793 h4794 h4795 h4796
  exact h4797

theorem N34 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h57 : C 14 ≤ 27) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h81 : C 20 ≤ 45) (h97 : C 24 ≤ 57)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106)
    (h161 : C 40 ≤ 110) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10)
    (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37)
    (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h1868 : b 15 ≠ 6) (h1869 : b 16 ≠ 6)
    (h3241 : C 10 ≤ 16) (h3276 : 5 ≤ b 15) (h3412 : b 20 ≠ 13) (h3413 : b 20 ≠ 14) (h3414 : b 20 ≠ 15) (h3415 : b 20 ≠ 16)
    (h3416 : b 20 ≠ 17) (h3439 : b 19 ≠ 13) (branchEq : C 15 = 29) : False := by
  have h4337 : 29 ≤ C 15 := branchEq.ge
  have h4338 : C 15 ≤ 29 := branchEq.le
  have h4349 : b 15 ≠ 5 := R.capNe (x:=15) (v:=5) h3241 h81 h4337
  have h4353 : 7 ≤ b 15 := a40 (b 15) h3276 h4349 h1868
  have h4358 : 6 ≤ b 16 := R.lipLoForward (x:=15) h4353
  have h4360 : 16 ≤ b 16 := a41 (b 16) h4358 h1869 h337 h338 h339 h340 h341 h342 h343 h344 h345
  have h4361 : 15 ≤ b 17 := R.lipLoForward (x:=16) h4360
  have h4367 : 14 ≤ b 18 := R.lipLoForward (x:=17) h4361
  have h4376 : 13 ≤ b 19 := R.lipLoForward (x:=18) h4367
  have h4385 : 14 ≤ b 19 := a26 (b 19) h4376 h3439
  have h4386 : 13 ≤ b 20 := R.lipLoForward (x:=19) h4385
  have h4392 : 18 ≤ b 20 := a27 (b 20) h4386 h3412 h3413 h3414 h3415 h3416
  have h4393 : 17 ≤ b 21 := R.lipLoForward (x:=20) h4392
  have h4410 : 16 ≤ b 22 := R.lipLoForward (x:=21) h4393
  have h4426 : 15 ≤ b 23 := R.lipLoForward (x:=22) h4410
  have h4441 : 14 ≤ b 24 := R.lipLoForward (x:=23) h4426
  have h4455 : 13 ≤ b 25 := R.lipLoForward (x:=24) h4441
  have h4468 : 12 ≤ b 26 := R.lipLoForward (x:=25) h4455
  have h4480 : 11 ≤ b 27 := R.lipLoForward (x:=26) h4468
  have h4491 : 10 ≤ b 28 := R.lipLoForward (x:=27) h4480
  have h4501 : 9 ≤ b 29 := R.lipLoForward (x:=28) h4491
  have h4510 : 8 ≤ b 30 := R.lipLoForward (x:=29) h4501
  have h4518 : 7 ≤ b 31 := R.lipLoForward (x:=30) h4510
  have h4525 : 6 ≤ b 32 := R.lipLoForward (x:=31) h4518
  have h4545 : b 16 = 16 := le_antisymm h67 h4360
  have h4546 : 80 ≤ C 32 := R.capLoRight (x:=16) (v:=16) h4545 h333 h1
  have h4547 : b 32 ≠ 6 := R.capNe (x:=32) (v:=6) h105 h153 h4546
  have h4548 : b 32 ≠ 7 := R.capNe (x:=32) (v:=7) h101 h157 h4546
  have h4549 : b 32 ≠ 8 := R.capNe (x:=32) (v:=8) h97 h161 h4546
  have h4550 : 9 ≤ b 32 := a28 (b 32) h4525 h4547 h4548 h4549
  have h4577 : 15 ≤ b 15 := R.lipLoBack (x:=15) h4360
  have h4585 : 8 ≤ b 33 := R.lipLoForward (x:=32) h4550
  have h4589 : 7 ≤ b 34 := R.lipLoForward (x:=33) h4585
  have h4593 : 6 ≤ b 35 := R.lipLoForward (x:=34) h4589
  have h4597 : 5 ≤ b 36 := R.lipLoForward (x:=35) h4593
  have h4601 : 4 ≤ b 37 := R.lipLoForward (x:=36) h4597
  have h4604 : 8 ≤ b 37 := a38 (b 37) h4601 h403 h404 h405 h406
  have h4605 : 7 ≤ b 38 := R.lipLoForward (x:=37) h4604
  have h4637 : 102 ≤ C 38 := R.winLoNext (x:=15) (y:=37) h4577 h63 h4604 h151 h350 h4337 h57
  have h4639 : False := R.winFalse (x:=16) (y:=38) h4360 h67 h4605 h155 h157 h4637 h333 h4338
  exact h4639

theorem N33 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4)
    (h33 : C 8 ≤ 12) (h67 : b 16 ≤ 16) (h81 : C 20 ≤ 45) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62)
    (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4)
    (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h333 : 32 ≤ C 16) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14)
    (h345 : b 16 ≠ 15) (h402 : b 15 ≠ 12) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7)
    (h425 : 101 ≤ C 38) (h3273 : 6 ≤ b 14) (h3412 : b 20 ≠ 13) (h3413 : b 20 ≠ 14) (h3414 : b 20 ≠ 15) (h3415 : b 20 ≠ 16)
    (h3416 : b 20 ≠ 17) (h3439 : b 19 ≠ 13) (h3565 : C 15 ≤ 28) (h3582 : b 14 ≠ 7) (branchEq : C 14 = 26) : False := by
  have h4041 : 26 ≤ C 14 := branchEq.ge
  have h4053 : b 14 ≠ 6 := R.capNe (x:=14) (v:=6) h33 h81 h4041
  have h4054 : b 14 ≠ 10 := R.capNe (x:=14) (v:=10) h17 h97 h4041
  have h4055 : b 14 ≠ 11 := R.capNe (x:=14) (v:=11) h13 h101 h4041
  have h4056 : b 14 ≠ 12 := R.capNe (x:=14) (v:=12) h9 h105 h4041
  have h4057 : 8 ≤ b 14 := a34 (b 14) h3273 h4053 h3582
  have h4062 : b 14 ≠ 9 := R.winNeY (x:=3) (y:=14) (v:=9) h247 h15 h3565 h4041 h216 h9
  have h4063 : b 14 ≠ 8 := R.winNeY (x:=4) (y:=14) (v:=8) h204 h19 h3565 h4041 h200 h13
  have h4064 : 13 ≤ b 14 := a35 (b 14) h4057 h4063 h4062 h4054 h4055 h4056
  have h4071 : 12 ≤ b 15 := R.lipLoForward (x:=14) h4064
  have h4075 : 13 ≤ b 15 := a36 (b 15) h4071 h402
  have h4076 : 12 ≤ b 16 := R.lipLoForward (x:=15) h4075
  have h4078 : 16 ≤ b 16 := a37 (b 16) h4076 h342 h343 h344 h345
  have h4079 : 15 ≤ b 17 := R.lipLoForward (x:=16) h4078
  have h4085 : 14 ≤ b 18 := R.lipLoForward (x:=17) h4079
  have h4094 : 13 ≤ b 19 := R.lipLoForward (x:=18) h4085
  have h4103 : 14 ≤ b 19 := a26 (b 19) h4094 h3439
  have h4104 : 13 ≤ b 20 := R.lipLoForward (x:=19) h4103
  have h4109 : 18 ≤ b 20 := a27 (b 20) h4104 h3412 h3413 h3414 h3415 h3416
  have h4110 : 17 ≤ b 21 := R.lipLoForward (x:=20) h4109
  have h4127 : 16 ≤ b 22 := R.lipLoForward (x:=21) h4110
  have h4143 : 15 ≤ b 23 := R.lipLoForward (x:=22) h4127
  have h4158 : 14 ≤ b 24 := R.lipLoForward (x:=23) h4143
  have h4172 : 13 ≤ b 25 := R.lipLoForward (x:=24) h4158
  have h4185 : 12 ≤ b 26 := R.lipLoForward (x:=25) h4172
  have h4197 : 11 ≤ b 27 := R.lipLoForward (x:=26) h4185
  have h4208 : 10 ≤ b 28 := R.lipLoForward (x:=27) h4197
  have h4218 : 9 ≤ b 29 := R.lipLoForward (x:=28) h4208
  have h4227 : 8 ≤ b 30 := R.lipLoForward (x:=29) h4218
  have h4235 : 7 ≤ b 31 := R.lipLoForward (x:=30) h4227
  have h4242 : 6 ≤ b 32 := R.lipLoForward (x:=31) h4235
  have h4262 : b 16 = 16 := le_antisymm h67 h4078
  have h4263 : 80 ≤ C 32 := R.capLoRight (x:=16) (v:=16) h4262 h333 h1
  have h4264 : b 32 ≠ 6 := R.capNe (x:=32) (v:=6) h105 h153 h4263
  have h4265 : b 32 ≠ 7 := R.capNe (x:=32) (v:=7) h101 h157 h4263
  have h4266 : b 32 ≠ 8 := R.capNe (x:=32) (v:=8) h97 h161 h4263
  have h4267 : 9 ≤ b 32 := a28 (b 32) h4242 h4264 h4265 h4266
  have h4279 : b 38 ≠ 7 := R.winNeY (x:=16) (y:=38) (v:=7) h4078 h67 h157 h425 h333 h3565
  have h4280 : b 38 ≤ 6 := a11 (b 38) h155 h4279
  have h4309 : 8 ≤ b 33 := R.lipLoForward (x:=32) h4267
  have h4313 : 7 ≤ b 34 := R.lipLoForward (x:=33) h4309
  have h4317 : 6 ≤ b 35 := R.lipLoForward (x:=34) h4313
  have h4321 : 5 ≤ b 36 := R.lipLoForward (x:=35) h4317
  have h4325 : 4 ≤ b 37 := R.lipLoForward (x:=36) h4321
  have h4328 : 8 ≤ b 37 := a38 (b 37) h4325 h403 h404 h405 h406
  have h4329 : 7 ≤ b 38 := R.lipLoForward (x:=37) h4328
  have h4336 : False := a39 (b 38) h4329 h4280
  exact h4336

theorem N32 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h65 : C 16 ≤ 32) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h82 : 1 ≤ b 20) (h85 : C 21 ≤ 48)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h1868 : b 15 ≠ 6) (h3241 : C 10 ≤ 16) (h3276 : 5 ≤ b 15)
    (h3405 : b 20 ≠ 6) (h3406 : b 20 ≠ 7) (h3407 : b 20 ≠ 8) (h3408 : b 20 ≠ 9) (h3564 : 28 ≤ C 15) (h3577 : b 20 ≠ 5)
    (branchEq : b 16 = 5) : False := by
  have h3879 : b 16 ≤ 5 := branchEq.le
  have h3880 : b 15 ≤ 6 := R.lipHiBack (x:=15) h3879
  have h3886 : b 15 ≤ 5 := a30 (b 15) h3880 h1868
  have h3887 : b 17 ≤ 6 := R.lipHiForward (x:=16) h3879
  have h3893 : b 18 ≤ 7 := R.lipHiForward (x:=17) h3887
  have h3902 : b 19 ≤ 8 := R.lipHiForward (x:=18) h3893
  have h3910 : b 20 ≤ 9 := R.lipHiForward (x:=19) h3902
  have h3914 : b 20 ≤ 4 := a31 (b 20) h3910 h3577 h3405 h3406 h3407 h3408
  have h4031 : b 15 = 5 := le_antisymm h3886 h3276
  have h4032 : 45 ≤ C 20 := R.capLoRight (x:=15) (v:=5) h4031 h3564 h3241
  have h4036 : b 20 ≠ 1 := R.capNe (x:=20) (v:=1) h77 h85 h4032
  have h4037 : b 20 ≠ 2 := R.capNe (x:=20) (v:=2) h73 h89 h4032
  have h4038 : b 20 ≠ 3 := R.capNe (x:=20) (v:=3) h69 h93 h4032
  have h4039 : b 20 ≠ 4 := R.capNe (x:=20) (v:=4) h65 h97 h4032
  have h4040 : False := a32 (b 20) h82 h3914 h4036 h4037 h4038 h4039
  exact h4040

theorem N31 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h63 : b 15 ≤ 15) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h151 : b 37 ≤ 8)
    (h153 : C 38 ≤ 102) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h333 : 32 ≤ C 16) (h350 : 98 ≤ C 37) (h403 : b 37 ≠ 4)
    (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h3412 : b 20 ≠ 13) (h3413 : b 20 ≠ 14) (h3414 : b 20 ≠ 15)
    (h3415 : b 20 ≠ 16) (h3416 : b 20 ≠ 17) (h3439 : b 19 ≠ 13) (h3564 : 28 ≤ C 15) (h3584 : C 14 ≤ 25) (branchEq : b 16 = 16) : False := by
  have h3599 : 16 ≤ b 16 := branchEq.ge
  have h3600 : b 16 ≤ 16 := branchEq.le
  have h3601 : 15 ≤ b 15 := R.lipLoBack (x:=15) h3599
  have h3607 : 15 ≤ b 17 := R.lipLoForward (x:=16) h3599
  have h3613 : 14 ≤ b 18 := R.lipLoForward (x:=17) h3607
  have h3622 : 13 ≤ b 19 := R.lipLoForward (x:=18) h3613
  have h3631 : 14 ≤ b 19 := a26 (b 19) h3622 h3439
  have h3632 : 13 ≤ b 20 := R.lipLoForward (x:=19) h3631
  have h3637 : 18 ≤ b 20 := a27 (b 20) h3632 h3412 h3413 h3414 h3415 h3416
  have h3638 : 17 ≤ b 21 := R.lipLoForward (x:=20) h3637
  have h3655 : 16 ≤ b 22 := R.lipLoForward (x:=21) h3638
  have h3671 : 15 ≤ b 23 := R.lipLoForward (x:=22) h3655
  have h3686 : 14 ≤ b 24 := R.lipLoForward (x:=23) h3671
  have h3700 : 13 ≤ b 25 := R.lipLoForward (x:=24) h3686
  have h3713 : 12 ≤ b 26 := R.lipLoForward (x:=25) h3700
  have h3725 : 11 ≤ b 27 := R.lipLoForward (x:=26) h3713
  have h3736 : 10 ≤ b 28 := R.lipLoForward (x:=27) h3725
  have h3746 : 9 ≤ b 29 := R.lipLoForward (x:=28) h3736
  have h3755 : 8 ≤ b 30 := R.lipLoForward (x:=29) h3746
  have h3763 : 7 ≤ b 31 := R.lipLoForward (x:=30) h3755
  have h3770 : 6 ≤ b 32 := R.lipLoForward (x:=31) h3763
  have h3802 : b 16 = 16 := le_antisymm h3600 h3599
  have h3803 : 80 ≤ C 32 := R.capLoRight (x:=16) (v:=16) h3802 h333 h1
  have h3804 : b 32 ≠ 6 := R.capNe (x:=32) (v:=6) h105 h153 h3803
  have h3805 : b 32 ≠ 7 := R.capNe (x:=32) (v:=7) h101 h157 h3803
  have h3806 : b 32 ≠ 8 := R.capNe (x:=32) (v:=8) h97 h161 h3803
  have h3807 : 9 ≤ b 32 := a28 (b 32) h3770 h3804 h3805 h3806
  have h3824 : b 37 ≠ 8 := R.winNeY (x:=15) (y:=37) (v:=8) h3601 h63 h153 h350 h3564 h3584
  have h3825 : b 37 ≤ 3 := a16 (b 37) h151 h403 h404 h405 h406 h3824
  have h3858 : 8 ≤ b 33 := R.lipLoForward (x:=32) h3807
  have h3862 : 7 ≤ b 34 := R.lipLoForward (x:=33) h3858
  have h3866 : 6 ≤ b 35 := R.lipLoForward (x:=34) h3862
  have h3870 : 5 ≤ b 36 := R.lipLoForward (x:=35) h3866
  have h3874 : 4 ≤ b 37 := R.lipLoForward (x:=36) h3870
  have h3877 : False := a29 (b 37) h3874 h3825
  exact h3877

theorem N30 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h63 : b 15 ≤ 15) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38)
    (h77 : C 19 ≤ 41) (h82 : 1 ≤ b 20) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110)
    (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11)
    (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37) (h403 : b 37 ≠ 4)
    (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h1745 : 5 ≤ b 16) (h1868 : b 15 ≠ 6) (h1869 : b 16 ≠ 6)
    (h3241 : C 10 ≤ 16) (h3276 : 5 ≤ b 15) (h3405 : b 20 ≠ 6) (h3406 : b 20 ≠ 7) (h3407 : b 20 ≠ 8) (h3408 : b 20 ≠ 9)
    (h3412 : b 20 ≠ 13) (h3413 : b 20 ≠ 14) (h3414 : b 20 ≠ 15) (h3415 : b 20 ≠ 16) (h3416 : b 20 ≠ 17) (h3439 : b 19 ≠ 13)
    (h3564 : 28 ≤ C 15) (h3577 : b 20 ≠ 5) (branchEq : C 14 = 25) : False := by
  have h3584 : C 14 ≤ 25 := branchEq.le
  rcases a33 (b 16) h1745 h67 h1869 h337 h338 h339 h340 h341 h342 h343 h344 h345 with hcase | hcase
  · exact N31 (R:=R) h1 h63 h97 h101 h105 h151 h153 h157 h161 h333 h350 h403 h404 h405 h406 h3412 h3413 h3414 h3415 h3416 h3439 h3564 h3584 hcase
  · exact N32 (R:=R) h65 h69 h73 h77 h82 h85 h89 h93 h97 h1868 h3241 h3276 h3405 h3406 h3407 h3408 h3564 h3577 hcase

theorem N29 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4)
    (h33 : C 8 ≤ 12) (h63 : b 15 ≤ 15) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38)
    (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56)
    (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7)
    (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3)
    (h331 : 25 ≤ C 14) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10)
    (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37)
    (h402 : b 15 ≠ 12) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38)
    (h1745 : 5 ≤ b 16) (h1868 : b 15 ≠ 6) (h1869 : b 16 ≠ 6) (h3241 : C 10 ≤ 16) (h3273 : 6 ≤ b 14) (h3276 : 5 ≤ b 15)
    (h3404 : 42 ≤ C 20) (h3405 : b 20 ≠ 6) (h3406 : b 20 ≠ 7) (h3407 : b 20 ≠ 8) (h3408 : b 20 ≠ 9) (h3412 : b 20 ≠ 13)
    (h3413 : b 20 ≠ 14) (h3414 : b 20 ≠ 15) (h3415 : b 20 ≠ 16) (h3416 : b 20 ≠ 17) (h3439 : b 19 ≠ 13) (branchEq : C 15 = 28) : False := by
  have h3564 : 28 ≤ C 15 := branchEq.ge
  have h3565 : C 15 ≤ 28 := branchEq.le
  have h3566 : C 14 ≤ 26 := R.curvHiLeft (x:=15) h3565 h333
  have h3577 : b 20 ≠ 5 := R.capNe (x:=20) (v:=5) h3565 h101 h3404
  have h3582 : b 14 ≠ 7 := R.winNeY (x:=4) (y:=14) (v:=7) h204 h19 h3565 h331 h200 h13
  rcases a14 (C 14) h331 h3566 with hcase | hcase
  · exact N30 (R:=R) h1 h63 h65 h67 h69 h73 h77 h82 h85 h89 h93 h97 h101 h105 h151 h153 h157 h161 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h350 h403 h404 h405 h406 h1745 h1868 h1869 h3241 h3276 h3405 h3406 h3407 h3408 h3412 h3413 h3414 h3415 h3416 h3439 h3564 h3577 hcase
  · exact N33 (R:=R) h1 h9 h13 h15 h17 h19 h33 h67 h81 h97 h101 h105 h153 h155 h157 h161 h200 h204 h216 h247 h333 h342 h343 h344 h345 h402 h403 h404 h405 h406 h425 h3273 h3412 h3413 h3414 h3415 h3416 h3439 h3565 h3582 hcase

theorem N28 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4)
    (h33 : C 8 ≤ 12) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 29)
    (h63 : b 15 ≤ 15) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41)
    (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h129 : C 32 ≤ 81)
    (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8)
    (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4)
    (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h331 : 25 ≤ C 14) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8)
    (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14)
    (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37) (h376 : 28 ≤ C 15) (h402 : b 15 ≠ 12) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5)
    (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h1698 : C 5 ≤ 5) (h1714 : C 6 ≤ 7) (h1730 : C 7 ≤ 9)
    (h1745 : 5 ≤ b 16) (h1868 : b 15 ≠ 6) (h1869 : b 16 ≠ 6) (h3240 : 16 ≤ C 10) (h3241 : C 10 ≤ 16) (h3273 : 6 ≤ b 14)
    (h3276 : 5 ≤ b 15) (h3289 : 35 ≤ C 18) (branchEq : b 10 = 10) : False := by
  have h3390 : 10 ≤ b 10 := branchEq.ge
  have h3391 : b 10 ≤ 10 := branchEq.le
  have h3403 : b 10 = 10 := le_antisymm h3391 h3390
  have h3404 : 42 ≤ C 20 := R.capLoRight (x:=10) (v:=10) h3403 h3240 h1
  have h3405 : b 20 ≠ 6 := R.capNe (x:=20) (v:=6) h57 h105 h3404
  have h3406 : b 20 ≠ 7 := R.capNe (x:=20) (v:=7) h53 h109 h3404
  have h3407 : b 20 ≠ 8 := R.capNe (x:=20) (v:=8) h49 h113 h3404
  have h3408 : b 20 ≠ 9 := R.capNe (x:=20) (v:=9) h45 h117 h3404
  have h3412 : b 20 ≠ 13 := R.capNe (x:=20) (v:=13) h1730 h133 h3404
  have h3413 : b 20 ≠ 14 := R.capNe (x:=20) (v:=14) h1714 h137 h3404
  have h3414 : b 20 ≠ 15 := R.capNe (x:=20) (v:=15) h1698 h141 h3404
  have h3415 : b 20 ≠ 16 := R.capNe (x:=20) (v:=16) h17 h145 h3404
  have h3416 : b 20 ≠ 17 := R.capNe (x:=20) (v:=17) h13 h149 h3404
  have h3423 : 38 ≤ C 19 := R.curvLo (x:=19) h3289 h3404
  have h3439 : b 19 ≠ 13 := R.capNe (x:=19) (v:=13) h1714 h129 h3423
  rcases a25 (C 15) h376 h61 with hcase | hcase
  · exact N29 (R:=R) h1 h9 h13 h15 h17 h19 h33 h63 h65 h67 h69 h73 h77 h81 h82 h85 h89 h93 h97 h101 h105 h151 h153 h155 h157 h161 h200 h204 h216 h247 h331 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h350 h402 h403 h404 h405 h406 h425 h1745 h1868 h1869 h3241 h3273 h3276 h3404 h3405 h3406 h3407 h3408 h3412 h3413 h3414 h3415 h3416 h3439 hcase
  · exact N34 (R:=R) h1 h57 h63 h67 h81 h97 h101 h105 h151 h153 h155 h157 h161 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h350 h403 h404 h405 h406 h1868 h1869 h3241 h3276 h3412 h3413 h3414 h3415 h3416 h3439 hcase

theorem N27 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4)
    (h33 : C 8 ≤ 12) (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24) (h57 : C 14 ≤ 27)
    (h61 : C 15 ≤ 29) (h63 : b 15 ≤ 15) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36) (h73 : C 18 ≤ 38)
    (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h85 : C 21 ≤ 48) (h86 : 1 ≤ b 21) (h89 : C 22 ≤ 53)
    (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65)
    (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81) (h133 : C 33 ≤ 85)
    (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102)
    (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4) (h216 : 2 ≤ C 3)
    (h247 : 3 ≤ b 3) (h331 : 25 ≤ C 14) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7) (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9)
    (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13) (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15)
    (h350 : 98 ≤ C 37) (h376 : 28 ≤ C 15) (h402 : b 15 ≠ 12) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6)
    (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h1698 : C 5 ≤ 5) (h1714 : C 6 ≤ 7) (h1730 : C 7 ≤ 9) (h1745 : 5 ≤ b 16)
    (h1856 : 13 ≤ C 9) (h1868 : b 15 ≠ 6) (h1869 : b 16 ≠ 6) (h3240 : 16 ≤ C 10) (h3241 : C 10 ≤ 16) (h3253 : 9 ≤ b 10)
    (h3273 : 6 ≤ b 14) (h3276 : 5 ≤ b 15) (branchEq : b 9 = 9) : False := by
  have h3278 : 9 ≤ b 9 := branchEq.ge
  have h3279 : b 9 ≤ 9 := branchEq.le
  have h3288 : b 9 = 9 := le_antisymm h3279 h3278
  have h3289 : 35 ≤ C 18 := R.capLoRight (x:=9) (v:=9) h3288 h1856 h1
  rcases a45 (b 10) h3253 h43 with hcase | hcase
  · exact N28 (R:=R) h1 h9 h13 h15 h17 h19 h33 h45 h49 h53 h57 h61 h63 h65 h67 h69 h73 h77 h81 h82 h85 h89 h93 h97 h101 h105 h109 h113 h117 h129 h133 h137 h141 h145 h149 h151 h153 h155 h157 h161 h200 h204 h216 h247 h331 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h350 h376 h402 h403 h404 h405 h406 h425 h1698 h1714 h1730 h1745 h1868 h1869 h3240 h3241 h3273 h3276 h3289 hcase
  · exact N35 (R:=R) h45 h49 h53 h57 h61 h65 h69 h73 h77 h81 h85 h86 h90 h93 h97 h101 h105 h109 h113 h117 h121 h125 h129 h133 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h1745 h1869 hcase

theorem N26 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h1 : C 0 ≤ 0) (h9 : C 2 ≤ 1) (h13 : C 3 ≤ 2) (h15 : b 3 ≤ 3) (h17 : C 4 ≤ 4) (h19 : b 4 ≤ 4)
    (h33 : C 8 ≤ 12) (h39 : b 9 ≤ 9) (h43 : b 10 ≤ 10) (h45 : C 11 ≤ 21) (h49 : C 12 ≤ 22) (h53 : C 13 ≤ 24)
    (h57 : C 14 ≤ 27) (h61 : C 15 ≤ 29) (h63 : b 15 ≤ 15) (h65 : C 16 ≤ 32) (h67 : b 16 ≤ 16) (h69 : C 17 ≤ 36)
    (h73 : C 18 ≤ 38) (h77 : C 19 ≤ 41) (h81 : C 20 ≤ 45) (h82 : 1 ≤ b 20) (h85 : C 21 ≤ 48) (h86 : 1 ≤ b 21)
    (h89 : C 22 ≤ 53) (h90 : 1 ≤ b 22) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57) (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62)
    (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h121 : C 30 ≤ 74) (h125 : C 31 ≤ 78) (h129 : C 32 ≤ 81)
    (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8)
    (h153 : C 38 ≤ 102) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h200 : 4 ≤ C 4) (h204 : 4 ≤ b 4)
    (h216 : 2 ≤ C 3) (h247 : 3 ≤ b 3) (h310 : 6 ≤ b 10) (h331 : 25 ≤ C 14) (h333 : 32 ≤ C 16) (h337 : b 16 ≠ 7)
    (h338 : b 16 ≠ 8) (h339 : b 16 ≠ 9) (h340 : b 16 ≠ 10) (h341 : b 16 ≠ 11) (h342 : b 16 ≠ 12) (h343 : b 16 ≠ 13)
    (h344 : b 16 ≠ 14) (h345 : b 16 ≠ 15) (h350 : 98 ≤ C 37) (h376 : 28 ≤ C 15) (h402 : b 15 ≠ 12) (h403 : b 37 ≠ 4)
    (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h1698 : C 5 ≤ 5) (h1707 : b 12 ≠ 7)
    (h1714 : C 6 ≤ 7) (h1730 : C 7 ≤ 9) (h1745 : 5 ≤ b 16) (h1856 : 13 ≤ C 9) (h1868 : b 15 ≠ 6) (h1869 : b 16 ≠ 6)
    (branchEq : C 10 = 16) : False := by
  have h3240 : 16 ≤ C 10 := branchEq.ge
  have h3241 : C 10 ≤ 16 := branchEq.le
  have h3250 : b 10 ≠ 6 := R.capNe (x:=10) (v:=6) h17 h65 h3240
  have h3251 : b 10 ≠ 7 := R.capNe (x:=10) (v:=7) h13 h69 h3240
  have h3252 : b 10 ≠ 8 := R.capNe (x:=10) (v:=8) h9 h73 h3240
  have h3253 : 9 ≤ b 10 := a28 (b 10) h310 h3250 h3251 h3252
  have h3258 : 8 ≤ b 9 := R.lipLoBack (x:=9) h3253
  have h3260 : 8 ≤ b 11 := R.lipLoForward (x:=10) h3253
  have h3264 : 7 ≤ b 12 := R.lipLoForward (x:=11) h3260
  have h3267 : 8 ≤ b 12 := a46 (b 12) h3264 h1707
  have h3268 : 7 ≤ b 13 := R.lipLoForward (x:=12) h3267
  have h3273 : 6 ≤ b 14 := R.lipLoForward (x:=13) h3268
  have h3276 : 5 ≤ b 15 := R.lipLoForward (x:=14) h3273
  rcases a47 (b 9) h3258 h39 with hcase | hcase
  · exact N27 (R:=R) h1 h9 h13 h15 h17 h19 h33 h43 h45 h49 h53 h57 h61 h63 h65 h67 h69 h73 h77 h81 h82 h85 h86 h89 h90 h93 h97 h101 h105 h109 h113 h117 h121 h125 h129 h133 h137 h141 h145 h149 h151 h153 h155 h157 h161 h200 h204 h216 h247 h331 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h350 h376 h402 h403 h404 h405 h406 h425 h1698 h1714 h1730 h1745 h1856 h1868 h1869 h3240 h3241 h3253 h3273 h3276 hcase
  · exact N36 (R:=R) h45 h49 h53 h57 h61 h65 h69 h73 h77 h81 h85 h86 h90 h93 h97 h101 h105 h109 h113 h117 h121 h125 h129 h133 h333 h337 h338 h339 h340 h341 h342 h343 h344 h345 h1745 h1869 hcase

theorem N25 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h35 : b 8 ≤ 8) (h65 : C 16 ≤ 32) (h69 : C 17 ≤ 36) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h97 : C 24 ≤ 57)
    (h101 : C 25 ≤ 60) (h105 : C 26 ≤ 62) (h109 : C 27 ≤ 65) (h113 : C 28 ≤ 69) (h123 : b 30 ≤ 15) (h125 : C 31 ≤ 78)
    (h129 : C 32 ≤ 81) (h130 : 1 ≤ b 32) (h133 : C 33 ≤ 85) (h134 : 1 ≤ b 33) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92)
    (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98) (h153 : C 38 ≤ 102) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h206 : 12 ≤ C 8)
    (h266 : 8 ≤ b 8) (h1730 : C 7 ≤ 9) (h2024 : 3 ≤ b 29) (h2027 : 2 ≤ b 30) (h2649 : b 30 ≠ 9) (h2650 : b 30 ≠ 10)
    (h2651 : b 30 ≠ 11) (h2652 : b 30 ≠ 12) (branchEq : C 30 = 74) : False := by
  have h3126 : 74 ≤ C 30 := branchEq.ge
  have h3127 : C 30 ≤ 74 := branchEq.le
  have h3144 : b 30 ≠ 3 := R.capNe (x:=30) (v:=3) h109 h133 h3126
  have h3145 : b 30 ≠ 4 := R.capNe (x:=30) (v:=4) h105 h137 h3126
  have h3146 : b 30 ≠ 5 := R.capNe (x:=30) (v:=5) h101 h141 h3126
  have h3147 : b 30 ≠ 6 := R.capNe (x:=30) (v:=6) h97 h145 h3126
  have h3148 : b 30 ≠ 7 := R.capNe (x:=30) (v:=7) h93 h149 h3126
  have h3149 : b 30 ≠ 8 := R.capNe (x:=30) (v:=8) h89 h153 h3126
  have h3150 : b 30 ≠ 13 := R.capNe (x:=30) (v:=13) h69 h173 h3126
  have h3151 : b 30 ≠ 14 := R.capNe (x:=30) (v:=14) h65 h177 h3126
  have h3156 : b 30 ≠ 15 := R.winNeY (x:=8) (y:=30) (v:=15) h266 h35 h125 h3126 h206 h1730
  have h3157 : b 30 ≤ 2 := a20 (b 30) h123 h3144 h3145 h3146 h3147 h3148 h3149 h2649 h2650 h2651 h2652 h3150 h3151 h3156
  have h3162 : b 29 ≤ 3 := R.lipHiBack (x:=29) h3157
  have h3176 : b 31 ≤ 3 := R.lipHiForward (x:=30) h3157
  have h3187 : b 32 ≤ 4 := R.lipHiForward (x:=31) h3176
  have h3193 : b 33 ≤ 5 := R.lipHiForward (x:=32) h3187
  have h3220 : b 29 = 3 := le_antisymm h3162 h2024
  have h3221 : C 29 ≤ 70 := R.capHi (x:=29) (v:=3) h3220 h105 h129
  have h3223 : b 30 = 2 := le_antisymm h3157 h2027
  have h3225 : 81 ≤ C 32 := R.capLoRight (x:=30) (v:=2) h3223 h3126 h113
  have h3227 : b 32 ≠ 2 := R.capNe (x:=32) (v:=2) h3127 h137 h3225
  have h3228 : b 32 ≠ 3 := R.capNe (x:=32) (v:=3) h3221 h141 h3225
  have h3229 : b 32 ≠ 4 := R.capNe (x:=32) (v:=4) h113 h145 h3225
  have h3230 : b 32 ≤ 1 := a21 (b 32) h3187 h3227 h3228 h3229
  have h3231 : b 32 = 1 := le_antisymm h3230 h130
  have h3233 : 85 ≤ C 33 := R.capLoRight (x:=32) (v:=1) h3231 h3225 h125
  have h3234 : b 33 ≠ 1 := R.capNe (x:=33) (v:=1) h129 h137 h3233
  have h3235 : b 33 ≠ 2 := R.capNe (x:=33) (v:=2) h125 h141 h3233
  have h3236 : b 33 ≠ 3 := R.capNe (x:=33) (v:=3) h3127 h145 h3233
  have h3237 : b 33 ≠ 4 := R.capNe (x:=33) (v:=4) h3221 h149 h3233
  have h3238 : b 33 ≠ 5 := R.capNe (x:=33) (v:=5) h113 h153 h3233
  have h3239 : False := a22 (b 33) h134 h3193 h3234 h3235 h3236 h3237 h3238
  exact h3239

theorem N24 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h43 : b 10 ≤ 10) (h47 : b 11 ≤ 11) (h51 : b 12 ≤ 12) (h67 : b 16 ≤ 16) (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48)
    (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71) (h130 : 1 ≤ b 32) (h131 : b 32 ≤ 13)
    (h133 : C 33 ≤ 85) (h135 : b 33 ≤ 12) (h137 : C 34 ≤ 89) (h139 : b 34 ≤ 11) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95)
    (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h333 : 32 ≤ C 16) (h400 : 20 ≤ C 12)
    (h437 : 17 ≤ C 11) (h1857 : C 9 ≤ 13) (h1874 : 15 ≤ C 10) (h1875 : C 10 ≤ 15) (h1888 : 16 ≤ b 16) (h1891 : b 32 ≠ 5)
    (h1892 : b 32 ≠ 6) (h1893 : b 32 ≠ 7) (h1894 : b 32 ≠ 8) (h2101 : 12 ≤ b 12) (h2124 : 11 ≤ b 11) (h2138 : 10 ≤ b 10)
    (h2631 : C 15 ≤ 29) (h2660 : C 30 ≤ 73) (branchEq : C 32 = 81) : False := by
  have h2995 : 81 ≤ C 32 := branchEq.ge
  have h3015 : b 32 ≠ 2 := R.capNe (x:=32) (v:=2) h2660 h137 h2995
  have h3016 : b 32 ≠ 3 := R.capNe (x:=32) (v:=3) h117 h141 h2995
  have h3017 : b 32 ≠ 4 := R.capNe (x:=32) (v:=4) h113 h145 h2995
  have h3018 : b 32 ≠ 9 := R.capNe (x:=32) (v:=9) h93 h165 h2995
  have h3019 : b 32 ≠ 10 := R.capNe (x:=32) (v:=10) h89 h169 h2995
  have h3020 : b 32 ≠ 11 := R.capNe (x:=32) (v:=11) h85 h173 h2995
  have h3021 : b 32 ≠ 12 := R.capNe (x:=32) (v:=12) h81 h177 h2995
  have h3026 : b 32 ≠ 1 := R.winNeY (x:=16) (y:=32) (v:=1) h1888 h67 h133 h2995 h333 h2631
  have h3027 : 13 ≤ b 32 := a19 (b 32) h130 h3026 h3015 h3016 h3017 h1891 h1892 h1893 h1894 h3018 h3019 h3020 h3021
  have h3039 : 12 ≤ b 33 := R.lipLoForward (x:=32) h3027
  have h3051 : 11 ≤ b 34 := R.lipLoForward (x:=33) h3039
  have h3118 : 85 ≤ C 33 := R.winLoNext (x:=10) (y:=32) h2138 h43 h3027 h131 h2995 h1874 h1857
  have h3120 : 89 ≤ C 34 := R.winLoNext (x:=11) (y:=33) h2124 h47 h3039 h135 h3118 h437 h1875
  have h3121 : C 11 ≤ 17 := R.winHiX (x:=11) (y:=33) h2124 h47 h3039 h135 h137 h3118 h1875
  have h3125 : False := R.winFalse (x:=12) (y:=34) h2101 h51 h3051 h139 h141 h3120 h400 h3121
  exact h3125

theorem N23 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h67 : b 16 ≤ 16) (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h149 : C 37 ≤ 98)
    (h154 : 1 ≤ b 38) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h169 : C 42 ≤ 118)
    (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h333 : 32 ≤ C 16) (h1888 : 16 ≤ b 16) (h2631 : C 15 ≤ 29) (h2683 : C 32 ≤ 80)
    (branchEq : C 38 = 102) : False := by
  have h2958 : 102 ≤ C 38 := branchEq.ge
  have h2976 : b 38 ≠ 1 := R.capNe (x:=38) (v:=1) h149 h157 h2958
  have h2977 : b 38 ≠ 2 := R.capNe (x:=38) (v:=2) h145 h161 h2958
  have h2978 : b 38 ≠ 3 := R.capNe (x:=38) (v:=3) h141 h165 h2958
  have h2979 : b 38 ≠ 4 := R.capNe (x:=38) (v:=4) h137 h169 h2958
  have h2980 : b 38 ≠ 5 := R.capNe (x:=38) (v:=5) h133 h173 h2958
  have h2981 : b 38 ≠ 6 := R.capNe (x:=38) (v:=6) h2683 h177 h2958
  have h2982 : 7 ≤ b 38 := a17 (b 38) h154 h2976 h2977 h2978 h2979 h2980 h2981
  have h2994 : False := R.winFalse (x:=16) (y:=38) h1888 h67 h2982 h155 h157 h2958 h333 h2631
  exact h2994

theorem N22 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h146 : 1 ≤ b 36) (h149 : C 37 ≤ 98) (h157 : C 39 ≤ 106)
    (h2705 : C 38 ≤ 101) (h2746 : b 36 ≤ 3) (branchEq : C 36 = 95) : False := by
  have h2936 : 95 ≤ C 36 := branchEq.ge
  have h2954 : b 36 ≠ 1 := R.capNe (x:=36) (v:=1) h141 h149 h2936
  have h2955 : b 36 ≠ 2 := R.capNe (x:=36) (v:=2) h137 h2705 h2936
  have h2956 : b 36 ≠ 3 := R.capNe (x:=36) (v:=3) h133 h157 h2936
  have h2957 : False := a5 (b 36) h146 h2746 h2954 h2955 h2956
  exact h2957

theorem N21 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h171 : b 42 ≤ 3) (h173 : C 43 ≤ 123) (h233 : 118 ≤ C 42) (h263 : 114 ≤ C 41)
    (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h396 : 3 ≤ b 42) (h2727 : b 37 ≤ 3) (branchEq : C 36 = 94) : False := by
  have h2906 : C 36 ≤ 94 := branchEq.le
  have h2933 : b 37 ≠ 2 := R.winNeX (x:=37) (y:=41) (v:=2) h348 h167 h169 h263 h350 h2906
  have h2934 : 3 ≤ b 37 := a15 (b 37) h371 h2933
  have h2935 : False := R.winFalse (x:=37) (y:=42) h2934 h2727 h396 h171 h173 h233 h350 h2906
  exact h2935

theorem N20 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h57 : C 14 ≤ 27) (h63 : b 15 ≤ 15) (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95)
    (h146 : 1 ≤ b 36) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h167 : b 41 ≤ 4)
    (h169 : C 42 ≤ 118) (h171 : b 42 ≤ 3) (h173 : C 43 ≤ 123) (h233 : 118 ≤ C 42) (h263 : 114 ≤ C 41) (h348 : 4 ≤ b 41)
    (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h396 : 3 ≤ b 42) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6)
    (h406 : b 37 ≠ 7) (h1910 : 15 ≤ b 15) (h2630 : 29 ≤ C 15) (h2683 : C 32 ≤ 80) (branchEq : C 38 = 101) : False := by
  have h2705 : C 38 ≤ 101 := branchEq.le
  have h2726 : b 37 ≠ 8 := R.winNeY (x:=15) (y:=37) (v:=8) h1910 h63 h2705 h350 h2630 h57
  have h2727 : b 37 ≤ 3 := a16 (b 37) h151 h403 h404 h405 h406 h2726
  have h2730 : 94 ≤ C 36 := R.winLoPrev (x:=37) (y:=41) h371 h2727 h348 h167 h169 h263 h350
  have h2733 : b 36 ≤ 4 := R.lipHiBack (x:=36) h2727
  have h2745 : b 36 ≠ 4 := R.capNe (x:=36) (v:=4) h2683 h161 h2730
  have h2746 : b 36 ≤ 3 := a0 (b 36) h2733 h2745
  rcases a7 (C 36) h2730 h145 with hcase | hcase
  · exact N21 (R:=R) h167 h169 h171 h173 h233 h263 h348 h350 h371 h396 h2727 hcase
  · exact N22 (R:=R) h133 h137 h141 h146 h149 h157 h2705 h2746 hcase

theorem N19 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h57 : C 14 ≤ 27) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16) (h133 : C 33 ≤ 85) (h137 : C 34 ≤ 89) (h141 : C 35 ≤ 92)
    (h145 : C 36 ≤ 95) (h146 : 1 ≤ b 36) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8) (h153 : C 38 ≤ 102) (h154 : 1 ≤ b 38)
    (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114) (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118)
    (h171 : b 42 ≤ 3) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h233 : 118 ≤ C 42) (h263 : 114 ≤ C 41) (h333 : 32 ≤ C 16)
    (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h396 : 3 ≤ b 42) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5)
    (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38) (h1888 : 16 ≤ b 16) (h1910 : 15 ≤ b 15) (h2630 : 29 ≤ C 15)
    (h2631 : C 15 ≤ 29) (branchEq : C 32 = 80) : False := by
  have h2683 : C 32 ≤ 80 := branchEq.le
  rcases a18 (C 38) h425 h153 with hcase | hcase
  · exact N20 (R:=R) h57 h63 h133 h137 h141 h145 h146 h149 h151 h157 h161 h167 h169 h171 h173 h233 h263 h348 h350 h371 h396 h403 h404 h405 h406 h1910 h2630 h2683 hcase
  · exact N23 (R:=R) h67 h133 h137 h141 h145 h149 h154 h155 h157 h161 h165 h169 h173 h177 h333 h1888 h2631 h2683 hcase

theorem N18 {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts 45 C b)
    (h43 : b 10 ≤ 10) (h47 : b 11 ≤ 11) (h51 : b 12 ≤ 12) (h57 : C 14 ≤ 27) (h63 : b 15 ≤ 15) (h67 : b 16 ≤ 16)
    (h81 : C 20 ≤ 45) (h85 : C 21 ≤ 48) (h89 : C 22 ≤ 53) (h93 : C 23 ≤ 56) (h113 : C 28 ≤ 69) (h117 : C 29 ≤ 71)
    (h129 : C 32 ≤ 81) (h130 : 1 ≤ b 32) (h131 : b 32 ≤ 13) (h133 : C 33 ≤ 85) (h135 : b 33 ≤ 12) (h137 : C 34 ≤ 89)
    (h139 : b 34 ≤ 11) (h141 : C 35 ≤ 92) (h145 : C 36 ≤ 95) (h146 : 1 ≤ b 36) (h149 : C 37 ≤ 98) (h151 : b 37 ≤ 8)
    (h153 : C 38 ≤ 102) (h154 : 1 ≤ b 38) (h155 : b 38 ≤ 7) (h157 : C 39 ≤ 106) (h161 : C 40 ≤ 110) (h165 : C 41 ≤ 114)
    (h167 : b 41 ≤ 4) (h169 : C 42 ≤ 118) (h171 : b 42 ≤ 3) (h173 : C 43 ≤ 123) (h177 : C 44 ≤ 128) (h233 : 118 ≤ C 42)
    (h263 : 114 ≤ C 41) (h333 : 32 ≤ C 16) (h348 : 4 ≤ b 41) (h350 : 98 ≤ C 37) (h371 : 2 ≤ b 37) (h396 : 3 ≤ b 42)
    (h400 : 20 ≤ C 12) (h403 : b 37 ≠ 4) (h404 : b 37 ≠ 5) (h405 : b 37 ≠ 6) (h406 : b 37 ≠ 7) (h425 : 101 ≤ C 38)
    (h437 : 17 ≤ C 11) (h1857 : C 9 ≤ 13) (h1874 : 15 ≤ C 10) (h1875 : C 10 ≤ 15) (h1888 : 16 ≤ b 16) (h1890 : 80 ≤ C 32)
    (h1891 : b 32 ≠ 5) (h1892 : b 32 ≠ 6) (h1893 : b 32 ≠ 7) (h1894 : b 32 ≠ 8) (h1910 : 15 ≤ b 15) (h2101 : 12 ≤ b 12)
    (h2124 : 11 ≤ b 11) (h2138 : 10 ≤ b 10) (h2630 : 29 ≤ C 15) (h2631 : C 15 ≤ 29) (branchEq : C 30 = 73) : False := by
  have h2660 : C 30 ≤ 73 := branchEq.le
  rcases a9 (C 32) h1890 h129 with hcase | hcase
  · exact N19 (R:=R) h57 h63 h67 h133 h137 h141 h145 h146 h149 h151 h153 h154 h155 h157 h161 h165 h167 h169 h171 h173 h177 h233 h263 h333 h348 h350 h371 h396 h403 h404 h405 h406 h425 h1888 h1910 h2630 h2631 hcase
  · exact N24 (R:=R) h43 h47 h51 h67 h81 h85 h89 h93 h113 h117 h130 h131 h133 h135 h137 h139 h141 h145 h165 h169 h173 h177 h333 h400 h437 h1857 h1874 h1875 h1888 h1891 h1892 h1893 h1894 h2101 h2124 h2138 h2631 h2660 hcase

end OddIntervalColoring.Replay45H134
