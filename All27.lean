module
public import Bx27G0
public import Bx27G192
public import Bx27G384
public import Bx27G576
public import Bx27Tree0
public import Bx27Base0
public import Bx27Base192
public import Bx27Base384
public import Bx27Base576
public import Bx27W0
public import Bx27W192
public import Bx27W384
public import Bx27W576
public import Bx27P0
public import Bx27P192
public import Bx27P384
public import Bx27P576
public import Bx27F0
public import Bx27F192
public import Bx27F384
public import Bx27F576
public import Bx27R0
public import Bx27R192
public import Bx27R384
public import Bx27R576
public import Bx27L0
public import Bx27L10
public import Bx27L20
public import Bx27L30
public import Bx27L40
public import Bx27L50
public import Bx27S0
public import Bx27S1
public import Bx27S2
public import Bx27S3
public import Bx27S4
public import Bx27S5
public import Bx27S6
public import Bx27S7
public import Bx27S8
public import Bx27S9
public import Bx27S10

@[expose] public section
namespace C27
set_option maxHeartbeats 1500000
theorem chkG_ok (i : Nat) (hi : i < 729) : chkG i = true := by
  by_cases h384 : i < 384
  ·
    by_cases h192 : i < 192
    ·
      by_cases h64 : i < 64
      ·
        exact spanCheck chkG 0 64 chkG_0 i (by omega) (by omega)
      by_cases h128 : i < 128
      ·
        exact spanCheck chkG 64 64 chkG_64 i (by omega) (by omega)
      exact spanCheck chkG 128 64 chkG_128 i (by omega) (by omega)
    by_cases h256 : i < 256
    ·
      exact spanCheck chkG 192 64 chkG_192 i (by omega) (by omega)
    by_cases h320 : i < 320
    ·
      exact spanCheck chkG 256 64 chkG_256 i (by omega) (by omega)
    exact spanCheck chkG 320 64 chkG_320 i (by omega) (by omega)
  by_cases h576 : i < 576
  ·
    by_cases h448 : i < 448
    ·
      exact spanCheck chkG 384 64 chkG_384 i (by omega) (by omega)
    by_cases h512 : i < 512
    ·
      exact spanCheck chkG 448 64 chkG_448 i (by omega) (by omega)
    exact spanCheck chkG 512 64 chkG_512 i (by omega) (by omega)
  by_cases h640 : i < 640
  ·
    exact spanCheck chkG 576 64 chkG_576 i (by omega) (by omega)
  by_cases h704 : i < 704
  ·
    exact spanCheck chkG 640 64 chkG_640 i (by omega) (by omega)
  exact spanCheck chkG 704 25 chkG_704 i (by omega) (by omega)
theorem chkTree_ok (i : Nat) (hi : i < 27) : chkTree i = true := by
  exact spanCheck chkTree 0 27 chkTree_0 i (by omega) (by omega)
theorem chkBase_ok (i : Nat) (hi : i < 729) : chkBase i = true := by
  by_cases h352 : i < 352
  ·
    by_cases h160 : i < 160
    ·
      by_cases h64 : i < 64
      ·
        by_cases h32 : i < 32
        ·
          exact spanCheck chkBase 0 32 chkBase_0 i (by omega) (by omega)
        exact spanCheck chkBase 32 32 chkBase_32 i (by omega) (by omega)
      by_cases h96 : i < 96
      ·
        exact spanCheck chkBase 64 32 chkBase_64 i (by omega) (by omega)
      by_cases h128 : i < 128
      ·
        exact spanCheck chkBase 96 32 chkBase_96 i (by omega) (by omega)
      exact spanCheck chkBase 128 32 chkBase_128 i (by omega) (by omega)
    by_cases h256 : i < 256
    ·
      by_cases h192 : i < 192
      ·
        exact spanCheck chkBase 160 32 chkBase_160 i (by omega) (by omega)
      by_cases h224 : i < 224
      ·
        exact spanCheck chkBase 192 32 chkBase_192 i (by omega) (by omega)
      exact spanCheck chkBase 224 32 chkBase_224 i (by omega) (by omega)
    by_cases h288 : i < 288
    ·
      exact spanCheck chkBase 256 32 chkBase_256 i (by omega) (by omega)
    by_cases h320 : i < 320
    ·
      exact spanCheck chkBase 288 32 chkBase_288 i (by omega) (by omega)
    exact spanCheck chkBase 320 32 chkBase_320 i (by omega) (by omega)
  by_cases h544 : i < 544
  ·
    by_cases h448 : i < 448
    ·
      by_cases h384 : i < 384
      ·
        exact spanCheck chkBase 352 32 chkBase_352 i (by omega) (by omega)
      by_cases h416 : i < 416
      ·
        exact spanCheck chkBase 384 32 chkBase_384 i (by omega) (by omega)
      exact spanCheck chkBase 416 32 chkBase_416 i (by omega) (by omega)
    by_cases h480 : i < 480
    ·
      exact spanCheck chkBase 448 32 chkBase_448 i (by omega) (by omega)
    by_cases h512 : i < 512
    ·
      exact spanCheck chkBase 480 32 chkBase_480 i (by omega) (by omega)
    exact spanCheck chkBase 512 32 chkBase_512 i (by omega) (by omega)
  by_cases h640 : i < 640
  ·
    by_cases h576 : i < 576
    ·
      exact spanCheck chkBase 544 32 chkBase_544 i (by omega) (by omega)
    by_cases h608 : i < 608
    ·
      exact spanCheck chkBase 576 32 chkBase_576 i (by omega) (by omega)
    exact spanCheck chkBase 608 32 chkBase_608 i (by omega) (by omega)
  by_cases h672 : i < 672
  ·
    exact spanCheck chkBase 640 32 chkBase_640 i (by omega) (by omega)
  by_cases h704 : i < 704
  ·
    exact spanCheck chkBase 672 32 chkBase_672 i (by omega) (by omega)
  exact spanCheck chkBase 704 25 chkBase_704 i (by omega) (by omega)
theorem chkW_ok (i : Nat) (hi : i < 729) : chkW i = true := by
  by_cases h368 : i < 368
  ·
    by_cases h176 : i < 176
    ·
      by_cases h80 : i < 80
      ·
        by_cases h32 : i < 32
        ·
          by_cases h16 : i < 16
          ·
            exact spanCheck chkW 0 16 chkW_0 i (by omega) (by omega)
          exact spanCheck chkW 16 16 chkW_16 i (by omega) (by omega)
        by_cases h48 : i < 48
        ·
          exact spanCheck chkW 32 16 chkW_32 i (by omega) (by omega)
        by_cases h64 : i < 64
        ·
          exact spanCheck chkW 48 16 chkW_48 i (by omega) (by omega)
        exact spanCheck chkW 64 16 chkW_64 i (by omega) (by omega)
      by_cases h128 : i < 128
      ·
        by_cases h96 : i < 96
        ·
          exact spanCheck chkW 80 16 chkW_80 i (by omega) (by omega)
        by_cases h112 : i < 112
        ·
          exact spanCheck chkW 96 16 chkW_96 i (by omega) (by omega)
        exact spanCheck chkW 112 16 chkW_112 i (by omega) (by omega)
      by_cases h144 : i < 144
      ·
        exact spanCheck chkW 128 16 chkW_128 i (by omega) (by omega)
      by_cases h160 : i < 160
      ·
        exact spanCheck chkW 144 16 chkW_144 i (by omega) (by omega)
      exact spanCheck chkW 160 16 chkW_160 i (by omega) (by omega)
    by_cases h272 : i < 272
    ·
      by_cases h224 : i < 224
      ·
        by_cases h192 : i < 192
        ·
          exact spanCheck chkW 176 16 chkW_176 i (by omega) (by omega)
        by_cases h208 : i < 208
        ·
          exact spanCheck chkW 192 16 chkW_192 i (by omega) (by omega)
        exact spanCheck chkW 208 16 chkW_208 i (by omega) (by omega)
      by_cases h240 : i < 240
      ·
        exact spanCheck chkW 224 16 chkW_224 i (by omega) (by omega)
      by_cases h256 : i < 256
      ·
        exact spanCheck chkW 240 16 chkW_240 i (by omega) (by omega)
      exact spanCheck chkW 256 16 chkW_256 i (by omega) (by omega)
    by_cases h320 : i < 320
    ·
      by_cases h288 : i < 288
      ·
        exact spanCheck chkW 272 16 chkW_272 i (by omega) (by omega)
      by_cases h304 : i < 304
      ·
        exact spanCheck chkW 288 16 chkW_288 i (by omega) (by omega)
      exact spanCheck chkW 304 16 chkW_304 i (by omega) (by omega)
    by_cases h336 : i < 336
    ·
      exact spanCheck chkW 320 16 chkW_320 i (by omega) (by omega)
    by_cases h352 : i < 352
    ·
      exact spanCheck chkW 336 16 chkW_336 i (by omega) (by omega)
    exact spanCheck chkW 352 16 chkW_352 i (by omega) (by omega)
  by_cases h544 : i < 544
  ·
    by_cases h448 : i < 448
    ·
      by_cases h400 : i < 400
      ·
        by_cases h384 : i < 384
        ·
          exact spanCheck chkW 368 16 chkW_368 i (by omega) (by omega)
        exact spanCheck chkW 384 16 chkW_384 i (by omega) (by omega)
      by_cases h416 : i < 416
      ·
        exact spanCheck chkW 400 16 chkW_400 i (by omega) (by omega)
      by_cases h432 : i < 432
      ·
        exact spanCheck chkW 416 16 chkW_416 i (by omega) (by omega)
      exact spanCheck chkW 432 16 chkW_432 i (by omega) (by omega)
    by_cases h496 : i < 496
    ·
      by_cases h464 : i < 464
      ·
        exact spanCheck chkW 448 16 chkW_448 i (by omega) (by omega)
      by_cases h480 : i < 480
      ·
        exact spanCheck chkW 464 16 chkW_464 i (by omega) (by omega)
      exact spanCheck chkW 480 16 chkW_480 i (by omega) (by omega)
    by_cases h512 : i < 512
    ·
      exact spanCheck chkW 496 16 chkW_496 i (by omega) (by omega)
    by_cases h528 : i < 528
    ·
      exact spanCheck chkW 512 16 chkW_512 i (by omega) (by omega)
    exact spanCheck chkW 528 16 chkW_528 i (by omega) (by omega)
  by_cases h640 : i < 640
  ·
    by_cases h592 : i < 592
    ·
      by_cases h560 : i < 560
      ·
        exact spanCheck chkW 544 16 chkW_544 i (by omega) (by omega)
      by_cases h576 : i < 576
      ·
        exact spanCheck chkW 560 16 chkW_560 i (by omega) (by omega)
      exact spanCheck chkW 576 16 chkW_576 i (by omega) (by omega)
    by_cases h608 : i < 608
    ·
      exact spanCheck chkW 592 16 chkW_592 i (by omega) (by omega)
    by_cases h624 : i < 624
    ·
      exact spanCheck chkW 608 16 chkW_608 i (by omega) (by omega)
    exact spanCheck chkW 624 16 chkW_624 i (by omega) (by omega)
  by_cases h688 : i < 688
  ·
    by_cases h656 : i < 656
    ·
      exact spanCheck chkW 640 16 chkW_640 i (by omega) (by omega)
    by_cases h672 : i < 672
    ·
      exact spanCheck chkW 656 16 chkW_656 i (by omega) (by omega)
    exact spanCheck chkW 672 16 chkW_672 i (by omega) (by omega)
  by_cases h704 : i < 704
  ·
    exact spanCheck chkW 688 16 chkW_688 i (by omega) (by omega)
  by_cases h720 : i < 720
  ·
    exact spanCheck chkW 704 16 chkW_704 i (by omega) (by omega)
  exact spanCheck chkW 720 9 chkW_720 i (by omega) (by omega)
theorem chkP_ok (i : Nat) (hi : i < 729) : chkP i = true := by
  by_cases h368 : i < 368
  ·
    by_cases h176 : i < 176
    ·
      by_cases h80 : i < 80
      ·
        by_cases h32 : i < 32
        ·
          by_cases h16 : i < 16
          ·
            exact spanCheck chkP 0 16 chkP_0 i (by omega) (by omega)
          exact spanCheck chkP 16 16 chkP_16 i (by omega) (by omega)
        by_cases h48 : i < 48
        ·
          exact spanCheck chkP 32 16 chkP_32 i (by omega) (by omega)
        by_cases h64 : i < 64
        ·
          exact spanCheck chkP 48 16 chkP_48 i (by omega) (by omega)
        exact spanCheck chkP 64 16 chkP_64 i (by omega) (by omega)
      by_cases h128 : i < 128
      ·
        by_cases h96 : i < 96
        ·
          exact spanCheck chkP 80 16 chkP_80 i (by omega) (by omega)
        by_cases h112 : i < 112
        ·
          exact spanCheck chkP 96 16 chkP_96 i (by omega) (by omega)
        exact spanCheck chkP 112 16 chkP_112 i (by omega) (by omega)
      by_cases h144 : i < 144
      ·
        exact spanCheck chkP 128 16 chkP_128 i (by omega) (by omega)
      by_cases h160 : i < 160
      ·
        exact spanCheck chkP 144 16 chkP_144 i (by omega) (by omega)
      exact spanCheck chkP 160 16 chkP_160 i (by omega) (by omega)
    by_cases h272 : i < 272
    ·
      by_cases h224 : i < 224
      ·
        by_cases h192 : i < 192
        ·
          exact spanCheck chkP 176 16 chkP_176 i (by omega) (by omega)
        by_cases h208 : i < 208
        ·
          exact spanCheck chkP 192 16 chkP_192 i (by omega) (by omega)
        exact spanCheck chkP 208 16 chkP_208 i (by omega) (by omega)
      by_cases h240 : i < 240
      ·
        exact spanCheck chkP 224 16 chkP_224 i (by omega) (by omega)
      by_cases h256 : i < 256
      ·
        exact spanCheck chkP 240 16 chkP_240 i (by omega) (by omega)
      exact spanCheck chkP 256 16 chkP_256 i (by omega) (by omega)
    by_cases h320 : i < 320
    ·
      by_cases h288 : i < 288
      ·
        exact spanCheck chkP 272 16 chkP_272 i (by omega) (by omega)
      by_cases h304 : i < 304
      ·
        exact spanCheck chkP 288 16 chkP_288 i (by omega) (by omega)
      exact spanCheck chkP 304 16 chkP_304 i (by omega) (by omega)
    by_cases h336 : i < 336
    ·
      exact spanCheck chkP 320 16 chkP_320 i (by omega) (by omega)
    by_cases h352 : i < 352
    ·
      exact spanCheck chkP 336 16 chkP_336 i (by omega) (by omega)
    exact spanCheck chkP 352 16 chkP_352 i (by omega) (by omega)
  by_cases h544 : i < 544
  ·
    by_cases h448 : i < 448
    ·
      by_cases h400 : i < 400
      ·
        by_cases h384 : i < 384
        ·
          exact spanCheck chkP 368 16 chkP_368 i (by omega) (by omega)
        exact spanCheck chkP 384 16 chkP_384 i (by omega) (by omega)
      by_cases h416 : i < 416
      ·
        exact spanCheck chkP 400 16 chkP_400 i (by omega) (by omega)
      by_cases h432 : i < 432
      ·
        exact spanCheck chkP 416 16 chkP_416 i (by omega) (by omega)
      exact spanCheck chkP 432 16 chkP_432 i (by omega) (by omega)
    by_cases h496 : i < 496
    ·
      by_cases h464 : i < 464
      ·
        exact spanCheck chkP 448 16 chkP_448 i (by omega) (by omega)
      by_cases h480 : i < 480
      ·
        exact spanCheck chkP 464 16 chkP_464 i (by omega) (by omega)
      exact spanCheck chkP 480 16 chkP_480 i (by omega) (by omega)
    by_cases h512 : i < 512
    ·
      exact spanCheck chkP 496 16 chkP_496 i (by omega) (by omega)
    by_cases h528 : i < 528
    ·
      exact spanCheck chkP 512 16 chkP_512 i (by omega) (by omega)
    exact spanCheck chkP 528 16 chkP_528 i (by omega) (by omega)
  by_cases h640 : i < 640
  ·
    by_cases h592 : i < 592
    ·
      by_cases h560 : i < 560
      ·
        exact spanCheck chkP 544 16 chkP_544 i (by omega) (by omega)
      by_cases h576 : i < 576
      ·
        exact spanCheck chkP 560 16 chkP_560 i (by omega) (by omega)
      exact spanCheck chkP 576 16 chkP_576 i (by omega) (by omega)
    by_cases h608 : i < 608
    ·
      exact spanCheck chkP 592 16 chkP_592 i (by omega) (by omega)
    by_cases h624 : i < 624
    ·
      exact spanCheck chkP 608 16 chkP_608 i (by omega) (by omega)
    exact spanCheck chkP 624 16 chkP_624 i (by omega) (by omega)
  by_cases h688 : i < 688
  ·
    by_cases h656 : i < 656
    ·
      exact spanCheck chkP 640 16 chkP_640 i (by omega) (by omega)
    by_cases h672 : i < 672
    ·
      exact spanCheck chkP 656 16 chkP_656 i (by omega) (by omega)
    exact spanCheck chkP 672 16 chkP_672 i (by omega) (by omega)
  by_cases h704 : i < 704
  ·
    exact spanCheck chkP 688 16 chkP_688 i (by omega) (by omega)
  by_cases h720 : i < 720
  ·
    exact spanCheck chkP 704 16 chkP_704 i (by omega) (by omega)
  exact spanCheck chkP 720 9 chkP_720 i (by omega) (by omega)
theorem chkF_ok (i : Nat) (hi : i < 729) : chkF i = true := by
  by_cases h368 : i < 368
  ·
    by_cases h176 : i < 176
    ·
      by_cases h80 : i < 80
      ·
        by_cases h32 : i < 32
        ·
          by_cases h16 : i < 16
          ·
            exact spanCheck chkF 0 16 chkF_0 i (by omega) (by omega)
          exact spanCheck chkF 16 16 chkF_16 i (by omega) (by omega)
        by_cases h48 : i < 48
        ·
          exact spanCheck chkF 32 16 chkF_32 i (by omega) (by omega)
        by_cases h64 : i < 64
        ·
          exact spanCheck chkF 48 16 chkF_48 i (by omega) (by omega)
        exact spanCheck chkF 64 16 chkF_64 i (by omega) (by omega)
      by_cases h128 : i < 128
      ·
        by_cases h96 : i < 96
        ·
          exact spanCheck chkF 80 16 chkF_80 i (by omega) (by omega)
        by_cases h112 : i < 112
        ·
          exact spanCheck chkF 96 16 chkF_96 i (by omega) (by omega)
        exact spanCheck chkF 112 16 chkF_112 i (by omega) (by omega)
      by_cases h144 : i < 144
      ·
        exact spanCheck chkF 128 16 chkF_128 i (by omega) (by omega)
      by_cases h160 : i < 160
      ·
        exact spanCheck chkF 144 16 chkF_144 i (by omega) (by omega)
      exact spanCheck chkF 160 16 chkF_160 i (by omega) (by omega)
    by_cases h272 : i < 272
    ·
      by_cases h224 : i < 224
      ·
        by_cases h192 : i < 192
        ·
          exact spanCheck chkF 176 16 chkF_176 i (by omega) (by omega)
        by_cases h208 : i < 208
        ·
          exact spanCheck chkF 192 16 chkF_192 i (by omega) (by omega)
        exact spanCheck chkF 208 16 chkF_208 i (by omega) (by omega)
      by_cases h240 : i < 240
      ·
        exact spanCheck chkF 224 16 chkF_224 i (by omega) (by omega)
      by_cases h256 : i < 256
      ·
        exact spanCheck chkF 240 16 chkF_240 i (by omega) (by omega)
      exact spanCheck chkF 256 16 chkF_256 i (by omega) (by omega)
    by_cases h320 : i < 320
    ·
      by_cases h288 : i < 288
      ·
        exact spanCheck chkF 272 16 chkF_272 i (by omega) (by omega)
      by_cases h304 : i < 304
      ·
        exact spanCheck chkF 288 16 chkF_288 i (by omega) (by omega)
      exact spanCheck chkF 304 16 chkF_304 i (by omega) (by omega)
    by_cases h336 : i < 336
    ·
      exact spanCheck chkF 320 16 chkF_320 i (by omega) (by omega)
    by_cases h352 : i < 352
    ·
      exact spanCheck chkF 336 16 chkF_336 i (by omega) (by omega)
    exact spanCheck chkF 352 16 chkF_352 i (by omega) (by omega)
  by_cases h544 : i < 544
  ·
    by_cases h448 : i < 448
    ·
      by_cases h400 : i < 400
      ·
        by_cases h384 : i < 384
        ·
          exact spanCheck chkF 368 16 chkF_368 i (by omega) (by omega)
        exact spanCheck chkF 384 16 chkF_384 i (by omega) (by omega)
      by_cases h416 : i < 416
      ·
        exact spanCheck chkF 400 16 chkF_400 i (by omega) (by omega)
      by_cases h432 : i < 432
      ·
        exact spanCheck chkF 416 16 chkF_416 i (by omega) (by omega)
      exact spanCheck chkF 432 16 chkF_432 i (by omega) (by omega)
    by_cases h496 : i < 496
    ·
      by_cases h464 : i < 464
      ·
        exact spanCheck chkF 448 16 chkF_448 i (by omega) (by omega)
      by_cases h480 : i < 480
      ·
        exact spanCheck chkF 464 16 chkF_464 i (by omega) (by omega)
      exact spanCheck chkF 480 16 chkF_480 i (by omega) (by omega)
    by_cases h512 : i < 512
    ·
      exact spanCheck chkF 496 16 chkF_496 i (by omega) (by omega)
    by_cases h528 : i < 528
    ·
      exact spanCheck chkF 512 16 chkF_512 i (by omega) (by omega)
    exact spanCheck chkF 528 16 chkF_528 i (by omega) (by omega)
  by_cases h640 : i < 640
  ·
    by_cases h592 : i < 592
    ·
      by_cases h560 : i < 560
      ·
        exact spanCheck chkF 544 16 chkF_544 i (by omega) (by omega)
      by_cases h576 : i < 576
      ·
        exact spanCheck chkF 560 16 chkF_560 i (by omega) (by omega)
      exact spanCheck chkF 576 16 chkF_576 i (by omega) (by omega)
    by_cases h608 : i < 608
    ·
      exact spanCheck chkF 592 16 chkF_592 i (by omega) (by omega)
    by_cases h624 : i < 624
    ·
      exact spanCheck chkF 608 16 chkF_608 i (by omega) (by omega)
    exact spanCheck chkF 624 16 chkF_624 i (by omega) (by omega)
  by_cases h688 : i < 688
  ·
    by_cases h656 : i < 656
    ·
      exact spanCheck chkF 640 16 chkF_640 i (by omega) (by omega)
    by_cases h672 : i < 672
    ·
      exact spanCheck chkF 656 16 chkF_656 i (by omega) (by omega)
    exact spanCheck chkF 672 16 chkF_672 i (by omega) (by omega)
  by_cases h704 : i < 704
  ·
    exact spanCheck chkF 688 16 chkF_688 i (by omega) (by omega)
  by_cases h720 : i < 720
  ·
    exact spanCheck chkF 704 16 chkF_704 i (by omega) (by omega)
  exact spanCheck chkF 720 9 chkF_720 i (by omega) (by omega)
theorem chkR_ok (i : Nat) (hi : i < 729) : chkR i = true := by
  by_cases h368 : i < 368
  ·
    by_cases h184 : i < 184
    ·
      by_cases h88 : i < 88
      ·
        by_cases h40 : i < 40
        ·
          by_cases h16 : i < 16
          ·
            by_cases h8 : i < 8
            ·
              exact spanCheck chkR 0 8 chkR_0 i (by omega) (by omega)
            exact spanCheck chkR 8 8 chkR_8 i (by omega) (by omega)
          by_cases h24 : i < 24
          ·
            exact spanCheck chkR 16 8 chkR_16 i (by omega) (by omega)
          by_cases h32 : i < 32
          ·
            exact spanCheck chkR 24 8 chkR_24 i (by omega) (by omega)
          exact spanCheck chkR 32 8 chkR_32 i (by omega) (by omega)
        by_cases h64 : i < 64
        ·
          by_cases h48 : i < 48
          ·
            exact spanCheck chkR 40 8 chkR_40 i (by omega) (by omega)
          by_cases h56 : i < 56
          ·
            exact spanCheck chkR 48 8 chkR_48 i (by omega) (by omega)
          exact spanCheck chkR 56 8 chkR_56 i (by omega) (by omega)
        by_cases h72 : i < 72
        ·
          exact spanCheck chkR 64 8 chkR_64 i (by omega) (by omega)
        by_cases h80 : i < 80
        ·
          exact spanCheck chkR 72 8 chkR_72 i (by omega) (by omega)
        exact spanCheck chkR 80 8 chkR_80 i (by omega) (by omega)
      by_cases h136 : i < 136
      ·
        by_cases h112 : i < 112
        ·
          by_cases h96 : i < 96
          ·
            exact spanCheck chkR 88 8 chkR_88 i (by omega) (by omega)
          by_cases h104 : i < 104
          ·
            exact spanCheck chkR 96 8 chkR_96 i (by omega) (by omega)
          exact spanCheck chkR 104 8 chkR_104 i (by omega) (by omega)
        by_cases h120 : i < 120
        ·
          exact spanCheck chkR 112 8 chkR_112 i (by omega) (by omega)
        by_cases h128 : i < 128
        ·
          exact spanCheck chkR 120 8 chkR_120 i (by omega) (by omega)
        exact spanCheck chkR 128 8 chkR_128 i (by omega) (by omega)
      by_cases h160 : i < 160
      ·
        by_cases h144 : i < 144
        ·
          exact spanCheck chkR 136 8 chkR_136 i (by omega) (by omega)
        by_cases h152 : i < 152
        ·
          exact spanCheck chkR 144 8 chkR_144 i (by omega) (by omega)
        exact spanCheck chkR 152 8 chkR_152 i (by omega) (by omega)
      by_cases h168 : i < 168
      ·
        exact spanCheck chkR 160 8 chkR_160 i (by omega) (by omega)
      by_cases h176 : i < 176
      ·
        exact spanCheck chkR 168 8 chkR_168 i (by omega) (by omega)
      exact spanCheck chkR 176 8 chkR_176 i (by omega) (by omega)
    by_cases h272 : i < 272
    ·
      by_cases h224 : i < 224
      ·
        by_cases h200 : i < 200
        ·
          by_cases h192 : i < 192
          ·
            exact spanCheck chkR 184 8 chkR_184 i (by omega) (by omega)
          exact spanCheck chkR 192 8 chkR_192 i (by omega) (by omega)
        by_cases h208 : i < 208
        ·
          exact spanCheck chkR 200 8 chkR_200 i (by omega) (by omega)
        by_cases h216 : i < 216
        ·
          exact spanCheck chkR 208 8 chkR_208 i (by omega) (by omega)
        exact spanCheck chkR 216 8 chkR_216 i (by omega) (by omega)
      by_cases h248 : i < 248
      ·
        by_cases h232 : i < 232
        ·
          exact spanCheck chkR 224 8 chkR_224 i (by omega) (by omega)
        by_cases h240 : i < 240
        ·
          exact spanCheck chkR 232 8 chkR_232 i (by omega) (by omega)
        exact spanCheck chkR 240 8 chkR_240 i (by omega) (by omega)
      by_cases h256 : i < 256
      ·
        exact spanCheck chkR 248 8 chkR_248 i (by omega) (by omega)
      by_cases h264 : i < 264
      ·
        exact spanCheck chkR 256 8 chkR_256 i (by omega) (by omega)
      exact spanCheck chkR 264 8 chkR_264 i (by omega) (by omega)
    by_cases h320 : i < 320
    ·
      by_cases h296 : i < 296
      ·
        by_cases h280 : i < 280
        ·
          exact spanCheck chkR 272 8 chkR_272 i (by omega) (by omega)
        by_cases h288 : i < 288
        ·
          exact spanCheck chkR 280 8 chkR_280 i (by omega) (by omega)
        exact spanCheck chkR 288 8 chkR_288 i (by omega) (by omega)
      by_cases h304 : i < 304
      ·
        exact spanCheck chkR 296 8 chkR_296 i (by omega) (by omega)
      by_cases h312 : i < 312
      ·
        exact spanCheck chkR 304 8 chkR_304 i (by omega) (by omega)
      exact spanCheck chkR 312 8 chkR_312 i (by omega) (by omega)
    by_cases h344 : i < 344
    ·
      by_cases h328 : i < 328
      ·
        exact spanCheck chkR 320 8 chkR_320 i (by omega) (by omega)
      by_cases h336 : i < 336
      ·
        exact spanCheck chkR 328 8 chkR_328 i (by omega) (by omega)
      exact spanCheck chkR 336 8 chkR_336 i (by omega) (by omega)
    by_cases h352 : i < 352
    ·
      exact spanCheck chkR 344 8 chkR_344 i (by omega) (by omega)
    by_cases h360 : i < 360
    ·
      exact spanCheck chkR 352 8 chkR_352 i (by omega) (by omega)
    exact spanCheck chkR 360 8 chkR_360 i (by omega) (by omega)
  by_cases h552 : i < 552
  ·
    by_cases h456 : i < 456
    ·
      by_cases h408 : i < 408
      ·
        by_cases h384 : i < 384
        ·
          by_cases h376 : i < 376
          ·
            exact spanCheck chkR 368 8 chkR_368 i (by omega) (by omega)
          exact spanCheck chkR 376 8 chkR_376 i (by omega) (by omega)
        by_cases h392 : i < 392
        ·
          exact spanCheck chkR 384 8 chkR_384 i (by omega) (by omega)
        by_cases h400 : i < 400
        ·
          exact spanCheck chkR 392 8 chkR_392 i (by omega) (by omega)
        exact spanCheck chkR 400 8 chkR_400 i (by omega) (by omega)
      by_cases h432 : i < 432
      ·
        by_cases h416 : i < 416
        ·
          exact spanCheck chkR 408 8 chkR_408 i (by omega) (by omega)
        by_cases h424 : i < 424
        ·
          exact spanCheck chkR 416 8 chkR_416 i (by omega) (by omega)
        exact spanCheck chkR 424 8 chkR_424 i (by omega) (by omega)
      by_cases h440 : i < 440
      ·
        exact spanCheck chkR 432 8 chkR_432 i (by omega) (by omega)
      by_cases h448 : i < 448
      ·
        exact spanCheck chkR 440 8 chkR_440 i (by omega) (by omega)
      exact spanCheck chkR 448 8 chkR_448 i (by omega) (by omega)
    by_cases h504 : i < 504
    ·
      by_cases h480 : i < 480
      ·
        by_cases h464 : i < 464
        ·
          exact spanCheck chkR 456 8 chkR_456 i (by omega) (by omega)
        by_cases h472 : i < 472
        ·
          exact spanCheck chkR 464 8 chkR_464 i (by omega) (by omega)
        exact spanCheck chkR 472 8 chkR_472 i (by omega) (by omega)
      by_cases h488 : i < 488
      ·
        exact spanCheck chkR 480 8 chkR_480 i (by omega) (by omega)
      by_cases h496 : i < 496
      ·
        exact spanCheck chkR 488 8 chkR_488 i (by omega) (by omega)
      exact spanCheck chkR 496 8 chkR_496 i (by omega) (by omega)
    by_cases h528 : i < 528
    ·
      by_cases h512 : i < 512
      ·
        exact spanCheck chkR 504 8 chkR_504 i (by omega) (by omega)
      by_cases h520 : i < 520
      ·
        exact spanCheck chkR 512 8 chkR_512 i (by omega) (by omega)
      exact spanCheck chkR 520 8 chkR_520 i (by omega) (by omega)
    by_cases h536 : i < 536
    ·
      exact spanCheck chkR 528 8 chkR_528 i (by omega) (by omega)
    by_cases h544 : i < 544
    ·
      exact spanCheck chkR 536 8 chkR_536 i (by omega) (by omega)
    exact spanCheck chkR 544 8 chkR_544 i (by omega) (by omega)
  by_cases h640 : i < 640
  ·
    by_cases h592 : i < 592
    ·
      by_cases h568 : i < 568
      ·
        by_cases h560 : i < 560
        ·
          exact spanCheck chkR 552 8 chkR_552 i (by omega) (by omega)
        exact spanCheck chkR 560 8 chkR_560 i (by omega) (by omega)
      by_cases h576 : i < 576
      ·
        exact spanCheck chkR 568 8 chkR_568 i (by omega) (by omega)
      by_cases h584 : i < 584
      ·
        exact spanCheck chkR 576 8 chkR_576 i (by omega) (by omega)
      exact spanCheck chkR 584 8 chkR_584 i (by omega) (by omega)
    by_cases h616 : i < 616
    ·
      by_cases h600 : i < 600
      ·
        exact spanCheck chkR 592 8 chkR_592 i (by omega) (by omega)
      by_cases h608 : i < 608
      ·
        exact spanCheck chkR 600 8 chkR_600 i (by omega) (by omega)
      exact spanCheck chkR 608 8 chkR_608 i (by omega) (by omega)
    by_cases h624 : i < 624
    ·
      exact spanCheck chkR 616 8 chkR_616 i (by omega) (by omega)
    by_cases h632 : i < 632
    ·
      exact spanCheck chkR 624 8 chkR_624 i (by omega) (by omega)
    exact spanCheck chkR 632 8 chkR_632 i (by omega) (by omega)
  by_cases h688 : i < 688
  ·
    by_cases h664 : i < 664
    ·
      by_cases h648 : i < 648
      ·
        exact spanCheck chkR 640 8 chkR_640 i (by omega) (by omega)
      by_cases h656 : i < 656
      ·
        exact spanCheck chkR 648 8 chkR_648 i (by omega) (by omega)
      exact spanCheck chkR 656 8 chkR_656 i (by omega) (by omega)
    by_cases h672 : i < 672
    ·
      exact spanCheck chkR 664 8 chkR_664 i (by omega) (by omega)
    by_cases h680 : i < 680
    ·
      exact spanCheck chkR 672 8 chkR_672 i (by omega) (by omega)
    exact spanCheck chkR 680 8 chkR_680 i (by omega) (by omega)
  by_cases h712 : i < 712
  ·
    by_cases h696 : i < 696
    ·
      exact spanCheck chkR 688 8 chkR_688 i (by omega) (by omega)
    by_cases h704 : i < 704
    ·
      exact spanCheck chkR 696 8 chkR_696 i (by omega) (by omega)
    exact spanCheck chkR 704 8 chkR_704 i (by omega) (by omega)
  by_cases h720 : i < 720
  ·
    exact spanCheck chkR 712 8 chkR_712 i (by omega) (by omega)
  by_cases h728 : i < 728
  ·
    exact spanCheck chkR 720 8 chkR_720 i (by omega) (by omega)
  exact spanCheck chkR 728 1 chkR_728 i (by omega) (by omega)
theorem chkL_ok (i : Nat) (hi : i < 53) : chkL i = true := by
  by_cases h26 : i < 26
  ·
    by_cases h13 : i < 13
    ·
      by_cases h6 : i < 6
      ·
        by_cases h3 : i < 3
        ·
          by_cases h1 : i < 1
          ·
            exact spanCheck chkL 0 1 chkL_0 i (by omega) (by omega)
          by_cases h2 : i < 2
          ·
            exact spanCheck chkL 1 1 chkL_1 i (by omega) (by omega)
          exact spanCheck chkL 2 1 chkL_2 i (by omega) (by omega)
        by_cases h4 : i < 4
        ·
          exact spanCheck chkL 3 1 chkL_3 i (by omega) (by omega)
        by_cases h5 : i < 5
        ·
          exact spanCheck chkL 4 1 chkL_4 i (by omega) (by omega)
        exact spanCheck chkL 5 1 chkL_5 i (by omega) (by omega)
      by_cases h9 : i < 9
      ·
        by_cases h7 : i < 7
        ·
          exact spanCheck chkL 6 1 chkL_6 i (by omega) (by omega)
        by_cases h8 : i < 8
        ·
          exact spanCheck chkL 7 1 chkL_7 i (by omega) (by omega)
        exact spanCheck chkL 8 1 chkL_8 i (by omega) (by omega)
      by_cases h11 : i < 11
      ·
        by_cases h10 : i < 10
        ·
          exact spanCheck chkL 9 1 chkL_9 i (by omega) (by omega)
        exact spanCheck chkL 10 1 chkL_10 i (by omega) (by omega)
      by_cases h12 : i < 12
      ·
        exact spanCheck chkL 11 1 chkL_11 i (by omega) (by omega)
      exact spanCheck chkL 12 1 chkL_12 i (by omega) (by omega)
    by_cases h19 : i < 19
    ·
      by_cases h16 : i < 16
      ·
        by_cases h14 : i < 14
        ·
          exact spanCheck chkL 13 1 chkL_13 i (by omega) (by omega)
        by_cases h15 : i < 15
        ·
          exact spanCheck chkL 14 1 chkL_14 i (by omega) (by omega)
        exact spanCheck chkL 15 1 chkL_15 i (by omega) (by omega)
      by_cases h17 : i < 17
      ·
        exact spanCheck chkL 16 1 chkL_16 i (by omega) (by omega)
      by_cases h18 : i < 18
      ·
        exact spanCheck chkL 17 1 chkL_17 i (by omega) (by omega)
      exact spanCheck chkL 18 1 chkL_18 i (by omega) (by omega)
    by_cases h22 : i < 22
    ·
      by_cases h20 : i < 20
      ·
        exact spanCheck chkL 19 1 chkL_19 i (by omega) (by omega)
      by_cases h21 : i < 21
      ·
        exact spanCheck chkL 20 1 chkL_20 i (by omega) (by omega)
      exact spanCheck chkL 21 1 chkL_21 i (by omega) (by omega)
    by_cases h24 : i < 24
    ·
      by_cases h23 : i < 23
      ·
        exact spanCheck chkL 22 1 chkL_22 i (by omega) (by omega)
      exact spanCheck chkL 23 1 chkL_23 i (by omega) (by omega)
    by_cases h25 : i < 25
    ·
      exact spanCheck chkL 24 1 chkL_24 i (by omega) (by omega)
    exact spanCheck chkL 25 1 chkL_25 i (by omega) (by omega)
  by_cases h39 : i < 39
  ·
    by_cases h32 : i < 32
    ·
      by_cases h29 : i < 29
      ·
        by_cases h27 : i < 27
        ·
          exact spanCheck chkL 26 1 chkL_26 i (by omega) (by omega)
        by_cases h28 : i < 28
        ·
          exact spanCheck chkL 27 1 chkL_27 i (by omega) (by omega)
        exact spanCheck chkL 28 1 chkL_28 i (by omega) (by omega)
      by_cases h30 : i < 30
      ·
        exact spanCheck chkL 29 1 chkL_29 i (by omega) (by omega)
      by_cases h31 : i < 31
      ·
        exact spanCheck chkL 30 1 chkL_30 i (by omega) (by omega)
      exact spanCheck chkL 31 1 chkL_31 i (by omega) (by omega)
    by_cases h35 : i < 35
    ·
      by_cases h33 : i < 33
      ·
        exact spanCheck chkL 32 1 chkL_32 i (by omega) (by omega)
      by_cases h34 : i < 34
      ·
        exact spanCheck chkL 33 1 chkL_33 i (by omega) (by omega)
      exact spanCheck chkL 34 1 chkL_34 i (by omega) (by omega)
    by_cases h37 : i < 37
    ·
      by_cases h36 : i < 36
      ·
        exact spanCheck chkL 35 1 chkL_35 i (by omega) (by omega)
      exact spanCheck chkL 36 1 chkL_36 i (by omega) (by omega)
    by_cases h38 : i < 38
    ·
      exact spanCheck chkL 37 1 chkL_37 i (by omega) (by omega)
    exact spanCheck chkL 38 1 chkL_38 i (by omega) (by omega)
  by_cases h46 : i < 46
  ·
    by_cases h42 : i < 42
    ·
      by_cases h40 : i < 40
      ·
        exact spanCheck chkL 39 1 chkL_39 i (by omega) (by omega)
      by_cases h41 : i < 41
      ·
        exact spanCheck chkL 40 1 chkL_40 i (by omega) (by omega)
      exact spanCheck chkL 41 1 chkL_41 i (by omega) (by omega)
    by_cases h44 : i < 44
    ·
      by_cases h43 : i < 43
      ·
        exact spanCheck chkL 42 1 chkL_42 i (by omega) (by omega)
      exact spanCheck chkL 43 1 chkL_43 i (by omega) (by omega)
    by_cases h45 : i < 45
    ·
      exact spanCheck chkL 44 1 chkL_44 i (by omega) (by omega)
    exact spanCheck chkL 45 1 chkL_45 i (by omega) (by omega)
  by_cases h49 : i < 49
  ·
    by_cases h47 : i < 47
    ·
      exact spanCheck chkL 46 1 chkL_46 i (by omega) (by omega)
    by_cases h48 : i < 48
    ·
      exact spanCheck chkL 47 1 chkL_47 i (by omega) (by omega)
    exact spanCheck chkL 48 1 chkL_48 i (by omega) (by omega)
  by_cases h51 : i < 51
  ·
    by_cases h50 : i < 50
    ·
      exact spanCheck chkL 49 1 chkL_49 i (by omega) (by omega)
    exact spanCheck chkL 50 1 chkL_50 i (by omega) (by omega)
  by_cases h52 : i < 52
  ·
    exact spanCheck chkL 51 1 chkL_51 i (by omega) (by omega)
  exact spanCheck chkL 52 1 chkL_52 i (by omega) (by omega)
theorem allS : ∀ i < 53, ∀ t < 27*height (gen i), chkS i t = true := by
  intro i hi
  by_cases e0 : i = 0
  · subst i; exact done0
  by_cases e1 : i = 1
  · subst i; exact done1
  by_cases e2 : i = 2
  · subst i; exact done2
  by_cases e3 : i = 3
  · subst i; exact done3
  by_cases e4 : i = 4
  · subst i; exact done4
  by_cases e5 : i = 5
  · subst i; exact done5
  by_cases e6 : i = 6
  · subst i; exact done6
  by_cases e7 : i = 7
  · subst i; exact done7
  by_cases e8 : i = 8
  · subst i; exact done8
  by_cases e9 : i = 9
  · subst i; exact done9
  by_cases e10 : i = 10
  · subst i; exact done10
  by_cases e11 : i = 11
  · subst i; exact done11
  by_cases e12 : i = 12
  · subst i; exact done12
  by_cases e13 : i = 13
  · subst i; exact done13
  by_cases e14 : i = 14
  · subst i; exact done14
  by_cases e15 : i = 15
  · subst i; exact done15
  by_cases e16 : i = 16
  · subst i; exact done16
  by_cases e17 : i = 17
  · subst i; exact done17
  by_cases e18 : i = 18
  · subst i; exact done18
  by_cases e19 : i = 19
  · subst i; exact done19
  by_cases e20 : i = 20
  · subst i; exact done20
  by_cases e21 : i = 21
  · subst i; exact done21
  by_cases e22 : i = 22
  · subst i; exact done22
  by_cases e23 : i = 23
  · subst i; exact done23
  by_cases e24 : i = 24
  · subst i; exact done24
  by_cases e25 : i = 25
  · subst i; exact done25
  by_cases e26 : i = 26
  · subst i; exact done26
  by_cases e27 : i = 27
  · subst i; exact done27
  by_cases e28 : i = 28
  · subst i; exact done28
  by_cases e29 : i = 29
  · subst i; exact done29
  by_cases e30 : i = 30
  · subst i; exact done30
  by_cases e31 : i = 31
  · subst i; exact done31
  by_cases e32 : i = 32
  · subst i; exact done32
  by_cases e33 : i = 33
  · subst i; exact done33
  by_cases e34 : i = 34
  · subst i; exact done34
  by_cases e35 : i = 35
  · subst i; exact done35
  by_cases e36 : i = 36
  · subst i; exact done36
  by_cases e37 : i = 37
  · subst i; exact done37
  by_cases e38 : i = 38
  · subst i; exact done38
  by_cases e39 : i = 39
  · subst i; exact done39
  by_cases e40 : i = 40
  · subst i; exact done40
  by_cases e41 : i = 41
  · subst i; exact done41
  by_cases e42 : i = 42
  · subst i; exact done42
  by_cases e43 : i = 43
  · subst i; exact done43
  by_cases e44 : i = 44
  · subst i; exact done44
  by_cases e45 : i = 45
  · subst i; exact done45
  by_cases e46 : i = 46
  · subst i; exact done46
  by_cases e47 : i = 47
  · subst i; exact done47
  by_cases e48 : i = 48
  · subst i; exact done48
  by_cases e49 : i = 49
  · subst i; exact done49
  by_cases e50 : i = 50
  · subst i; exact done50
  by_cases e51 : i = 51
  · subst i; exact done51
  by_cases e52 : i = 52
  · subst i; exact done52
  omega
end C27
