module
public import Bx32G0
public import Bx32G192
public import Bx32G384
public import Bx32G576
public import Bx32G768
public import Bx32G960
public import Bx32Tree0
public import Bx32Base0
public import Bx32Base192
public import Bx32Base384
public import Bx32Base576
public import Bx32Base768
public import Bx32Base960
public import Bx32W0
public import Bx32W192
public import Bx32W384
public import Bx32W576
public import Bx32W768
public import Bx32W960
public import Bx32P0
public import Bx32P192
public import Bx32P384
public import Bx32P576
public import Bx32P768
public import Bx32P960
public import Bx32F0
public import Bx32F192
public import Bx32F384
public import Bx32F576
public import Bx32F768
public import Bx32F960
public import Bx32R0
public import Bx32R192
public import Bx32R384
public import Bx32R576
public import Bx32R768
public import Bx32R960
public import Bx32L0
public import Bx32L10
public import Bx32L20
public import Bx32L30
public import Bx32L40
public import Bx32L50
public import Bx32L60
public import Bx32L70
public import Bx32L80
public import Bx32L90
public import Bx32S0
public import Bx32S1
public import Bx32S2
public import Bx32S3
public import Bx32S4
public import Bx32S5
public import Bx32S6
public import Bx32S7
public import Bx32S8
public import Bx32S9
public import Bx32S10
public import Bx32S11
public import Bx32S12
public import Bx32S13
public import Bx32S14
public import Bx32S15
public import Bx32S16
public import Bx32S17
public import Bx32S18
public import Bx32S19
public import Bx32S20
public import Bx32S21
public import Bx32S22
public import Bx32S23

@[expose] public section
namespace C32
set_option maxHeartbeats 1500000
theorem chkG_ok (i : Nat) (hi : i < 1024) : chkG i = true := by
  by_cases h512 : i < 512
  ·
    by_cases h256 : i < 256
    ·
      by_cases h128 : i < 128
      ·
        by_cases h64 : i < 64
        ·
          exact spanCheck chkG 0 64 chkG_0 i (by omega) (by omega)
        exact spanCheck chkG 64 64 chkG_64 i (by omega) (by omega)
      by_cases h192 : i < 192
      ·
        exact spanCheck chkG 128 64 chkG_128 i (by omega) (by omega)
      exact spanCheck chkG 192 64 chkG_192 i (by omega) (by omega)
    by_cases h384 : i < 384
    ·
      by_cases h320 : i < 320
      ·
        exact spanCheck chkG 256 64 chkG_256 i (by omega) (by omega)
      exact spanCheck chkG 320 64 chkG_320 i (by omega) (by omega)
    by_cases h448 : i < 448
    ·
      exact spanCheck chkG 384 64 chkG_384 i (by omega) (by omega)
    exact spanCheck chkG 448 64 chkG_448 i (by omega) (by omega)
  by_cases h768 : i < 768
  ·
    by_cases h640 : i < 640
    ·
      by_cases h576 : i < 576
      ·
        exact spanCheck chkG 512 64 chkG_512 i (by omega) (by omega)
      exact spanCheck chkG 576 64 chkG_576 i (by omega) (by omega)
    by_cases h704 : i < 704
    ·
      exact spanCheck chkG 640 64 chkG_640 i (by omega) (by omega)
    exact spanCheck chkG 704 64 chkG_704 i (by omega) (by omega)
  by_cases h896 : i < 896
  ·
    by_cases h832 : i < 832
    ·
      exact spanCheck chkG 768 64 chkG_768 i (by omega) (by omega)
    exact spanCheck chkG 832 64 chkG_832 i (by omega) (by omega)
  by_cases h960 : i < 960
  ·
    exact spanCheck chkG 896 64 chkG_896 i (by omega) (by omega)
  exact spanCheck chkG 960 64 chkG_960 i (by omega) (by omega)
theorem chkTree_ok (i : Nat) (hi : i < 32) : chkTree i = true := by
  exact spanCheck chkTree 0 32 chkTree_0 i (by omega) (by omega)
theorem chkBase_ok (i : Nat) (hi : i < 1024) : chkBase i = true := by
  by_cases h512 : i < 512
  ·
    by_cases h256 : i < 256
    ·
      by_cases h128 : i < 128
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
        exact spanCheck chkBase 96 32 chkBase_96 i (by omega) (by omega)
      by_cases h192 : i < 192
      ·
        by_cases h160 : i < 160
        ·
          exact spanCheck chkBase 128 32 chkBase_128 i (by omega) (by omega)
        exact spanCheck chkBase 160 32 chkBase_160 i (by omega) (by omega)
      by_cases h224 : i < 224
      ·
        exact spanCheck chkBase 192 32 chkBase_192 i (by omega) (by omega)
      exact spanCheck chkBase 224 32 chkBase_224 i (by omega) (by omega)
    by_cases h384 : i < 384
    ·
      by_cases h320 : i < 320
      ·
        by_cases h288 : i < 288
        ·
          exact spanCheck chkBase 256 32 chkBase_256 i (by omega) (by omega)
        exact spanCheck chkBase 288 32 chkBase_288 i (by omega) (by omega)
      by_cases h352 : i < 352
      ·
        exact spanCheck chkBase 320 32 chkBase_320 i (by omega) (by omega)
      exact spanCheck chkBase 352 32 chkBase_352 i (by omega) (by omega)
    by_cases h448 : i < 448
    ·
      by_cases h416 : i < 416
      ·
        exact spanCheck chkBase 384 32 chkBase_384 i (by omega) (by omega)
      exact spanCheck chkBase 416 32 chkBase_416 i (by omega) (by omega)
    by_cases h480 : i < 480
    ·
      exact spanCheck chkBase 448 32 chkBase_448 i (by omega) (by omega)
    exact spanCheck chkBase 480 32 chkBase_480 i (by omega) (by omega)
  by_cases h768 : i < 768
  ·
    by_cases h640 : i < 640
    ·
      by_cases h576 : i < 576
      ·
        by_cases h544 : i < 544
        ·
          exact spanCheck chkBase 512 32 chkBase_512 i (by omega) (by omega)
        exact spanCheck chkBase 544 32 chkBase_544 i (by omega) (by omega)
      by_cases h608 : i < 608
      ·
        exact spanCheck chkBase 576 32 chkBase_576 i (by omega) (by omega)
      exact spanCheck chkBase 608 32 chkBase_608 i (by omega) (by omega)
    by_cases h704 : i < 704
    ·
      by_cases h672 : i < 672
      ·
        exact spanCheck chkBase 640 32 chkBase_640 i (by omega) (by omega)
      exact spanCheck chkBase 672 32 chkBase_672 i (by omega) (by omega)
    by_cases h736 : i < 736
    ·
      exact spanCheck chkBase 704 32 chkBase_704 i (by omega) (by omega)
    exact spanCheck chkBase 736 32 chkBase_736 i (by omega) (by omega)
  by_cases h896 : i < 896
  ·
    by_cases h832 : i < 832
    ·
      by_cases h800 : i < 800
      ·
        exact spanCheck chkBase 768 32 chkBase_768 i (by omega) (by omega)
      exact spanCheck chkBase 800 32 chkBase_800 i (by omega) (by omega)
    by_cases h864 : i < 864
    ·
      exact spanCheck chkBase 832 32 chkBase_832 i (by omega) (by omega)
    exact spanCheck chkBase 864 32 chkBase_864 i (by omega) (by omega)
  by_cases h960 : i < 960
  ·
    by_cases h928 : i < 928
    ·
      exact spanCheck chkBase 896 32 chkBase_896 i (by omega) (by omega)
    exact spanCheck chkBase 928 32 chkBase_928 i (by omega) (by omega)
  by_cases h992 : i < 992
  ·
    exact spanCheck chkBase 960 32 chkBase_960 i (by omega) (by omega)
  exact spanCheck chkBase 992 32 chkBase_992 i (by omega) (by omega)
theorem chkW_ok (i : Nat) (hi : i < 1024) : chkW i = true := by
  by_cases h512 : i < 512
  ·
    by_cases h256 : i < 256
    ·
      by_cases h128 : i < 128
      ·
        by_cases h64 : i < 64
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
          exact spanCheck chkW 48 16 chkW_48 i (by omega) (by omega)
        by_cases h96 : i < 96
        ·
          by_cases h80 : i < 80
          ·
            exact spanCheck chkW 64 16 chkW_64 i (by omega) (by omega)
          exact spanCheck chkW 80 16 chkW_80 i (by omega) (by omega)
        by_cases h112 : i < 112
        ·
          exact spanCheck chkW 96 16 chkW_96 i (by omega) (by omega)
        exact spanCheck chkW 112 16 chkW_112 i (by omega) (by omega)
      by_cases h192 : i < 192
      ·
        by_cases h160 : i < 160
        ·
          by_cases h144 : i < 144
          ·
            exact spanCheck chkW 128 16 chkW_128 i (by omega) (by omega)
          exact spanCheck chkW 144 16 chkW_144 i (by omega) (by omega)
        by_cases h176 : i < 176
        ·
          exact spanCheck chkW 160 16 chkW_160 i (by omega) (by omega)
        exact spanCheck chkW 176 16 chkW_176 i (by omega) (by omega)
      by_cases h224 : i < 224
      ·
        by_cases h208 : i < 208
        ·
          exact spanCheck chkW 192 16 chkW_192 i (by omega) (by omega)
        exact spanCheck chkW 208 16 chkW_208 i (by omega) (by omega)
      by_cases h240 : i < 240
      ·
        exact spanCheck chkW 224 16 chkW_224 i (by omega) (by omega)
      exact spanCheck chkW 240 16 chkW_240 i (by omega) (by omega)
    by_cases h384 : i < 384
    ·
      by_cases h320 : i < 320
      ·
        by_cases h288 : i < 288
        ·
          by_cases h272 : i < 272
          ·
            exact spanCheck chkW 256 16 chkW_256 i (by omega) (by omega)
          exact spanCheck chkW 272 16 chkW_272 i (by omega) (by omega)
        by_cases h304 : i < 304
        ·
          exact spanCheck chkW 288 16 chkW_288 i (by omega) (by omega)
        exact spanCheck chkW 304 16 chkW_304 i (by omega) (by omega)
      by_cases h352 : i < 352
      ·
        by_cases h336 : i < 336
        ·
          exact spanCheck chkW 320 16 chkW_320 i (by omega) (by omega)
        exact spanCheck chkW 336 16 chkW_336 i (by omega) (by omega)
      by_cases h368 : i < 368
      ·
        exact spanCheck chkW 352 16 chkW_352 i (by omega) (by omega)
      exact spanCheck chkW 368 16 chkW_368 i (by omega) (by omega)
    by_cases h448 : i < 448
    ·
      by_cases h416 : i < 416
      ·
        by_cases h400 : i < 400
        ·
          exact spanCheck chkW 384 16 chkW_384 i (by omega) (by omega)
        exact spanCheck chkW 400 16 chkW_400 i (by omega) (by omega)
      by_cases h432 : i < 432
      ·
        exact spanCheck chkW 416 16 chkW_416 i (by omega) (by omega)
      exact spanCheck chkW 432 16 chkW_432 i (by omega) (by omega)
    by_cases h480 : i < 480
    ·
      by_cases h464 : i < 464
      ·
        exact spanCheck chkW 448 16 chkW_448 i (by omega) (by omega)
      exact spanCheck chkW 464 16 chkW_464 i (by omega) (by omega)
    by_cases h496 : i < 496
    ·
      exact spanCheck chkW 480 16 chkW_480 i (by omega) (by omega)
    exact spanCheck chkW 496 16 chkW_496 i (by omega) (by omega)
  by_cases h768 : i < 768
  ·
    by_cases h640 : i < 640
    ·
      by_cases h576 : i < 576
      ·
        by_cases h544 : i < 544
        ·
          by_cases h528 : i < 528
          ·
            exact spanCheck chkW 512 16 chkW_512 i (by omega) (by omega)
          exact spanCheck chkW 528 16 chkW_528 i (by omega) (by omega)
        by_cases h560 : i < 560
        ·
          exact spanCheck chkW 544 16 chkW_544 i (by omega) (by omega)
        exact spanCheck chkW 560 16 chkW_560 i (by omega) (by omega)
      by_cases h608 : i < 608
      ·
        by_cases h592 : i < 592
        ·
          exact spanCheck chkW 576 16 chkW_576 i (by omega) (by omega)
        exact spanCheck chkW 592 16 chkW_592 i (by omega) (by omega)
      by_cases h624 : i < 624
      ·
        exact spanCheck chkW 608 16 chkW_608 i (by omega) (by omega)
      exact spanCheck chkW 624 16 chkW_624 i (by omega) (by omega)
    by_cases h704 : i < 704
    ·
      by_cases h672 : i < 672
      ·
        by_cases h656 : i < 656
        ·
          exact spanCheck chkW 640 16 chkW_640 i (by omega) (by omega)
        exact spanCheck chkW 656 16 chkW_656 i (by omega) (by omega)
      by_cases h688 : i < 688
      ·
        exact spanCheck chkW 672 16 chkW_672 i (by omega) (by omega)
      exact spanCheck chkW 688 16 chkW_688 i (by omega) (by omega)
    by_cases h736 : i < 736
    ·
      by_cases h720 : i < 720
      ·
        exact spanCheck chkW 704 16 chkW_704 i (by omega) (by omega)
      exact spanCheck chkW 720 16 chkW_720 i (by omega) (by omega)
    by_cases h752 : i < 752
    ·
      exact spanCheck chkW 736 16 chkW_736 i (by omega) (by omega)
    exact spanCheck chkW 752 16 chkW_752 i (by omega) (by omega)
  by_cases h896 : i < 896
  ·
    by_cases h832 : i < 832
    ·
      by_cases h800 : i < 800
      ·
        by_cases h784 : i < 784
        ·
          exact spanCheck chkW 768 16 chkW_768 i (by omega) (by omega)
        exact spanCheck chkW 784 16 chkW_784 i (by omega) (by omega)
      by_cases h816 : i < 816
      ·
        exact spanCheck chkW 800 16 chkW_800 i (by omega) (by omega)
      exact spanCheck chkW 816 16 chkW_816 i (by omega) (by omega)
    by_cases h864 : i < 864
    ·
      by_cases h848 : i < 848
      ·
        exact spanCheck chkW 832 16 chkW_832 i (by omega) (by omega)
      exact spanCheck chkW 848 16 chkW_848 i (by omega) (by omega)
    by_cases h880 : i < 880
    ·
      exact spanCheck chkW 864 16 chkW_864 i (by omega) (by omega)
    exact spanCheck chkW 880 16 chkW_880 i (by omega) (by omega)
  by_cases h960 : i < 960
  ·
    by_cases h928 : i < 928
    ·
      by_cases h912 : i < 912
      ·
        exact spanCheck chkW 896 16 chkW_896 i (by omega) (by omega)
      exact spanCheck chkW 912 16 chkW_912 i (by omega) (by omega)
    by_cases h944 : i < 944
    ·
      exact spanCheck chkW 928 16 chkW_928 i (by omega) (by omega)
    exact spanCheck chkW 944 16 chkW_944 i (by omega) (by omega)
  by_cases h992 : i < 992
  ·
    by_cases h976 : i < 976
    ·
      exact spanCheck chkW 960 16 chkW_960 i (by omega) (by omega)
    exact spanCheck chkW 976 16 chkW_976 i (by omega) (by omega)
  by_cases h1008 : i < 1008
  ·
    exact spanCheck chkW 992 16 chkW_992 i (by omega) (by omega)
  exact spanCheck chkW 1008 16 chkW_1008 i (by omega) (by omega)
theorem chkP_ok (i : Nat) (hi : i < 1024) : chkP i = true := by
  by_cases h512 : i < 512
  ·
    by_cases h256 : i < 256
    ·
      by_cases h128 : i < 128
      ·
        by_cases h64 : i < 64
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
          exact spanCheck chkP 48 16 chkP_48 i (by omega) (by omega)
        by_cases h96 : i < 96
        ·
          by_cases h80 : i < 80
          ·
            exact spanCheck chkP 64 16 chkP_64 i (by omega) (by omega)
          exact spanCheck chkP 80 16 chkP_80 i (by omega) (by omega)
        by_cases h112 : i < 112
        ·
          exact spanCheck chkP 96 16 chkP_96 i (by omega) (by omega)
        exact spanCheck chkP 112 16 chkP_112 i (by omega) (by omega)
      by_cases h192 : i < 192
      ·
        by_cases h160 : i < 160
        ·
          by_cases h144 : i < 144
          ·
            exact spanCheck chkP 128 16 chkP_128 i (by omega) (by omega)
          exact spanCheck chkP 144 16 chkP_144 i (by omega) (by omega)
        by_cases h176 : i < 176
        ·
          exact spanCheck chkP 160 16 chkP_160 i (by omega) (by omega)
        exact spanCheck chkP 176 16 chkP_176 i (by omega) (by omega)
      by_cases h224 : i < 224
      ·
        by_cases h208 : i < 208
        ·
          exact spanCheck chkP 192 16 chkP_192 i (by omega) (by omega)
        exact spanCheck chkP 208 16 chkP_208 i (by omega) (by omega)
      by_cases h240 : i < 240
      ·
        exact spanCheck chkP 224 16 chkP_224 i (by omega) (by omega)
      exact spanCheck chkP 240 16 chkP_240 i (by omega) (by omega)
    by_cases h384 : i < 384
    ·
      by_cases h320 : i < 320
      ·
        by_cases h288 : i < 288
        ·
          by_cases h272 : i < 272
          ·
            exact spanCheck chkP 256 16 chkP_256 i (by omega) (by omega)
          exact spanCheck chkP 272 16 chkP_272 i (by omega) (by omega)
        by_cases h304 : i < 304
        ·
          exact spanCheck chkP 288 16 chkP_288 i (by omega) (by omega)
        exact spanCheck chkP 304 16 chkP_304 i (by omega) (by omega)
      by_cases h352 : i < 352
      ·
        by_cases h336 : i < 336
        ·
          exact spanCheck chkP 320 16 chkP_320 i (by omega) (by omega)
        exact spanCheck chkP 336 16 chkP_336 i (by omega) (by omega)
      by_cases h368 : i < 368
      ·
        exact spanCheck chkP 352 16 chkP_352 i (by omega) (by omega)
      exact spanCheck chkP 368 16 chkP_368 i (by omega) (by omega)
    by_cases h448 : i < 448
    ·
      by_cases h416 : i < 416
      ·
        by_cases h400 : i < 400
        ·
          exact spanCheck chkP 384 16 chkP_384 i (by omega) (by omega)
        exact spanCheck chkP 400 16 chkP_400 i (by omega) (by omega)
      by_cases h432 : i < 432
      ·
        exact spanCheck chkP 416 16 chkP_416 i (by omega) (by omega)
      exact spanCheck chkP 432 16 chkP_432 i (by omega) (by omega)
    by_cases h480 : i < 480
    ·
      by_cases h464 : i < 464
      ·
        exact spanCheck chkP 448 16 chkP_448 i (by omega) (by omega)
      exact spanCheck chkP 464 16 chkP_464 i (by omega) (by omega)
    by_cases h496 : i < 496
    ·
      exact spanCheck chkP 480 16 chkP_480 i (by omega) (by omega)
    exact spanCheck chkP 496 16 chkP_496 i (by omega) (by omega)
  by_cases h768 : i < 768
  ·
    by_cases h640 : i < 640
    ·
      by_cases h576 : i < 576
      ·
        by_cases h544 : i < 544
        ·
          by_cases h528 : i < 528
          ·
            exact spanCheck chkP 512 16 chkP_512 i (by omega) (by omega)
          exact spanCheck chkP 528 16 chkP_528 i (by omega) (by omega)
        by_cases h560 : i < 560
        ·
          exact spanCheck chkP 544 16 chkP_544 i (by omega) (by omega)
        exact spanCheck chkP 560 16 chkP_560 i (by omega) (by omega)
      by_cases h608 : i < 608
      ·
        by_cases h592 : i < 592
        ·
          exact spanCheck chkP 576 16 chkP_576 i (by omega) (by omega)
        exact spanCheck chkP 592 16 chkP_592 i (by omega) (by omega)
      by_cases h624 : i < 624
      ·
        exact spanCheck chkP 608 16 chkP_608 i (by omega) (by omega)
      exact spanCheck chkP 624 16 chkP_624 i (by omega) (by omega)
    by_cases h704 : i < 704
    ·
      by_cases h672 : i < 672
      ·
        by_cases h656 : i < 656
        ·
          exact spanCheck chkP 640 16 chkP_640 i (by omega) (by omega)
        exact spanCheck chkP 656 16 chkP_656 i (by omega) (by omega)
      by_cases h688 : i < 688
      ·
        exact spanCheck chkP 672 16 chkP_672 i (by omega) (by omega)
      exact spanCheck chkP 688 16 chkP_688 i (by omega) (by omega)
    by_cases h736 : i < 736
    ·
      by_cases h720 : i < 720
      ·
        exact spanCheck chkP 704 16 chkP_704 i (by omega) (by omega)
      exact spanCheck chkP 720 16 chkP_720 i (by omega) (by omega)
    by_cases h752 : i < 752
    ·
      exact spanCheck chkP 736 16 chkP_736 i (by omega) (by omega)
    exact spanCheck chkP 752 16 chkP_752 i (by omega) (by omega)
  by_cases h896 : i < 896
  ·
    by_cases h832 : i < 832
    ·
      by_cases h800 : i < 800
      ·
        by_cases h784 : i < 784
        ·
          exact spanCheck chkP 768 16 chkP_768 i (by omega) (by omega)
        exact spanCheck chkP 784 16 chkP_784 i (by omega) (by omega)
      by_cases h816 : i < 816
      ·
        exact spanCheck chkP 800 16 chkP_800 i (by omega) (by omega)
      exact spanCheck chkP 816 16 chkP_816 i (by omega) (by omega)
    by_cases h864 : i < 864
    ·
      by_cases h848 : i < 848
      ·
        exact spanCheck chkP 832 16 chkP_832 i (by omega) (by omega)
      exact spanCheck chkP 848 16 chkP_848 i (by omega) (by omega)
    by_cases h880 : i < 880
    ·
      exact spanCheck chkP 864 16 chkP_864 i (by omega) (by omega)
    exact spanCheck chkP 880 16 chkP_880 i (by omega) (by omega)
  by_cases h960 : i < 960
  ·
    by_cases h928 : i < 928
    ·
      by_cases h912 : i < 912
      ·
        exact spanCheck chkP 896 16 chkP_896 i (by omega) (by omega)
      exact spanCheck chkP 912 16 chkP_912 i (by omega) (by omega)
    by_cases h944 : i < 944
    ·
      exact spanCheck chkP 928 16 chkP_928 i (by omega) (by omega)
    exact spanCheck chkP 944 16 chkP_944 i (by omega) (by omega)
  by_cases h992 : i < 992
  ·
    by_cases h976 : i < 976
    ·
      exact spanCheck chkP 960 16 chkP_960 i (by omega) (by omega)
    exact spanCheck chkP 976 16 chkP_976 i (by omega) (by omega)
  by_cases h1008 : i < 1008
  ·
    exact spanCheck chkP 992 16 chkP_992 i (by omega) (by omega)
  exact spanCheck chkP 1008 16 chkP_1008 i (by omega) (by omega)
theorem chkF_ok (i : Nat) (hi : i < 1024) : chkF i = true := by
  by_cases h512 : i < 512
  ·
    by_cases h256 : i < 256
    ·
      by_cases h128 : i < 128
      ·
        by_cases h64 : i < 64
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
          exact spanCheck chkF 48 16 chkF_48 i (by omega) (by omega)
        by_cases h96 : i < 96
        ·
          by_cases h80 : i < 80
          ·
            exact spanCheck chkF 64 16 chkF_64 i (by omega) (by omega)
          exact spanCheck chkF 80 16 chkF_80 i (by omega) (by omega)
        by_cases h112 : i < 112
        ·
          exact spanCheck chkF 96 16 chkF_96 i (by omega) (by omega)
        exact spanCheck chkF 112 16 chkF_112 i (by omega) (by omega)
      by_cases h192 : i < 192
      ·
        by_cases h160 : i < 160
        ·
          by_cases h144 : i < 144
          ·
            exact spanCheck chkF 128 16 chkF_128 i (by omega) (by omega)
          exact spanCheck chkF 144 16 chkF_144 i (by omega) (by omega)
        by_cases h176 : i < 176
        ·
          exact spanCheck chkF 160 16 chkF_160 i (by omega) (by omega)
        exact spanCheck chkF 176 16 chkF_176 i (by omega) (by omega)
      by_cases h224 : i < 224
      ·
        by_cases h208 : i < 208
        ·
          exact spanCheck chkF 192 16 chkF_192 i (by omega) (by omega)
        exact spanCheck chkF 208 16 chkF_208 i (by omega) (by omega)
      by_cases h240 : i < 240
      ·
        exact spanCheck chkF 224 16 chkF_224 i (by omega) (by omega)
      exact spanCheck chkF 240 16 chkF_240 i (by omega) (by omega)
    by_cases h384 : i < 384
    ·
      by_cases h320 : i < 320
      ·
        by_cases h288 : i < 288
        ·
          by_cases h272 : i < 272
          ·
            exact spanCheck chkF 256 16 chkF_256 i (by omega) (by omega)
          exact spanCheck chkF 272 16 chkF_272 i (by omega) (by omega)
        by_cases h304 : i < 304
        ·
          exact spanCheck chkF 288 16 chkF_288 i (by omega) (by omega)
        exact spanCheck chkF 304 16 chkF_304 i (by omega) (by omega)
      by_cases h352 : i < 352
      ·
        by_cases h336 : i < 336
        ·
          exact spanCheck chkF 320 16 chkF_320 i (by omega) (by omega)
        exact spanCheck chkF 336 16 chkF_336 i (by omega) (by omega)
      by_cases h368 : i < 368
      ·
        exact spanCheck chkF 352 16 chkF_352 i (by omega) (by omega)
      exact spanCheck chkF 368 16 chkF_368 i (by omega) (by omega)
    by_cases h448 : i < 448
    ·
      by_cases h416 : i < 416
      ·
        by_cases h400 : i < 400
        ·
          exact spanCheck chkF 384 16 chkF_384 i (by omega) (by omega)
        exact spanCheck chkF 400 16 chkF_400 i (by omega) (by omega)
      by_cases h432 : i < 432
      ·
        exact spanCheck chkF 416 16 chkF_416 i (by omega) (by omega)
      exact spanCheck chkF 432 16 chkF_432 i (by omega) (by omega)
    by_cases h480 : i < 480
    ·
      by_cases h464 : i < 464
      ·
        exact spanCheck chkF 448 16 chkF_448 i (by omega) (by omega)
      exact spanCheck chkF 464 16 chkF_464 i (by omega) (by omega)
    by_cases h496 : i < 496
    ·
      exact spanCheck chkF 480 16 chkF_480 i (by omega) (by omega)
    exact spanCheck chkF 496 16 chkF_496 i (by omega) (by omega)
  by_cases h768 : i < 768
  ·
    by_cases h640 : i < 640
    ·
      by_cases h576 : i < 576
      ·
        by_cases h544 : i < 544
        ·
          by_cases h528 : i < 528
          ·
            exact spanCheck chkF 512 16 chkF_512 i (by omega) (by omega)
          exact spanCheck chkF 528 16 chkF_528 i (by omega) (by omega)
        by_cases h560 : i < 560
        ·
          exact spanCheck chkF 544 16 chkF_544 i (by omega) (by omega)
        exact spanCheck chkF 560 16 chkF_560 i (by omega) (by omega)
      by_cases h608 : i < 608
      ·
        by_cases h592 : i < 592
        ·
          exact spanCheck chkF 576 16 chkF_576 i (by omega) (by omega)
        exact spanCheck chkF 592 16 chkF_592 i (by omega) (by omega)
      by_cases h624 : i < 624
      ·
        exact spanCheck chkF 608 16 chkF_608 i (by omega) (by omega)
      exact spanCheck chkF 624 16 chkF_624 i (by omega) (by omega)
    by_cases h704 : i < 704
    ·
      by_cases h672 : i < 672
      ·
        by_cases h656 : i < 656
        ·
          exact spanCheck chkF 640 16 chkF_640 i (by omega) (by omega)
        exact spanCheck chkF 656 16 chkF_656 i (by omega) (by omega)
      by_cases h688 : i < 688
      ·
        exact spanCheck chkF 672 16 chkF_672 i (by omega) (by omega)
      exact spanCheck chkF 688 16 chkF_688 i (by omega) (by omega)
    by_cases h736 : i < 736
    ·
      by_cases h720 : i < 720
      ·
        exact spanCheck chkF 704 16 chkF_704 i (by omega) (by omega)
      exact spanCheck chkF 720 16 chkF_720 i (by omega) (by omega)
    by_cases h752 : i < 752
    ·
      exact spanCheck chkF 736 16 chkF_736 i (by omega) (by omega)
    exact spanCheck chkF 752 16 chkF_752 i (by omega) (by omega)
  by_cases h896 : i < 896
  ·
    by_cases h832 : i < 832
    ·
      by_cases h800 : i < 800
      ·
        by_cases h784 : i < 784
        ·
          exact spanCheck chkF 768 16 chkF_768 i (by omega) (by omega)
        exact spanCheck chkF 784 16 chkF_784 i (by omega) (by omega)
      by_cases h816 : i < 816
      ·
        exact spanCheck chkF 800 16 chkF_800 i (by omega) (by omega)
      exact spanCheck chkF 816 16 chkF_816 i (by omega) (by omega)
    by_cases h864 : i < 864
    ·
      by_cases h848 : i < 848
      ·
        exact spanCheck chkF 832 16 chkF_832 i (by omega) (by omega)
      exact spanCheck chkF 848 16 chkF_848 i (by omega) (by omega)
    by_cases h880 : i < 880
    ·
      exact spanCheck chkF 864 16 chkF_864 i (by omega) (by omega)
    exact spanCheck chkF 880 16 chkF_880 i (by omega) (by omega)
  by_cases h960 : i < 960
  ·
    by_cases h928 : i < 928
    ·
      by_cases h912 : i < 912
      ·
        exact spanCheck chkF 896 16 chkF_896 i (by omega) (by omega)
      exact spanCheck chkF 912 16 chkF_912 i (by omega) (by omega)
    by_cases h944 : i < 944
    ·
      exact spanCheck chkF 928 16 chkF_928 i (by omega) (by omega)
    exact spanCheck chkF 944 16 chkF_944 i (by omega) (by omega)
  by_cases h992 : i < 992
  ·
    by_cases h976 : i < 976
    ·
      exact spanCheck chkF 960 16 chkF_960 i (by omega) (by omega)
    exact spanCheck chkF 976 16 chkF_976 i (by omega) (by omega)
  by_cases h1008 : i < 1008
  ·
    exact spanCheck chkF 992 16 chkF_992 i (by omega) (by omega)
  exact spanCheck chkF 1008 16 chkF_1008 i (by omega) (by omega)
theorem chkR_ok (i : Nat) (hi : i < 1024) : chkR i = true := by
  by_cases h512 : i < 512
  ·
    by_cases h256 : i < 256
    ·
      by_cases h128 : i < 128
      ·
        by_cases h64 : i < 64
        ·
          by_cases h32 : i < 32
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
            exact spanCheck chkR 24 8 chkR_24 i (by omega) (by omega)
          by_cases h48 : i < 48
          ·
            by_cases h40 : i < 40
            ·
              exact spanCheck chkR 32 8 chkR_32 i (by omega) (by omega)
            exact spanCheck chkR 40 8 chkR_40 i (by omega) (by omega)
          by_cases h56 : i < 56
          ·
            exact spanCheck chkR 48 8 chkR_48 i (by omega) (by omega)
          exact spanCheck chkR 56 8 chkR_56 i (by omega) (by omega)
        by_cases h96 : i < 96
        ·
          by_cases h80 : i < 80
          ·
            by_cases h72 : i < 72
            ·
              exact spanCheck chkR 64 8 chkR_64 i (by omega) (by omega)
            exact spanCheck chkR 72 8 chkR_72 i (by omega) (by omega)
          by_cases h88 : i < 88
          ·
            exact spanCheck chkR 80 8 chkR_80 i (by omega) (by omega)
          exact spanCheck chkR 88 8 chkR_88 i (by omega) (by omega)
        by_cases h112 : i < 112
        ·
          by_cases h104 : i < 104
          ·
            exact spanCheck chkR 96 8 chkR_96 i (by omega) (by omega)
          exact spanCheck chkR 104 8 chkR_104 i (by omega) (by omega)
        by_cases h120 : i < 120
        ·
          exact spanCheck chkR 112 8 chkR_112 i (by omega) (by omega)
        exact spanCheck chkR 120 8 chkR_120 i (by omega) (by omega)
      by_cases h192 : i < 192
      ·
        by_cases h160 : i < 160
        ·
          by_cases h144 : i < 144
          ·
            by_cases h136 : i < 136
            ·
              exact spanCheck chkR 128 8 chkR_128 i (by omega) (by omega)
            exact spanCheck chkR 136 8 chkR_136 i (by omega) (by omega)
          by_cases h152 : i < 152
          ·
            exact spanCheck chkR 144 8 chkR_144 i (by omega) (by omega)
          exact spanCheck chkR 152 8 chkR_152 i (by omega) (by omega)
        by_cases h176 : i < 176
        ·
          by_cases h168 : i < 168
          ·
            exact spanCheck chkR 160 8 chkR_160 i (by omega) (by omega)
          exact spanCheck chkR 168 8 chkR_168 i (by omega) (by omega)
        by_cases h184 : i < 184
        ·
          exact spanCheck chkR 176 8 chkR_176 i (by omega) (by omega)
        exact spanCheck chkR 184 8 chkR_184 i (by omega) (by omega)
      by_cases h224 : i < 224
      ·
        by_cases h208 : i < 208
        ·
          by_cases h200 : i < 200
          ·
            exact spanCheck chkR 192 8 chkR_192 i (by omega) (by omega)
          exact spanCheck chkR 200 8 chkR_200 i (by omega) (by omega)
        by_cases h216 : i < 216
        ·
          exact spanCheck chkR 208 8 chkR_208 i (by omega) (by omega)
        exact spanCheck chkR 216 8 chkR_216 i (by omega) (by omega)
      by_cases h240 : i < 240
      ·
        by_cases h232 : i < 232
        ·
          exact spanCheck chkR 224 8 chkR_224 i (by omega) (by omega)
        exact spanCheck chkR 232 8 chkR_232 i (by omega) (by omega)
      by_cases h248 : i < 248
      ·
        exact spanCheck chkR 240 8 chkR_240 i (by omega) (by omega)
      exact spanCheck chkR 248 8 chkR_248 i (by omega) (by omega)
    by_cases h384 : i < 384
    ·
      by_cases h320 : i < 320
      ·
        by_cases h288 : i < 288
        ·
          by_cases h272 : i < 272
          ·
            by_cases h264 : i < 264
            ·
              exact spanCheck chkR 256 8 chkR_256 i (by omega) (by omega)
            exact spanCheck chkR 264 8 chkR_264 i (by omega) (by omega)
          by_cases h280 : i < 280
          ·
            exact spanCheck chkR 272 8 chkR_272 i (by omega) (by omega)
          exact spanCheck chkR 280 8 chkR_280 i (by omega) (by omega)
        by_cases h304 : i < 304
        ·
          by_cases h296 : i < 296
          ·
            exact spanCheck chkR 288 8 chkR_288 i (by omega) (by omega)
          exact spanCheck chkR 296 8 chkR_296 i (by omega) (by omega)
        by_cases h312 : i < 312
        ·
          exact spanCheck chkR 304 8 chkR_304 i (by omega) (by omega)
        exact spanCheck chkR 312 8 chkR_312 i (by omega) (by omega)
      by_cases h352 : i < 352
      ·
        by_cases h336 : i < 336
        ·
          by_cases h328 : i < 328
          ·
            exact spanCheck chkR 320 8 chkR_320 i (by omega) (by omega)
          exact spanCheck chkR 328 8 chkR_328 i (by omega) (by omega)
        by_cases h344 : i < 344
        ·
          exact spanCheck chkR 336 8 chkR_336 i (by omega) (by omega)
        exact spanCheck chkR 344 8 chkR_344 i (by omega) (by omega)
      by_cases h368 : i < 368
      ·
        by_cases h360 : i < 360
        ·
          exact spanCheck chkR 352 8 chkR_352 i (by omega) (by omega)
        exact spanCheck chkR 360 8 chkR_360 i (by omega) (by omega)
      by_cases h376 : i < 376
      ·
        exact spanCheck chkR 368 8 chkR_368 i (by omega) (by omega)
      exact spanCheck chkR 376 8 chkR_376 i (by omega) (by omega)
    by_cases h448 : i < 448
    ·
      by_cases h416 : i < 416
      ·
        by_cases h400 : i < 400
        ·
          by_cases h392 : i < 392
          ·
            exact spanCheck chkR 384 8 chkR_384 i (by omega) (by omega)
          exact spanCheck chkR 392 8 chkR_392 i (by omega) (by omega)
        by_cases h408 : i < 408
        ·
          exact spanCheck chkR 400 8 chkR_400 i (by omega) (by omega)
        exact spanCheck chkR 408 8 chkR_408 i (by omega) (by omega)
      by_cases h432 : i < 432
      ·
        by_cases h424 : i < 424
        ·
          exact spanCheck chkR 416 8 chkR_416 i (by omega) (by omega)
        exact spanCheck chkR 424 8 chkR_424 i (by omega) (by omega)
      by_cases h440 : i < 440
      ·
        exact spanCheck chkR 432 8 chkR_432 i (by omega) (by omega)
      exact spanCheck chkR 440 8 chkR_440 i (by omega) (by omega)
    by_cases h480 : i < 480
    ·
      by_cases h464 : i < 464
      ·
        by_cases h456 : i < 456
        ·
          exact spanCheck chkR 448 8 chkR_448 i (by omega) (by omega)
        exact spanCheck chkR 456 8 chkR_456 i (by omega) (by omega)
      by_cases h472 : i < 472
      ·
        exact spanCheck chkR 464 8 chkR_464 i (by omega) (by omega)
      exact spanCheck chkR 472 8 chkR_472 i (by omega) (by omega)
    by_cases h496 : i < 496
    ·
      by_cases h488 : i < 488
      ·
        exact spanCheck chkR 480 8 chkR_480 i (by omega) (by omega)
      exact spanCheck chkR 488 8 chkR_488 i (by omega) (by omega)
    by_cases h504 : i < 504
    ·
      exact spanCheck chkR 496 8 chkR_496 i (by omega) (by omega)
    exact spanCheck chkR 504 8 chkR_504 i (by omega) (by omega)
  by_cases h768 : i < 768
  ·
    by_cases h640 : i < 640
    ·
      by_cases h576 : i < 576
      ·
        by_cases h544 : i < 544
        ·
          by_cases h528 : i < 528
          ·
            by_cases h520 : i < 520
            ·
              exact spanCheck chkR 512 8 chkR_512 i (by omega) (by omega)
            exact spanCheck chkR 520 8 chkR_520 i (by omega) (by omega)
          by_cases h536 : i < 536
          ·
            exact spanCheck chkR 528 8 chkR_528 i (by omega) (by omega)
          exact spanCheck chkR 536 8 chkR_536 i (by omega) (by omega)
        by_cases h560 : i < 560
        ·
          by_cases h552 : i < 552
          ·
            exact spanCheck chkR 544 8 chkR_544 i (by omega) (by omega)
          exact spanCheck chkR 552 8 chkR_552 i (by omega) (by omega)
        by_cases h568 : i < 568
        ·
          exact spanCheck chkR 560 8 chkR_560 i (by omega) (by omega)
        exact spanCheck chkR 568 8 chkR_568 i (by omega) (by omega)
      by_cases h608 : i < 608
      ·
        by_cases h592 : i < 592
        ·
          by_cases h584 : i < 584
          ·
            exact spanCheck chkR 576 8 chkR_576 i (by omega) (by omega)
          exact spanCheck chkR 584 8 chkR_584 i (by omega) (by omega)
        by_cases h600 : i < 600
        ·
          exact spanCheck chkR 592 8 chkR_592 i (by omega) (by omega)
        exact spanCheck chkR 600 8 chkR_600 i (by omega) (by omega)
      by_cases h624 : i < 624
      ·
        by_cases h616 : i < 616
        ·
          exact spanCheck chkR 608 8 chkR_608 i (by omega) (by omega)
        exact spanCheck chkR 616 8 chkR_616 i (by omega) (by omega)
      by_cases h632 : i < 632
      ·
        exact spanCheck chkR 624 8 chkR_624 i (by omega) (by omega)
      exact spanCheck chkR 632 8 chkR_632 i (by omega) (by omega)
    by_cases h704 : i < 704
    ·
      by_cases h672 : i < 672
      ·
        by_cases h656 : i < 656
        ·
          by_cases h648 : i < 648
          ·
            exact spanCheck chkR 640 8 chkR_640 i (by omega) (by omega)
          exact spanCheck chkR 648 8 chkR_648 i (by omega) (by omega)
        by_cases h664 : i < 664
        ·
          exact spanCheck chkR 656 8 chkR_656 i (by omega) (by omega)
        exact spanCheck chkR 664 8 chkR_664 i (by omega) (by omega)
      by_cases h688 : i < 688
      ·
        by_cases h680 : i < 680
        ·
          exact spanCheck chkR 672 8 chkR_672 i (by omega) (by omega)
        exact spanCheck chkR 680 8 chkR_680 i (by omega) (by omega)
      by_cases h696 : i < 696
      ·
        exact spanCheck chkR 688 8 chkR_688 i (by omega) (by omega)
      exact spanCheck chkR 696 8 chkR_696 i (by omega) (by omega)
    by_cases h736 : i < 736
    ·
      by_cases h720 : i < 720
      ·
        by_cases h712 : i < 712
        ·
          exact spanCheck chkR 704 8 chkR_704 i (by omega) (by omega)
        exact spanCheck chkR 712 8 chkR_712 i (by omega) (by omega)
      by_cases h728 : i < 728
      ·
        exact spanCheck chkR 720 8 chkR_720 i (by omega) (by omega)
      exact spanCheck chkR 728 8 chkR_728 i (by omega) (by omega)
    by_cases h752 : i < 752
    ·
      by_cases h744 : i < 744
      ·
        exact spanCheck chkR 736 8 chkR_736 i (by omega) (by omega)
      exact spanCheck chkR 744 8 chkR_744 i (by omega) (by omega)
    by_cases h760 : i < 760
    ·
      exact spanCheck chkR 752 8 chkR_752 i (by omega) (by omega)
    exact spanCheck chkR 760 8 chkR_760 i (by omega) (by omega)
  by_cases h896 : i < 896
  ·
    by_cases h832 : i < 832
    ·
      by_cases h800 : i < 800
      ·
        by_cases h784 : i < 784
        ·
          by_cases h776 : i < 776
          ·
            exact spanCheck chkR 768 8 chkR_768 i (by omega) (by omega)
          exact spanCheck chkR 776 8 chkR_776 i (by omega) (by omega)
        by_cases h792 : i < 792
        ·
          exact spanCheck chkR 784 8 chkR_784 i (by omega) (by omega)
        exact spanCheck chkR 792 8 chkR_792 i (by omega) (by omega)
      by_cases h816 : i < 816
      ·
        by_cases h808 : i < 808
        ·
          exact spanCheck chkR 800 8 chkR_800 i (by omega) (by omega)
        exact spanCheck chkR 808 8 chkR_808 i (by omega) (by omega)
      by_cases h824 : i < 824
      ·
        exact spanCheck chkR 816 8 chkR_816 i (by omega) (by omega)
      exact spanCheck chkR 824 8 chkR_824 i (by omega) (by omega)
    by_cases h864 : i < 864
    ·
      by_cases h848 : i < 848
      ·
        by_cases h840 : i < 840
        ·
          exact spanCheck chkR 832 8 chkR_832 i (by omega) (by omega)
        exact spanCheck chkR 840 8 chkR_840 i (by omega) (by omega)
      by_cases h856 : i < 856
      ·
        exact spanCheck chkR 848 8 chkR_848 i (by omega) (by omega)
      exact spanCheck chkR 856 8 chkR_856 i (by omega) (by omega)
    by_cases h880 : i < 880
    ·
      by_cases h872 : i < 872
      ·
        exact spanCheck chkR 864 8 chkR_864 i (by omega) (by omega)
      exact spanCheck chkR 872 8 chkR_872 i (by omega) (by omega)
    by_cases h888 : i < 888
    ·
      exact spanCheck chkR 880 8 chkR_880 i (by omega) (by omega)
    exact spanCheck chkR 888 8 chkR_888 i (by omega) (by omega)
  by_cases h960 : i < 960
  ·
    by_cases h928 : i < 928
    ·
      by_cases h912 : i < 912
      ·
        by_cases h904 : i < 904
        ·
          exact spanCheck chkR 896 8 chkR_896 i (by omega) (by omega)
        exact spanCheck chkR 904 8 chkR_904 i (by omega) (by omega)
      by_cases h920 : i < 920
      ·
        exact spanCheck chkR 912 8 chkR_912 i (by omega) (by omega)
      exact spanCheck chkR 920 8 chkR_920 i (by omega) (by omega)
    by_cases h944 : i < 944
    ·
      by_cases h936 : i < 936
      ·
        exact spanCheck chkR 928 8 chkR_928 i (by omega) (by omega)
      exact spanCheck chkR 936 8 chkR_936 i (by omega) (by omega)
    by_cases h952 : i < 952
    ·
      exact spanCheck chkR 944 8 chkR_944 i (by omega) (by omega)
    exact spanCheck chkR 952 8 chkR_952 i (by omega) (by omega)
  by_cases h992 : i < 992
  ·
    by_cases h976 : i < 976
    ·
      by_cases h968 : i < 968
      ·
        exact spanCheck chkR 960 8 chkR_960 i (by omega) (by omega)
      exact spanCheck chkR 968 8 chkR_968 i (by omega) (by omega)
    by_cases h984 : i < 984
    ·
      exact spanCheck chkR 976 8 chkR_976 i (by omega) (by omega)
    exact spanCheck chkR 984 8 chkR_984 i (by omega) (by omega)
  by_cases h1008 : i < 1008
  ·
    by_cases h1000 : i < 1000
    ·
      exact spanCheck chkR 992 8 chkR_992 i (by omega) (by omega)
    exact spanCheck chkR 1000 8 chkR_1000 i (by omega) (by omega)
  by_cases h1016 : i < 1016
  ·
    exact spanCheck chkR 1008 8 chkR_1008 i (by omega) (by omega)
  exact spanCheck chkR 1016 8 chkR_1016 i (by omega) (by omega)
theorem chkL_ok (i : Nat) (hi : i < 94) : chkL i = true := by
  by_cases h47 : i < 47
  ·
    by_cases h23 : i < 23
    ·
      by_cases h11 : i < 11
      ·
        by_cases h5 : i < 5
        ·
          by_cases h2 : i < 2
          ·
            by_cases h1 : i < 1
            ·
              exact spanCheck chkL 0 1 chkL_0 i (by omega) (by omega)
            exact spanCheck chkL 1 1 chkL_1 i (by omega) (by omega)
          by_cases h3 : i < 3
          ·
            exact spanCheck chkL 2 1 chkL_2 i (by omega) (by omega)
          by_cases h4 : i < 4
          ·
            exact spanCheck chkL 3 1 chkL_3 i (by omega) (by omega)
          exact spanCheck chkL 4 1 chkL_4 i (by omega) (by omega)
        by_cases h8 : i < 8
        ·
          by_cases h6 : i < 6
          ·
            exact spanCheck chkL 5 1 chkL_5 i (by omega) (by omega)
          by_cases h7 : i < 7
          ·
            exact spanCheck chkL 6 1 chkL_6 i (by omega) (by omega)
          exact spanCheck chkL 7 1 chkL_7 i (by omega) (by omega)
        by_cases h9 : i < 9
        ·
          exact spanCheck chkL 8 1 chkL_8 i (by omega) (by omega)
        by_cases h10 : i < 10
        ·
          exact spanCheck chkL 9 1 chkL_9 i (by omega) (by omega)
        exact spanCheck chkL 10 1 chkL_10 i (by omega) (by omega)
      by_cases h17 : i < 17
      ·
        by_cases h14 : i < 14
        ·
          by_cases h12 : i < 12
          ·
            exact spanCheck chkL 11 1 chkL_11 i (by omega) (by omega)
          by_cases h13 : i < 13
          ·
            exact spanCheck chkL 12 1 chkL_12 i (by omega) (by omega)
          exact spanCheck chkL 13 1 chkL_13 i (by omega) (by omega)
        by_cases h15 : i < 15
        ·
          exact spanCheck chkL 14 1 chkL_14 i (by omega) (by omega)
        by_cases h16 : i < 16
        ·
          exact spanCheck chkL 15 1 chkL_15 i (by omega) (by omega)
        exact spanCheck chkL 16 1 chkL_16 i (by omega) (by omega)
      by_cases h20 : i < 20
      ·
        by_cases h18 : i < 18
        ·
          exact spanCheck chkL 17 1 chkL_17 i (by omega) (by omega)
        by_cases h19 : i < 19
        ·
          exact spanCheck chkL 18 1 chkL_18 i (by omega) (by omega)
        exact spanCheck chkL 19 1 chkL_19 i (by omega) (by omega)
      by_cases h21 : i < 21
      ·
        exact spanCheck chkL 20 1 chkL_20 i (by omega) (by omega)
      by_cases h22 : i < 22
      ·
        exact spanCheck chkL 21 1 chkL_21 i (by omega) (by omega)
      exact spanCheck chkL 22 1 chkL_22 i (by omega) (by omega)
    by_cases h35 : i < 35
    ·
      by_cases h29 : i < 29
      ·
        by_cases h26 : i < 26
        ·
          by_cases h24 : i < 24
          ·
            exact spanCheck chkL 23 1 chkL_23 i (by omega) (by omega)
          by_cases h25 : i < 25
          ·
            exact spanCheck chkL 24 1 chkL_24 i (by omega) (by omega)
          exact spanCheck chkL 25 1 chkL_25 i (by omega) (by omega)
        by_cases h27 : i < 27
        ·
          exact spanCheck chkL 26 1 chkL_26 i (by omega) (by omega)
        by_cases h28 : i < 28
        ·
          exact spanCheck chkL 27 1 chkL_27 i (by omega) (by omega)
        exact spanCheck chkL 28 1 chkL_28 i (by omega) (by omega)
      by_cases h32 : i < 32
      ·
        by_cases h30 : i < 30
        ·
          exact spanCheck chkL 29 1 chkL_29 i (by omega) (by omega)
        by_cases h31 : i < 31
        ·
          exact spanCheck chkL 30 1 chkL_30 i (by omega) (by omega)
        exact spanCheck chkL 31 1 chkL_31 i (by omega) (by omega)
      by_cases h33 : i < 33
      ·
        exact spanCheck chkL 32 1 chkL_32 i (by omega) (by omega)
      by_cases h34 : i < 34
      ·
        exact spanCheck chkL 33 1 chkL_33 i (by omega) (by omega)
      exact spanCheck chkL 34 1 chkL_34 i (by omega) (by omega)
    by_cases h41 : i < 41
    ·
      by_cases h38 : i < 38
      ·
        by_cases h36 : i < 36
        ·
          exact spanCheck chkL 35 1 chkL_35 i (by omega) (by omega)
        by_cases h37 : i < 37
        ·
          exact spanCheck chkL 36 1 chkL_36 i (by omega) (by omega)
        exact spanCheck chkL 37 1 chkL_37 i (by omega) (by omega)
      by_cases h39 : i < 39
      ·
        exact spanCheck chkL 38 1 chkL_38 i (by omega) (by omega)
      by_cases h40 : i < 40
      ·
        exact spanCheck chkL 39 1 chkL_39 i (by omega) (by omega)
      exact spanCheck chkL 40 1 chkL_40 i (by omega) (by omega)
    by_cases h44 : i < 44
    ·
      by_cases h42 : i < 42
      ·
        exact spanCheck chkL 41 1 chkL_41 i (by omega) (by omega)
      by_cases h43 : i < 43
      ·
        exact spanCheck chkL 42 1 chkL_42 i (by omega) (by omega)
      exact spanCheck chkL 43 1 chkL_43 i (by omega) (by omega)
    by_cases h45 : i < 45
    ·
      exact spanCheck chkL 44 1 chkL_44 i (by omega) (by omega)
    by_cases h46 : i < 46
    ·
      exact spanCheck chkL 45 1 chkL_45 i (by omega) (by omega)
    exact spanCheck chkL 46 1 chkL_46 i (by omega) (by omega)
  by_cases h70 : i < 70
  ·
    by_cases h58 : i < 58
    ·
      by_cases h52 : i < 52
      ·
        by_cases h49 : i < 49
        ·
          by_cases h48 : i < 48
          ·
            exact spanCheck chkL 47 1 chkL_47 i (by omega) (by omega)
          exact spanCheck chkL 48 1 chkL_48 i (by omega) (by omega)
        by_cases h50 : i < 50
        ·
          exact spanCheck chkL 49 1 chkL_49 i (by omega) (by omega)
        by_cases h51 : i < 51
        ·
          exact spanCheck chkL 50 1 chkL_50 i (by omega) (by omega)
        exact spanCheck chkL 51 1 chkL_51 i (by omega) (by omega)
      by_cases h55 : i < 55
      ·
        by_cases h53 : i < 53
        ·
          exact spanCheck chkL 52 1 chkL_52 i (by omega) (by omega)
        by_cases h54 : i < 54
        ·
          exact spanCheck chkL 53 1 chkL_53 i (by omega) (by omega)
        exact spanCheck chkL 54 1 chkL_54 i (by omega) (by omega)
      by_cases h56 : i < 56
      ·
        exact spanCheck chkL 55 1 chkL_55 i (by omega) (by omega)
      by_cases h57 : i < 57
      ·
        exact spanCheck chkL 56 1 chkL_56 i (by omega) (by omega)
      exact spanCheck chkL 57 1 chkL_57 i (by omega) (by omega)
    by_cases h64 : i < 64
    ·
      by_cases h61 : i < 61
      ·
        by_cases h59 : i < 59
        ·
          exact spanCheck chkL 58 1 chkL_58 i (by omega) (by omega)
        by_cases h60 : i < 60
        ·
          exact spanCheck chkL 59 1 chkL_59 i (by omega) (by omega)
        exact spanCheck chkL 60 1 chkL_60 i (by omega) (by omega)
      by_cases h62 : i < 62
      ·
        exact spanCheck chkL 61 1 chkL_61 i (by omega) (by omega)
      by_cases h63 : i < 63
      ·
        exact spanCheck chkL 62 1 chkL_62 i (by omega) (by omega)
      exact spanCheck chkL 63 1 chkL_63 i (by omega) (by omega)
    by_cases h67 : i < 67
    ·
      by_cases h65 : i < 65
      ·
        exact spanCheck chkL 64 1 chkL_64 i (by omega) (by omega)
      by_cases h66 : i < 66
      ·
        exact spanCheck chkL 65 1 chkL_65 i (by omega) (by omega)
      exact spanCheck chkL 66 1 chkL_66 i (by omega) (by omega)
    by_cases h68 : i < 68
    ·
      exact spanCheck chkL 67 1 chkL_67 i (by omega) (by omega)
    by_cases h69 : i < 69
    ·
      exact spanCheck chkL 68 1 chkL_68 i (by omega) (by omega)
    exact spanCheck chkL 69 1 chkL_69 i (by omega) (by omega)
  by_cases h82 : i < 82
  ·
    by_cases h76 : i < 76
    ·
      by_cases h73 : i < 73
      ·
        by_cases h71 : i < 71
        ·
          exact spanCheck chkL 70 1 chkL_70 i (by omega) (by omega)
        by_cases h72 : i < 72
        ·
          exact spanCheck chkL 71 1 chkL_71 i (by omega) (by omega)
        exact spanCheck chkL 72 1 chkL_72 i (by omega) (by omega)
      by_cases h74 : i < 74
      ·
        exact spanCheck chkL 73 1 chkL_73 i (by omega) (by omega)
      by_cases h75 : i < 75
      ·
        exact spanCheck chkL 74 1 chkL_74 i (by omega) (by omega)
      exact spanCheck chkL 75 1 chkL_75 i (by omega) (by omega)
    by_cases h79 : i < 79
    ·
      by_cases h77 : i < 77
      ·
        exact spanCheck chkL 76 1 chkL_76 i (by omega) (by omega)
      by_cases h78 : i < 78
      ·
        exact spanCheck chkL 77 1 chkL_77 i (by omega) (by omega)
      exact spanCheck chkL 78 1 chkL_78 i (by omega) (by omega)
    by_cases h80 : i < 80
    ·
      exact spanCheck chkL 79 1 chkL_79 i (by omega) (by omega)
    by_cases h81 : i < 81
    ·
      exact spanCheck chkL 80 1 chkL_80 i (by omega) (by omega)
    exact spanCheck chkL 81 1 chkL_81 i (by omega) (by omega)
  by_cases h88 : i < 88
  ·
    by_cases h85 : i < 85
    ·
      by_cases h83 : i < 83
      ·
        exact spanCheck chkL 82 1 chkL_82 i (by omega) (by omega)
      by_cases h84 : i < 84
      ·
        exact spanCheck chkL 83 1 chkL_83 i (by omega) (by omega)
      exact spanCheck chkL 84 1 chkL_84 i (by omega) (by omega)
    by_cases h86 : i < 86
    ·
      exact spanCheck chkL 85 1 chkL_85 i (by omega) (by omega)
    by_cases h87 : i < 87
    ·
      exact spanCheck chkL 86 1 chkL_86 i (by omega) (by omega)
    exact spanCheck chkL 87 1 chkL_87 i (by omega) (by omega)
  by_cases h91 : i < 91
  ·
    by_cases h89 : i < 89
    ·
      exact spanCheck chkL 88 1 chkL_88 i (by omega) (by omega)
    by_cases h90 : i < 90
    ·
      exact spanCheck chkL 89 1 chkL_89 i (by omega) (by omega)
    exact spanCheck chkL 90 1 chkL_90 i (by omega) (by omega)
  by_cases h92 : i < 92
  ·
    exact spanCheck chkL 91 1 chkL_91 i (by omega) (by omega)
  by_cases h93 : i < 93
  ·
    exact spanCheck chkL 92 1 chkL_92 i (by omega) (by omega)
  exact spanCheck chkL 93 1 chkL_93 i (by omega) (by omega)
theorem allS : ∀ i < 94, ∀ t < 32*height (gen i), chkS i t = true := by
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
  by_cases e53 : i = 53
  · subst i; exact done53
  by_cases e54 : i = 54
  · subst i; exact done54
  by_cases e55 : i = 55
  · subst i; exact done55
  by_cases e56 : i = 56
  · subst i; exact done56
  by_cases e57 : i = 57
  · subst i; exact done57
  by_cases e58 : i = 58
  · subst i; exact done58
  by_cases e59 : i = 59
  · subst i; exact done59
  by_cases e60 : i = 60
  · subst i; exact done60
  by_cases e61 : i = 61
  · subst i; exact done61
  by_cases e62 : i = 62
  · subst i; exact done62
  by_cases e63 : i = 63
  · subst i; exact done63
  by_cases e64 : i = 64
  · subst i; exact done64
  by_cases e65 : i = 65
  · subst i; exact done65
  by_cases e66 : i = 66
  · subst i; exact done66
  by_cases e67 : i = 67
  · subst i; exact done67
  by_cases e68 : i = 68
  · subst i; exact done68
  by_cases e69 : i = 69
  · subst i; exact done69
  by_cases e70 : i = 70
  · subst i; exact done70
  by_cases e71 : i = 71
  · subst i; exact done71
  by_cases e72 : i = 72
  · subst i; exact done72
  by_cases e73 : i = 73
  · subst i; exact done73
  by_cases e74 : i = 74
  · subst i; exact done74
  by_cases e75 : i = 75
  · subst i; exact done75
  by_cases e76 : i = 76
  · subst i; exact done76
  by_cases e77 : i = 77
  · subst i; exact done77
  by_cases e78 : i = 78
  · subst i; exact done78
  by_cases e79 : i = 79
  · subst i; exact done79
  by_cases e80 : i = 80
  · subst i; exact done80
  by_cases e81 : i = 81
  · subst i; exact done81
  by_cases e82 : i = 82
  · subst i; exact done82
  by_cases e83 : i = 83
  · subst i; exact done83
  by_cases e84 : i = 84
  · subst i; exact done84
  by_cases e85 : i = 85
  · subst i; exact done85
  by_cases e86 : i = 86
  · subst i; exact done86
  by_cases e87 : i = 87
  · subst i; exact done87
  by_cases e88 : i = 88
  · subst i; exact done88
  by_cases e89 : i = 89
  · subst i; exact done89
  by_cases e90 : i = 90
  · subst i; exact done90
  by_cases e91 : i = 91
  · subst i; exact done91
  by_cases e92 : i = 92
  · subst i; exact done92
  by_cases e93 : i = 93
  · subst i; exact done93
  omega
end C32
