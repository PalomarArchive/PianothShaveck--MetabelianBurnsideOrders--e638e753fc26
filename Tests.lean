module
public import Data16

@[expose] public section
namespace Cert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def chkW (i : Nat) : Bool := mix (vv i) ww == u i
def chkF (i : Nat) : Bool := mix (ww i) ff == low ((16/dd i)*u i)
def chkP (i : Nat) : Bool := mix (pp i) rr == low (dd i * ww i)
def chkR (i : Nat) : Bool := (decide (code i < 131088)) && (rr i == row u (code i))
def chkG (i : Nat) : Bool := decide (whichG i < 46) && decide (multG i % 2 = 1) &&
   (go 0 (gen (whichG i)) (multG i) == i)
def height (g : Nat) := if g/16 == 0 then 16 else g/16
def chkL (i : Nat) : Bool :=
  let g := gen i
  decide (g < 256) && check (fun t => low (square ff g t) == 0) (16*height g) &&
    check (fun a => low (across ff g a) == 0) 16
def small (m : Nat → Nat) (i : Nat) : Bool := low (m i) == m i
def chkBase (i : Nat) : Bool := small ww i && small ff i && small rr i &&
   (low (along ff 1 i) == 0)
def chkTree (i : Nat) : Bool := ff i == 0

theorem spanCheck (p : Nat → Bool) (a b : Nat)
    (h : block p a b = true) (i : Nat) (ha : a ≤ i) (hb : i < a+b) : p i = true := by
  suffices p (a+(i-a)) = true by rwa [Nat.add_sub_of_le ha] at this
  have hh : check (fun j => p (a+j)) b = true := h
  have hk : i-a < b := by omega
  generalize i-a = j at hk ⊢
  clear h hb
  induction b with
  | zero => omega
  | succ b ih =>
    rw [check,Bool.and_eq_true] at hh
    by_cases hj : j = b
    · subst j; exact hh.2
    exact ih hh.1 (by omega)
theorem chkG_0 : block chkG 0 256 = true := by decide +kernel
theorem chkG_ok (i : Nat) (hi : i < 256) : chkG i = true := by
  by_cases h : i < 256
  · exact spanCheck chkG 0 256 chkG_0 i (by omega) h
  contradiction
theorem chkTree_0 : block chkTree 0 16 = true := by decide +kernel
theorem chkTree_ok (i : Nat) (hi : i < 16) : chkTree i = true := by
  by_cases h : i < 16
  · exact spanCheck chkTree 0 16 chkTree_0 i (by omega) h
  contradiction
theorem chkR_0 : block chkR 0 64 = true := by decide +kernel
theorem chkR_64 : block chkR 64 64 = true := by decide +kernel
theorem chkR_128 : block chkR 128 64 = true := by decide +kernel
theorem chkR_192 : block chkR 192 64 = true := by decide +kernel
theorem chkR_ok (i : Nat) (hi : i < 256) : chkR i = true := by
  by_cases h : i < 64
  · exact spanCheck chkR 0 64 chkR_0 i (by omega) h
  by_cases h : i < 128
  · exact spanCheck chkR 64 64 chkR_64 i (by omega) h
  by_cases h : i < 192
  · exact spanCheck chkR 128 64 chkR_128 i (by omega) h
  by_cases h : i < 256
  · exact spanCheck chkR 192 64 chkR_192 i (by omega) h
  contradiction
theorem chkBase_0 : block chkBase 0 64 = true := by decide +kernel
theorem chkBase_64 : block chkBase 64 64 = true := by decide +kernel
theorem chkBase_128 : block chkBase 128 64 = true := by decide +kernel
theorem chkBase_192 : block chkBase 192 64 = true := by decide +kernel
theorem chkBase_ok (i : Nat) (hi : i < 256) : chkBase i = true := by
  by_cases h : i < 64
  · exact spanCheck chkBase 0 64 chkBase_0 i (by omega) h
  by_cases h : i < 128
  · exact spanCheck chkBase 64 64 chkBase_64 i (by omega) h
  by_cases h : i < 192
  · exact spanCheck chkBase 128 64 chkBase_128 i (by omega) h
  by_cases h : i < 256
  · exact spanCheck chkBase 192 64 chkBase_192 i (by omega) h
  contradiction
theorem chkW_0 : block chkW 0 16 = true := by decide +kernel
theorem chkW_16 : block chkW 16 16 = true := by decide +kernel
theorem chkW_32 : block chkW 32 16 = true := by decide +kernel
theorem chkW_48 : block chkW 48 16 = true := by decide +kernel
theorem chkW_64 : block chkW 64 16 = true := by decide +kernel
theorem chkW_80 : block chkW 80 16 = true := by decide +kernel
theorem chkW_96 : block chkW 96 16 = true := by decide +kernel
theorem chkW_112 : block chkW 112 16 = true := by decide +kernel
theorem chkW_128 : block chkW 128 16 = true := by decide +kernel
theorem chkW_144 : block chkW 144 16 = true := by decide +kernel
theorem chkW_160 : block chkW 160 16 = true := by decide +kernel
theorem chkW_176 : block chkW 176 16 = true := by decide +kernel
theorem chkW_192 : block chkW 192 16 = true := by decide +kernel
theorem chkW_208 : block chkW 208 16 = true := by decide +kernel
theorem chkW_224 : block chkW 224 16 = true := by decide +kernel
theorem chkW_240 : block chkW 240 16 = true := by decide +kernel
theorem chkW_ok (i : Nat) (hi : i < 256) : chkW i = true := by
  by_cases h : i < 16
  · exact spanCheck chkW 0 16 chkW_0 i (by omega) h
  by_cases h : i < 32
  · exact spanCheck chkW 16 16 chkW_16 i (by omega) h
  by_cases h : i < 48
  · exact spanCheck chkW 32 16 chkW_32 i (by omega) h
  by_cases h : i < 64
  · exact spanCheck chkW 48 16 chkW_48 i (by omega) h
  by_cases h : i < 80
  · exact spanCheck chkW 64 16 chkW_64 i (by omega) h
  by_cases h : i < 96
  · exact spanCheck chkW 80 16 chkW_80 i (by omega) h
  by_cases h : i < 112
  · exact spanCheck chkW 96 16 chkW_96 i (by omega) h
  by_cases h : i < 128
  · exact spanCheck chkW 112 16 chkW_112 i (by omega) h
  by_cases h : i < 144
  · exact spanCheck chkW 128 16 chkW_128 i (by omega) h
  by_cases h : i < 160
  · exact spanCheck chkW 144 16 chkW_144 i (by omega) h
  by_cases h : i < 176
  · exact spanCheck chkW 160 16 chkW_160 i (by omega) h
  by_cases h : i < 192
  · exact spanCheck chkW 176 16 chkW_176 i (by omega) h
  by_cases h : i < 208
  · exact spanCheck chkW 192 16 chkW_192 i (by omega) h
  by_cases h : i < 224
  · exact spanCheck chkW 208 16 chkW_208 i (by omega) h
  by_cases h : i < 240
  · exact spanCheck chkW 224 16 chkW_224 i (by omega) h
  by_cases h : i < 256
  · exact spanCheck chkW 240 16 chkW_240 i (by omega) h
  contradiction
theorem chkP_0 : block chkP 0 16 = true := by decide +kernel
theorem chkP_16 : block chkP 16 16 = true := by decide +kernel
theorem chkP_32 : block chkP 32 16 = true := by decide +kernel
theorem chkP_48 : block chkP 48 16 = true := by decide +kernel
theorem chkP_64 : block chkP 64 16 = true := by decide +kernel
theorem chkP_80 : block chkP 80 16 = true := by decide +kernel
theorem chkP_96 : block chkP 96 16 = true := by decide +kernel
theorem chkP_112 : block chkP 112 16 = true := by decide +kernel
theorem chkP_128 : block chkP 128 16 = true := by decide +kernel
theorem chkP_144 : block chkP 144 16 = true := by decide +kernel
theorem chkP_160 : block chkP 160 16 = true := by decide +kernel
theorem chkP_176 : block chkP 176 16 = true := by decide +kernel
theorem chkP_192 : block chkP 192 16 = true := by decide +kernel
theorem chkP_208 : block chkP 208 16 = true := by decide +kernel
theorem chkP_224 : block chkP 224 16 = true := by decide +kernel
theorem chkP_240 : block chkP 240 16 = true := by decide +kernel
theorem chkP_ok (i : Nat) (hi : i < 256) : chkP i = true := by
  by_cases h : i < 16
  · exact spanCheck chkP 0 16 chkP_0 i (by omega) h
  by_cases h : i < 32
  · exact spanCheck chkP 16 16 chkP_16 i (by omega) h
  by_cases h : i < 48
  · exact spanCheck chkP 32 16 chkP_32 i (by omega) h
  by_cases h : i < 64
  · exact spanCheck chkP 48 16 chkP_48 i (by omega) h
  by_cases h : i < 80
  · exact spanCheck chkP 64 16 chkP_64 i (by omega) h
  by_cases h : i < 96
  · exact spanCheck chkP 80 16 chkP_80 i (by omega) h
  by_cases h : i < 112
  · exact spanCheck chkP 96 16 chkP_96 i (by omega) h
  by_cases h : i < 128
  · exact spanCheck chkP 112 16 chkP_112 i (by omega) h
  by_cases h : i < 144
  · exact spanCheck chkP 128 16 chkP_128 i (by omega) h
  by_cases h : i < 160
  · exact spanCheck chkP 144 16 chkP_144 i (by omega) h
  by_cases h : i < 176
  · exact spanCheck chkP 160 16 chkP_160 i (by omega) h
  by_cases h : i < 192
  · exact spanCheck chkP 176 16 chkP_176 i (by omega) h
  by_cases h : i < 208
  · exact spanCheck chkP 192 16 chkP_192 i (by omega) h
  by_cases h : i < 224
  · exact spanCheck chkP 208 16 chkP_208 i (by omega) h
  by_cases h : i < 240
  · exact spanCheck chkP 224 16 chkP_224 i (by omega) h
  by_cases h : i < 256
  · exact spanCheck chkP 240 16 chkP_240 i (by omega) h
  contradiction
theorem chkF_0 : block chkF 0 16 = true := by decide +kernel
theorem chkF_16 : block chkF 16 16 = true := by decide +kernel
theorem chkF_32 : block chkF 32 16 = true := by decide +kernel
theorem chkF_48 : block chkF 48 16 = true := by decide +kernel
theorem chkF_64 : block chkF 64 16 = true := by decide +kernel
theorem chkF_80 : block chkF 80 16 = true := by decide +kernel
theorem chkF_96 : block chkF 96 16 = true := by decide +kernel
theorem chkF_112 : block chkF 112 16 = true := by decide +kernel
theorem chkF_128 : block chkF 128 16 = true := by decide +kernel
theorem chkF_144 : block chkF 144 16 = true := by decide +kernel
theorem chkF_160 : block chkF 160 16 = true := by decide +kernel
theorem chkF_176 : block chkF 176 16 = true := by decide +kernel
theorem chkF_192 : block chkF 192 16 = true := by decide +kernel
theorem chkF_208 : block chkF 208 16 = true := by decide +kernel
theorem chkF_224 : block chkF 224 16 = true := by decide +kernel
theorem chkF_240 : block chkF 240 16 = true := by decide +kernel
theorem chkF_ok (i : Nat) (hi : i < 256) : chkF i = true := by
  by_cases h : i < 16
  · exact spanCheck chkF 0 16 chkF_0 i (by omega) h
  by_cases h : i < 32
  · exact spanCheck chkF 16 16 chkF_16 i (by omega) h
  by_cases h : i < 48
  · exact spanCheck chkF 32 16 chkF_32 i (by omega) h
  by_cases h : i < 64
  · exact spanCheck chkF 48 16 chkF_48 i (by omega) h
  by_cases h : i < 80
  · exact spanCheck chkF 64 16 chkF_64 i (by omega) h
  by_cases h : i < 96
  · exact spanCheck chkF 80 16 chkF_80 i (by omega) h
  by_cases h : i < 112
  · exact spanCheck chkF 96 16 chkF_96 i (by omega) h
  by_cases h : i < 128
  · exact spanCheck chkF 112 16 chkF_112 i (by omega) h
  by_cases h : i < 144
  · exact spanCheck chkF 128 16 chkF_128 i (by omega) h
  by_cases h : i < 160
  · exact spanCheck chkF 144 16 chkF_144 i (by omega) h
  by_cases h : i < 176
  · exact spanCheck chkF 160 16 chkF_160 i (by omega) h
  by_cases h : i < 192
  · exact spanCheck chkF 176 16 chkF_176 i (by omega) h
  by_cases h : i < 208
  · exact spanCheck chkF 192 16 chkF_192 i (by omega) h
  by_cases h : i < 224
  · exact spanCheck chkF 208 16 chkF_208 i (by omega) h
  by_cases h : i < 240
  · exact spanCheck chkF 224 16 chkF_224 i (by omega) h
  by_cases h : i < 256
  · exact spanCheck chkF 240 16 chkF_240 i (by omega) h
  contradiction
end Cert

