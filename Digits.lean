module

@[expose] public section
namespace Cert
set_option maxRecDepth 4096
def mask : Nat := ((2^4096-1)/65535)*15
def low (x : Nat) := x &&& mask
def dig (z i : Nat) := (z >>> (16*i)) % 16
def accum (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | k+1 => accum f k + f k
def mix (z : Nat) (m : Nat → Nat) := low (accum (fun i => dig z i * m i) 256)
def check (p : Nat → Bool) : Nat → Bool
 | 0 => true
 | k+1 => check p k && p k
def u (i : Nat) := 1 <<< (16*i)
def xyI (a b : Nat) := a%16 + 16*(b%16)
def go (t g j : Nat) := xyI (t%16+g%16*j) (t/16+g/16*j)
def along (m : Nat → Nat) (g t : Nat) := accum (fun j => m (go t g j)) 16
def across (m : Nat → Nat) (g t : Nat) := accum (fun i => along m g (go t 1 i)) (g%16)
def square (m : Nat → Nat) (g t : Nat) := along m g (go t 16 1)+15*along m g t
def row (m : Nat → Nat) (c : Nat) :=
  if c < 16 then m c else
    let a := (c-16)/2
    low (if c%2 = 1 then across m (a/256) (a%256) else square m (a/256) (a%256))
def dd (i : Nat) := if i < 106 then 1 else if i < 135 then 2 else if i < 185 then 4
  else if i < 232 then 8 else 16
def lane (z i : Nat) := (z >>> (16*i)) % 65536
def block (p : Nat → Bool) (start len : Nat) := check (fun i => p (start+i)) len
end Cert
