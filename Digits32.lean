module

@[expose] public section
namespace C32
set_option maxRecDepth 8192
def ones : Nat := ((1 <<< 40960)-1)/1099511627775
def mask : Nat := ones*31
def cut (z : Nat) := z &&& mask
def quo (z : Nat) := ((z * 1048576) >>> 25) &&& (ones*32767)
def low (z : Nat) : Nat :=
  let q := quo z
  let r := cut (z - 32*q)
  if z == r + 32*q then r else z
def lane (z i : Nat) := (z >>> (40*i)) % 1099511627776
def dig (z i : Nat) := (z >>> (40*i)) % 32
def accum (f : Nat → Nat) (k : Nat) := Nat.rec (motive:=fun _ => Nat) 0 (fun i a => Nat.add a (f i)) k
def mix (z : Nat) (m : Nat → Nat) := low (accum (fun i => Nat.mul (dig z i) (m i)) 1024)
def check (p : Nat → Bool) : Nat → Bool
 | 0 => true
 | k+1 => check p k && p k
def u (i : Nat) := 1 <<< (40*i)
def xyI (a b : Nat) := a%32 + 32*(b%32)
def go (t g j : Nat) := xyI (t%32+g%32*j) (t/32+g/32*j)
def along (m : Nat → Nat) (g t : Nat) := accum (fun j => m (go t g j)) 32
def across (m : Nat → Nat) (g t : Nat) := accum (fun i => along m g (go t 1 i)) (g%32)
def square (m : Nat → Nat) (g t : Nat) := along m g (go t 32 1)+31*along m g t
def row (m : Nat → Nat) (c : Nat) :=
  if c < 32 then m c else
    let a := (c-32)/2
    low (if (c-32)%2 = 1 then across m (a/1024) (a%1024) else square m (a/1024) (a%1024))
def dd (i : Nat) := if i < 334 then 1 else if i < 484 then 2 else if i < 580 then 4 else if i < 776 then 8 else if i < 939 then 16 else 32
def block (p : Nat → Bool) (start len : Nat) := check (fun i => p (start+i)) len
end C32
