module

@[expose] public section
namespace C27
set_option maxRecDepth 8192
def ones : Nat := ((1 <<< 29160)-1)/1099511627775
def mask : Nat := ones*31
def cut (z : Nat) := z &&& mask
def quo (z : Nat) := ((z * 1242757) >>> 25) &&& (ones*32767)
def low (z : Nat) : Nat :=
  let q := quo z
  let r := cut (z - 27*q)
  if z == r + 27*q then r else z
def lane (z i : Nat) := (z >>> (40*i)) % 1099511627776
def dig (z i : Nat) := (z >>> (40*i)) % 32
def accum (f : Nat → Nat) (k : Nat) := Nat.rec (motive:=fun _ => Nat) 0 (fun i a => Nat.add a (f i)) k
def mix (z : Nat) (m : Nat → Nat) := low (accum (fun i => Nat.mul (dig z i) (m i)) 729)
def check (p : Nat → Bool) : Nat → Bool
 | 0 => true
 | k+1 => check p k && p k
def u (i : Nat) := 1 <<< (40*i)
def xyI (a b : Nat) := a%27 + 27*(b%27)
def go (t g j : Nat) := xyI (t%27+g%27*j) (t/27+g/27*j)
def along (m : Nat → Nat) (g t : Nat) := accum (fun j => m (go t g j)) 27
def across (m : Nat → Nat) (g t : Nat) := accum (fun i => along m g (go t 1 i)) (g%27)
def square (m : Nat → Nat) (g t : Nat) := along m g (go t 27 1)+26*along m g t
def row (m : Nat → Nat) (c : Nat) :=
  if c < 27 then m c else
    let a := (c-27)/2
    low (if (c-27)%2 = 1 then across m (a/729) (a%729) else square m (a/729) (a%729))
def dd (i : Nat) := if i < 254 then 1 else if i < 436 then 3 else if i < 615 then 9 else 27
def block (p : Nat → Bool) (start len : Nat) := check (fun i => p (start+i)) len
end C27
