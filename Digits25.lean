module

@[expose] public section
namespace C25
set_option maxRecDepth 8192
def ones : Nat := ((1 <<< 25000)-1)/1099511627775
def mask : Nat := ones*31
def cut (z : Nat) := z &&& mask
def quo (z : Nat) := ((z * 1342178) >>> 25) &&& (ones*32767)
def low (z : Nat) : Nat :=
  let q := quo z
  let r := cut (z - 25*q)
  if z == r + 25*q then r else z
def lane (z i : Nat) := (z >>> (40*i)) % 1099511627776
def dig (z i : Nat) := (z >>> (40*i)) % 32
def accum (f : Nat → Nat) (k : Nat) := Nat.rec (motive:=fun _ => Nat) 0 (fun i a => Nat.add a (f i)) k
def mix (z : Nat) (m : Nat → Nat) := low (accum (fun i => Nat.mul (dig z i) (m i)) 625)
def check (p : Nat → Bool) : Nat → Bool
 | 0 => true
 | k+1 => check p k && p k
def u (i : Nat) := 1 <<< (40*i)
def xyI (a b : Nat) := a%25 + 25*(b%25)
def go (t g j : Nat) := xyI (t%25+g%25*j) (t/25+g/25*j)
def along (m : Nat → Nat) (g t : Nat) := accum (fun j => m (go t g j)) 25
def across (m : Nat → Nat) (g t : Nat) := accum (fun i => along m g (go t 1 i)) (g%25)
def square (m : Nat → Nat) (g t : Nat) := along m g (go t 25 1)+24*along m g t
def row (m : Nat → Nat) (c : Nat) :=
  if c < 25 then m c else
    let a := (c-25)/2
    low (if (c-25)%2 = 1 then across m (a/625) (a%625) else square m (a/625) (a%625))
def dd (i : Nat) := if i < 241 then 1 else if i < 487 then 5 else 25
def block (p : Nat → Bool) (start len : Nat) := check (fun i => p (start+i)) len
end C25
