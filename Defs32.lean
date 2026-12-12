module
public import WW32
public import VV32
public import FF32
public import PP32
public import RR32

@[expose] public section
namespace C32
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem joint (p : Nat → Bool) (a b c : Nat)
    (l : ∀ t, a ≤ t → t < b → p t = true) (r : ∀ t, b ≤ t → t < c → p t = true) :
    ∀ t, a ≤ t → t < c → p t = true :=
    fun t ha hc => if h : t < b then l t ha h else r t (Nat.le_of_not_gt h) hc
def chkW (i : Nat) : Bool := mix (vv i) ww == u i
def chkF (i : Nat) : Bool := mix (ww i) ff == low ((32/dd i)*u i)
def chkP (i : Nat) : Bool := mix (pp i) rr == low (dd i * ww i)
def chkR (i : Nat) : Bool := (decide (code i < 2097184)) && (rr i == row u (code i))
def chkG (i : Nat) : Bool := decide (whichG i < 94) && decide (multG i % 2 ≠ 0) &&
   (go 0 (gen (whichG i)) (multG i) == i)
def height (g : Nat) := if g/32 == 0 then 32 else g/32
def eager (f : Nat → Nat) (i : Nat) := Nat.rec (motive:=fun _ => Nat) (f 0) (fun j _ => f (Nat.succ j)) i
theorem eager_eq (f : Nat → Nat) : eager f = f := by funext i; cases i <;> rfl
def chkL (i : Nat) : Bool := decide (gen i < 1024) && (low (across (eager ff) (gen i) 0) == 0)
def chkS (i : Nat) (t : Nat) := low (square (eager ff) (gen i) t) == 0
def small (m : Nat → Nat) (i : Nat) : Bool := cut (m i) == m i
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
end C32
