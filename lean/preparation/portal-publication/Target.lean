import Mathlib

def wishpool_target_prop : Prop :=
  Set.Infinite {n : ℕ | 1 < n ∧ Odd n ∧
    n ∣ Finset.sum (Finset.Icc 1 n) (fun i => Nat.fib (3 * i) ^ 3)}
