module Test where

open import Agda.Builtin.Nat

add2 : Nat → Nat → Nat
add2 zero zero       = zero
add2 zero (suc b)    = zero
add2 (suc a) zero    = zero
add2 (suc a) (suc b) = add2 a b
