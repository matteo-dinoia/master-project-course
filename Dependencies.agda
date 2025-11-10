module Dependencies where

open import Agda.Builtin.List
open import Agda.Builtin.Equality

-- BASIC LOGIC -----------------------------

data ⊥ : Set where

data ⊤ : Set where
  <> : ⊤

¬_ : Set -> Set
¬_ A = A -> ⊥


-- LIST -------------------------------------------

-- _++_ : ∀{A : Set} -> List A -> List A -> List A
-- [] ++ ys = ys
-- (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

data Any {A : Set} (P : A → Set) : List A → Set where
  anyHere  : ∀ {x : A} {xs : List A}
    → P x
    ---------------------------------
    → Any P (x ∷ xs)
  anyThere : ∀ {x : A} {xs : List A}
    → Any P xs
    -----------------------------
    → Any P (x ∷ xs)

_∈_ : ∀ {A : Set} (x : A) (xs : List A) → Set
x ∈ xs = Any (x ≡_) xs

-- PAIR ------------------------------------------
data Pair (A : Set) (B : Set) : Set where
  [[_,_]] : A -> B -> Pair A B

-- MAP & SET -------------------------------------
data HashMap {A : Set} {B : Set} : List (Pair A B) -> Set where
  mapEmpty : HashMap []
  mapCons : ∀{key val any rest}
    -> ¬(([[ key , any ]]) ∈ rest)
    --------------------------
    -> HashMap (([[ key , val ]]) ∷ rest)

data HashSet {A : Set} : List A -> Set where
  setEmpty : HashSet []
  setCons : ∀{key rest}
    -> ¬(key ∈ rest)
    --------------------------
    -> HashSet (key ∷ rest)
