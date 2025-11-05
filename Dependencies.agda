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
