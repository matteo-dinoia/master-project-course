module Dependencies where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Equality



-- BASIC LOGIC -----------------------------

data ⊥ : Set where

data ⊤ : Set where
  <> : ⊤

¬_ : Set -> Set
¬_ A = A -> ⊥

data _∧_ (A B : Set) : Set where
  _,_ : A → B → A ∧ B

data _∨_ (A B : Set) : Set where
  inl : A -> A ∨ B
  inr : B -> A ∨ B

-- pattern is for abbreviating
pattern yes x = inr x
pattern no x = inl x

ex-falso : ∀{A : Set} -> ⊥ -> A
ex-falso ()


symm : {A : Set} {x y : A} -> x ≡ y -> y ≡ x
symm refl = refl

tran : {A : Set} {x y z : A} -> x ≡ y -> y ≡ z -> x ≡ z
tran refl refl = refl

cong : {A B : Set} (f : A -> B) {x y : A} -> x ≡ y -> f x ≡ f y
cong _ refl = refl

cong2 : {A B C : Set} (f : A -> B -> C) {x y : A} {u v : B} -> x ≡ y -> u ≡ v -> f x u ≡ f y v
cong2 _ refl refl = refl

subst : {A : Set} (P : A -> Set) {x y : A} -> x ≡ y -> P x -> P y
subst _ refl p = p

Decidible : Set -> Set
Decidible A = (¬ A) ∨ A

_≡ℕ?_ : (x y : Nat) → Decidible (x ≡ y)
zero ≡ℕ? zero = yes refl
zero ≡ℕ? suc y = no λ () -- is impossibility (opposite of refl)
suc x ≡ℕ? zero = no λ ()
suc x ≡ℕ? suc y with x ≡ℕ? y
... | yes eq = yes (cong suc eq)
... | no neq = no λ {refl -> neq refl}


-- LIST -------------------------------------------

_++_ : ∀{A : Set} -> List A -> List A -> List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

len :  ∀{A : Set} -> List A -> Nat
len [] = 0
len (x ∷ list) = suc(len list)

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


_∈ℕ?_ : (el : Nat) (list : List Nat) -> Decidible (el ∈ list)
el ∈ℕ? [] = no λ ()
el ∈ℕ? (x ∷ list) with el ∈ℕ? list | el ≡ℕ? x
... | yes eql | _      = yes (anyThere eql)
... | no neql | no neq = no λ { (anyHere eq) → neq eq ; (anyThere eql) → neql eql}
... | no neql | yes eq = yes (anyHere eq)

-- PAIR ------------------------------------------
Pair = _∧_

-- EITHER ----------------------------------------
data Either (A B : Set) : Set where
  left : A -> Either A B
  right : B -> Either A B

-- MAP & SET -------------------------------------
_∈ₘₗ_ : ∀ {A B : Set} (x : A) (xs : List (Pair A B)) → Set
key ∈ₘₗ list = Any (λ {(key2 , _) → (key ≡ key2)}) list

data IsHashMap {A B : Set} : List (Pair A B) -> Set where
  [] : IsHashMap []
  mapCons : ∀ {key : A} {val : B} {rest : List (Pair A B)}
    -> ¬(key ∈ₘₗ rest)
    -> IsHashMap rest
    --------------------------
    -> IsHashMap (( key , val ) ∷ rest)

data HashMap (A B : Set) : Set where
  map : (list : List (Pair A B)) -> IsHashMap list -> HashMap A B 

_∈ₘ_ : ∀ {A B : Set} (x : A) (xs : HashMap A B) → Set
key ∈ₘ map list proof = key ∈ₘₗ list

-- For now assume key is index (is valid assuption)
_∈ℕₘ?_ : ∀ {B} -> (el : Nat) (map : List (Pair Nat B)) -> Decidible (el ∈ₘₗ map)
el ∈ℕₘ? [] = no λ ()
el ∈ℕₘ? ((key , val) ∷ list) with el ∈ℕₘ? list | el ≡ℕ? key
... | yes eql | _      = yes (anyThere eql)
... | no neql | no neq = no λ { (anyHere eq) → neq eq ; (anyThere eql) → neql eql}
... | no neql | yes eq = yes (anyHere eq)


{-
data IsHashSet {A : Set} : List Nat -> Set where
  setEmpty : IsHashSet []
  setCons : ∀{key rest}
    -> ¬(key ∈ rest)
    --------------------------
    -> IsHashSet (key ∷ rest)
-}
