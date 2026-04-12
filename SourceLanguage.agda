module SourceLanguage where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Equality

open import Dependencies




----------------------------------------------------------------------

Index = Nat
-- For variable names (in the form X = Vn 0)
-- To be checked 
data sName : Set where  
   name : Index -> sName

sVar = sName

sReference = Nat

-- Have been merged because equivalent
-- but easier to use here
data sType : Set where
  ℕ : sType 
  ref1 : sType
  ref1/2 : sType
  -----------------------------
  _⇒_ : sType -> sType -> sType
  _⇒⊥ : sType -> sType

data sFuncName : Set where
  fun : sName -> sFuncName

-- Have been merged because equivalent
-- but easier to use here
data sExpr : Set where
  var : sVar -> sExpr
  num : Nat -> sExpr
  abort : sExpr
  ---------------------
  op : (Nat -> Nat -> Nat) -> sExpr -> sExpr -> sExpr -- a op b
  arrRead : sVar -> sExpr -> sExpr -- a[b]
  arrWrite : sVar -> sExpr -> sExpr -> sExpr --a[b] = c
  lett : sVar -> sExpr -> sExpr -> sExpr -- let x = a in b
  lettNew : sVar -> sExpr -> sExpr -> sExpr -- let x = new a in b
  delete : sVar -> sExpr
  return : sExpr -> sExpr
  call : sFuncName -> sExpr -> sExpr -- call foo e
  ifz : sExpr -> sExpr -> sExpr -> sExpr -- ifz a then b else c

data sPoison : Set where
  normal : sPoison
  poisoned : sPoison

data sSandbox : Set where
  ctx : sSandbox
  comp : sSandbox

data sSubst : Set where
  sub : Nat -> sVar -> sSubst --[v/x]

-- Γ=[.] | Γ,x:τ
data sTypeMapping : Set where
  _:ₜ_ : Either sExpr sFuncName -> sType -> sTypeMapping

sTypingEnv = List sTypeMapping

data sFunc : Set where
  on_:ₜ_⇒_:=_ : sVar -> sType -> sType -> sExpr -> sFunc 

sLibrary = Map sFunc -- List (Pair sFunctionName sFunc)

data sProgram : Set where -- prog Ξctx Ξcomp
  prog : sLibrary -> sLibrary -> sProgram 




----------------------------------------------------------------------

data sEvalCtx : Set where
  [] : sEvalCtx
  opL : sEvalCtx -> sExpr -> sEvalCtx -- K op e
  opR : sExpr -> sEvalCtx -> sEvalCtx -- e op K
  arrRead : sVar -> sEvalCtx -> sEvalCtx  -- x[K]
  arrWriteL : sVar -> sEvalCtx -> sExpr -> sEvalCtx --a[K] = c
  arrWriteR : sVar -> sExpr -> sEvalCtx -> sEvalCtx --a[b] = K
  lett : sVar -> sEvalCtx -> sExpr -> sEvalCtx -- let x = K in b
  lettNew : sVar -> sEvalCtx -> sExpr -> sEvalCtx -- let x = new K in b
  return : sEvalCtx -> sEvalCtx
  call : sFuncName -> sEvalCtx -> sEvalCtx -- call foo e
  ifz : sEvalCtx -> sExpr -> sExpr -> sEvalCtx -- ifz a then b else c

data sStackEntry : Set where
  entry : sEvalCtx -> sFuncName -> sStackEntry

sStack = List sStackEntry
sHeap = List Nat
sRelevant = List sFuncName

record sFlowState : Set where -- Φ
  constructor f[_,_,_]
  field
    ξ : sRelevant
    Ξ : sLibrary
    K : sStack

data sArrMapping : Set where -- Δ
  ⇒[_,_,_,_] : sReference -> sSandbox -> sPoison -> Nat -> sArrMapping

sArrays = Map sArrMapping -- sVar -> sArrMapping

record sMemoryState : Set where -- Ψ
  constructor m[_,_,_]
  field
    Hctx : sHeap
    Hcomp : sHeap
    Δ : sArrays

record sState : Set where -- Ω
  constructor s[_,_,_]
  field
    Φ : sFlowState
    t : sSandbox
    Ψ : sMemoryState

-- My interpretation of H function

data BoundCheck : ∀{A : Set} -> List A -> Nat -> Set₁ where
  boundZero : ∀ {A : Set}{x : A}{list : List A}
    -> BoundCheck {A} (x ∷ list) zero
  boundCons : ∀ {el}{A : Set}{x : A}{list : List A}
    -> BoundCheck list el
    -----------------------
    -> BoundCheck {A} (x ∷ list) (suc el)

_∈dom_ : ∀{A : Set} -> Nat -> List A -> Set₁
el ∈dom list = BoundCheck list ((len list) - el)

getHeap : sMemoryState -> sSandbox -> sHeap
getHeap m[ Hctx , Hcomp , Δ ] ctx = Hctx
getHeap m[ Hctx , Hcomp , Δ ] comp = Hcomp


setHeap : sMemoryState -> sSandbox -> sHeap -> sMemoryState
setHeap Ψ ctx h' = record Ψ { Hctx = h' }
setHeap Ψ comp h' = record Ψ { Hcomp = h' }

getHeapVal : (heap : sHeap) -> (el : Nat) -> (BoundCheck heap (len(heap) - el)) -> Nat
getHeapVal heap offset bound = utils heap ((len heap) - offset) bound
  where
    utils : (heap : sHeap) -> (el : Nat) -> (BoundCheck heap el) -> Nat
    utils (x ∷ list) zero boundZero = x
    utils (x ∷ list) (suc el) (boundCons bound) = utils list el bound

setHeapVal : (heap : sHeap) -> (el : Nat) -> Nat -> (BoundCheck heap (len(heap) - el)) -> sHeap
setHeapVal heap offset v bound = utils heap ((len heap) - offset) v bound
  where
    utils : (heap : sHeap) -> (el : Nat) -> Nat -> (BoundCheck heap el) -> sHeap
    utils (x ∷ list) zero v boundZero = v ∷ list
    utils (x ∷ list) (suc el) v (boundCons bound) = x ∷ (utils list el v bound)



-- TYPING ENVIRONMENT ------------------------------------------------

data InterfaceVar : sType -> Set₁ where
  interfaceNat : InterfaceVar ℕ

data _≡_∘_ : sTypingEnv -> sTypingEnv -> sTypingEnv -> Set₁ where
  splitEmpty :  [] ≡ [] ∘ []
  splitEmptyL : ∀ {Γ}
    -> Γ ≡ [] ∘ Γ
  splitEmptyR : ∀ {Γ}
    -> Γ ≡ Γ ∘ []
  NatSplit : ∀ {x Γ Γ1 Γ2}
    -> Γ ≡ Γ1 ∘ Γ2
    -------------------------------
    -> ((x :ₜ ℕ) ∷ Γ)  ≡ ((x :ₜ ℕ) ∷ Γ1) ∘ ((x :ₜ ℕ) ∷ Γ2)
  weakPtrSplit : ∀ {x Γ Γ1 Γ2}
    -> Γ ≡ Γ1 ∘ Γ2
    -------------------------------
    -> ((x :ₜ ref1/2) ∷ Γ)
      ≡ ((x :ₜ ref1/2) ∷ Γ1) ∘ ((x :ₜ ref1/2) ∷ Γ2)
  ptrLSplit : ∀ {x Γ Γ1 Γ2}
    -> Γ ≡ Γ1 ∘ Γ2
    -------------------------------
    -> ((x :ₜ ref1) ∷ Γ)  ≡ ((x :ₜ ref1) ∷ Γ1) ∘ Γ2  
  ptrRSplit : ∀ {x Γ Γ1 Γ2}
    -> Γ ≡ Γ1 ∘ Γ2
    -------------------------------
    -> ((x :ₜ ref1) ∷ Γ)  ≡ Γ1 ∘ ((x :ₜ ref1) ∷ Γ2)
  arrowSplit : ∀ {foo τ1 τ2 Γ Γ1 Γ2}
    -> Γ ≡ Γ1 ∘ Γ2
    -> InterfaceVar τ1
    -> InterfaceVar τ2
    -------------------------------
    -> ((foo :ₜ (τ1 ⇒ τ2)) ∷ Γ)
      ≡ ((foo :ₜ (τ1 ⇒ τ2)) ∷ Γ1) ∘ ((foo :ₜ (τ1 ⇒ τ2)) ∷ Γ2)


data noOwnedPtr : sTypingEnv -> Set where
  noOwnedEmpty : noOwnedPtr []
  noOwnedNoPtr1 : ∀ {x τ list}
    -> noOwnedPtr list
    -> ¬ (τ ≡ ref1)
    --------------------------
    -> noOwnedPtr (x :ₜ τ ∷ list)

-- Use ∈ instead of showing where it is included
-- Possibly need to be fixed later as x, gamma make no sense
data _⊢_:ₜ_ : sTypingEnv -> Either sExpr sFuncName -> sType -> Set₁ where
  t-var : ∀ {x Γ τ}
    -> (x :ₜ τ) ∈ Γ
    -> noOwnedPtr Γ
    -----------------------------
    -> Γ ⊢ x :ₜ τ
  t-Nat : ∀ {Γ n}
    -> noOwnedPtr Γ
    -----------------------------
    -> Γ ⊢ n :ₜ ℕ
  t-op : ∀ {Γ Γ1 Γ2 e1 e2 func}
    -> Γ1 ⊢ left e1 :ₜ ℕ
    -> Γ2 ⊢ left e2 :ₜ ℕ
    -> Γ ≡ Γ1 ∘ Γ2
    -----------------------------
    -> Γ ⊢ left (op func e1 e2) :ₜ ℕ
  t-get : ∀ {Γ Γ1 Γ2 arr offset}
    -> Γ1 ⊢ left (var  arr) :ₜ ref1/2
    -> Γ2 ⊢ left offset :ₜ ℕ
    -> Γ ≡ Γ1 ∘ Γ2
    -----------------------------
    -> Γ ⊢ left (arrRead arr offset) :ₜ ℕ
  t-set : ∀ {Γ Γ1 Γ2 Γ3 arr offset newVal}
    -> Γ1 ⊢ left (var  arr) :ₜ ref1/2
    -> Γ2 ⊢ left offset :ₜ ℕ
    -> Γ3 ⊢ left newVal :ₜ ℕ
    -> Γ ≡ Γ1 ∘ Γ2
    -----------------------------
    -> Γ ⊢ left (arrWrite arr offset newVal) :ₜ ℕ
  t-let : ∀ {x Γ Γ1 Γ2 τ1 τ2 e1 e2}
    -> Γ1 ⊢ left e1 :ₜ τ1
    -> ((left e1 :ₜ τ1) ∷ Γ2) ⊢ left e2 :ₜ τ2
    -> Γ ≡ Γ1 ∘ Γ2
    -----------------------------
    -> Γ ⊢ left (lett x e1 e2) :ₜ τ2
  t-new : ∀ {x Γ Γ1 Γ2 e1 e2}
    -> Γ1 ⊢ left e1 :ₜ ℕ
    -> ((left (var x) :ₜ ref1) ∷ Γ2) ⊢ left e2 :ₜ ℕ
    -> Γ ≡ Γ1 ∘ Γ2
    -----------------------------
    -> Γ ⊢ left (lettNew x e1 e2) :ₜ ℕ
  -- Delete don't make sense to me (here is changed)
  t-delete : ∀ {x Γ}
    -> (left (var x) :ₜ ref1) ∈ Γ
    -----------------------------
    -> Γ ⊢ left (delete x) :ₜ ℕ
  t-call : ∀ {Γ τ1 τ2 foo e}
    -> InterfaceVar τ1
    -> InterfaceVar τ2
    -> Γ ⊢ right (fun foo) :ₜ (τ1 ⇒ τ2)
    -> Γ ⊢ left e :ₜ τ1
    -----------------------------
    -> Γ ⊢ left (call (fun foo) e) :ₜ τ2
  t-ifz : ∀ {Γ Γ1 Γ2 Γ3 τ dec e1 e2}
    -> Γ1 ⊢ left dec :ₜ ℕ
    -> Γ2 ⊢ left e1 :ₜ τ
    -> Γ3 ⊢ left e2 :ₜ τ
    -> Γ ≡ Γ1 ∘ Γ2
    -----------------------------
    -> Γ ⊢ left (ifz dec e1 e2) :ₜ τ
  t-return : ∀ {Γ τ e}
    -> InterfaceVar τ
    -> Γ ⊢ left e :ₜ τ
    -----------------------------
    -> Γ ⊢ left (return e) :ₜ (τ ⇒⊥)
  t-abort : ∀ {Γ τ}
    -> Γ ⊢ left abort :ₜ τ


-- TODO fix using where?

--LIBRARY -----------------------------------------------------------------
data _↓=_ : (list : sLibrary) -> sTypingEnv -> Set where -- Ξ ↓= Γ
  p-empty : [] ↓= []
  p-cons : ∀ {foo x τ1 τ2 exp projected list}
    -> list ↓= projected
    ------------------------------------
    --
    -> (((foo , (on x :ₜ τ1 ⇒ τ2 := exp)) ∷ list) ↓= (((right (fun (name foo))) :ₜ (τ1 ⇒ τ2)) ∷ projected))


dom : sLibrary -> List sFuncName
dom [] = []
dom ((foo , (on x :ₜ τ1 ⇒ τ2 := exp)) ∷ list) = (fun (name foo)) ∷ dom list


-- NEED TO DEFINE SETS
{-
_∪_ : ∀ {B : Set} -> List (Pair Nat B) -> List (Pair Nat B) -> List (Pair Nat B) 
[] ∪ b = b
(( key , val ) ∷ a) ∪ b with (key ∈ℕₘ? b)
... | no ncont = {!a!}
... | yes cont = {!!}


_∪_ : ∀ {B : Set} -> HashMap Nat B -> HashMap Nat B -> HashMap Nat B
(map [] proof) ∪ b = b
(map ((key , val) ∷ list1) (mapCons _ subproof1)) ∪ m2@(map list2 proof2)
           with (key ∈ℕₘ? list2)
... | no ncont = (map list1 subproof1) ∪ (map ((key , val) ∷ list2) (mapCons ncont proof2))
... | yes cont = (map list1 subproof1) ∪ m2
-}

-- a ∪ (x ∷ b) = x ∷ (a ∪ b)
-- Any (λ { (key2 , _) → key ≡ key2 }) list2 → ⊥
-- Any (λ { (key2 , _) → key ≡ key2 }) list2 → ⊥


-- Broken for now but to skip is implemented as such
data _wh_⋈_wh_≡_wh_ : (list1 : sLibrary) -> (IsUniqueMap list1) -> (list2 : sLibrary) -> (IsUniqueMap list2) -> (list : sLibrary) -> (IsUniqueMap list) -> Set where
  [] : ∀ {list1 ulist1} -> [] wh [] ⋈ list1 wh ulist1 ≡ list1 wh ulist1
  ⋈Cons : ∀ {key value list1 ulist1 ukey list2 ulist2 list ulist ukeyfull}
    -> list1 wh ulist1 ⋈ list2 wh ulist2 ≡ list wh ulist
    ->  ((key , value) ∷ list1) wh (mapCons ukey ulist1) ⋈ list2 wh ulist2 ≡ ((key , value) ∷ list) wh (mapCons ukeyfull ulist)



-- again "t, typing" does not make sense
data _⊢_ok : sTypingEnv -> sLibrary -> Set₁ where
  t-empty : ∀ {Γ}
    -> Γ ⊢ [] ok
  t-cons : ∀ {Γ x e foo τ1 τ2 Ξ}
    -> InterfaceVar τ1
    -> InterfaceVar τ2
    -> Γ ⊢ Ξ ok
    -> ((left (var x) :ₜ τ1) ∷ Γ) ⊢ left e :ₜ (τ2 ⇒⊥)
    -------------------------------
    -> Γ ⊢ ((foo , (on x :ₜ τ1 ⇒ τ2 := e)) ∷ Ξ) ok




-- EVAL_CTX -----------------------------------------

data _⊢ₖ_:ₜ_ : sTypingEnv -> sEvalCtx -> sType -> Set₁ where
  et-[] : ∀ {Γ τ}
    -> Γ ⊢ₖ [] :ₜ (τ ⇒ τ)
  et-opL : ∀ {Γ v K τ}
    -> Γ ⊢ left v :ₜ ℕ
    -> Γ ⊢ₖ K :ₜ (τ ⇒ ℕ)
    -------------------------------
    -> Γ ⊢ₖ (opL K v) :ₜ (τ ⇒ ℕ)
  et-opR : ∀ {Γ v K τ}
    -> Γ ⊢ left v :ₜ ℕ
    -> Γ ⊢ₖ K :ₜ (τ ⇒ ℕ)
    -------------------------------
    -> Γ ⊢ₖ (opR v K) :ₜ (τ ⇒ ℕ)
  et-get : ∀ {Γ x K τ}
    -> Γ ⊢ left (var x) :ₜ ref1/2
    -> Γ ⊢ₖ K :ₜ (τ ⇒ ℕ)
    -------------------------------
    -> Γ ⊢ₖ (arrRead x K) :ₜ (τ ⇒ ℕ)
  -- Paper is wrong for the 2 set
  et-setR : ∀ {Γ K x τ v}
    -> Γ ⊢ left (var x) :ₜ ref1/2
    -> Γ ⊢ left v :ₜ ℕ
    -> Γ ⊢ₖ K :ₜ (τ ⇒ ℕ)
    -------------------------------
    -> Γ ⊢ₖ (arrWriteR x v K) :ₜ (τ ⇒ ℕ)
  et-setL : ∀ {Γ K x τ v}
    -> Γ ⊢ left (var x) :ₜ ref1/2
    -> Γ ⊢ₖ K :ₜ (τ ⇒ ℕ)
    -> Γ ⊢ left v :ₜ ℕ
    -------------------------------
    -> Γ ⊢ₖ (arrWriteL x K v) :ₜ (τ ⇒ ℕ)
  et-let : ∀ {Γ K x τ1 τ2 τ3 e}
    -> Γ ⊢ₖ K :ₜ (τ1 ⇒ τ2)
    -> ((left (var x) :ₜ τ2) ∷ Γ) ⊢ left e :ₜ τ3
    -------------------------------
    -> Γ ⊢ₖ (lett x K e) :ₜ (τ1 ⇒ τ3)
  et-new : ∀ {Γ K x τ1 τ2 e}
    -> Γ ⊢ₖ K :ₜ (τ1 ⇒ ℕ)
    -> ((left (var x) :ₜ ref1) ∷ Γ) ⊢ left e :ₜ τ2
    -------------------------------
    -> Γ ⊢ₖ (lettNew x K e) :ₜ (τ1 ⇒ τ2)
  et-ifz : ∀ {Γ K τ1 τ2 e1 e2}
    -> Γ ⊢ₖ K :ₜ (τ1 ⇒ ℕ)
    -> Γ ⊢ left e1 :ₜ τ2
    -> Γ ⊢ left e2 :ₜ τ2
    -------------------------------
    -> Γ ⊢ₖ (ifz K e1 e2) :ₜ (τ1 ⇒ τ2)
  et-call : ∀ {Γ K τ1 τ2 τ3 foo}
    -> Γ ⊢ₖ K :ₜ (τ1 ⇒ τ2)
    -> Γ ⊢ right (fun foo) :ₜ (τ2 ⇒ τ3)
    -------------------------------
    -> Γ ⊢ₖ (call (fun foo) K) :ₜ (τ1 ⇒ τ3)
  et-ret : ∀ {Γ K τ1 τ2}
    -> Γ ⊢ₖ K :ₜ (τ1 ⇒ τ2)
    -------------------------------
    -> Γ ⊢ₖ (return K) :ₜ (τ1 ⇒ (τ2 ⇒⊥))




-- SUBSTITUTION ----------------------------------------------------
-- TODO Missing case of not fresh
_[_/_] : sExpr -> sExpr -> sVar -> sExpr
-- Substitution cases
var y@(name ny) [ v / x@(name nx) ] with nx ≡ℕ? ny -- Same var?
... | yes eq = v     -- change
... | no neq = var x -- don't change
-- Particular cases (assume there is shadowing)
lett y@(name ny) e1 e2 [ v / x@(name nx) ] with nx ≡ℕ? ny
... | yes eq = lett y e1 e2
... | no neq = lett y (e1 [ v / x ]) (e2 [ v / x ])
lettNew y@(name ny) e1 e2 [ v / x@(name nx) ] with nx ≡ℕ? ny
... | yes eq = lettNew y e1 e2 
... | no neq = lettNew y (e1 [ v / x ]) (e2 [ v / x ])
-- Recursive substitution
op f e1 e2 [ v / x ] = op f (e1 [ v / x ]) (e2 [ v / x ])
ifz e0 e1 e2 [ v / x ] = ifz (e0 [ v / x ]) (e1 [ v / x ]) (e2 [ v / x ])
return e [ v / x ] = return (e [ v / x ])
call foo e [ v / x ] = call foo (e [ v / x ])
arrRead y e [ v / x ] = arrRead y (e [ v / x ])
arrWrite y e1 e2 [ v / x ] = arrWrite y (e1 [ v / x ]) (e2 [ v / x ])
-- No substitution
delete y [ v / x ] = delete y
num n [ v / x ] = num n
abort [ v / x ] = abort




-- [RUNTIME] PROGRAM TYPECHECK --------------------------------------
data _⊢ₛ_:ₜ_ : sLibrary -> sArrays -> sTypingEnv -> Set where
  s-Δ-empty : ∀ {Ξ Γ}
    -> Ξ ↓= Γ
    --------------
    -> Ξ ⊢ₛ [] :ₜ Γ
  s-ref1 : ∀ {Ξ Δ Γ x l t n}
    ->  Ξ ⊢ₛ Δ :ₜ Γ
    --------------
    -> Ξ ⊢ₛ (x , ⇒[ l , t , normal , n ]) ∷ Δ :ₜ (((left (var (name x))) :ₜ ref1) ∷ Γ)
  s-ref1-poison : ∀ {Ξ Δ Γ x l t n}
    ->  Ξ ⊢ₛ Δ :ₜ Γ
    --------------
    -> Ξ ⊢ₛ (x , ⇒[ l , t , poisoned , n ]) ∷ Δ :ₜ Γ

main : sName
main = name 0

-- miss bowtie (assume distinct)
data ⊢prog_wh_,_wh_⊣_wh_,_ : (list1 : sLibrary) -> (IsUniqueMap list1) -> (list2 : sLibrary) -> (IsUniqueMap list2) -> (list : sLibrary) -> (IsUniqueMap list) -> sRelevant -> Set₁ where
  t-prog : ∀ {Ξ uΞ Ξctx uΞctx Ξcomp uΞcomp Γ}
    -> Ξctx wh uΞctx ⋈ Ξcomp wh uΞcomp ≡ Ξ wh uΞ
    -> Ξ ↓= Γ
    -> Γ ⊢ Ξ ok
    -> Γ ⊢ right (fun main) :ₜ (ℕ ⇒ ℕ) -- this also contains main ∈ dom Γ
    ----------------------
    -> (⊢prog Ξctx wh uΞctx , Ξcomp wh uΞcomp ⊣ Ξ wh uΞ , (dom Ξcomp))

data ⊢_▷_:ₜ_ : sState -> Either sExpr sFuncName -> sType -> Set₁ where
  t-runtime : ∀ {Ξ Γ Δ τ e ξ K t Hctx Hcomp}
    -> Ξ ⊢ₛ Δ :ₜ Γ
    -> Γ ⊢ e :ₜ τ
    ----------------------
    -> ⊢ s[ f[ ξ , Ξ , K ] , t , m[ Hctx , Hcomp , Δ ] ] ▷ e :ₜ τ




-- DYNAMIC SEMANTIC ---------------------------------------
data sContextSwitch : Set where
  sw? : sContextSwitch
  sw! : sContextSwitch
  sw∅ : sContextSwitch


data sBaseEvent : Set where
  alloc : Nat -> Nat -> sBaseEvent
  dealloc : Nat -> sBaseEvent
  get : Nat -> Nat -> sBaseEvent -- HELP both nat
  set : Nat -> Nat -> Nat -> sBaseEvent
  call : sContextSwitch -> sFuncName -> sVar -> sBaseEvent
  ret : sContextSwitch -> sVar -> sBaseEvent
  start : sBaseEvent
  end : sVar -> sBaseEvent

data sEvent : Set where
  empty : sEvent
  stuck : sEvent
  _,_ : sBaseEvent -> sSandbox -> sEvent 

data _▷_-[_]->_▷_ : sState -> sExpr -> sEvent -> sState -> sExpr -> Set₂ where
  e-op : ∀ {n1 n2 n3 Ω func}
    -> func n1 n2 ≡ n3 -- n1 op n2 = n3
    ----------------------------
    -> Ω ▷ (op func (num n1) (num n2) ) -[ empty ]-> Ω ▷ (num n3)
  e-get-∈ : ∀ {t Φ x n l ρ m Ψ}
    -> (x ,  ⇒[ l , t , ρ , m ]) ∈ (sMemoryState.Δ Ψ)
    -> (bound : (l + n) ∈dom  (getHeap Ψ t))
    ----------------------------
    -> s[ Φ , t , Ψ ] ▷ arrRead (name x) (num n)
          -[ (get l n) , t ]->
          s[ Φ , t , Ψ ] ▷ (num (getHeapVal (getHeap Ψ t) (l + n) bound))
  e-get-∉ :  ∀ {t Φ x n l ρ m Ψ}
    -> (x ,  ⇒[ l , t , ρ , m ]) ∈ (sMemoryState.Δ Ψ)
    -> (((l + n) ∈dom  (getHeap Ψ t)) -> ⊥) -- equal to neg (¬)
    ----------------------------
    -> s[ Φ , t , Ψ ] ▷ arrRead (name x) (num n)  -[ (get l n) , t ]->  s[ Φ , t , Ψ ] ▷ (num 1729) --Why
  e-set-∈ : ∀ {t Φ x n l ρ m Ψ v Ht' Ψ'}
    -> (x ,  ⇒[ l , t , ρ , m ]) ∈ (sMemoryState.Δ Ψ)
    -> (bound : (l + n) ∈dom  (getHeap Ψ t))
    -> Ht' ≡ setHeapVal (getHeap Ψ t) (l + n) v bound  -- Ψ.Ht[l + n <- v]
    -> Ψ' ≡ (setHeap Ψ t Ht') -- Ψ' = Ψ[Ht <- Ht']
    ----------------------------
    -> s[ Φ , t , Ψ ] ▷ arrWrite (name x) (num n) (num v)  -[ (set l n v) , t ]->  s[ Φ , t , Ψ' ] ▷ (num v)
  e-set-∉ : ∀ {t Φ x n l ρ m Ψ v Ψ'}
    -> (x ,  ⇒[ l , t , ρ , m ]) ∈ (sMemoryState.Δ Ψ)
    -> (((l + n) ∈dom  (getHeap Ψ t)) -> ⊥) -- neg
    ----------------------------
    -> s[ Φ , t , Ψ ] ▷ arrWrite (name x) (num n) (num v)  -[ (set l n v) , t ]->  s[ Φ , t , Ψ' ] ▷ (num v)
  e-let : ∀ {Ω e f x}
    ----------------------------
    -> Ω ▷ (lett x f e)  -[ empty ]->  Ω ▷ ((e [ f / x ]))
  e-delete : ∀ {t Φ x l m Ψ Ψ'}
    -> (x ,  ⇒[ l , t , normal , m ]) ∈ (sMemoryState.Δ Ψ)
    -> (x ,  ⇒[ l , t , poisoned , m ]) ∈ (sMemoryState.Δ Ψ')
    ----------------------------
    -> s[ Φ , t , Ψ ] ▷ delete (name x)  -[ (dealloc l) , t ]->  s[ Φ , t , Ψ' ] ▷ (num 0)
  -- TODO strongly reinvented
  e-new : ∀ {t Φ x l z  n e Hctx Hcomp Δ}
    -- -> ¬ (l ∈ₘ (sMemoryState.Δ Ψ))
    -> ¬ (z ∈ₘ (sMemoryState.Δ Ψ)) 
    ----------------------------
    -> s[ Φ , t , Ψ ] ▷ lettNew x (num n) e  -[ (alloc l n) , t ]->  s[ Φ , t , Ψ' ] ▷ e  -- so-sub
  
  e-ifz-true : ∀{Ω e1 e2}
    -> Ω ▷ (ifz (num 0) e1 e2 ) -[ empty ]-> Ω ▷ e1
  e-ifz-false : ∀{Ω e1 e2 n}
    -> Ω ▷ (ifz (num (suc n)) e1 e2 ) -[ empty ]-> Ω ▷ e2
  e-abort : ∀{Ω}
    -> Ω ▷ abort -[ stuck ]-> Ω ▷ abort -- slightly changed



-- EVAL CTX
data  _▷_[_]-[_]->ctx_▷_[_] : sState -> sEvalCtx -> sExpr -> sEvent
                         -> sState -> sEvalCtx -> sExpr -> Set₂ where
  e-ctx : ∀{Ω Ω' a e e' K}
    -> Ω ▷ e -[ a ]-> Ω' ▷ e'
    ----------------------------------------
    -> Ω ▷ K [ e ]-[ a ]->ctx Ω' ▷ K [ e' ]
  e-ctx-abort : ∀{Ω Ω' e K}
    -> Ω ▷ e -[ stuck ]-> Ω' ▷ abort
    ----------------------------------------
    -> Ω ▷ K [ e ]-[ stuck ]->ctx Ω' ▷ K [ abort ]  



-- TODO need to assum
data  _▷_[_]-[_]->ctx*_▷_[_] : sState -> sExpr -> sEvalCtx -> List sEvent
                         -> sState -> sExpr -> sEvalCtx -> Set₂ where
-- TODO


-- LEMMA 23
-- lemma23 : ∀{Ξ Ξ₁ Ξ₂} -> 


-- Progress
-- ⊢ Ω ⦊ e γ : τ
-- ∃Ω', f↯, a .  Ω ⦊ eγ → a Ω' ⦊ e'γ'

-- Preservation
-- ⊢ Ω ⦊ e γ : τ
-- Ω ⦊ eγ → a Ω' ⦊ e'γ'
-- Ω' ≠ ↯
-- Ω' ⦊ e'γ' : τ

