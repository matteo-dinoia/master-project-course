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

data sVar : Set where  
   name : sName -> sVar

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
  name : sName -> sFuncName

-- Have been merged because equivalent
-- but easier to use here
data sExpr : Set where
  var : sVar -> sExpr
  num : Nat -> sExpr
  abort : sExpr
  ---------------------
  op : sExpr -> sExpr -> sExpr -- a op b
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
  _:ₜ_ : sExpr -> sType -> sTypeMapping 

sTypingEnv = List sTypeMapping

data sFunc : Set where
  fun_on_:ₜ_⇒_:=_ : sFuncName -> sVar -> sType -> sType -> sExpr -> sFunc 

sLibrary = List sFunc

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

data sFlowState : Set where -- Φ
  f[_,_,_] : sRelevant -> sLibrary -> sStack -> sFlowState  

data sStoreMapping : Set where -- Δ
  m_⇒[_,_,_,_] : sVar -> sReference -> sSandbox -> sPoison -> Nat -> sStoreMapping

sStore = List sStoreMapping

data sMemoryState : Set where -- Ψ
  m[_,_,_] : sHeap -> sHeap -> sStore -> sMemoryState

data sState : Set where -- Ω
  s[_,_,_] : sFlowState -> sSandbox -> sMemoryState -> sState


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


data noOwnedPtr : sTypingEnv -> Set₁ where
  noOwnedEmpty : noOwnedPtr []
  noOwnedNoPtr1 : ∀ {x τ list}
    -> noOwnedPtr list
    -> ¬ (τ ≡ ref1)
    --------------------------
    -> noOwnedPtr (x :ₜ τ ∷ list)

-- Use ∈ instead of showing where it is included
-- Possibly need to be fixed later as x, gamma make no sense
data _⊢_:ₜ_ : sTypingEnv -> sExpr -> sType -> Set₁ where
  t-var : ∀ {x Γ τ}
    -> (x :ₜ τ) ∈ Γ
    -> noOwnedPtr Γ
    -----------------------------
    -> Γ ⊢ x :ₜ τ
  t-Nat : ∀ {Γ n}
    -> noOwnedPtr Γ
    -----------------------------
    -> Γ ⊢ n :ₜ ℕ
  t-op : ∀ {Γ Γ1 Γ2 e1 e2}
    -> Γ1 ⊢ e1 :ₜ ℕ
    -> Γ2 ⊢ e2 :ₜ ℕ
    -> Γ ≡ Γ1 ∘ Γ2
    -----------------------------
    -> Γ ⊢ (op e1 e2) :ₜ ℕ
  t-get : ∀ {Γ Γ1 Γ2 arr offset}
    -> Γ1 ⊢ (var  arr) :ₜ ref1/2
    -> Γ2 ⊢ offset :ₜ ℕ
    -> Γ ≡ Γ1 ∘ Γ2
    -----------------------------
    -> Γ ⊢ (arrRead arr offset) :ₜ ℕ
  t-set : ∀ {Γ Γ1 Γ2 Γ3 arr offset newVal}
    -> Γ1 ⊢ (var  arr) :ₜ ref1/2
    -> Γ2 ⊢ offset :ₜ ℕ
    -> Γ3 ⊢ newVal :ₜ ℕ
    -> Γ ≡ Γ1 ∘ Γ2
    -----------------------------
    -> Γ ⊢ (arrWrite arr offset newVal) :ₜ ℕ
  t-let : ∀ {x Γ Γ1 Γ2 τ1 τ2 e1 e2}
    -> Γ1 ⊢ e1 :ₜ τ1
    -> ((e1 :ₜ τ1) ∷ Γ2) ⊢ e2 :ₜ τ2
    -> Γ ≡ Γ1 ∘ Γ2
    -----------------------------
    -> Γ ⊢ (lett x e1 e2) :ₜ τ2
  t-new : ∀ {x Γ Γ1 Γ2 e1 e2}
    -> Γ1 ⊢ e1 :ₜ ℕ
    -> (((var x) :ₜ ref1) ∷ Γ2) ⊢ e2 :ₜ ℕ
    -> Γ ≡ Γ1 ∘ Γ2
    -----------------------------
    -> Γ ⊢ (lettNew x e1 e2) :ₜ ℕ
  -- Delete don't make sense to me (here is changed)
  t-delete : ∀ {x Γ}
    -> ((var x) :ₜ ref1) ∈ Γ
    -----------------------------
    -> Γ ⊢ (delete x) :ₜ ℕ
  -- Again this is wrong (no correct answer yet)
  t-call : ∀ {Γ τ1 τ2 foo e}
    -> InterfaceVar τ1
    -> InterfaceVar τ2
    -- -> Γ ⊢ (fun foo) :ₜ (tarr (τ1 ⇒ τ2))
    -> Γ ⊢ e :ₜ τ1
    -----------------------------
    -> Γ ⊢ (call foo e) :ₜ τ2
  t-ifz : ∀ {Γ Γ1 Γ2 Γ3 τ dec e1 e2}
    -> Γ1 ⊢ dec :ₜ ℕ
    -> Γ2 ⊢ e1 :ₜ τ
    -> Γ3 ⊢ e2 :ₜ τ
    -> Γ ≡ Γ1 ∘ Γ2
    -----------------------------
    -> Γ ⊢ (ifz dec e1 e2) :ₜ τ
  t-return : ∀ {Γ τ e}
    -> InterfaceVar τ
    -> Γ ⊢ e :ₜ τ
    -----------------------------
    -> Γ ⊢ (return e) :ₜ (τ ⇒⊥)
  t-abort : ∀ {Γ τ}
    -> Γ ⊢ abort :ₜ τ


--LIBRARY -----------------------------------------------------------------
-- _↓=_ currently broken as it mix the typing of function and of expression
{- 
projectLibrary : sLibrary -> sTypingEnv 
projectLibrary [] = []
projectLibrary ((fun foo on x :ₜ type := exp) ∷ list) =
  ((res (valid (var  foo))) :ₜ (tarr type) ∷ projectLibrary list)
-}

dom : sLibrary -> List sFuncName
dom [] = []
dom ((fun foo on x :ₜ t1 ⇒ t2 := exp) ∷ list) = foo ∷ dom list

-- NEED TO DEFINE SETS
-- _∪_ : sLibrary -> sLibrary -> sLibrary
-- a ∪ [] = a
-- (x ∷ a) ∪ (x ∷ b) = x ∷ (a ∪ b)
-- a ∪ (x ∷ b) = x ∷ (a ∪ b)

-- _⋈_ : Library -> Library -> Library

-- again "t, typing" does not make sense
data _⊢_ok : sTypingEnv -> sLibrary -> Set₁ where
  t-empty : ∀ {Γ}
    -> Γ ⊢ [] ok
  t-cons : ∀ {Γ x e foo τ1 τ2 Ξ}
    -> InterfaceVar τ1
    -> InterfaceVar τ2
    -> Γ ⊢ Ξ ok
    -> (((var x) :ₜ τ1) ∷ Γ) ⊢ e :ₜ (τ2 ⇒⊥)
    -------------------------------
    -> Γ ⊢ ((fun foo on x :ₜ τ1 ⇒ τ2 := e) ∷ Ξ) ok

-- EVAL_CTX -----------------------------------------
data _⊢ₖ_:ₜ_ : sTypingEnv -> sEvalCtx -> sType -> Set₁ where
  et-[] : ∀ {Γ τ}
    -> Γ ⊢ₖ [] :ₜ (τ ⇒ τ)
  et-opL : ∀ {Γ v K τ}
    -> Γ ⊢ v :ₜ ℕ
    -> Γ ⊢ₖ K :ₜ (τ ⇒ ℕ)
    -------------------------------
    -> Γ ⊢ₖ (opL K v) :ₜ (τ ⇒ ℕ)
  et-opR : ∀ {Γ v K τ}
    -> Γ ⊢ v :ₜ ℕ
    -> Γ ⊢ₖ K :ₜ (τ ⇒ ℕ)
    -------------------------------
    -> Γ ⊢ₖ (opR v K) :ₜ (τ ⇒ ℕ)
  et-get : ∀ {Γ x K τ}
    -> Γ ⊢ (var x) :ₜ ref1/2
    -> Γ ⊢ₖ K :ₜ (τ ⇒ ℕ)
    -------------------------------
    -> Γ ⊢ₖ (arrRead x K) :ₜ (τ ⇒ ℕ)
  -- Paper is wrong for the 2 set
  et-setR : ∀ {Γ K x τ v}
    -> Γ ⊢ (var x) :ₜ ref1/2
    -> Γ ⊢ v :ₜ ℕ
    -> Γ ⊢ₖ K :ₜ (τ ⇒ ℕ)
    -------------------------------
    -> Γ ⊢ₖ (arrWriteR x v K) :ₜ (τ ⇒ ℕ)
  et-setL : ∀ {Γ K x τ v}
    -> Γ ⊢ (var x) :ₜ ref1/2
    -> Γ ⊢ₖ K :ₜ (τ ⇒ ℕ)
    -> Γ ⊢ v :ₜ ℕ
    -------------------------------
    -> Γ ⊢ₖ (arrWriteL x K v) :ₜ (τ ⇒ ℕ)
  et-let : ∀ {Γ K x τ1 τ2 τ3 e}
    -> Γ ⊢ₖ K :ₜ (τ1 ⇒ τ2)
    -> (((var x) :ₜ τ2) ∷ Γ) ⊢ e :ₜ τ3
    -------------------------------
    -> Γ ⊢ₖ (lett x K e) :ₜ (τ1 ⇒ τ3)
  et-new : ∀ {Γ K x τ1 τ2 e}
    -> Γ ⊢ₖ K :ₜ (τ1 ⇒ ℕ)
    -> (((var x) :ₜ ref1) ∷ Γ) ⊢ e :ₜ τ2
    -------------------------------
    -> Γ ⊢ₖ (lettNew x K e) :ₜ (τ1 ⇒ τ2)
  et-ifz : ∀ {Γ K τ1 τ2 e1 e2}
    -> Γ ⊢ₖ K :ₜ (τ1 ⇒ ℕ)
    -> Γ ⊢ e1 :ₜ τ2
    -> Γ ⊢ e2 :ₜ τ2
    -------------------------------
    -> Γ ⊢ₖ (ifz K e1 e2) :ₜ (τ1 ⇒ τ2)
  -- No correct answer yet
  et-call : ∀ {Γ K τ1 τ2 τ3 foo}
    -> Γ ⊢ₖ K :ₜ (τ1 ⇒ τ2)
    -- need foo t2 -> t3
    -------------------------------
    -> Γ ⊢ₖ (call foo K) :ₜ (τ1 ⇒ τ3)
  et-ret : ∀ {Γ K τ1 τ2}
    -> Γ ⊢ₖ K :ₜ (τ1 ⇒ τ2)
    -------------------------------
    -> Γ ⊢ₖ (return K) :ₜ (τ1 ⇒ (τ2 ⇒⊥))


-- ⊢ prog Ξctx Ξcomp ⊣ Ξ, ξ  miss bowtie

-- Need Gamma to contains function types
-- data _⊢ₗₛ_:ₜ_ : sLibrary -> sStore -> sTypingEnv -> Set₁ where
--  tempty-Δ : ∀ {Ξ Γ}
--    -> Ξ ↓= Γ
--    ------------------------
--    -> Ξ ⊢ₗₛ ? :ₜ Γ


-- need library yield
-- data ⊢_▷_:ₜ_ : sState -> sExpr -> sType -> Set₁ where
--   t-prog-runtime : ∀ {Ξ Δ Γ e τ}
--    -> Ξ ⊢ \


-- Progress
-- ⊢ Ω ⦊ e γ : τ
-- ∃Ω', f↯, a .  Ω ⦊ eγ → a Ω' ⦊ e'γ'

-- Preservation
-- ⊢ Ω ⦊ e γ : τ
-- Ω ⦊ eγ → a Ω' ⦊ e'γ'
-- Ω' ≠ ↯
-- Ω' ⦊ e'γ' : τ

