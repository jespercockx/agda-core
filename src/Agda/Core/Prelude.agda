module Agda.Core.Prelude where

open import Haskell.Prelude as Prelude public
  hiding (All; coerce; Type; _,_,_; a; b; c; d; e; f; m; s; t)

open import Haskell.Extra.Dec public
open import Haskell.Extra.Erase public
open import Haskell.Extra.Refinement public

open import Haskell.Law.Eq public
open import Haskell.Law.Equality public hiding (subst)
open import Haskell.Law.Equality using (subst)
open import Haskell.Law.Monoid public
open import Haskell.Law.Semigroup.Def public

open import Utils.Either public

private variable
  a b c : Set

-- agda2hs 1.5 no longer supports renaming on public imports, so 'transport'
-- (previously a renaming of 'subst') is defined as an alias instead.
transport : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
transport = subst

-- we have 3 kinds of dependent pairs available,
-- encoding (x : a) (y : p x)

-- ∃  from Haskell.Extra.Refinement, which erases the snd component
-- Σ0 from Haskell.Extra.Erasure,    which erases the fst component
-- Σ  from this module,              which keeps both components

record Σ (a : Set) (b : @0 a → Set) : Set where
  constructor _,_
  field
    fst : a
    snd : b fst
open Σ public
{-# COMPILE AGDA2HS Σ tuple #-}

-- Use the same (lack of) fixity as the tuple constructor from Haskell.Prelude,
-- so that the two overloaded '_,_' names do not yield an ambiguous grammar.
infix -1 _,_

-- we provide a shorthand syntax for all 3
------------------------------------------

infixr 2 ∃-syntax Σ Σ0-syntax

∃-syntax  = ∃
{-# COMPILE AGDA2HS ∃-syntax inline #-}

Σ0-syntax = Σ0
{-# COMPILE AGDA2HS Σ0-syntax inline #-}

syntax ∃-syntax  a (λ x → b) =  ∃[ x ∈ a ] b
syntax Σ0-syntax a (λ x → b) = Σ0[ x ∈ a ] b
syntax Σ         a (λ x → b) =  Σ[ x ∈ a ] b

pattern ∃⟨_⟩  x = x ⟨ _ ⟩
pattern Σ0⟨_⟩ x = ⟨ _ ⟩ x

map2 : {a : Set} {b c : @0 a → Set} (f : (@0 x : a) → b x → c x) → Σ a b →  Σ a c
map2 f (av , bv) = av , f av bv
{-# COMPILE AGDA2HS map2 #-}

data Fuel : Set where
  None : Fuel
  More : {{Fuel}} → Fuel
{-# COMPILE AGDA2HS Fuel #-}

witheq : (x : a) → ∃ a (λ y → x ≡ y)
witheq x = x ⟨ refl ⟩
{-# COMPILE AGDA2HS witheq transparent #-}

it : {{a}} → a
it {{x}} = x

record Instance (a : Set) : Set where
  constructor I
  field
    {{inst}} : a

{-# COMPILE AGDA2HS Instance unboxed #-}

record Equivalence (a b : Set) : Set where
  no-eta-equality
  constructor Equiv
  field
    σ : a → b
    τ : b → a
    @0 left : (x : a) → τ (σ x) ≡ x
    @0 right : (y : b) → σ (τ y) ≡ y

open Equivalence public

{-# COMPILE AGDA2HS Equivalence #-}


caseMaybe : ∀ {@0 ℓ₁ ℓ₂} {@0 a : Set ℓ₁} {@0 b : Set ℓ₂} → (mb : Maybe a) → ((x : a) → @0 {{Just x ≡ mb}} → b) → (@0 {{Nothing ≡ mb}} → b) → b
caseMaybe Nothing j n  = n
caseMaybe (Just x) j n = j x
