module Library where

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.List using (List; []; _∷_; _++_; length; map)
open import Data.List.Properties using (map-id; map-∘)
open import Data.Product using (Σ; _,_; proj₁; proj₂; Σ-syntax; _×_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Fin using (Fin; zero; suc)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; _≢_)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Nat.Properties using (_≟_)

record DecType : Set₁ where
  field
    carr   : Set
    test-≡ : (x y : carr) → Dec (x ≡ y)

open DecType

module NoDupList where
  add : ⦃ DS : DecType ⦄ → List (carr DS) → carr DS → List (carr DS)
  add [] x' = x' ∷ []
  add ⦃ DS ⦄ (x ∷ xs) x' with (test-≡ DS) x x'
  ...                       | yes refl = x ∷ xs
  ...                       | no  p    = x ∷ add xs x'


  safe-lookup : {A : Set} → (xs : List A) → Fin (length xs) → A
  safe-lookup (x ∷ xs) zero    = x
  safe-lookup (x ∷ xs) (suc n) = safe-lookup xs n

  NoDup' : {A : Set} → List A → Set
  NoDup' xs = (i j : Fin (length xs)) → i ≢ j → safe-lookup xs i ≢ safe-lookup xs j


  infix 4 _∈_

  data _∈_ {A : Set} : A → List A → Set where
    ∈-here  : {x : A} → {xs : List A} → x ∈ (x ∷ xs)
    ∈-there : {x y : A} {xs : List A} → x ∈ xs → x ∈ (y ∷ xs)

  data NoDup {A : Set} : List A → Set where
      nd-[] : NoDup []
      nd-cons : {x : A} → {xs : List A} → ¬ (x ∈ xs) → NoDup xs → NoDup (x ∷ xs)


  add-nodup-lemma : ⦃ DS : DecType ⦄ → {xs : List (carr DS)} → {x x' : carr DS} 
                → ¬ x ≡ x' 
                → x ∈ add xs x' 
                → x ∈ xs
  add-nodup-lemma {xs = []} x≢x' ∈-here = ⊥-elim (x≢x' refl)
  add-nodup-lemma ⦃ DS ⦄ {xs = y ∷ ys} {x} {x'} x≢x' x∈add with (test-≡ DS) y x'
  ... | yes refl = x∈add
  ... | no y≢x'-test with x∈add 
  ...    | ∈-here = ∈-here
  ...    | ∈-there x∈inner = ∈-there (add-nodup-lemma x≢x' x∈inner)
  
  add-nodup : ⦃ DS : DecType ⦄ → (xs : List (carr DS)) → (y : carr DS)
            → NoDup xs
            → NoDup (add xs y)
  add-nodup [] y nd-xs = nd-cons (λ ()) nd-xs
  add-nodup ⦃ DS ⦄ (x ∷ xs) y (nd-cons x∉xs nd-xs-tail) with (test-≡ DS) x y
  ... | yes refl = nd-cons x∉xs nd-xs-tail
  ... | no y≢x = nd-cons helper (add-nodup xs y nd-xs-tail) where
    helper : x ∈ add xs y → ⊥
    helper x∈add = x∉xs (add-nodup-lemma y≢x x∈add)


module AssocList (K : DecType) (V : Set) where

  Assoc : Set
  Assoc = List (carr K × V)

  empty-assoc : Assoc
  empty-assoc = []

  {- Elementhood relation -}
  _∈_ : carr K → Assoc → Set
  k ∈ [] = ⊥
  k ∈ ((fst , snd) ∷ kvs) = k ≡ fst ⊎ k ∈ kvs

  {- Safe lookup -}
  lookup : {k : carr K} {kvs : Assoc} → k ∈ kvs → V
  lookup {k} {kvs = (fst , snd) ∷ kvs} (inj₁ k=fst) = snd
  lookup {k} {kvs = (fst , snd) ∷ kvs} (inj₂ k∈kvs) = lookup k∈kvs

  {- The decidability of the elementhood relation -}
  _∈?_ : (k : carr K) → (kvs : Assoc) → Dec (k ∈ kvs)
  k ∈? [] = no (λ x → x)
  k ∈? ((fst , snd) ∷ kvs) with test-≡ K k fst
  ... | yes k≡fst = yes (inj₁ k≡fst)
  ... | no k≢fst with k ∈? kvs
  ...    | yes k∈kvs = yes (inj₂ k∈kvs)
  ...    | no k∉kvs = no helper where
           helper : k ≡ fst ⊎ (k ∈ kvs) → ⊥
           helper (inj₁ x) = k≢fst x
           helper (inj₂ y) = k∉kvs y

  {- Lookup returning a maybe -}
  _‼_ : (kvs : Assoc) → (k : carr K) → Maybe V
  kvs ‼ k with k ∈? kvs
  ... | yes k∈kvs = just (lookup k∈kvs)
  ... | no k∉kvs = nothing

  {-
     Update value

     Note: Here if `k` is not in `kvs` we append it to the front, otherwise we
     step into `kvs` and replace the odl value with the new value.
  -}
  update-value : (k : carr K) → (v : V) → (kvs : Assoc) →  k ∈ kvs → Assoc
  update-value k v ((fst , snd) ∷ kvs) (inj₁ k≡fst) = (k , v) ∷ kvs
  update-value k v ((fst , snd) ∷ kvs) (inj₂ k∈kvs) = (fst , snd) ∷ update-value k v kvs k∈kvs

  _[_]≔_ : Assoc → carr K → V → Assoc
  kvs [ k ]≔ v with k ∈? kvs
  ... | no k∉kvs = (k , v) ∷ kvs
  ... | yes k∈kvs = update-value k v kvs k∈kvs

  -- TODO
  postulate
    lookup-update-same : ∀ (ρ : Assoc) x b
        → (ρ [ x ]≔ b) ‼ x ≡ just b
    lookup-update-diff : ∀ (ρ : Assoc) x y b
        → x ≢ y
        → (ρ [ x ]≔ b) ‼ y ≡ ρ ‼ y


module Assoc (K : DecType) (V : Set) where
  open NoDupList renaming (_∈_ to _∈-list_)
  open AssocList K V renaming (Assoc to AssocList ; _∈_ to _∈-alist_ ; _∈?_ to _∈?-alist_ ; lookup to lookup-alist ; _‼_ to _‼-alist_ ; _[_]≔_ to _[_]ᴸ≔_; lookup-update-same to lookup-update-same-list; lookup-update-diff to lookup-update-diff-list) hiding (empty-assoc)

  record Assoc : Set where
    constructor assoc
    field
      kv-list : List (carr K × V)
      keys-unique : NoDup (map proj₁ kv-list)
  
  open Assoc

  empty-assoc : Assoc
  empty-assoc = assoc [] nd-[]

  _∈_ : carr K → Assoc → Set
  k ∈ kvs = k ∈-alist (kv-list kvs)

  lookup : {k : carr K} {kvs : Assoc} → k ∈ kvs → V
  lookup {k} {kvs} p = lookup-alist p

  _∈?_ : (k : carr K) → (kvs : Assoc) → Dec (k ∈ kvs)
  k ∈? kvs = k ∈?-alist (kv-list kvs)

  _‼_ : (kvs : Assoc) → (k : carr K) → Maybe V
  kvs ‼ k = kv-list kvs ‼-alist k

  update-value-preserves-keys : (l : List (carr K × V)) → (k : carr K) → (v : V)
                               → (p : k ∈-alist l)
                               → map proj₁ (update-value k v l p) ≡ map proj₁ l
  update-value-preserves-keys ((fst , snd) ∷ l) .fst v (inj₁ refl) = cong (λ xs → fst ∷ xs) refl
  update-value-preserves-keys ((fst , snd) ∷ l) k v (inj₂ k∈l) = cong (λ xs → fst ∷ xs) (update-value-preserves-keys l k v k∈l)

  ∉-alist→∉-keys : (k : carr K) → (l : List (carr K × V))
                 → ¬ (k ∈-alist l) → ¬ (k ∈-list map proj₁ l)
  ∉-alist→∉-keys k [] ¬k∈l = λ ()
  ∉-alist→∉-keys k ((fst , snd) ∷ l) ¬k∈l k∈keys with test-≡ K k fst
  ... | yes refl = ¬k∈l (inj₁ refl)
  ... | no k≢fst with k∈keys
  ...   | ∈-here = k≢fst refl
  ...   | ∈-there rest = ∉-alist→∉-keys k l (λ z → ¬k∈l (inj₂ z)) rest

  update-preserves-nodup : (l : List (carr K × V)) → NoDup (map proj₁ l)
                          → (k : carr K) → (v : V)
                          → NoDup (map proj₁ (l [ k ]ᴸ≔ v))
  update-preserves-nodup l nodup-l k v with k ∈?-alist l
  ... | no ¬k∈l = nd-cons (∉-alist→∉-keys k l ¬k∈l) nodup-l
  ... | yes k∈l = subst NoDup (sym (update-value-preserves-keys l k v k∈l)) nodup-l

  _[_]≔_ : Assoc → carr K → V → Assoc
  (assoc l p) [ k ]≔ v = assoc (l [ k ]ᴸ≔ v) (update-preserves-nodup l p k v)

  lookup-update-same : ∀ (ρ : Assoc) x b
      → (ρ [ x ]≔ b) ‼ x ≡ just b
  lookup-update-same ρ x b = lookup-update-same-list (kv-list  ρ) x b

  lookup-update-diff : ∀ (ρ : Assoc) x y b
      → x ≢ y
      → (ρ [ x ]≔ b) ‼ y ≡ ρ ‼ y
  lookup-update-diff ρ x y b x≢y = lookup-update-diff-list (kv-list ρ) x y b x≢y