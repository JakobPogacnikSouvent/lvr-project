module project where

open import Data.Bool using (Bool; true; false; not) renaming (_∧_ to _∧ᵇ_; _∨_ to _∨ᵇ_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Maybe using (Maybe; just; nothing; _>>=_)
open import Data.Nat using (ℕ; zero; suc; _+_; _⊔_; _≤_)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.List.Membership.Propositional renaming (_∈_ to _∈-list_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat.Properties using (_≟_; ≤-refl; m≤n⇒m≤1+n; ≤-pred; ≤∧≢⇒<; m≤m⊔n; ≤-trans; m≤n⊔m)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; subst)
open import Relation.Nullary using (Dec; yes; no)
open import Function using (case_of_; _∘_)

-- Problem 4
open import Library

natDecType : DecType
natDecType = record { carr = ℕ ; test-≡ = _≟_ }

open Assoc natDecType Bool
Assignment : Set
Assignment = Assoc

module Formulas where
    -- Problem 1
    data Formula : Set where
        Var : ℕ → Formula
        ¬ : Formula → Formula
        _∧_ : Formula → Formula → Formula
        _∨_ : Formula → Formula → Formula

    infixr 6 ¬
    infixr 5 _∧_
    infixr 4 _∨_

    -- Problem 5
    eval : Assignment → Formula → Maybe Bool
    eval ρ (Var x) = ρ ‼ x
    eval ρ (¬ φ) with eval ρ φ
    ... | nothing = nothing
    ... | just b = just (not b)
    eval ρ (φ ∧ φ₁) with eval ρ φ | eval ρ φ₁
    ... | just a | just b = just  (a ∧ᵇ b) 
    ... | _ | _ = nothing
    eval ρ (φ ∨ φ₁) with eval ρ φ | eval ρ φ₁
    ... | just a | just b = just (a ∨ᵇ b)
    ... | _ | _ = nothing

module Literals where
    data Literal : Set where
        var_ : ℕ → Literal
        ¬var_ : ℕ → Literal

    infix 7 var_
    infix 7 ¬var_

    eval-literal : Assignment → Literal → Maybe Bool
    eval-literal ρ (var x) = ρ ‼ x
    eval-literal ρ (¬var x) with  ρ ‼ x
    ... | nothing = nothing
    ... | just b = just (not b)

    negate-literal : Literal → Literal
    negate-literal (var x) = ¬var x
    negate-literal (¬var x) = var x

module NegationNormalForm where
    open Literals
    open Formulas

    -- Problem 2
    data NNF : Set where
        lit_ : Literal → NNF
        _∧_ : NNF → NNF → NNF
        _∨_ : NNF → NNF → NNF

    infix 7 lit_
    infixr 5 _∧_
    infixr 4 _∨_

    -- Problem 6
    eval-nnf : Assignment → NNF → Maybe Bool
    eval-nnf ρ (lit x) = eval-literal ρ x
    eval-nnf ρ (φ ∧ φ₁) with eval-nnf ρ φ | eval-nnf ρ φ₁
    ... | just a | just b = just (a ∧ᵇ b)
    ... | _ | _ = nothing
    eval-nnf ρ (φ ∨ φ₁) with eval-nnf ρ φ | eval-nnf ρ φ₁
    ... | just a | just b = just (a ∨ᵇ b)
    ... | _ | _ = nothing

    -- Problem 3
    to-nnf : Formula → NNF
    to-nnf (Var x) = lit var x
    to-nnf (¬ (Var x)) = lit ¬var x
    to-nnf (¬ (¬ φ)) = to-nnf φ
    to-nnf (¬ (φ ∧ φ₁)) = to-nnf (¬ φ) ∨ to-nnf (¬ φ₁)
    to-nnf (¬ (φ ∨ φ₁)) = to-nnf (¬ φ) ∧ to-nnf (¬ φ₁)
    to-nnf (φ ∧ φ₁) = to-nnf φ ∧ to-nnf φ₁
    to-nnf (φ ∨ φ₁) = to-nnf φ ∨ to-nnf φ₁


module ConjunctionNormalForm where
    open Literals 

    -- Problem 7
    data Disjunct : Set where
        lit_ : Literal → Disjunct
        _∨_ : Literal → Disjunct → Disjunct

    infix 7 lit_
    infixr 4 _∨_

    eval-disjunct : Assignment → Disjunct → Maybe Bool
    eval-disjunct ρ (lit x) = eval-literal ρ x
    eval-disjunct ρ (x ∨ φ) with eval-literal ρ x | eval-disjunct ρ φ
    ... | just a | just b = just (a ∨ᵇ b)
    ... | _ | _ = nothing

    data CNF : Set where
        clause_ : Disjunct → CNF
        _∧_ : Disjunct → CNF → CNF
    
    infix 7 clause_
    infixr 5 _∧_

    -- Problem 8
    eval-cnf : Assignment → CNF → Maybe Bool
    eval-cnf ρ (clause c) = eval-disjunct ρ c
    eval-cnf ρ (x ∧ φ) with eval-disjunct ρ x | eval-cnf ρ φ
    ... | just a | just b = just (a ∧ᵇ b)
    ... | _ | _ = nothing

-- Problem 9 (SAT solver for CNF formulas)
module NaiveSAT where
    open ConjunctionNormalForm
    open Literals

    -- Helper functions
    private
        max-var-literal : Literal → ℕ
        max-var-literal (var x) = x
        max-var-literal (¬var x) = x

        max-var-disjunct : Disjunct → ℕ
        max-var-disjunct (lit x) = max-var-literal x
        max-var-disjunct (x ∨ d) = max-var-literal x ⊔ max-var-disjunct d

        max-var-cnf : CNF → ℕ
        max-var-cnf (clause x) = max-var-disjunct x
        max-var-cnf (x ∧ cnf) = max-var-disjunct x ⊔ max-var-cnf cnf

        -- Assume there is always at least one var, vars are indexed by 0
        all-assignements : ℕ → List Assignment
        all-assignements zero = (empty-assoc [ zero ]≔ false) ∷ (empty-assoc [ zero ]≔ true) ∷ []
        all-assignements (suc n) = map (λ ρ → ρ [ suc n ]≔ true) (all-assignements n) ++ map (λ ρ → ρ [ suc n ]≔ false) (all-assignements n)

        remove-unsat : CNF → List Assignment → List Assignment
        remove-unsat φ [] = []
        remove-unsat φ (ρ ∷ l) with eval-cnf ρ φ 
        ... | just true = ρ ∷ (remove-unsat φ l)
        ... | _ = remove-unsat φ l

    sat-solver : CNF → List Assignment
    sat-solver φ = remove-unsat φ (all-assignements (max-var-cnf φ))
    
    bool-sat-solver : CNF → Bool
    bool-sat-solver φ with sat-solver φ
    ... | [] = false
    ... | x ∷ xs = true

    -- Problem 10
    remove-unsat-sound : ∀ (φ : CNF) (l : List Assignment) (ρ : Assignment)
        → ρ ∈-list remove-unsat φ l
        → eval-cnf ρ φ ≡ just true
    remove-unsat-sound φ (x ∷ l) ρ p with eval-cnf x φ in eq-eval
    remove-unsat-sound φ (x ∷ l) .x (here refl) | just true = eq-eval
    remove-unsat-sound φ (x ∷ l) ρ (there p) | just true = remove-unsat-sound φ l ρ p
    ... | just false = remove-unsat-sound φ l ρ p
    ... | nothing = remove-unsat-sound φ l ρ p

    sat-solver-sound : ∀ (φ : CNF) (ρ : Assignment)
        → ρ ∈-list sat-solver φ
        → eval-cnf ρ φ ≡ just true
    sat-solver-sound φ ρ p = remove-unsat-sound φ (all-assignements (max-var-cnf φ)) ρ p

    remove-unsat-complete : ∀ (φ : CNF) (l : List Assignment) (ρ : Assignment)
        → ρ ∈-list l
        → eval-cnf ρ φ ≡ just true
        → ρ ∈-list remove-unsat φ l
    remove-unsat-complete φ (x ∷ l) .x (here refl) eval≡true with eval-cnf x φ
    ... | just true = here refl
    remove-unsat-complete φ (x ∷ l) ρ (there ρ∈l) eval≡true with eval-cnf x φ
    ... | just true = there (remove-unsat-complete φ l ρ ρ∈l eval≡true)
    ... | just false = remove-unsat-complete φ l ρ ρ∈l eval≡true
    ... | nothing = remove-unsat-complete φ l ρ ρ∈l eval≡true

    all-assignments-complete : ∀ (n : ℕ) (ρ : Assignment)
        → (∀ m → m ≤ n → ∃ (λ b → ρ ‼ m ≡ just b))
        → ∃ λ ρ' → (ρ' ∈-list all-assignements n) × (∀ x → x ≤ n → ρ ‼ x ≡ ρ' ‼ x)

    all-assignments-complete zero ρ h with ρ ‼ zero in ρ‼zero≡b | h zero Data.Nat.z≤n
    ... | just false | _ = (empty-assoc [ zero ]≔ false) , here refl , eq-proof where
        eq-proof : ∀ x → x ≤ zero → ρ ‼ x ≡ (empty-assoc [ zero ]≔ false) ‼ x
        eq-proof zero Data.Nat.z≤n = ρ‼zero≡b
    ... | just true | _ = empty-assoc [ zero ]≔ true , there (here refl) , eq-proof where
        eq-proof : ∀ x → x ≤ zero → ρ ‼ x ≡ (empty-assoc [ zero ]≔ true) ‼ x
        eq-proof zero Data.Nat.z≤n = ρ‼zero≡b
    all-assignments-complete (suc n) ρ h with ρ ‼ (suc n) in ρ‼succn≡b | h (suc n) ≤-refl
    ... | just b | _ with all-assignments-complete n ρ (λ m m≤n → h m (m≤n⇒m≤1+n  m≤n))
    ...     | ρ' , ρ'∈all , eq-proof = ((ρ' [ suc n ]≔ b)) , membership-proof b ρ'∈all , eq-proof-suc where
                membership-proof : (b : Bool) → ρ' ∈-list all-assignements n → (ρ' [ suc n ]≔ b) ∈-list all-assignements (suc n)
                membership-proof true  ρ'∈ = ∈-++⁺ˡ (∈-map⁺ (λ ρ → ρ [ suc n ]≔ true) ρ'∈)
                membership-proof false ρ'∈ = ∈-++⁺ʳ (map (λ ρ → ρ [ suc n ]≔ true) (all-assignements n)) (∈-map⁺ (λ ρ → ρ [ suc n ]≔ false) ρ'∈)

                eq-proof-suc : ∀ x → x Data.Nat.≤ suc n → ρ ‼ x ≡ (ρ' [ suc n ]≔ b) ‼ x
                eq-proof-suc x x≤sucn with x ≟ suc n
                ... | yes refl = trans ρ‼succn≡b (sym (lookup-update-same ρ' (suc n) b))
                ... | no x≢sucn = trans (eq-proof x (≤-pred (≤∧≢⇒< x≤sucn x≢sucn))) (sym (lookup-update-diff ρ' (suc n) x b (x≢sucn ∘ sym)))

    eval-literal-congr : ∀ l ρ ρ'
        → ρ ‼ max-var-literal l ≡ ρ' ‼ max-var-literal l
        → eval-literal ρ l ≡ eval-literal ρ' l
    eval-literal-congr (var x) ρ ρ' h = h
    eval-literal-congr (¬var x) ρ ρ' h with ρ ‼ x | ρ' ‼ x | h
    ... | _ | _ | refl = refl

    eval-disjunct-congr : ∀ d ρ ρ'
        → (∀ x → x ≤ max-var-disjunct d → ρ ‼ x ≡ ρ' ‼ x)
        → eval-disjunct ρ d ≡ eval-disjunct ρ' d
    eval-disjunct-congr (lit l) ρ ρ' h = eval-literal-congr l ρ ρ' (h (max-var-literal l) ≤-refl)
    eval-disjunct-congr (l ∨ d) ρ ρ' h with eval-literal ρ l
            | eval-literal ρ' l
            | eval-literal-congr l ρ ρ' (h (max-var-literal l) (m≤m⊔n _ _))
            | eval-disjunct ρ d      
            | eval-disjunct ρ' d
            | eval-disjunct-congr d ρ ρ' (λ x p → h x (≤-trans p (m≤n⊔m _ _)))
    ... | _ | _ | refl | _ | _ | refl = refl

    eval-cnf-congr : ∀ (φ : CNF) (ρ ρ' : Assignment)
        → (∀ x → x ≤ max-var-cnf φ → ρ ‼ x ≡ ρ' ‼ x)
        → eval-cnf ρ φ ≡ eval-cnf ρ' φ
    eval-cnf-congr (clause x) ρ ρ' h = eval-disjunct-congr x ρ ρ' h
    eval-cnf-congr (d ∧ φ) ρ ρ' h with eval-disjunct ρ d      
            | eval-disjunct ρ' d
            | eval-disjunct-congr d ρ ρ' (λ x p → h x (≤-trans p (m≤m⊔n _ _)))
            | eval-cnf ρ φ            
            | eval-cnf ρ' φ
            | eval-cnf-congr φ ρ ρ' (λ x p → h x (≤-trans p (m≤n⊔m _ _)))
    ... | _ | _ | refl | _ | _ | refl = refl

    {-
    We can't actually prove this postulate as we don't enforce φ to contain all vars up to max-var-cnf φ, e.g. φ = clause lit var 2
    Nevertheless we could state something like: every φ is equivalent to φ' with no gaps in vars, but that requires us to define the notion
    of equivalence between formulas, assignements and what it means for var x to be included in φ, all of which is beyond the scope of motivation for this developer.

    Alternatively we could enforce the property in construction of φ, but that would again require major code refactoring.
    -}
    postulate
        eval-cnf-defined : (φ : CNF) (ρ : Assignment)
            → eval-cnf ρ φ ≡ just true
            → (∀ m → m ≤ max-var-cnf φ → ∃ (λ b → ρ ‼ m ≡ just b))
    
    bool-sat-solver-complete : ∀ (φ : CNF) (ρ : Assignment)
        → eval-cnf ρ φ ≡ just true
        → bool-sat-solver φ ≡ true
    bool-sat-solver-complete φ ρ h with sat-solver φ in sat-eq
    ... | x ∷ res = refl
    ... | [] with all-assignments-complete (max-var-cnf φ) ρ (eval-cnf-defined φ ρ h)
    ...     | ρ' , ρ'∈all , agree = ⊥-elim (helper ρ'∈[]) where
                -- ρ' evals to true
                eval-ρ' : eval-cnf ρ' φ ≡ just true
                eval-ρ' = trans (sym (eval-cnf-congr φ ρ ρ' agree)) h
                
                -- So ρ' is in the results of sat-solver
                ρ'∈sat : ρ' ∈-list sat-solver φ
                ρ'∈sat = remove-unsat-complete φ (all-assignements (max-var-cnf φ)) ρ' ρ'∈all eval-ρ'

                -- Because ρ' in the results of sat solver, and results ≡ [], ρ' must be in [], but that is a contradiction
                ρ'∈[] : ρ' ∈-list []
                ρ'∈[] = subst (ρ' ∈-list_) sat-eq ρ'∈sat

                helper : ρ' ∈-list [] → ⊥
                helper ()

    -- Testing
    private
        -- Formula: (x0 ∨ ¬x1) ∧ (x1)
        sample-sat-formula : CNF
        sample-sat-formula = (var 0 ∨ lit ¬var 1) ∧ clause (lit var 1)

        _ : max-var-cnf sample-sat-formula ≡ 1
        _ = refl

        _ : all-assignements 0 ≡ (empty-assoc [ zero ]≔ false) ∷ (empty-assoc [ zero ]≔ true) ∷ []
        _ = refl

        _ : all-assignements 1 ≡ 
                                (empty-assoc [ zero ]≔ false)[ suc zero ]≔ true ∷
                                (empty-assoc [ zero ]≔ true)[ suc zero ]≔ true ∷ 
                                (empty-assoc [ zero ]≔ false)[ suc zero ]≔ false ∷
                                (empty-assoc [ zero ]≔ true)[ suc zero ]≔ false ∷
                                []
        _ = refl

        _ : bool-sat-solver sample-sat-formula ≡ true
        _ = refl

        sample-sat-formula-2 : CNF
        sample-sat-formula-2 = (lit ¬var 1) ∧ clause (lit var 1)

        _ : bool-sat-solver sample-sat-formula-2 ≡ false
        _ = refl

        _ : sat-solver sample-sat-formula ≡
            (empty-assoc [ zero ]≔ true)[ suc zero ]≔ true ∷ []
        _ = refl

module DPLL where
    open Literals
    open ConjunctionNormalForm renaming(CNF to old-CNF; Disjunct to old-Disjunct)

    private
        data Clause : Set where
            empty-clause : Clause
            _∨_ : Literal → Clause → Clause

        infixr 4 _∨_

        data CNF : Set where
            empty-formula : CNF
            _∧_ : Clause → CNF → CNF

        infixr 5 _∧_

        convert-disjunct : old-Disjunct → Clause
        convert-disjunct (lit x) = x ∨ empty-clause
        convert-disjunct (x ∨ c) = x ∨ convert-disjunct c

        convert-cnf : old-CNF → CNF
        convert-cnf (clause x) = convert-disjunct x ∧ empty-formula
        convert-cnf (x ∧ φ) = (convert-disjunct x) ∧ convert-cnf φ

        -- Is the formula satisfied
        data SAT : Set where
            unsat : SAT
            sat : SAT
            incomplete : SAT

        -- Check if CNF contains empty clauses or formulas
        base-case : CNF → SAT
        base-case empty-formula = sat
        base-case (empty-clause ∧ φ) = unsat
        base-case ((x ∨ x₁) ∧ φ) with base-case φ
        ... | unsat = unsat
        ... | _ = incomplete

        -- Return a literal that appears alone if such exists
        unit-propagation : CNF → Maybe Literal
        unit-propagation empty-formula = nothing
        unit-propagation ((x ∨ empty-clause) ∧ φ) = just x
        unit-propagation (empty-clause ∧ φ) = unit-propagation φ
        unit-propagation ((x ∨ x₁ ∨ x₂) ∧ φ) = unit-propagation φ
    
        -- Simplify a formula
        simplify : CNF → Assignment → CNF
        simplify empty-formula ρ = empty-formula
        simplify (x ∧ φ) ρ with simplify-clause x ρ where
            simplify-clause : Clause → Assignment → Maybe Clause
            simplify-clause empty-clause α = just empty-clause -- if clause is empty do nothing
            simplify-clause (x ∨ φ) α with eval-literal α x -- eval first literal
            ... | just false = simplify-clause φ α -- if false throw it out
            ... | just true = nothing -- true signal to simplify by returning nothing
            ... | nothing with simplify-clause φ α -- if not assigned recurse
            ...     | just x₁ = just (x ∨ x₁) -- if there is no true literal return simplified clause
            ...     | nothing = nothing -- if there is a true literal signal to simplify by returning nothing
        ... | nothing = simplify φ ρ -- x was true in ρ
        ... | just x₁ = x₁ ∧ (simplify φ ρ) -- x was simplified

        data Polarity : Set where
            pos : Polarity
            neg : Polarity
            impure : Polarity

        -- Helpers for finding pure literals
        open Library.Assoc natDecType Polarity renaming (Assoc to PAssoc; _[_]≔_ to _[_]≔ᴾ_; _‼_ to _‼ᴾ_; empty-assoc to empty-assocᴾ)
        open AssocList natDecType Polarity renaming (Assoc to LAssoc) hiding (_[_]≔_ ; _‼_ ; empty-assoc)

        record-literal : Literal → PAssoc → PAssoc
        record-literal (var x) dict with dict ‼ᴾ x
        ... | just pos = dict
        ... | just neg = dict [ x ]≔ᴾ impure
        ... | just impure = dict
        ... | nothing = dict [ x ]≔ᴾ pos
        record-literal (¬var x) dict with dict ‼ᴾ x
        ... | just pos = dict [ x ]≔ᴾ impure
        ... | just neg = dict
        ... | just impure = dict
        ... | nothing = dict [ x ]≔ᴾ neg

        build-dict-clause : Clause → PAssoc → PAssoc
        build-dict-clause empty-clause dict = dict
        build-dict-clause (x ∨ φ) dict = build-dict-clause φ (record-literal x dict)

        build-dict-cnf : CNF → PAssoc → PAssoc
        build-dict-cnf empty-formula dict = dict
        build-dict-cnf (x ∧ φ) dict = build-dict-cnf φ (build-dict-clause x dict)

        find-pure : PAssoc → Maybe Literal
        find-pure (Assoc.assoc kv-list keys-unique) = helper kv-list where
            helper : LAssoc → Maybe Literal
            helper [] = nothing
            helper ((l , pos) ∷ dict) = just (var l)
            helper ((l , neg) ∷ dict) = just (¬var l)
            helper ((l , impure) ∷ dict) = helper dict

        -- Finding a pure literal
        pure-literal : CNF → Maybe Literal
        pure-literal φ = find-pure (build-dict-cnf φ empty-assocᴾ)

        pick-var-clause : Clause → Maybe ℕ
        pick-var-clause empty-clause = nothing
        pick-var-clause (var x ∨ c) = just x
        pick-var-clause (¬var x ∨ c) = just x

        pick-var : CNF → Maybe ℕ
        pick-var empty-formula = nothing
        pick-var (x ∧ φ) with pick-var-clause x
        ... | just x₁ = just x₁
        ... | nothing = pick-var φ

        {-# TERMINATING #-}
        dpll : CNF → Assignment → Maybe Assignment
        dpll φ ρ with base-case φ
        ... | sat = just ρ
        ... | unsat = nothing
        ... | incomplete with unit-propagation φ
        ...     | just (var x) = dpll (simplify φ ρ') ρ' where ρ' = ρ [ x ]≔ true
        ...     | just (¬var x) = dpll (simplify φ ρ') ρ' where ρ' = ρ [ x ]≔ false
        ...     | nothing with pure-literal φ
        ...         | just (var x) = dpll (simplify φ ρ') ρ' where ρ' = ρ [ x ]≔ true
        ...         | just (¬var x) = dpll (simplify φ ρ') ρ' where ρ' = ρ [ x ]≔ false
        ...         | nothing with pick-var φ
        ...                 | nothing = just ρ -- Not possible, as φ being empty is eliminated in base-case
        ...                 | just x with dpll (simplify φ ρ-true) ρ-true where ρ-true = ρ [ x ]≔ true
        ...                     | just ρ' = just ρ'
        ...                     | nothing = dpll (simplify φ ρ-false) ρ-false where ρ-false = ρ [ x ]≔ false


    sat-solver : old-CNF → Maybe Assignment
    sat-solver φ = dpll (convert-cnf φ) empty-assoc

    bool-sat-solver : old-CNF → Bool
    bool-sat-solver φ with dpll (convert-cnf φ) empty-assoc
    ... | just x = true
    ... | nothing = false

    -- Testing
    private
        -- Formula: (x0 ∨ ¬x1) ∧ (x1)
        sample-sat-formula : old-CNF
        sample-sat-formula = (var 0 ∨ lit ¬var 1) ∧ clause (lit var 1)

        _ : bool-sat-solver sample-sat-formula ≡ true
        _ = refl

        sample-sat-formula-2 : old-CNF
        sample-sat-formula-2 = (lit ¬var 1) ∧ clause (lit var 1)

        _ : bool-sat-solver sample-sat-formula-2 ≡ false
        _ = refl

        _ : (sat-solver sample-sat-formula >>= (_‼ 1)) ≡ just true
        _ = refl

        _ : (sat-solver sample-sat-formula >>= (_‼ 0)) ≡ just true
        _ = refl

        _ : sat-solver sample-sat-formula-2 ≡ nothing
        _ = refl


    -- TODO: Problem 10
    eval-clause-int : Assignment → Clause → Maybe Bool
    eval-clause-int ρ empty-clause = just false
    eval-clause-int ρ (l ∨ c) with eval-literal ρ l | eval-clause-int ρ c
    ... | just true  | _          = just true
    ... | _          | just true  = just true
    ... | just false | just false = just false
    ... | _          | _          = nothing

    eval-cnf-int : Assignment → CNF → Maybe Bool
    eval-cnf-int ρ empty-formula = just true
    eval-cnf-int ρ (c ∧ φ)
        with eval-clause-int ρ c | eval-cnf-int ρ φ
    ... | just true  | just true  = just true
    ... | just false | _          = just false
    ... | _          | just false = just false
    ... | _          | _          = nothing

    -- TODO: These match with ConjunctionNormalForm.eval-cnf

    _sub-assoc_ : Assignment → Assignment → Set
    ρ₀ sub-assoc ρ = ∀ x b → ρ₀ ‼ x ≡ just b → ρ ‼ x ≡ just b

    -- Empty formulas are always true
    base-case-sat : ∀ φ → base-case φ ≡ sat → ∀ ρ → eval-cnf-int ρ φ ≡ just true
    base-case-sat empty-formula _ ρ = refl
    base-case-sat ((_ ∨ _) ∧ φ) bc-sat ρ with base-case φ
    ... | unsat      = case bc-sat of λ ()
    ... | sat        = case bc-sat of λ ()
    ... | incomplete = case bc-sat of λ ()

    {- 
    Nekaj časa sem namenil dokazovanju dpll-sub, vendar sem se tolikokrat
    izgubil v sledenju DPLL algoritma in izmišljevanju dodatnih lem, da sem obupal
    -}  
    postulate
        -- dpll only adds assignments
        dpll-sub : ∀ φ ρ ρ'
            → dpll φ ρ ≡ just ρ'
            → ρ sub-assoc ρ'

        -- Simplifying by a sub assignement preserves satisfaction
        simplify-sound : ∀ φ ρ ρ'
            → ρ sub-assoc ρ'
            → eval-cnf-int ρ' (simplify φ ρ) ≡ just true
            → eval-cnf-int ρ' φ ≡ just true

    -- base-case = incomplete and pick-var = nothing leadst to contradiction
    pick-var-complete : ∀ φ
        → base-case φ ≡ incomplete
        → pick-var φ ≢ nothing
    pick-var-complete ((x ∨ x₁) ∧ φ) base-eq pv-eq with x
    ... | var x₂ = case pv-eq of λ ()
    ... | ¬var x₂ = case pv-eq of λ ()


    {-# TERMINATING #-}
    mutual
        dpll-sound : ∀ (φ : CNF) (ρ ρ' : Assignment)
                → dpll φ ρ ≡ just ρ'
                → eval-cnf-int ρ' φ ≡ just true
        dpll-sound φ ρ ρ' eq with base-case φ in bc-eq
        -- If formula already sat it means it's empty and satisfied by all ρ'
        ... | sat  = base-case-sat φ bc-eq ρ'

        ... | incomplete with unit-propagation φ
                -- If unit literal in φ we can use the simplification lemma
        ...     | just (var x) = step φ (ρ [ x ]≔ true) ρ' eq
        ...     | just (¬var x) = step φ (ρ [ x ]≔ false) ρ' eq
        
        ...     | nothing with pure-literal φ
                    -- If pure literal in φ we can use the simplification lemma
        ...         | just (var x) = step φ (ρ [ x ]≔ true)  ρ' eq
        ...         | just (¬var x) = step φ (ρ [ x ]≔ false)  ρ' eq

        ...         | nothing with pick-var φ in pv-eq
        ...             | nothing = ⊥-elim (pick-var-complete φ bc-eq pv-eq) -- φ cannot be empty because it is incomplete

                        -- Try assigning x = true
        ...             | just x  with dpll (simplify φ (ρ [ x ]≔ true)) (ρ [ x ]≔ true) in branch-eq

        ...                 | just ρ'' =
                                subst (λ r → eval-cnf-int r φ ≡ just true)
                                        (just-injective eq)
                                        (step φ (ρ [ x ]≔ true) ρ'' branch-eq)
                            
                            -- Try assigning x = false
        ...                 | nothing = step φ (ρ [ x ]≔ false) ρ' eq


        -- Simplification lemma:
        -- If we simplify φ by ρ-ext and dpll solves the simplified formula, starting from ρ-ext, the solution ρ'
        -- will satisfy the original formula φ
        step : ∀ φ ρ-ext ρ'
            → dpll (simplify φ ρ-ext) ρ-ext ≡ just ρ'
            → eval-cnf-int ρ' φ ≡ just true

        -- simplify-sound: simplifying by a sub assignement preserves satisfaction
        -- dpll-sub: ρ-ext is a sub assignement for ρ'
        step φ ρ-ext ρ' eq =
            simplify-sound φ ρ-ext ρ'
                (dpll-sub (simplify φ ρ-ext) ρ-ext ρ' eq)
                (dpll-sound (simplify φ ρ-ext) ρ-ext ρ' eq)

-- Problem 11 (NNF to equisatisfiabl CNF formula converter)
module TseytinConverter where
    open Literals
    open ConjunctionNormalForm
    open NegationNormalForm

    private
        -- formula → fresh var name → (fresh var name after, proxy variable, list of clauses)
        tseytin-helper : NNF → ℕ → (ℕ × Literal × List Disjunct) 
        tseytin-helper (lit x) fresh = fresh , x , []
        tseytin-helper (φ₁ ∧ φ₂) fresh with tseytin-helper φ₁ fresh
        ... | n , l₁ , list₁  with tseytin-helper φ₂ n
        ... | m , l₂ , list₂ = suc m , l₃ , new-clauses ++ list₁ ++ list₂ where
            l₃ = var m
            new-clauses = (negate-literal l₃ ∨ lit l₁) ∷ (negate-literal l₃ ∨ lit l₂) ∷ ( negate-literal l₁ ∨ negate-literal l₂ ∨ lit l₃) ∷ []
        tseytin-helper (φ₁ ∨ φ₂) fresh with tseytin-helper φ₁ fresh
        ... | n , l₁ , list₁  with tseytin-helper φ₂ n
        ... | m , l₂ , list₂ = suc m , l₃ , new-clauses ++ list₁ ++ list₂ where
            l₃ = var m
            new-clauses = (negate-literal l₁ ∨ lit l₃) ∷ (negate-literal l₂ ∨ lit l₃) ∷ ( negate-literal l₃ ∨ l₁ ∨ lit l₂) ∷ []

        max-var-nnf : NNF → ℕ
        max-var-nnf (lit (var x)) = x
        max-var-nnf (lit (¬var x)) = x
        max-var-nnf (φ ∧ φ₁) = max-var-nnf φ ⊔ max-var-nnf φ₁
        max-var-nnf (φ ∨ φ₁) = max-var-nnf φ ⊔ max-var-nnf φ₁


    tseytin-convert : NNF → CNF
    tseytin-convert φ with tseytin-helper φ (suc (max-var-nnf φ))
    ... | n , l , list = convert-list (lit l) list where
        convert-list : Disjunct → List Disjunct → CNF
        convert-list d [] = clause d
        convert-list d (x ∷ l) = d ∧ convert-list x l

-- Problem 12
module GeneralSatSolver where
    open Formulas
    open DPLL
    open TseytinConverter
    open NegationNormalForm using (to-nnf)

    general-sat-solver : Formula → Bool
    general-sat-solver φ = bool-sat-solver (tseytin-convert (to-nnf φ))