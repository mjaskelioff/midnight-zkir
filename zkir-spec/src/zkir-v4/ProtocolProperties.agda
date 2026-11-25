{-# OPTIONS --safe #-}
open import zkir-v4.Assumptions

module zkir-v4.ProtocolProperties (⋯ : Assumptions) (open Assumptions ⋯) where

open import zkir-v4.Circuit ⋯
open import zkir-v4.CircuitBridge ⋯ using (view)
open import zkir-v4.CircuitProof ⋯ using (honest-witness)
open import zkir-v4.CircuitEffects ⋯ using (PreparationLaws)
open import zkir-v4.EncodingProperties ⋯ using (EncodingLaws)
open import zkir-v4.ExtractedWitness ⋯ using (RebuiltShape; rebuilt-satisfies)
open import zkir-v4.Protocol ⋯
open import zkir-v4.Semantics ⋯ using (preprocess; full-public-inputs; State; ProofPreimage)
open import zkir-v4.SemanticsProperties ⋯ using (preprocess-exposure; preprocess-full-inputs)
open import zkir-v4.Syntax ⋯ using (IrSource)
open import Data.List using (List; [])
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (just)
open import Data.Product using (∃; _,_; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; subst)

module Backend (OuterOK : List Byte → List Fr → Set) where
  open Verification OuterOK public

  -- Backend completeness produces proof bytes for a satisfying assignment.
  -- The VM trace supplies the key count and both parts of the instance.
  FromCircuit : IrSource → Set
  FromCircuit src = ∀ w st → satisfies src w st
                  → ∃ λ raw → OuterOK raw (CircuitWitness.full-pis w)

  prover-complete : ∀ {src p final}
                  → FromCircuit src
                  → preprocess src p ≡ just final
                  → satisfies src (honest-witness p final) (view final [])
                  → All PairingOK (State.exposed final)
                  → ∃ λ raw → Accepts (exposures (IrSource.instructions src))
                                      (proof raw (State.exposed final)) (State.pis final)
  prover-complete {src} {p} {final} backend ran checked pairs with backend _ _ checked
  ... | raw , verifies = raw , complete {s = src}
      (proj₂ (preprocess-exposure {src} {p} ran))
      (subst (OuterOK raw) (preprocess-full-inputs {src} {p} ran) verifies) pairs

  language-complete : ∀ {src p final} → EncodingLaws → PreparationLaws → FromCircuit src
                    → (ran : preprocess src p ≡ just final) → RebuiltShape src p final ran
                    → All PairingOK (State.exposed final)
                    → ∃ λ raw → Accepts (exposures (IrSource.instructions src))
                                        (proof raw (State.exposed final)) (State.pis final)
  language-complete {src} {p} {final} codecs prepare backend ran shape =
    prover-complete {src} {p} {final} backend ran (rebuilt-satisfies codecs prepare src p final ran shape)
