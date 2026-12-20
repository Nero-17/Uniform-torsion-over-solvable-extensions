import SearchExtend19Layers

namespace Q473Plus.Effect.FiniteProof.Extend19
open Payload Polynomial
set_option synthInstance.maxSize 6500
set_option maxHeartbeats 1500000

theorem absoluteLayers (ids : ℕ → ℕ) (good : ∀ n, absoluteAccept (ids n) = true)
    (N : ℕ → ℕ)
    (maps : ∀ n, model (ids n) →+* model (ids (n+1))) :
    letI : ∀ n, Field (model (ids n)) := fun n => modelField _ (good n)
    ∃ d : ∀ n, ℕ → model (ids n),
      (∀ n, Function.Surjective (d n)) ∧
      (∀ n i, i < N n → d (n+1) i = maps n (d n i)) := by
  letI : ∀ n, Field (model (ids n)) := fun n => modelField _ (good n)
  let F := fun n => model (ids n)
  letI : ∀ n, Field (F n) := fun n => modelField _ (good n)
  let c : ∀ n, ℕ → F n := fun n => coeffAt _ (good n)
  let fs : ∀ n, F n →+* F (n+1) := maps
  refine ⟨layerCoeff F c fs N,layerSurj F c fs N (fun n => coeffAt_surj _ (good n)),?_⟩
  intro n i hi
  rw [layerCoeff,prefixCoeff,if_pos hi]
  rfl

#print axioms absoluteLayers
end Q473Plus.Effect.FiniteProof.Extend19
