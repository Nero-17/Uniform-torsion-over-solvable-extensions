import SearchExtend19RealTower

namespace Q473Plus.Effect.FiniteProof.Extend19
open Payload Polynomial
set_option synthInstance.maxSize 6500
set_option maxHeartbeats 1500000

def rootOK (i j : ℕ) (hj : absoluteAccept j = true) (r : Coeff) : Prop :=
  letI : Fact (Irreducible (absoluteRational j)) := ⟨((absoluteAccept_spec j).mp hj).2⟩
  aeval (Payload.value (AdjoinRoot.root (absoluteRational j)) r) (absoluteRational i) = 0

noncomputable def edgeMap (i j : ℕ) (hj : absoluteAccept j = true) (r : Coeff)
    (hr : rootOK i j hj r) : model i →+* model j := by
  letI : Fact (Irreducible (absoluteRational j)) := ⟨((absoluteAccept_spec j).mp hj).2⟩
  exact modelMap i j hj r hr

theorem codedTower (ids N : ℕ → ℕ) (good : ∀ n, absoluteAccept (ids n) = true)
    (r : ℕ → Coeff)
    (ok : ∀ n, rootOK (ids n) (ids (n+1)) (good (n+1)) (r n)) :
    ∃ d : ∀ n, ℕ → model (ids n),
      (∀ n, Function.Surjective (d n)) ∧
      (∀ n i, i < N n → d (n+1) i =
        edgeMap _ _ (good (n+1)) (r n) (ok n) (d n i)) :=
  absoluteLayers ids good N (fun n => edgeMap _ _ (good (n+1)) (r n) (ok n))

#print axioms codedTower
end Q473Plus.Effect.FiniteProof.Extend19
