import CommonCurrentFieldCount
namespace Q473Plus.Effect.FiniteProof
open Project19 Atlas Atlas.Query
open Payload Leaf19 Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))

theorem wideFourSound1021 (zero : cs 0 = scalarValue c) :
    letI := wideDecidableEq J D
    letI := wideEncodable J D
    let verify := rootCheck (inputDispatch J E D (wideStart J))
      (wideRules J D (wideInsideCheck J D baseEquiv (pointEquiv J e) F cs f N z P rep)
        (branches19Check (Lift19.read21 J F cs f N e z P rep (D := D))))
    ∀ x u t, verify x u t = true → ∀ m,
      nativeRootOccurs (fun i => (E i).map (decodeEquation c)) D (wideOccurs J F cs f N) x m →
      sampleCheck (nativeRootOccurs (fun i => (E i).map (decodeEquation c)) D
        (wideOccurs J F cs f N)) m u := by
  intro verify x u t ok m hm
  letI := wideDecidableEq J D
  letI := wideEncodable J D
  refine rootSafe (fun i => (E i).map (decodeEquation c)) D (wideOccurs J F cs f N)
    (inputDispatch J E D (wideStart J))
    (wideRules J D (wideInsideCheck J D baseEquiv (pointEquiv J e) F cs f N z P rep)
      (branches19Check (Lift19.read21 J F cs f N e z P rep (D := D))))
    (dispatchEqn J E D (wideStart J) c (wideOccurs J F cs f N)
      (fun y => wideStartSound J F cs f N c zero (inputChoice J E D y))) ?_ x u t ok m hm
  intro a v s ha k hk
  rcases Bool.or_eq_true_iff.mp ha with h | h
  · exact checkWithinSound (wideInsideCheck J D baseEquiv (pointEquiv J e) F cs f N z P rep)
      (wideLocal J F cs f N)
      (nativeRootOccurs (fun i => (E i).map (decodeEquation c)) D (wideOccurs J F cs f N))
      (fun _ _ => rfl) (wideInsideSafe J D baseEquiv (pointEquiv J e) F cs f N z P rep)
      a v s h k hk
  · exact branches19WideSafe (fun i => (E i).map (decodeEquation c)) D (wideOccurs J F cs f N)
      (Lift19.read21 J F cs f N e z P rep (D := D))
      (Lift19.read21_sound J F cs f N e z P rep (D := D)) a v s h k hk

#print axioms wideFourSound1021
end Q473Plus.Effect.FiniteProof
