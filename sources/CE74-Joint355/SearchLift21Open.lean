import SearchLift21Raw
import SearchExtend19Surj
namespace Q473Plus.Effect.FiniteProof.Lift19
open Extend19 MvPolynomial
variable {T V K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem open21 (i : T ≃ V) (c : ℕ → K) (E H : List (EquationCode T))
    (b : EquationCode T) (v : V → Ω) :
    Raw21 (E.map (decodeEquation c)) ((b::H).map (decodeEquation c)) (v ∘ i) ↔
      Raw21 (E.map (decodeEquation c)) (H.map (decodeEquation c)) (v ∘ i) ∧
      MvPolynomial.aeval v (MvPolynomial.rename i (decodeEquation c b)) ≠ 0 := by
  have he : (aeval v).comp (rename i : MvPolynomial T K →ₐ[K] _) = aeval (v ∘ i) := by
    ext t
    simp
  have hb : aeval v (rename i (decodeEquation c b)) = aeval (v ∘ i) (decodeEquation c b) :=
    DFunLike.congr_fun he _
  rw [hb]
  simp [Raw21, and_assoc, and_comm, and_left_comm]

theorem encodeOpen21 (i : T ≃ V) (c : ℕ → K) (hc : Function.Surjective c)
    (B : MvPolynomial V K) :
    ∃ b : EquationCode T, MvPolynomial.rename i (decodeEquation c b) = B := by
  obtain ⟨b, hb⟩ := encodeEquation c hc (rename i.symm B)
  refine ⟨b, ?_⟩
  rw [hb]
  have he : (rename i).comp (rename i.symm : MvPolynomial V K →ₐ[K] _) =
      AlgHom.id K (MvPolynomial V K) := by
    ext t
    simp
  exact DFunLike.congr_fun he B

#print axioms open21
#print axioms encodeOpen21
end Q473Plus.Effect.FiniteProof.Lift19
