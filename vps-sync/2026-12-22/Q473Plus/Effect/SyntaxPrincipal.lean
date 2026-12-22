import Q473Plus.Effect.PrincipalGate
import Q473Plus.Effect.SyntaxEmit
import Q473Plus.Effect.SyntaxGateRequest
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas NumberField TensorProduct
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L S J : Type} [Field K] [Field L] [NumberField L] [Field S] [Algebra L S]
  [Algebra K L] [DecidableEq L] [DecidableEq S] [Encodable K] [Encodable L]
  [Fintype J] [Encodable J] [DecidableEq J] [DecidableEq K]
  {a : Ranked K} {n m d l q z : ℕ} (C : SeedAtlas a n)
  (A : J → Subalgebra L S) (H : Fin l → S × (∀ j, A j))
  (i : J) (x : Fin d → A i) (span : Algebra.adjoin L (Set.range x) = ⊤)
  (eqs : List (Formula L (Fin d))) (α : L) (field : Coeff) (hf : Represents field α)
  (u : Fin q → A i) (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
  (enumS : ℕ → S) (enumA : ∀ j, ℕ → A j) (h t : J → Sˣ)
  (solve : Query L Empty → Bool)
  (y : Fin m → L) (hy : Algebra.adjoin K (Set.range y) = ⊤)
  (F : List (Formula K (Fin m))) (hF : relations y F)
  (P : Formula K (Fin (C.m+m)))
  (b : C.R ⊗[K] L) (hb : chartExpression (tensorGenerators (K:=K) C.x y) P = b)
  [IsReduced (Localization.Away b)]

set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1600000

include hy hF hb in
theorem principalPresentations :
    HasPresentation (refineEquations (tensorEquations C.E F) P) ∧
      HasPresentation (refineEquations (baseEquations L C.E) (tensorFormula y P)) := by
  let := awayRightAlgebra b
  have facts := dual_principal C.x y C.full hy C.E F C.rel hF P b hb
  exact ⟨⟨Localization.Away b,inferInstance,inferInstance,inferInstance,principalTuple b (tensorGenerators (K:=K) C.x y),facts.2.1⟩,⟨Localization.Away b,inferInstance,inferInstance,awayRightAlgebra b,principalTuple b (fun j => C.x j ⊗ₜ[K] (1:L)),facts.2.2.2.1⟩⟩

def syntaxPrincipal : ℕ → Option RawRequest :=
  let ok := principalPresentations C y hy F hF P b hb
  let emit := syntaxEmit C A H i x span eqs α field hf u M
    (refineEquations (tensorEquations C.E F) P) ok.1
    (fun l => (localFormula y hy l).val.relabel (rightSlot C.m))
    (fun j : Fin (C.m+1) => .var (leftSlot m j)) (fun j => .var (leftSlot m j.succ))
  syntaxGateRequest A enumS enumA h t H solve eqs
    (refineEquations (baseEquations L C.E) (tensorFormula y P)) ok.2 emit

theorem syntaxPrincipal_eq :
    syntaxPrincipal C A H i x span eqs α field hf u M enumS enumA h t solve y hy F hF P b hb =
      principalGate C A H i x span eqs α field hf u M enumS enumA h t solve y hy F hF P b hb := by
  let := awayRightAlgebra b
  have facts := dual_principal C.x y C.full hy C.E F C.rel hF P b hb
  unfold syntaxPrincipal principalGate
  dsimp only
  rw [syntaxGateRequest_eq A enumS enumA h t H solve eqs _ _ facts.2.2.2.1]
  congr 1
  exact syntaxEmit_eq C A H i x span eqs α field hf u M _ _ facts.2.1 _ _ _ _
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
