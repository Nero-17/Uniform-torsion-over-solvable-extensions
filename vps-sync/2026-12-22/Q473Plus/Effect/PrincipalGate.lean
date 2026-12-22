import Q473Plus.Effect.DualPrincipal
import Q473Plus.Effect.PresentedGateRequest
import Q473Plus.Effect.SymbolicEmit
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

noncomputable def principalGate : ℕ → Option RawRequest :=
  let := awayRightAlgebra b
  let r := principalTuple b (tensorGenerators (K:=K) C.x y)
  let s := principalTuple b (fun j => C.x j ⊗ₜ[K] (1:L))
  let facts := dual_principal C.x y C.full hy C.E F C.rel hF P b hb
  let emit := symbolicEmit C A H i x span eqs α field hf u M r
    (refineEquations (tensorEquations C.E F) P) facts.2.1
    (fun l => (localFormula y hy l).val.relabel (rightSlot C.m))
    (fun j : Fin (C.m+1) => .var (leftSlot m j)) (fun j => .var (leftSlot m j.succ))
  presentedGateRequest A enumS enumA h t H solve eqs s
    (refineEquations (baseEquations L C.E) (tensorFormula y P)) facts.2.2.2.1 emit

theorem principalGate_eq [DecidableEq (Localization.Away b)] :
    letI := awayRightAlgebra b
    let r := principalTuple b (tensorGenerators (K:=K) C.x y)
    let s := principalTuple b (fun j => C.x j ⊗ₜ[K] (1:L))
    let facts := dual_principal C.x y C.full hy C.E F C.rel hF P b hb
    principalGate C A H i x span eqs α field hf u M enumS enumA h t solve y hy F hF P b hb =
      gateRequest A enumS enumA h t H solve eqs s
        (refineEquations (baseEquations L C.E) (tensorFormula y P))
        (emitRequest C A H i x span eqs α field hf u M (awayLeftMap b) r facts.1
          (refineEquations (tensorEquations C.E F) P) s) := by
  let := awayRightAlgebra b
  intro r s facts
  unfold principalGate
  dsimp only
  rw [presentedGateRequest_eq]
  congr 1
  exact symbolicEmit_eq C A H i x span eqs α field hf u M r _ facts.2.1 _ _ _
    (awayLeftMap b) facts.1 s facts.2.2.2.2.2.2
    (fun j => (facts.2.2.2.2.1 j).symm) facts.2.2.2.2.2.1
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
