import Q473Plus.Effect.GateRange
import Q473Plus.Effect.ScaleWitness
import Q473Plus.Effect.ScanPrincipal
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
  [∀ b : C.R ⊗[K] L, IsReduced (Localization.Away b)]
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 2000000

theorem scaleScanPrincipal (v : Sˣ)
    (hs : Function.Surjective enumS) (ha : ∀ j, Function.Surjective (enumA j))
    (req : RawRequest) :
    (∃ k, scanPrincipal C A (fun j => ((H j).1 * (v:S),(H j).2)) i x span eqs α field hf u M
      enumS enumA (fun j => h j / v) t solve y hy F hF k = some req) ↔
    ∃ k, scanPrincipal C A H i x span eqs α field hf u M enumS enumA h t solve y hy F hF k =
      some req := by
  classical
  rw [scanPrincipal_iff,scanPrincipal_iff]
  apply exists_congr
  intro P
  let b := chartExpression (tensorGenerators (K:=K) C.x y) P
  let := awayRightAlgebra b
  let : DecidableEq (Localization.Away b) := Classical.decEq _
  have facts := dual_principal C.x y C.full hy C.E F C.rel hF P b rfl
  let R := principalTuple b (tensorGenerators (K:=K) C.x y)
  let V := principalTuple b (fun j => C.x j ⊗ₜ[K] (1:L))
  let D := refineEquations (baseEquations L C.E) (tensorFormula y P)
  let emit := fun H' : Fin l → S × (∀ j, A j) =>
    emitRequest C A H' i x span eqs α field hf u M (awayLeftMap b) R facts.1
      (refineEquations (tensorEquations C.E F) P) V
  let H' := fun j => ((H j).1 * (v:S),(H j).2)
  have out : ∀ w, emit H' (scaleWitness A v w) = emit H w := by
    rintro ⟨e,b,c,s,W,inv,U⟩
    rfl
  simp only [principalGate_eq]
  exact gate_range_transfer A enumS enumA h t H solve eqs V D (emit H) hs ha
    (fun j => h j / v) H' (emit H') (scaleWitness A v) (scaleWitness_surjective A v)
    (scaleWitness_gate A v h t H) out req
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
