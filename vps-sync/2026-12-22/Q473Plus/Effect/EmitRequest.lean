import Q473Plus.Effect.GateRequest
import Q473Plus.Effect.CompileMapPlan
import Q473Plus.Effect.CheckedPlan
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas NumberField
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L S J R : Type} [Field K] [Field L] [NumberField L] [Field S] [Algebra L S]
  [DecidableEq L] [DecidableEq S] [Encodable K] [Encodable L] [Fintype J] [Encodable J] [DecidableEq J]
  [CommRing R] [Algebra K R] [Algebra L R] [DecidableEq R]
  {a : Ranked K} {n m d p l q z : ℕ} (C : SeedAtlas a n)

set_option synthInstance.maxSize 3500 in
def emitRequest (A : J → Subalgebra L S) (H : Fin l → S × (∀ j, A j))
    (i : J) (x : Fin d → A i) (span : Algebra.adjoin L (Set.range x) = ⊤)
    (eqs : List (Formula L (Fin d))) (α : L) (field : Coeff) (hf : Represents field α)
    (u : Fin q → A i) (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (φ : C.R →ₐ[K] R) (r : Fin m → R) (full : Algebra.adjoin K (Set.range r) = ⊤)
    (E : List (Formula K (Fin m))) (y : Fin p → R)
    (w : SectionWitness A l) (G : Fin d → Formula L (Fin p)) : RawRequest :=
  let ⟨_,b,c,s,W,_,V⟩ := w
  let N := absoluteCut (targetThreshold (b := b) (c := c) V M) (traceDiscriminant M)
  let packet := (contactPacket A H W α hf.2 b c i x span u).val
  let plan := compileMapPlan C φ r full E α (s.2 i) x span y G
  (Encodable.encode plan,field,equations α hf.2 eqs,packet,N)
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
