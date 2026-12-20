import Q473Plus.Effect.EmitRequest
import Q473Plus.Effect.SymbolicMapPlan
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas NumberField
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L S J R : Type} [Field K] [Field L] [NumberField L] [Field S] [Algebra L S]
  [DecidableEq L] [DecidableEq S] [Encodable K] [Encodable L] [Fintype J] [Encodable J] [DecidableEq J]
  [CommRing R] [Algebra K R] [Algebra L R] [IsReduced R] [DecidableEq K]
  {a : Ranked K} {n m d p l q z : ℕ} (C : SeedAtlas a n)

set_option synthInstance.maxSize 3500 in
def symbolicEmit (A : J → Subalgebra L S) (H : Fin l → S × (∀ j, A j))
    (i : J) (x : Fin d → A i) (span : Algebra.adjoin L (Set.range x) = ⊤)
    (eqs : List (Formula L (Fin d))) (α : L) (field : Coeff) (hf : Represents field α)
    (u : Fin q → A i) (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (r : Fin m → R)
    (E : List (Formula K (Fin m))) (rel : relations r E)
    (coeff : L → Formula K (Fin m)) (vars : Fin p → Formula K (Fin m))
    (edge : Fin C.m → Formula K (Fin m))
    (w : SectionWitness A l) (G : Fin d → Formula L (Fin p)) : RawRequest :=
  let ⟨_,b,c,s,W,_,V⟩ := w
  let N := absoluteCut (targetThreshold (b := b) (c := c) V M) (traceDiscriminant M)
  let packet := (contactPacket A H W α hf.2 b c i x span u).val
  let plan := symbolicMapPlan C r E coeff vars rel edge α (s.2 i) x span G
  (Encodable.encode plan,field,equations α hf.2 eqs,packet,N)
set_option synthInstance.maxSize 3500 in
theorem symbolicEmit_eq [DecidableEq R] (A : J → Subalgebra L S) (H : Fin l → S × (∀ j, A j))
    (i : J) (x : Fin d → A i) (span : Algebra.adjoin L (Set.range x) = ⊤)
    (eqs : List (Formula L (Fin d))) (α : L) (field : Coeff) (hf : Represents field α)
    (u : Fin q → A i) (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (r : Fin m → R)
    (E : List (Formula K (Fin m))) (rel : relations r E)
    (coeff : L → Formula K (Fin m)) (vars : Fin p → Formula K (Fin m))
    (edge : Fin C.m → Formula K (Fin m))
    (φ : C.R →ₐ[K] R) (full : Algebra.adjoin K (Set.range r) = ⊤) (y : Fin p → R)
    (hc : ∀ k, chartExpression r (coeff k) = algebraMap L R k)
    (hv : ∀ i, chartExpression r (vars i) = y i)
    (he : ∀ i, chartExpression r (edge i) = φ (C.x i)) :
    symbolicEmit C A H i x span eqs α field hf u M r E rel coeff vars edge =
      emitRequest C A H i x span eqs α field hf u M φ r full E y := by
  funext w G
  rcases w with ⟨e,b,c,s,W,inv,V⟩
  simp only [symbolicEmit,emitRequest,symbolicMapPlan_eq C r E coeff vars rel edge α
    (s.2 i) x span G φ full y hc hv he]
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
