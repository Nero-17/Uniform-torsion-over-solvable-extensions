import Q473Plus.Effect.SymbolicEmit
import Q473Plus.Effect.SyntaxEquality
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas NumberField
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L S J R : Type} [Field K] [Field L] [NumberField L] [Field S] [Algebra L S]
  [DecidableEq L] [DecidableEq S] [Encodable K] [Encodable L] [Fintype J] [Encodable J] [DecidableEq J]
  [CommRing R] [Algebra K R] [IsReduced R] [DecidableEq K]
  {a : Ranked K} {n m d p l q z : ℕ} (C : SeedAtlas a n)

set_option synthInstance.maxSize 3500 in
def syntaxEmit (A : J → Subalgebra L S) (H : Fin l → S × (∀ j, A j))
    (i : J) (x : Fin d → A i) (span : Algebra.adjoin L (Set.range x) = ⊤)
    (eqs : List (Formula L (Fin d))) (α : L) (field : Coeff) (hf : Represents field α)
    (u : Fin q → A i) (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (E : List (Formula K (Fin m))) (ok : HasPresentation E)
    (coeff : L → Formula K (Fin m)) (vars : Fin p → Formula K (Fin m))
    (edge : Fin C.m → Formula K (Fin m))
    (w : SectionWitness A l) (G : Fin d → Formula L (Fin p)) : RawRequest :=
  let ⟨_,b,c,s,W,_,V⟩ := w
  let N := absoluteCut (targetThreshold (b := b) (c := c) V M) (traceDiscriminant M)
  let packet := (contactPacket A H W α hf.2 b c i x span u).val
  let z := fun j => expandForm coeff vars (G j)
  let norm := syntaxLocal E ok
  let plan : AffinePlan K C.m := ⟨m,d,E,fun j => norm (edge j),norm (coeff α),
    norm (expandForm coeff z (localFormula x span (s.2 i)).val),fun j => norm (z j)⟩
  (Encodable.encode plan,field,equations α hf.2 eqs,packet,N)

set_option synthInstance.maxSize 3500 in
theorem syntaxEmit_eq (A : J → Subalgebra L S) (H : Fin l → S × (∀ j, A j))
    (i : J) (x : Fin d → A i) (span : Algebra.adjoin L (Set.range x) = ⊤)
    (eqs : List (Formula L (Fin d))) (α : L) (field : Coeff) (hf : Represents field α)
    (u : Fin q → A i) (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (r : Fin m → R)
    (E : List (Formula K (Fin m))) (rel : relations r E) (ok : HasPresentation E)
    (coeff : L → Formula K (Fin m)) (vars : Fin p → Formula K (Fin m))
    (edge : Fin C.m → Formula K (Fin m))
    : syntaxEmit C A H i x span eqs α field hf u M E ok coeff vars edge =
      symbolicEmit C A H i x span eqs α field hf u M r E rel coeff vars edge := by
  funext w G
  rcases w with ⟨e,b,c,s,W,inv,V⟩
  simp only [syntaxEmit,symbolicEmit,symbolicMapPlan,syntaxLocal_eq r E rel ok]
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
