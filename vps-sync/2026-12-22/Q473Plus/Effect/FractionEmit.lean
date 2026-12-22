import Q473Plus.Effect.SyntaxEmit
import Q473Plus.Effect.ContactBind
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas NumberField
variable {K L S J : Type} [Field K] [Field L] [NumberField L] [Field S] [Algebra L S]
  [DecidableEq L] [DecidableEq S] [Encodable K] [Encodable L] [Fintype J] [Encodable J] [DecidableEq J]
  [DecidableEq K] {a : Ranked K} {n m d p l q z r e b c : ℕ}
  (C : SeedAtlas a n)
  (test : Formula L (Fin r) → Bool) (G : Fin d → FractionPair L r)
  (X : Fin l → FractionPair L r) (Y : J → FractionPair L r)
  (U : Fin q → FractionPair L r) (Z : FractionPair L r)

def fractionEmitHit (b c : ℕ) : Prop :=
  contactPacketHit test G X Y U b c ∧ ∃ p, localFormulaCheck test G Z p = true

variable (eqs : List (Formula L (Fin d))) (α : L) (field : Coeff) (hf : Represents field α)
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (E : List (Formula K (Fin m))) (ok : HasPresentation E)
    (coeff : L → Formula K (Fin m)) (vars : Fin p → Formula K (Fin m))
    (edge : Fin C.m → Formula K (Fin m))
    (V : Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → L)

set_option synthInstance.maxSize 3500
def fractionEmit (hit : fractionEmitHit test G X Y U Z b c)
    (mapCode : Fin d → Formula L (Fin p)) : RawRequest :=
  let N := absoluteCut (targetThreshold (b := b) (c := c) V M) (traceDiscriminant M)
  let packet := contactPacketCode test G X Y U α hf.2 b c hit.1
  let images := fun j => expandForm coeff vars (mapCode j)
  let norm := syntaxLocal E ok
  let plan : AffinePlan K C.m := ⟨m,d,E,fun j => norm (edge j),norm (coeff α),
    norm (expandForm coeff images (localFormulaCode test G Z hit.2)),fun j => norm (images j)⟩
  (Encodable.encode plan,field,equations α hf.2 eqs,packet,N)

set_option maxHeartbeats 1600000 in
theorem fractionEmit_eq (v : Fin r → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra L S) (H : Fin l → S × (∀ j, A j))
    (i : J) (x : Fin d → A i) (span : Algebra.adjoin L (Set.range x) = ⊤)
    (u : Fin q → A i) (s : S × (∀ j, A j)) (W : J → S × (∀ j, A j))
    (inv : ∀ j, A j)
    (hg : ∀ k, representsFraction v (G k) (x k : S))
    (hx : ∀ k, representsFraction v (X k) ((H k).2 i : S))
    (hy : ∀ k, representsFraction v (Y k) ((W k).2 i : S))
    (hu : ∀ k, representsFraction v (U k) (u k : S))
    (hs : representsFraction v Z (s.2 i : S)) :
    ∃ hit : fractionEmitHit test G X Y U Z b c,
      fractionEmit C test G X Y U Z eqs α field hf M E ok coeff vars edge (b:=b) (c:=c) V hit =
        syntaxEmit C A H i x span eqs α field hf u M E ok coeff vars edge ⟨e,b,c,s,W,inv,V⟩ := by
  obtain ⟨hc,pc⟩ := contactPacketCode_correct test G X Y U α hf.2 v hz A H W b c i x span hg hx hy u hu
  obtain ⟨hl,pl⟩ := localFormulaCode_correct test G Z v hz (A i) x span (s.2 i) hg hs
  refine ⟨⟨hc,hl⟩,?_⟩
  funext mapCode
  simp only [fractionEmit,syntaxEmit,pc,pl]
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
