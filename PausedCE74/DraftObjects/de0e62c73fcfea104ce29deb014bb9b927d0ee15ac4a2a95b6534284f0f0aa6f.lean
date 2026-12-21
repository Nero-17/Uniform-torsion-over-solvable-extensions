import ActiveWide68
namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (w : WidthKey I D) (a : wideTables J w)
    (b q : EquationCode (baseIndex w ⊕ pointIndex J w))
    (y : baseIndex w → AlgebraicClosure (F a.1))

theorem innerCoords90 (x : pointIndex J w → AlgebraicClosure (F a.1)) :
    activeWide68 J F cs f N w (a.1,b :: a.2.1,q :: a.2.2) y x ↔
      activeWide68 J F cs f N w a y x ∧
      MvPolynomial.aeval (Sum.elim y x) (decodeEquation (layerCoeff F cs f N a.1) b) = 0 ∧
      MvPolynomial.aeval (Sum.elim y x) (decodeEquation (layerCoeff F cs f N a.1) q) ≠ 0 := by
  simp only [activeWide68, onTable68, List.map_cons, List.forall_mem_cons,
    List.prod_cons, map_mul, mul_ne_zero_iff]
  tauto

def innerEmbedding90 :
    {x // activeWide68 J F cs f N w (a.1,b :: a.2.1,q :: a.2.2) y x} ↪
    {x // activeWide68 J F cs f N w a y x} where
  toFun u := ⟨u.val, ((innerCoords90 J F cs f N w a b q y u.val).mp u.property).1⟩
  inj' := by
    intro u v h
    apply Subtype.ext
    exact congrArg (fun z : {x // activeWide68 J F cs f N w a y x} => z.val) h

theorem innerImage90 (v : {x // activeWide68 J F cs f N w a y x}) :
    v ∈ Set.range (innerEmbedding90 J F cs f N w a b q y) ↔
      MvPolynomial.aeval (Sum.elim y v.val) (decodeEquation (layerCoeff F cs f N a.1) b) = 0 ∧
      MvPolynomial.aeval (Sum.elim y v.val) (decodeEquation (layerCoeff F cs f N a.1) q) ≠ 0 := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ((innerCoords90 J F cs f N w a b q y u.val).mp u.property).2
  · intro h
    exact ⟨⟨v.val,(innerCoords90 J F cs f N w a b q y v.val).mpr ⟨v.property,h⟩⟩,Subtype.ext rfl⟩

#print axioms innerCoords90
#print axioms innerImage90
end Q473Plus.Effect.FiniteProof.Leaf19
