import SearchLift19Specialize
import CommonWide
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Extend19
variable {I : Type} (J : I → Type) {D : ℕ} (F : ℕ → Type)
    [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    (cs : ∀ t, ℕ → F t) (f : ∀ t, F t →+* F (t+1)) (N : ℕ → ℕ)

theorem wideRows (x y : WidthKey I D) (t : ℕ)
    [DecidableEq (baseIndex x)] [DecidableEq (baseIndex y)]
    [DecidableEq (pointIndex J x)] [DecidableEq (pointIndex J y)]
    [Encodable (pointIndex J x → F t)]
    (p q : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (p' q' : List (EquationCode (baseIndex y ⊕ pointIndex J y)))
    {n r s : ℕ} (e : ℕ ≃ (Fin n → F t)) (d : ℕ)
    (base : baseIndex y ≃ baseIndex x ⊕ Fin n) (point : pointIndex J y ≃ pointIndex J x)
    (i : baseIndex x ⊕ pointIndex J x ≃ Fin r) (j : Fin s ≃ baseIndex x)
    (lp lq : List (EquationCode (Fin n ⊕ Fin s)))
    (gp gq : List (EquationCode (Fin n ⊕ Fin r)))
    (ok : ∀ k ∈ liftTests d (rowsAt (layerCoeff F cs f N t) p q i)
      (rowsAt (layerCoeff F cs f N t) lp lq id) (fun a => i (.inl (j a)))
      (rowsAt (layerCoeff F cs f N t) gp gq id)
      (rowsAt (layerCoeff F cs f N t) p' q' (targetIndex i base point)),
      holds id k (Empty.elim : Empty → AlgebraicClosure (F t))) :
    Branches19Tables (wideOccurs J F cs f N) ⟨x,t,p,q⟩ d ⟨y,t,p',q'⟩ := by
  refine realizeRows e (wideOccurs J F cs f N) ⟨x,t,p,q⟩ ⟨y,t,p',q'⟩ d
    (layerCoeff F cs f N t) (layerCoeff F cs f N t) p q p' q' rfl rfl
    (fun u a => chartRows (layerCoeff F cs f N t) gp gq (Sum.elim u a ∘ i.symm))
    base point i j (rowsAt (layerCoeff F cs f N t) lp lq id)
    (rowsAt (layerCoeff F cs f N t) gp gq id) ?_ ok
  intro u a z
  exact rows_graph (layerCoeff F cs f N t) gp gq (Sum.elim u a ∘ i.symm) z

#print axioms wideRows
end Q473Plus.Effect.FiniteProof.Lift19
