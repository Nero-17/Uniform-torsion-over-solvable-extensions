import AtlasCertifiedParam
import AtlasParamPull

namespace Q473Plus.Effect.Atlas.Query
variable {K L : Type} [Field K] [Field L] [Algebra K L] {b c d : ℕ}

theorem relabelCertified_spec (T : Fin b → List (Formula K (Fin b ⊕ Fin c)))
    (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin c))
    (B : ∀ j, Fin (T j).length → Fin (T j).length → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (D : ∀ j, Fin b → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (j : Fin b) (f : Fin c → Fin d) (y : Fin d → L) :
    holds id (rename f (.both (liveJacobianParam T G B D) (projectiveParam T j))) y ↔
      holds id (liveJacobianParam T G B D) (y ∘ f) ∧
      holds id (projectiveParam T j) (y ∘ f) := by
  rw [holds_rename, holds]

theorem relabelCertified_table (T : Fin b → List (Formula K (Fin b ⊕ Fin c)))
    (f : Fin c → Fin d) (y : Fin d → L) :
    (fun k => ((T k).map (fun p => p.relabel (Sum.map id f))).map
      (specializeGraphParameter y)) =
    fun k => (T k).map (specializeGraphParameter (y ∘ f)) := by
  funext k
  exact specializeGraphParameter_relabel_list f y (T k)

#print axioms relabelCertified_spec
#print axioms relabelCertified_table
end Q473Plus.Effect.Atlas.Query
