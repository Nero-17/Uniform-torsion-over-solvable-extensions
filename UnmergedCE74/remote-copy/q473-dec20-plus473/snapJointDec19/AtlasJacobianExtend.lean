import AtlasJacobianParam
import AtlasParamPull

namespace Q473Plus.Effect.Atlas.Query
variable {K : Type} [Field K] [Algebra K ℂ] {b c d : ℕ}

set_option maxHeartbeats 3000000 in
theorem jacobianExtend (E : List (Formula K (Fin b ⊕ Fin c)))
    (G : Fin b → Formula K (Fin b ⊕ Fin c))
    (B : Fin E.length → Fin E.length → Fin E.length → Formula K (Fin b ⊕ Fin c))
    (C : Fin b → Fin E.length → Formula K (Fin b ⊕ Fin c))
    (z : Fin c → ℂ) (f : Fin c → Fin d) (v : Fin d → ℂ) (hv : v ∘ f = z)
    (ok : holds id (jacobianParam E G B C) z) :
    let E' := E.map (fun p => p.relabel (Sum.map id f))
    ∃ (B' : Fin E'.length → Fin E'.length → Fin E'.length → Formula K (Fin b ⊕ Fin d))
      (C' : Fin b → Fin E'.length → Formula K (Fin b ⊕ Fin d)),
      holds id (jacobianParam E' (fun i => (G i).relabel (Sum.map id f)) B' C') v := by
  let e := fun p : Formula K (Fin b ⊕ Fin c) => p.relabel (Sum.map id f)
  let r : Fin (E.map e).length ≃ Fin E.length := finCongr (List.length_map (f := e) (as := E))
  have hr (u : Fin (E.map e).length) :
      specializeGraphParameter v ((E.map e).get u) = specializeGraphParameter z (E.get (r u)) := by
    simp only [List.get_eq_getElem, List.getElem_map]
    exact (specializeGraphParameter_relabel f v (E.get (r u))).trans
      (congrArg (fun t => specializeGraphParameter t (E.get (r u))) hv)
  have ez : algebraMap ℂ ℂ ∘ z = z := by funext i; simp
  have ev : algebraMap ℂ ℂ ∘ v = v := by funext i; simp
  rw [← ez, jacobianParam_spec] at ok
  obtain ⟨hq, hx⟩ := ok
  refine ⟨fun i u w => (B (r i) (r u) (r w)).relabel (Sum.map id f),
    fun i u => (C i (r u)).relabel (Sum.map id f), ?_⟩
  rw [← ev, jacobianParam_spec]
  unfold e at hr
  simp only [hr, specializeGraphParameter_relabel, hv, hq, hx]
  constructor
  · intro j
    symm
    apply Fintype.sum_equiv r
    intro u
    apply Fintype.sum_equiv r
    intro w
    rfl
  · intro i
    symm
    apply Fintype.sum_equiv r
    intro u
    rfl

#print axioms jacobianExtend
end Q473Plus.Effect.Atlas.Query

