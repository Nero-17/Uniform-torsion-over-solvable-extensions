import Q473Plus.Effect.SectionRefinement
import Q473Plus.Effect.ProjectorTransition
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry

theorem projector_cover {X : Scheme.{0}} [IsIntegral X] {k : ℕ} {V : X.Opens}
    (av : IsAffineOpen V) [DecidableEq Γ(X,V)]
    (P : Matrix (Fin k) (Fin k) Γ(X,V)) (h : LineProjector P) :
    (⨆ i : LineProjector.surviving P, X.basicOpen (P i i)) = V ∧
      ∀ i : LineProjector.surviving P,
        Nonempty (X.basicOpen (P i i)) ∧ IsAffineOpen (X.basicOpen (P i i)) := by
  refine ⟨?_, fun i => ⟨?_, av.basicOpen (P i i)⟩⟩
  · have hc := av.iSup_basicOpen_eq_self_iff.mpr h.surviving_cover
    refine Eq.trans ?_ hc
    apply le_antisymm
    · exact iSup_le fun i => le_iSup (fun f : Set.range (fun i : LineProjector.surviving P =>
        P i i) => X.basicOpen f.val) ⟨P i i, i, rfl⟩
    · apply iSup_le
      rintro ⟨_, i, rfl⟩
      exact le_iSup (fun i : LineProjector.surviving P => X.basicOpen (P i i)) i
  · by_contra he
    apply (Finset.mem_filter.mp i.property).2
    apply eq_zero_of_basicOpen_eq_bot
    exact bot_unique (fun p hp => (he ⟨⟨p,hp⟩⟩).elim)

end Q473Plus.Effect.Payload
