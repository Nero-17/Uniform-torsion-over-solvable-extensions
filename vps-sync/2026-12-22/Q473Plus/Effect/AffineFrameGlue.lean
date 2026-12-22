import Q473Plus.Effect.DualFrame
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Module
variable {X : Scheme.{0}} (M : X.Modules) {n : ℕ} (V : X.Opens) (s : Fin n → Γ(M,V))
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def restrictedFrame (W : X.Opens) (h : W ≤ V) (i : Fin n) := M.presheaf.map (homOfLE h).op (s i)

theorem restrict_frame_sum {U W : X.Opens} (h : U ≤ V) (g : W ≤ U) (a : Fin n → Γ(X,U)) :
    M.presheaf.map (homOfLE g).op (∑ i, a i • restrictedFrame M V s U h i) =
      ∑ i, X.presheaf.map (homOfLE g).op (a i) • restrictedFrame M V s W (g.trans h) i := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  refine ((underlyingModule M).map_smul (homOfLE g).op (a i) (restrictedFrame M V s U h i)).trans ?_
  unfold restrictedFrame
  change X.presheaf.map (homOfLE g).op (a i) • M.presheaf.map (homOfLE g).op (M.presheaf.map (homOfLE h).op (s i)) = _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

theorem frame_restriction_unique {U W : X.Opens} (h : U ≤ V) (g : W ≤ U)
    (b : Basis (Fin n) Γ(X,W) Γ(M,W)) (hb : ∀ i, b i = restrictedFrame M V s W (g.trans h) i)
    (a : Fin n → Γ(X,U)) (t : Γ(M,U)) (ha : ∑ i, a i • restrictedFrame M V s U h i = t) (k : Fin n) :
    X.presheaf.map (homOfLE g).op (a k) = b.repr (M.presheaf.map (homOfLE g).op t) k := by
  rw [← ha,restrict_frame_sum]
  simp only [← hb]
  simp [map_sum, map_smul, Basis.repr_self, Finsupp.single_apply]

theorem affine_frame_glue [X.IsSeparated]
    (basis : ∀ (U : X.Opens) (h : U ≤ V), IsAffineOpen U →
      ∃ b : Basis (Fin n) Γ(X,U) Γ(M,U), ∀ i, b i = restrictedFrame M V s U h i)
    (W : X.Opens) (g : W ≤ V) :
    ∃ b : Basis (Fin n) Γ(X,W) Γ(M,W), ∀ i, b i = restrictedFrame M V s W g i := by
  choose U aff mem sub using fun p : W => exists_isAffineOpen_mem_and_subset p.property
  have l (p : W) : U p ≤ W := sub p
  choose b hb using fun p : W => basis (U p) ((l p).trans g) (aff p)
  have cov : W ≤ iSup U := fun p hp => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨p,hp⟩,mem _⟩
  have li : LinearIndependent Γ(X,W) (restrictedFrame M V s W g) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha k
    apply X.sheaf.eq_of_locally_eq' U W (fun p => homOfLE (l p)) cov
    intro p
    erw [frame_restriction_unique M V s g (l p) (b p) (hb p) a 0 ha k]
    simp
  have span : ⊤ ≤ Submodule.span Γ(X,W) (Set.range (restrictedFrame M V s W g)) := by
    intro t _
    let a (p : W) (k : Fin n) := (b p).repr (M.presheaf.map (homOfLE (l p)).op t) k
    have rep (p : W) : ∑ k, a p k • restrictedFrame M V s (U p) ((l p).trans g) k =
        M.presheaf.map (homOfLE (l p)).op t := by
      simp only [← hb p]
      exact (b p).sum_repr _
    have compat (k : Fin n) : TopCat.Presheaf.IsCompatible X.presheaf U (fun p => a p k) := by
      intro p q
      obtain ⟨c,hc⟩ := basis (U p ⊓ U q) (inf_le_left.trans ((l p).trans g)) ((aff p).inf (aff q))
      erw [frame_restriction_unique M V s _ inf_le_left c hc (a p) _ (rep p) k,
          frame_restriction_unique M V s _ inf_le_right c hc (a q) _ (rep q) k]
      rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← ConcreteCategory.comp_apply,← Functor.map_comp]
      rfl
    choose z hz using fun k => (X.sheaf.existsUnique_gluing' U W (fun p => homOfLE (l p)) cov
      (fun p => a p k) (compat k)).exists
    have repr : ∑ k, (show Γ(X,W) from z k) • restrictedFrame M V s W g k = t := by
      apply TopCat.Sheaf.eq_of_locally_eq' ⟨_,M.isSheaf⟩ U W (fun p => homOfLE (l p)) cov
      intro p
      erw [restrict_frame_sum]
      have res (k : Fin n) : X.presheaf.map (homOfLE (l p)).op (show Γ(X,W) from z k) = a p k := hz k p
      simp only [res]
      exact rep p
    rw [← repr]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  exact ⟨Basis.mk li span,fun i => Basis.mk_apply _ _ _⟩
end
end Q473Plus.Effect.Payload
