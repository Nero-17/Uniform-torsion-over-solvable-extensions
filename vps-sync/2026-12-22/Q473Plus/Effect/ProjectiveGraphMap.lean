import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Plus.Effect.Atlas
variable {K : Type} [Field K] [IsAlgClosed K] {X Y P : Scheme.{0}}

theorem projective_range_le (π : P ⟶ Spec (.of K)) (a : X ⟶ P) (b : Y ⟶ P)
    [LocallyOfFiniteType (a ≫ π)] [IsClosedImmersion b]
    (h : ∀ x : Spec (.of K) ⟶ X, x ≫ a ≫ π = 𝟙 _ → ∃ y : Spec (.of K) ⟶ Y, y ≫ b = x ≫ a) :
    Set.range a ⊆ Set.range b := by
  let : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace (a ≫ π)
  have hcl : closure (Set.univ ∩ closedPoints X) = Set.univ := by
    rw [JacobsonSpace.closure_inter_closedPoints_eq_closure isClosed_univ.isLocallyClosed, closure_univ]
  have all : Set.univ ⊆ a ⁻¹' Set.range b := by
    rw [← hcl]
    apply closure_minimal _ (b.isClosedEmbedding.isClosed_range.preimage a.continuous)
    rintro x ⟨_,hx⟩
    obtain ⟨y,hy⟩ := h (pointOfClosedPoint (a ≫ π) x hx) (pointOfClosedPoint_comp (a ≫ π) x hx)
    refine ⟨y (IsLocalRing.closedPoint K),?_⟩
    have w := congrArg (fun f : Spec (.of K) ⟶ P => f (IsLocalRing.closedPoint K)) hy
    exact w.trans (congrArg a (pointOfClosedPoint_apply (a ≫ π) x hx (IsLocalRing.closedPoint K)))
  rintro _ ⟨x,rfl⟩
  exact all (Set.mem_univ x)

theorem projective_graph_map (π : P ⟶ Spec (.of K)) (a : X ⟶ P) (b : Y ⟶ P)
    [IsReduced X] [IsReduced Y] [IsClosedImmersion a] [IsClosedImmersion b]
    [LocallyOfFiniteType (a ≫ π)] [LocallyOfFiniteType (b ≫ π)]
    (h : ∀ z : Spec (.of K) ⟶ P, z ≫ π = 𝟙 _ →
      ((∃ x, x ≫ a = z) ↔ (∃ y, y ≫ b = z))) :
    ∃ e : X ≅ Y, e.hom ≫ b = a ∧ e.inv ≫ a = b := by
  have le := projective_range_le π a b (fun x hx => (h (x ≫ a) (by rw [Category.assoc]; exact hx)).mp ⟨x,rfl⟩)
  have ge := projective_range_le π b a (fun y hy => (h (y ≫ b) (by rw [Category.assoc]; exact hy)).mpr ⟨y,rfl⟩)
  let : Surjective (pullback.fst a b) := by
    constructor
    rw [← Set.range_eq_univ, Scheme.Pullback.range_fst]
    exact Set.eq_univ_of_forall fun x => le ⟨x,rfl⟩
  let : Surjective (pullback.snd a b) := by
    constructor
    rw [← Set.range_eq_univ, Scheme.Pullback.range_snd]
    exact Set.eq_univ_of_forall fun y => ge ⟨y,rfl⟩
  let := isIso_of_isClosedImmersion_of_surjective (pullback.fst a b)
  let := isIso_of_isClosedImmersion_of_surjective (pullback.snd a b)
  refine ⟨(asIso (pullback.fst a b)).symm ≪≫ asIso (pullback.snd a b),?_,?_⟩
  · change (inv (pullback.fst a b) ≫ pullback.snd a b) ≫ b = a
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  · change (inv (pullback.snd a b) ≫ pullback.fst a b) ≫ a = b
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
end Q473Plus.Effect.Atlas
