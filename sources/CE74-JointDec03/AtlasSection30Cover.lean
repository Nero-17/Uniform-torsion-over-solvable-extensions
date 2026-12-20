import AtlasSection26Cover
import AtlasSection29Index
import AtlasSectionGateEnd19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Atlas Atlas.Query
set_option maxHeartbeats 7200000
set_option synthInstance.maxSize 4200
theorem equationFixedCover30 {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    {b c r s : ℕ} (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]
    (J : Fin s ↪ Fin b) (n : Fin s → ℕ) (e : Fin r ≃ Σ k, Fin (n k))
    (check : ∀ i, Nonempty ((equationCoordinates H) ⁻¹ᵁ coordOpen i) ↔ i ∈ Set.range J)
    (aff : ∀ k, IsAffineOpen (projectiveOpen (equationCoordinates H) k))
    (z : Fin c → L)
    (E : Fin b → List (Formula K (Fin b ⊕ Fin c)))
    (patch : allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _)
      (fun j => (E j).map (specializeGraphParameter z)))
    (u v : ∀ k, Fin (n k) → Formula K (Fin b ⊕ Fin c))
    (pass : ∀ k, Query.holds id (sectionCoverQuery19 (E (J k)) (u k) (v k)) (algebraMap L Ω ∘ z)) :
    let g := equationCoordinates H
    letI : ∀ k : live g, Algebra L Γ(equationTarget H, projectiveOpen g k) :=
      fun k => (baseRing (equationBase H) (projectiveOpen g k)).toAlgebra
    ∃ idx : Fin r → live g, (∀ j, (idx j).val = J (e j).1) ∧
      let U := fun j => (equationTarget H).basicOpen (chartExpression (fun l => allRatio g l (idx j))
        (specializeGraphParameter z (u (e j).1 (e j).2)))
      (∀ j, Nonempty (U j)) ∧
      (∀ j, U j ≤ projectiveOpen g (idx j)) ∧
      iSup U = ⊤ ∧ ∀ j, genericPoint (equationTarget H) ∈ U j := by
  intro g
  letI : ∀ k : live g, Algebra L Γ(equationTarget H, projectiveOpen g k) :=
    fun k => (baseRing (equationBase H) (projectiveOpen g k)).toAlgebra
  obtain ⟨d,_,hd,_,_⟩ := equationPrincipalIndex29 H J n e check
  let w : ∀ k, Fin (n k) ≃ Fin (n (d.symm (d k))) :=
    fun k => finCongr (congrArg n (d.symm_apply_apply k).symm)
  let f : Fin r ≃ Σ k : live g, Fin (n (d.symm k)) := e.trans (Equiv.sigmaCongr d w)
  let idx := fun j => (f j).1
  let x := fun k : live g => fun l => allRatio g l k
  have full (k : live g) : Algebra.adjoin L (Set.range (x k)) = ⊤ :=
    all_chart_generates (equationBase H) g (Equiv.refl _) k.val
  letI : ∀ k : live g, Nonempty (projectiveOpen g k) := fun k => k.property
  letI : ∀ k : live g, Algebra.FiniteType L Γ(equationTarget H, projectiveOpen g k) :=
    fun k => sectionFinite19 (x k) (full k)
  have hits (k : live g) : Query.holds id
      (sectionCoverQuery19 (E k.val) (u (d.symm k)) (v (d.symm k))) (algebraMap L Ω ∘ z) := by
    have h := pass (d.symm k)
    rw [← hd, d.apply_symm_apply] at h
    exact h
  have out := equationQueryCover26 H (fun k => n (d.symm k)) f aff z
    (fun k => E k.val) (fun k => u (d.symm k)) (fun k => v (d.symm k))
    x full (fun k => patch k.val) hits
  refine ⟨idx,fun j => hd (e j).1,?_⟩
  let P := fun j => u (d.symm (f j).1) (f j).2
  have eq : P = fun j => u (e j).1 (e j).2 := by
    funext j
    have tr (a b : Fin s) (h : b = a) (i : Fin (n a)) :
        u b (finCongr (congrArg n h.symm) i) = u a i := by
      subst b
      rfl
    exact tr (e j).1 _ (d.symm_apply_apply (e j).1) (e j).2
  let good := fun P : Fin r → Formula K (Fin b ⊕ Fin c) =>
    let U := fun j => (equationTarget H).basicOpen (chartExpression (x (idx j))
      (specializeGraphParameter z (P j)))
    (∀ j, Nonempty (U j)) ∧ (∀ j, U j ≤ projectiveOpen g (idx j)) ∧
      iSup U = ⊤ ∧ ∀ j, genericPoint (equationTarget H) ∈ U j
  exact (congrArg good eq).mp out
#print axioms equationFixedCover30
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
