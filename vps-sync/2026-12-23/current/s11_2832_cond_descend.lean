import s11_2832_geo_sections
import s11_2832_geo_image

namespace Q473.CE74.PowerDescent
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open Q473Plus.Effect.Payload Q473.CE74.GeoSections Q473.CE74.BCGlue
open Q473.S11BaseChange Q473.GeoImage2832
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- Select an index in the support of an actual geometric section. -/
theorem choose_coordinates {V W : Type} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module K W]
    (e : K ⊗[k] V ≃ₗ[K] W) (u : V → W)
    (hu : ∀ v, e ((1 : K) ⊗ₜ[k] v) = u v) (x : W) (hx : x ≠ 0) :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) k V) (B : Module.Basis (Fin d) K W)
      (j : Fin d), B.repr x j ≠ 0 ∧ b j ≠ 0 ∧ u (b j) ≠ 0 ∧
        ∀ i, B i = u (b i) := by
  classical
  let b := Module.finBasis k V
  let B := (b.baseChange K).map e
  have h : ∀ i, B i = u (b i) := by
    intro i
    change e ((b.baseChange K) i) = _
    rw [Module.Basis.baseChange_apply]
    exact hu _
  have hsupport : ∃ j, B.repr x j ≠ 0 := by
    by_contra! hz
    apply hx
    apply B.repr.injective
    rw [map_zero]
    exact Finsupp.ext hz
  obtain ⟨j,hj⟩ := hsupport
  refine ⟨_, b, B, j, hj, b.ne_zero j, ?_, h⟩
  rw [← h j]
  exact B.ne_zero j

variable {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of k))

/-- On the actual open U the map lies over k. Its pullback to Spec Γ(U)
is evaluation at the unique ratios of the restricted sections. -/
structure SystemMap (L : X.Modules) {d : ℕ} (s : Fin d → Γ(L,⊤)) (j : Fin d) where
  U : X.Opens
  nonempty : Nonempty U
  affine : IsAffineOpen U
  r : Fin d → Γ(X,U)
  one : r j = 1
  ratios : ∀ i, ∃! a : Γ(X,U),
    a • L.presheaf.map U.leTop.op (s j) = L.presheaf.map U.leTop.op (s i)
  values : ∀ i, r i • L.presheaf.map U.leTop.op (s j) = L.presheaf.map U.leTop.op (s i)
  f : (U : Scheme) ⟶ Spec (.of (MvPolynomial (Fin d) k))
  g : Spec (.of (MvPolynomial (Fin d) k)) ⟶ Spec (.of k)
  structureMap : g = Spec.map (CommRingCat.ofHom
    (MvPolynomial.C : k →+* MvPolynomial (Fin d) k))
  commutes : f ≫ g = U.ι ≫ π
  evaluation :
    letI : Algebra k Γ(X,U) := (scalars π U).toAlgebra
    affine.isoSpec.inv ≫ f = Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) r).toRingHom)
  qc : QuasiCompact f
  ft : LocallyOfFiniteType g

/-- Conditional on geometric fullness of this same complete system.
No assertion about bigness is made here. -/
theorem descend [NumberField k] [IsIntegral X] [Smooth π] [IsProper π]
    (D : X.Modules) (hD : fixedCanonical π D) (m n : ℕ) (hm : 0 < m)
    (K : Type) [Field K] [Algebra k K] :
    let p := Limits.pullback.fst π (Spec.map (incl k K))
    let q := Limits.pullback.snd π (Spec.map (incl k K))
    let L := linePower D m
    let T := (pullback p).obj L
    letI : Module k Γ(L,⊤) := actions π L ⊤
    letI : Module K Γ(T,⊤) := actions q T ⊤
    FiniteDimensional k Γ(L,⊤) →
    (∀ (d : ℕ) (b : Module.Basis (Fin d) k Γ(L,⊤)) (j : Fin d),
      ∃ A : SystemMap π L b j,
        topologicalKrullDim (closure (Set.range (Limits.pullback.snd A.f
          (Limits.pullback.snd (extMap k K) A.g)))) = n) →
    ∀ x : Γ(T,⊤), x ≠ 0 →
    ∃ (d : ℕ) (b : Module.Basis (Fin d) k Γ(L,⊤))
      (B : Module.Basis (Fin d) K Γ(T,⊤)) (j : Fin d) (A : SystemMap π L b j),
      0 < m ∧ B.repr x j ≠ 0 ∧ b j ≠ 0 ∧ topUnit p L (b j) ≠ 0 ∧
      (∀ i, B i = topUnit p L (b i)) ∧
      topologicalKrullDim (closure (Set.range A.f)) = n := by
  intro p q L T hfinite hgeo x hx
  letI : Module k Γ(L,⊤) := actions π L ⊤
  letI : Module K Γ(T,⊤) := actions q T ⊤
  letI : FiniteDimensional k Γ(L,⊤) := hfinite
  obtain ⟨e,he⟩ := linePowerComparison π p q
    (CategoryTheory.IsPullback.of_hasPullback π (Spec.map (incl k K))) D hD m
  obtain ⟨d,b,B,j,hxj,hj,hJ,hB⟩ :=
    choose_coordinates (k := k) (K := K) e (topUnit p L)
      (fun v => (he 1 v).trans (one_smul K _)) x hx
  obtain ⟨A,ha⟩ := hgeo d b j
  letI := A.qc
  letI := A.ft
  exact ⟨d,b,B,j,A,hm,hxj,hj,hJ,hB,(image_dim k K A.f A.g).symm.trans ha⟩

end
end Q473.CE74.PowerDescent
#print axioms Q473.CE74.PowerDescent.descend
