import Q473Plus.Effect.EmptyReturn
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K R L : Type} [Field K] [CommRing R] [Algebra K R]
  [Field L] [Algebra K L] (π : X ⟶ Spec (CommRingCat.of K))
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]

theorem point_factor (hbase : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (y : Spec (CommRingCat.of L) ⟶ X)
    (hy : y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (h : y (IsLocalRing.closedPoint L) ∈ j ''ᵁ ⊤) :
    ∃ v : R →ₐ[K] L, chartPoint j v = y := by
  have hw : y (IsLocalRing.closedPoint L) ∈ patchOpen j 1 := by
    obtain ⟨z,_,e⟩ := h
    exact ⟨z,by simp;trivial,e⟩
  obtain ⟨v,hv,_⟩ := patch_factor π j hbase y hy _ hw
  exact ⟨v,hv⟩

theorem point_base (hbase : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (v : R →ₐ[K] L) :
    chartPoint j v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  rw [chartPoint,Category.assoc,hbase,← Spec.map_comp]
  congr 1
  ext a
  exact v.commutes a

theorem point_inside (v : R →ₐ[K] L) :
    (chartPoint j v) (IsLocalRing.closedPoint L) ∈ j ''ᵁ ⊤ :=
  ⟨_,trivial,rfl⟩

theorem point_domain (y : Spec (CommRingCat.of L) ⟶ X)
    (h : y (IsLocalRing.closedPoint L) ∈ j ''ᵁ ⊤) : ⊤ ≤ y ⁻¹ᵁ (j ''ᵁ ⊤) := by
  intro a _
  rw [Subsingleton.elim a (IsLocalRing.closedPoint L)]
  exact h

def pointTuple {n : ℕ} (x : Fin n → R) (y : Spec (CommRingCat.of L) ⟶ X)
    (h : y (IsLocalRing.closedPoint L) ∈ j ''ᵁ ⊤) :=
  List.ofFn fun i => scalarValue y (chartLift j (x i)) (point_domain j y h)

theorem point_tuple {n : ℕ} (x : Fin n → R) (v : R →ₐ[K] L) :
    pointTuple j x (chartPoint j v) (point_inside j v) = List.ofFn (fun i => v (x i)) := by
  unfold pointTuple
  congr 1
  funext i
  exact (affine_value j v (j.preimage_image_eq ⊤).ge _).trans
    (congrArg v (chartLift_value j (x i)))
end
end Q473Plus.Effect.Payload
