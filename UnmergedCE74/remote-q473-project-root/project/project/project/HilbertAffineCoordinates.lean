import HilbertGluedIso

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry MvPolynomial

variable {K A L : Type} [Field K] [CommRing A] [Algebra K A] [Field L] [Algebra K L]
    {X : Scheme.{0}}

theorem hilbert_affine_coordinates (p : X ⟶ Spec (.of K))
    (j : X ⟶ Spec (.of A)) [Mono j]
    (base : j ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) = p)
    {n : ℕ} (x : Fin n → A) (full : Algebra.adjoin K (Set.range x) = ⊤) :
    ∃ E : markedPoints p L ↪ (Fin n → L),
      (∀ y i, E y i = (Spec.preimage (y.val ≫ j)).hom (x i)) ∧
      ∀ y, ∀ f ∈ RingHom.ker (aeval (R := K) x), aeval (E y) f = 0 := by
  have compat (y : markedPoints p L) :
      CommRingCat.ofHom (algebraMap K A) ≫ Spec.preimage (y.val ≫ j) =
        CommRingCat.ofHom (algebraMap K L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Category.assoc, base, y.property]
  let v : markedPoints p L → A →ₐ[K] L := fun y =>
    ⟨(Spec.preimage (y.val ≫ j)).hom, fun k =>
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (compat y)) k⟩
  have fac (y : markedPoints p L) :
      Spec.map (CommRingCat.ofHom (v y).toRingHom) = y.val ≫ j := by
    change Spec.map (Spec.preimage (y.val ≫ j)) = _
    rw [Spec.map_preimage]
  let E := fun y : markedPoints p L => fun i => v y (x i)
  have ev (y : markedPoints p L) :
      aeval (R := K) (E y) = (v y).comp (aeval x) := by ext; simp [E]
  have inj : Function.Injective E := by
    intro y z he
    have eq : (v y).comp (aeval x) = (v z).comp (aeval x) := by
      rw [← ev, ← ev, he]
    have h : v y = v z := by
      apply AlgHom.ext
      intro r
      rw [Algebra.adjoin_range_eq_range_aeval] at full
      have hr : r ∈ (aeval (R := K) x).range := by rw [full]; trivial
      obtain ⟨f,rfl⟩ := hr
      exact DFunLike.congr_fun eq f
    apply Subtype.ext
    apply (cancel_mono j).mp
    rw [← fac y, ← fac z, h]
  refine ⟨⟨E,inj⟩,fun _ _ => rfl,?_⟩
  intro y f hf
  change aeval (R := K) (E y) f = 0
  rw [ev, AlgHom.comp_apply, show aeval (R := K) x f = 0 from hf, map_zero]

end Q473Plus.Effect.Payload
