import Q473StrataSameL

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem twoOpenRebaseIso {k : Type} [Field k] (A : GeometricFamily k)
    (U : A.B.Opens) (B : GeometricFamily k) (e : B = A.rebase U.ι)
    (V : B.B.Opens) :
    let f := V.ι ≫ eqToHom (congrArg GeometricFamily.B e) ≫ U.ι
    ∃ i : (B.rebase V.ι).X ≅ (A.rebase f).X,
      i.hom ≫ (A.rebase f).π = (B.rebase V.ι).π ∧
      i.hom ≫ pullback.snd f A.π =
        pullback.snd V.ι B.π ≫ eqToHom (congrArg GeometricFamily.X e) ≫
          pullback.snd U.ι A.π := by
  subst B
  simp only [eqToHom_refl, Category.id_comp]
  let g := pullback.fst U.ι A.π
  let p := pullback.fst V.ι g
  let q := pullback.snd V.ι g
  let u := V.ι ≫ U.ι
  let h : pullback V.ι g ⟶ pullback u A.π :=
    pullback.lift p (q ≫ pullback.snd U.ι A.π) (by
      dsimp [p,q,g,u]
      rw [← Category.assoc, pullback.condition (f := V.ι) (g := pullback.fst U.ι A.π), Category.assoc, Category.assoc, pullback.condition (f := U.ι) (g := A.π)])
  let j : pullback u A.π ⟶ pullback U.ι A.π :=
    pullback.lift (pullback.fst u A.π ≫ V.ι) (pullback.snd u A.π) (by
      rw [Category.assoc]
      exact pullback.condition)
  let r : pullback u A.π ⟶ pullback V.ι g :=
    pullback.lift (pullback.fst u A.π) j (by simp [j,g])
  have hr : h ≫ r = 𝟙 _ := by
    apply pullback.hom_ext
    · simp [h,r,p]
    · apply pullback.hom_ext
      · simp [h,r,j,p,q,g,pullback.condition]
      · simp [h,r,j,q,g]
  have rh : r ≫ h = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [h,r,j,p,q,g]
  refine ⟨⟨h,r,hr,rh⟩,?_,?_⟩
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

#print axioms twoOpenRebaseIso
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

