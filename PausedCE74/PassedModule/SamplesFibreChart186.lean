import SamplesClassify185

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

theorem fibreChartSection186 {K : Type} [Field K] (F : GeometricFamily K)
    (U : F.X.OpenCover.{0}) {b : Spec (.of K) ⟶ F.B} (hb : F.valid b) :
    ∃ lift : F.points b ↪ hilbertChartPoints U (F.π ≫ F.t) K,
      (∀ x, (chartImage U (F.π ≫ F.t) (lift x)).val = x.val) ∧
      ∃ back : Set.range lift → F.points b,
        (∀ x, back ⟨lift x, x, rfl⟩ = x) ∧
        (∀ y, lift (back y) = y.val) ∧
        ∀ y, (back y).val = (chartImage U (F.π ≫ F.t) y.val).val := by
  classical
  have self : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
    have eq : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := by
      ext x
      rfl
    rw [eq,Spec.map_id]
  have localLift (x : F.points b) :
      ∃ c : hilbertChartPoints U (F.π ≫ F.t) K,
        (chartImage U (F.π ≫ F.t) c).val = x.val := by
    obtain ⟨i,y,hy⟩ := hilbert_lift_field_point U x.val
    have base : y ≫ U.f i ≫ F.π ≫ F.t =
        Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
      rw [← Category.assoc,hy,← Category.assoc,x.property.1,hb.1,self]
    exact ⟨⟨i,y,base⟩,hy⟩
  choose lift hl using localLift
  have inj : Function.Injective lift := by
    intro x y h
    apply Subtype.ext
    rw [← hl x,← hl y,h]
  let e := Equiv.ofInjective lift inj
  refine ⟨⟨lift,inj⟩,hl,e.symm,fun x => e.symm_apply_apply x,?_,?_⟩
  · intro y
    exact congrArg Subtype.val (e.apply_symm_apply y)
  · intro y
    have eq : lift (e.symm y) = y.val := congrArg Subtype.val (e.apply_symm_apply y)
    exact (hl (e.symm y)).symm.trans (congrArg (fun c => (chartImage U (F.π ≫ F.t) c).val) eq)

#print axioms fibreChartSection186
end Q473Plus.Effect.Payload
