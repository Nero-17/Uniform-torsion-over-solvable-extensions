import TateGeo138
import TateGeo12
import TateGeo7
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

theorem crossFrame94J6
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    {H : Type} [AddCommGroup H] (e : H ≃+ ↥(division U.variety.Points 3))
    (f : H ≃+ ↥(division A.Points 3)) (s : Gal L) :
    let u : Equiv.Perm H := ((e.trans (residueLevel138 U 3)).trans f.symm).toEquiv
    geo7Rep A f (residueRestriction K L s) = u * geo7Rep U.variety e s * u⁻¹ := by
  let u : Equiv.Perm H := ((e.trans (residueLevel138 U 3)).trans f.symm).toEquiv
  change geo7Rep A f (residueRestriction K L s) = u * geo7Rep U.variety e s * u⁻¹
  apply Equiv.ext
  intro w
  obtain ⟨v, rfl⟩ := u.surjective w
  change geo7Rep A f (residueRestriction K L s) (u v) =
    u (geo7Rep U.variety e s (u.symm (u v)))
  rw [u.symm_apply_apply]
  apply f.injective
  apply Subtype.ext
  change (f (geo7Perm A f (residueRestriction K L s)
    (f.symm (residueLevel138 U 3 (e v))))).val =
    (f (f.symm (residueLevel138 U 3 (e (geo7Perm U.variety e s v))))).val
  refine (geo7_apply A f (residueRestriction K L s)
    (f.symm (residueLevel138 U 3 (e v)))).trans ?_
  refine Eq.trans ?_ (congrArg Subtype.val (f.apply_symm_apply
    (residueLevel138 U 3 (e (geo7Perm U.variety e s v))))).symm
  rw [f.apply_symm_apply]
  change (show Gal K from residueRestriction K L s) • residuePointEquiv U (e v).val =
    residuePointEquiv U (e (geo7Perm U.variety e s v)).val
  rw [geo7_apply, residuePointEquiv_smul]

open Q473Plus.Cad.Fiber7
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    (h h' : GeometricUniformisation)

theorem kernel94J6 :
    (geo7Rep A (geo12Frame A h)).ker.comap (residueRestriction K L) =
      (geo7Rep U.variety (geo12Frame U.variety h')).ker := by
  refine Eq.trans (congrArg (fun S : Subgroup (Gal K) => S.comap (residueRestriction K L))
    (geo12_kernel A h)) ?_
  refine Eq.trans ?_ (geo12_kernel U.variety h').symm
  ext s
  exact residueFixed138 U s 3

theorem rightKernel94J6 (g : Standard U.variety.dim ≃ₗ[ZMod 3] Standard U.variety.dim) :
    (geo7Rep U.variety (g.toAddEquiv.trans (geo12Frame U.variety h))).ker =
      (geo7Rep U.variety (geo12Frame U.variety h')).ker :=
  (geo7_kernel U.variety (g.toAddEquiv.trans (geo12Frame U.variety h))).trans
    (geo12_kernel U.variety h').symm

theorem rightField94J6 (g : Standard U.variety.dim ≃ₗ[ZMod 3] Standard U.variety.dim) :
    IntermediateField.fixedField
      ((geo7Rep A (geo12Frame A h)).ker.comap (residueRestriction K L)) =
    IntermediateField.fixedField
      (geo7Rep U.variety (g.toAddEquiv.trans (geo12Frame U.variety h'))).ker := by
  exact congrArg (fun S : Subgroup (Gal L) => IntermediateField.fixedField S)
    ((kernel94J6 U h h').trans (rightKernel94J6 U h' h' g).symm)

end Q473Plus.Effect.RankTables
