import Mathlib
namespace Q473Plus
noncomputable section
variable {G R : Type} [Group G] [CommRing R] [Algebra ℚ R]
    (σ : G →* (R ≃ₐ[ℚ] R)) (f : R) (hf : ∀ g, σ g f = f)
local notation "LocRing" => Localization.Away f

def localizationEnd (hf : ∀ g, σ g f = f) (g : G) : LocRing →ₐ[ℚ] LocRing := by
  let a := (algebraMap R LocRing).comp (σ g).toAlgHom.toRingHom
  have h : IsUnit (a f) := by
    change IsUnit (algebraMap R LocRing (σ g f))
    rw [hf]
    exact IsLocalization.Away.algebraMap_isUnit f
  refine { IsLocalization.Away.lift f h with commutes' := ?_ }
  intro q
  change IsLocalization.Away.lift (S := LocRing) f h (algebraMap ℚ LocRing q) = algebraMap ℚ LocRing q
  rw [IsScalarTower.algebraMap_apply ℚ R LocRing, IsLocalization.Away.lift_eq]
  change algebraMap R LocRing (σ g (algebraMap ℚ R q)) = _
  rw [(σ g).commutes]

theorem localizationEnd_apply (g : G) (r : R) :
    localizationEnd σ f hf g (algebraMap R LocRing r) = algebraMap R LocRing (σ g r) :=
  IsLocalization.Away.lift_eq (S := LocRing) (g := (algebraMap R LocRing).comp (σ g).toAlgHom.toRingHom)
    f (by change IsUnit (algebraMap R LocRing (σ g f)); rw [hf]; exact IsLocalization.Away.algebraMap_isUnit f) r

theorem localizationEnd_one : localizationEnd σ f hf 1 = AlgHom.id ℚ LocRing := by
  apply IsLocalization.algHom_ext (Submonoid.powers f)
  ext r
  change localizationEnd σ f hf 1 (algebraMap R LocRing r) = algebraMap R LocRing r
  rw [localizationEnd_apply, map_one]
  rfl

theorem localizationEnd_mul (g h : G) :
    localizationEnd σ f hf (g*h) =
    (localizationEnd σ f hf g).comp (localizationEnd σ f hf h) := by
  apply IsLocalization.algHom_ext (Submonoid.powers f)
  ext r
  change localizationEnd σ f hf (g*h) (algebraMap R LocRing r) =
    localizationEnd σ f hf g (localizationEnd σ f hf h (algebraMap R LocRing r))
  rw [localizationEnd_apply, localizationEnd_apply, localizationEnd_apply, map_mul]
  rfl

def localizationAction (hf : ∀ g, σ g f = f) : G →* (LocRing ≃ₐ[ℚ] LocRing) where
  toFun g := AlgEquiv.ofAlgHom (localizationEnd σ f hf g) (localizationEnd σ f hf g⁻¹)
    (by rw [← localizationEnd_mul, mul_inv_cancel, localizationEnd_one])
    (by rw [← localizationEnd_mul, inv_mul_cancel, localizationEnd_one])
  map_one' := by
    ext x
    change localizationEnd σ f hf 1 x = x
    rw [localizationEnd_one]
    rfl
  map_mul' g h := by
    ext x
    change localizationEnd σ f hf (g*h) x = localizationEnd σ f hf g (localizationEnd σ f hf h x)
    rw [localizationEnd_mul]
    rfl

theorem localizationAction_apply (g : G) (r : R) :
    localizationAction σ f hf g (algebraMap R LocRing r) = algebraMap R LocRing (σ g r) :=
  localizationEnd_apply σ f hf g r
end
end Q473Plus

