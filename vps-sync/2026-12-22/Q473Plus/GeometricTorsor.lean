import Q473Plus.RefinedFiber
import Q473Plus.Cad.FreeFiberEquiv
namespace Q473Plus
variable {G R L : Type} [Group G] [CommRing R] [Algebra ℚ R] [Field L] [Algebra ℚ L]
    (σ : G →* (R ≃ₐ[ℚ] R)) (x : invariantAlgebra σ →ₐ[ℚ] L)
def AffineLifts := {y : R →ₐ[ℚ] L // ∀ r : invariantAlgebra σ, y r.val = x r}
instance : MulAction G (AffineLifts σ x) where
  smul g y := ⟨y.val.comp (σ g⁻¹).toAlgHom,fun r => by
    change y.val (σ g⁻¹ r.val) = x r
    rw [r.property,y.property]⟩
  one_smul y := by
    apply Subtype.ext
    change y.val.comp (σ ((1 : G)⁻¹)).toAlgHom = y.val
    rw [inv_one,map_one]
    rfl
  mul_smul g h y := by
    apply Subtype.ext
    change y.val.comp (σ (g*h)⁻¹).toAlgHom = (y.val.comp (σ h⁻¹).toAlgHom).comp (σ g⁻¹).toAlgHom
    rw [mul_inv_rev,map_mul]
    rfl
variable {J : Type} {T : J → Type} [∀ i, CommRing (T i)] [∀ i, Algebra ℚ (T i)]
   {τ : ∀ i, G →* (T i ≃ₐ[ℚ] T i)} {c : ∀ i, G → T i}
   (D : RegularRefinement T τ c) (coord : ∀ i u t, τ i u (c i t) = c i (t*u⁻¹))
   [Finite G] {j : D.Index} {q : invariantAlgebra (D.action j) →ₐ[ℚ] L}
include coord in
theorem RegularRefinement.torsor (v w : AffineLifts (D.action j) q) :
    ∃! g : G, g • v = w := by
  obtain ⟨g,hg,uniq⟩ := D.fiber coord j v.val w.val (fun r => (v.property r).trans (w.property r).symm)
  refine ⟨g⁻¹,?_,?_⟩
  · apply Subtype.ext
    change v.val.comp (D.action j (g⁻¹)⁻¹).toAlgHom = w.val
    rw [inv_inv]
    exact AlgHom.ext hg
  intro u hu
  have he : u⁻¹ = g := uniq _ (fun r => DFunLike.congr_fun (congrArg Subtype.val hu) r)
  exact inv_eq_iff_eq_inv.mp he
include coord in
theorem RegularRefinement.orbit_bijective {X : Type} [MulAction G X]
    (p : X → AffineLifts (D.action j) q) (hp : ∀ (g : G) z, p (g • z) = g • p z)
    (v : AffineLifts (D.action j) q) :
    Function.Bijective (fun z : {z // p z = v} => Quotient.mk (MulAction.orbitRel G X) z.val) :=
  Cad.free_fiber_bijective p hp v (D.torsor coord v)
end Q473Plus
