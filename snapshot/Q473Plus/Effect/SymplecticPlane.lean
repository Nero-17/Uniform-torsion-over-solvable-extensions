import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
noncomputable section
namespace Q473Plus.Effect.RankTables
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (b : M →ₗ[R] M →ₗ[R] R) (alt : ∀ t, b t t = 0)
    (nd : ∀ z, (∀ w, b w z = 0) → z = 0) (x y : M) (h : b x y = 1)

def planePerp : Submodule R M := (b x).ker ⊓ (b y).ker

include alt in
theorem plane_skew (u v : M) : b u v = - b v u := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [map_add, LinearMap.add_apply, alt, zero_add, add_zero, add_comm] using alt (u+v)

set_option maxHeartbeats 500000 in
def planeSplit (alt : ∀ t, b t t = 0) (x y : M) (h : b x y = 1) :
    M ≃ₗ[R] (R × R) × ↥(planePerp b x y) where
  toFun t := ((-b y t, b x t),⟨t + b y t • x - b x t • y,by
    change b x _ = 0 ∧ b y _ = 0
    simp [map_add, map_sub, map_smul, alt, h, plane_skew b alt y x]⟩)
  invFun u := u.1.1 • x + u.1.2 • y + u.2.val
  left_inv t := by dsimp; module
  right_inv u := by
    have hx : b x u.2.val = 0 := u.2.property.1
    have hy : b y u.2.val = 0 := u.2.property.2
    apply Prod.ext
    · apply Prod.ext <;> simp [hx,hy,alt,h,plane_skew b alt y x]
    · apply Subtype.ext
      simp [hx,hy,alt,h,plane_skew b alt y x]
      <;> module
  map_add' u v := by
    apply Prod.ext
    · apply Prod.ext <;> simp
      exact add_comm _ _
    · apply Subtype.ext
      simp
      <;> module
  map_smul' r u := by
    apply Prod.ext
    · apply Prod.ext <;> simp
    · apply Subtype.ext
      simp
      <;> module

include alt h in
theorem planeSplit_pair (u v : (R × R) × ↥(planePerp b x y)) :
    b ((planeSplit b alt x y h).symm u) ((planeSplit b alt x y h).symm v) =
      u.1.1 * v.1.2 - u.1.2 * v.1.1 + b u.2.val v.2.val := by
  have hx : b x v.2.val = 0 := v.2.property.1
  have hy : b y v.2.val = 0 := v.2.property.2
  have ux : b u.2.val x = 0 := by rw [plane_skew b alt,show b x u.2.val = 0 from u.2.property.1,neg_zero]
  have uy : b u.2.val y = 0 := by rw [plane_skew b alt,show b y u.2.val = 0 from u.2.property.2,neg_zero]
  change b (u.1.1 • x + u.1.2 • y + u.2.val) (v.1.1 • x + v.1.2 • y + v.2.val) = _
  simp [hx,hy,ux,uy,alt,h,plane_skew b alt y x]
  ring

include alt nd h in
theorem planePerp_nd (z : ↥(planePerp b x y))
    (hz : ∀ w : ↥(planePerp b x y), b w.val z.val = 0) : z = 0 := by
  apply Subtype.ext
  apply nd z.val
  intro t
  obtain ⟨u,rfl⟩ := (planeSplit b alt x y h).symm.surjective t
  change b (u.1.1 • x + u.1.2 • y + u.2.val) z.val = 0
  simp [show b x z.val = 0 from z.property.1,show b y z.val = 0 from z.property.2,hz]
end Q473Plus.Effect.RankTables
end
