import Mathlib

namespace Q473.CE74.PeriodDescent
open MulAction

variable {G D : Type*} [Group G] [MulAction G D]

/-- D is the retained component, acted upon by the same arithmetic group
both before and after the change of level. -/
def orbitForget (H : Subgroup G) :
    Quotient (orbitRel H D) → Quotient (orbitRel G D) :=
  Quotient.lift (fun x => Quotient.mk (orbitRel G D) x) (by
    intro x y h
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
    exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g.val, hg⟩)))

/-- Left cosets require inverse action. The coset map need not be injective. -/
def liftCoset (H : Subgroup G) (x : D) :
    G ⧸ H → Quotient (orbitRel H D) :=
  Quotient.lift (s := QuotientGroup.leftRel H) (fun g : G => Quotient.mk (orbitRel H D) (g⁻¹ • x)) (by
    intro g k h
    have hk : (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk k := Quotient.sound h
    have hm : g⁻¹ * k ∈ H := QuotientGroup.eq.mp hk
    apply Quotient.sound
    apply orbitRel_apply.mpr
    apply mem_orbit_iff.mpr
    refine ⟨⟨g⁻¹ * k, hm⟩, ?_⟩
    change (g⁻¹ * k) • (k⁻¹ • x) = g⁻¹ • x
    rw [mul_smul, smul_inv_smul])

theorem orbitForget_finite (H : Subgroup G) [H.FiniteIndex]
    (y : Quotient (orbitRel G D)) :
    Set.Finite {z | orbitForget H z = y} := by
  induction y using Quotient.inductionOn with
  | _ x =>
    apply (Set.finite_range (liftCoset H x)).subset
    intro z
    induction z using Quotient.inductionOn with
    | _ u =>
      intro hz
      change Quotient.mk (orbitRel G D) u = Quotient.mk (orbitRel G D) x at hz
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact hz))
      refine ⟨(g⁻¹ : G), ?_⟩
      change Quotient.mk (orbitRel H D) ((g⁻¹)⁻¹ • x) = Quotient.mk (orbitRel H D) u
      rw [inv_inv, hg]

variable {n : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℤ)

/-- Reduction on the retained integral lattice in a fixed integral basis. -/
def levelThreeKernel : Subgroup G :=
  ((Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom (ZMod 3))).comp ρ).ker

theorem levelThreeIndex : (levelThreeKernel ρ).FiniteIndex := by
  unfold levelThreeKernel
  infer_instance

variable {B : Type*}

/-- Restriction of this very forgetful map to the embedded BBT image. -/
theorem levelFinite
    (j : B ↪ Quotient (orbitRel (levelThreeKernel ρ) D))
    (y : Quotient (orbitRel G D)) :
    Set.Finite {z | orbitForget (levelThreeKernel ρ) (j z) = y} := by
  letI := levelThreeIndex ρ
  exact (orbitForget_finite (levelThreeKernel ρ) y).preimage_embedding j

end Q473.CE74.PeriodDescent

#print axioms Q473.CE74.PeriodDescent.levelFinite
