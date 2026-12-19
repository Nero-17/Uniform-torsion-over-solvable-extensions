import Q473.PolarBridge.Geometry

/-! The group of units preserving the target form acts on the
integral realization of a polarized isomorphism. -/

noncomputable section
namespace Q473.PolarBridge

variable {E M : Type} [Ring E] [AddCommGroup M]
  (ρ : E →+* Module.End ℤ M)

/-- The additive automorphism induced by a unit of the endomorphism ring. -/
def unitAction (f : Eˣ) : M ≃+ M where
  toFun x := ρ (f : E) x
  invFun x := ρ (↑f⁻¹ : E) x
  left_inv x := by
    have h : ρ (↑f⁻¹ : E) * ρ (f : E) = 1 := by rw [← map_mul]; simp
    exact DFunLike.congr_fun h x
  right_inv x := by
    have h : ρ (f : E) * ρ (↑f⁻¹ : E) = 1 := by rw [← map_mul]; simp
    exact DFunLike.congr_fun h x
  map_add' x y := map_add (ρ (f : E)) x y

@[simp] theorem unitAction_apply (f : Eˣ) (x : M) :
    unitAction ρ f x = ρ (f : E) x := rfl

theorem unitAction_injective (hρ : Function.Injective ρ) :
    Function.Injective (unitAction ρ) := by
  intro f g h
  apply Units.ext
  apply hρ
  exact LinearMap.ext fun x => DFunLike.congr_fun h x

theorem unitAction_mul_apply (f g : Eˣ) (x : M) :
    unitAction ρ (f * g) x = unitAction ρ f (unitAction ρ g x) :=
  DFunLike.congr_fun (map_mul ρ (f : E) (g : E)) x

variable [StarRing E]

private theorem pullback_product (f g : Eˣ) (K : E) :
    star ((f * g : Eˣ) : E) * K * ((f * g : Eˣ) : E) =
      star (g : E) * (star (f : E) * K * (f : E)) * (g : E) := by
  change star ((f : E) * (g : E)) * K * ((f : E) * (g : E)) = _
  rw [star_mul]
  simp only [mul_assoc]

/-- Two isomorphisms with the same pullback differ by an automorphism
of the target. No invertibility assumption on the form is needed. -/
theorem unitary_difference {H K : E} (f g : Eˣ)
    (hf : star (f : E) * K * (f : E) = H)
    (hg : star (g : E) * K * (g : E) = H) :
    star ((g * f⁻¹ : Eˣ) : E) * K * ((g * f⁻¹ : Eˣ) : E) = K := by
  rw [pullback_product, hg, ← hf, ← pullback_product, mul_inv_cancel]
  simp

private def formStabilizer (K : E) : Subgroup Eˣ where
  carrier := {a : Eˣ | star (a : E) * K * (a : E) = K}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change star (a : E) * K * (a : E) = K at ha
    change star ((a * b : Eˣ) : E) * K * ((a * b : Eˣ) : E) = K
    rw [pullback_product, ha]
    exact hb
  inv_mem' := by
    intro a ha
    have h := unitary_difference (H := K) (K := K) a 1 ha (by simp)
    rw [one_mul] at h
    exact h

/-- The target stabilizer supplies the finite group and the action. -/
def unitaryOrbit {H K : E} (f g : Eˣ)
    (hf : star (f : E) * K * (f : E) = H)
    (hg : star (g : E) * K * (g : E) = H)
    (hfin : Finite {a : Eˣ // star (a : E) * K * (a : E) = K}) :
    FiniteOrbit (unitAction ρ f) (unitAction ρ g) := by
  letI : DistribMulAction ↥(formStabilizer K) M :=
    { smul := fun a x => unitAction ρ a.val x
      one_smul := fun x => DFunLike.congr_fun (map_one ρ) x
      mul_smul := fun a b x => unitAction_mul_apply ρ a.val b.val x
      smul_zero := fun a => map_zero (unitAction ρ a.val)
      smul_add := fun a x y => map_add (unitAction ρ a.val) x y }
  refine { Γ := ↥(formStabilizer K), finite := hfin, relation := ?_ }
  refine ⟨⟨g * f⁻¹, unitary_difference f g hf hg⟩, fun x => ?_⟩
  change unitAction ρ g x = unitAction ρ (g * f⁻¹) (unitAction ρ f x)
  rw [← unitAction_mul_apply, mul_assoc, inv_mul_cancel, mul_one]

theorem unitary_orbit {H K : E} (f g : Eˣ)
    (hf : star (f : E) * K * (f : E) = H)
    (hg : star (g : E) * K * (g : E) = H)
    (hfin : Finite {a : Eˣ // star (a : E) * K * (a : E) = K}) :
    Nonempty (FiniteOrbit (unitAction ρ f) (unitAction ρ g)) :=
  ⟨unitaryOrbit ρ f g hf hg hfin⟩

end Q473.PolarBridge
