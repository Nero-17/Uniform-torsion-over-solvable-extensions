import Mathlib

noncomputable section
namespace Q473.MvDesc2727

open MvPolynomial
variable {G I K : Type*} [Group G] [Field K]

def fixedField (σ : G → K ≃+* K) : Subfield K where
  carrier := {x | ∀ h, σ h x = x}
  zero_mem' := fun h => map_zero (σ h)
  one_mem' := fun h => map_one (σ h)
  add_mem' := fun hx hy h => by rw [map_add, hx h, hy h]
  mul_mem' := fun hx hy h => by rw [map_mul, hx h, hy h]
  neg_mem' := fun hx h => by rw [map_neg, hx h]
  inv_mem' := fun x hx h => by rw [map_inv₀, hx h]

variable [Fintype G] [Fintype I]

def linear (z : G → I → K) (g : G) : MvPolynomial (Option I) K :=
  X none + ∑ i : I, C (z g i) * X (some i)

def orbitProduct (z : G → I → K) : MvPolynomial (Option I) K :=
  ∏ g : G, linear z g

theorem coeff_mem (σ : G → K ≃+* K) (z : G → I → K)
    (hz : ∀ h g i, σ h (z g i) = z (h * g) i)
    (d : Option I →₀ ℕ) :
    (orbitProduct z).coeff d ∈ fixedField σ := by
  change ∀ h, σ h ((orbitProduct z).coeff d) = (orbitProduct z).coeff d
  intro h
  have hf (g : G) :
      MvPolynomial.map (σ h).toRingHom (linear z g) = linear z (h * g) := by
    simp [linear, map_sum, hz]
  have hp : MvPolynomial.map (σ h).toRingHom (orbitProduct z) = orbitProduct z := by
    unfold orbitProduct
    rw [map_prod]
    simp only [hf]
    exact Equiv.prod_comp (Equiv.mulLeft h) (linear z)
  change (σ h).toRingHom ((orbitProduct z).coeff d) = _
  rw [← MvPolynomial.coeff_map, hp]

end Q473.MvDesc2727
