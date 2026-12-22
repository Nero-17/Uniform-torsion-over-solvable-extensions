import Mathlib

namespace Q473Plus.Cad

variable {k P : Type} [Field k] [Field P] [Algebra k P]
  {D : Type*} [Group D]

/-- The level can depend on the particular regular function. The restriction
map of the deck action on that level is onto its full Galois group. -/
inductive NormalInvariantStage (σ : D →* (P ≃ₐ[k] P)) (U : Subgroup D)
    (S : Subalgebra k P) (b : P) : Prop where
  | ofLevel {F L : Type} [Field F] [Field L] [Algebra S F] [IsFractionRing S F]
      [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
      (f : F →ₐ[S] P) (ι : L →+* P)
      (compat : ∀ y, ι (algebraMap F L y) = f y)
      (res : U →* (L ≃ₐ[F] L)) (surj : Function.Surjective res)
      (action : ∀ g : U, ∀ x, ι (res g x) = σ g.val (ι x))
      (x : L) (hx : ι x = b) : NormalInvariantStage σ U S b

structure NormalInvariantData (σ : D →* (P ≃ₐ[k] P)) (U : Subgroup D)
    (B S : Subalgebra k P) : Prop where
  normal : IsIntegrallyClosed S
  integral : ∀ b ∈ B, IsIntegral S b
  stage : ∀ b ∈ B, NormalInvariantStage σ U S b

variable {σ : D →* (P ≃ₐ[k] P)} {U : Subgroup D} {B S : Subalgebra k P}

theorem NormalInvariantData.mem (data : NormalInvariantData σ U B S)
    (b : P) (hb : b ∈ B) (fixed : ∀ g ∈ U, σ g b = b) : b ∈ S := by
  letI : IsIntegrallyClosed S := data.normal
  cases data.stage b hb with
  | @ofLevel F L _ _ _ _ _ _ _ f ι compat res surj action x hx =>
    have all : ∀ a : L ≃ₐ[F] L, a x = x := by
      intro a
      obtain ⟨g,rfl⟩ := surj a
      apply ι.injective
      rw [action, hx, fixed g.val g.property]
    obtain ⟨y,hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) x).mpr all
    have eq : f y = b := by rw [← compat,hy,hx]
    have hint : IsIntegral S y := (isIntegral_algHom_iff f f.injective).mp
      (by rw [eq]; exact data.integral b hb)
    obtain ⟨s,hs⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    rw [← eq, ← hs, f.commutes]
    exact s.property

theorem NormalInvariantData.finiteOrbit (data : NormalInvariantData σ U B S)
    (b : P) (hb : b ∈ B) : (Set.range fun g : U => σ g.val b).Finite := by
  cases data.stage b hb with
  | @ofLevel F L _ _ _ _ _ _ _ f ι compat res surj action x hx =>
    refine (Set.finite_range (fun a : L ≃ₐ[F] L => ι (a x))).subset ?_
    rintro _ ⟨g,rfl⟩
    exact ⟨res g, (action g x).trans (congrArg (σ g.val) hx)⟩

end Q473Plus.Cad

