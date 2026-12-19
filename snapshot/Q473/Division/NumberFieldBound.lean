import Mathlib
import Q473.Division.RasmussenTamagawa
import Q473.Division.ProCriterion
import Q473.Division.FixedFields

namespace Q473.Division

open IntermediateField

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G]
    {U : Type*} [CommGroup U]

structure DivisionData (χ : G →* U) {T : ℕ → Type v}
    (ρ : ∀ n, G →* Equiv.Perm (T n)) : Prop where
  finite : ∀ n, Finite (T n)
  compact : CompactSpace χ.ker
  descending : Antitone (fun n => (ρ n).ker)
  kerOpen : ∀ n, IsOpen ((ρ n).ker : Set G)
  kerClosed : ∀ n, IsClosed ((ρ n).ker : Set G)
  roots : divisionKernel ρ ≤ χ.ker

theorem DivisionData.proP_iff {χ : G →* U} {T : ℕ → Type v}
    {ρ : ∀ n, G →* Equiv.Perm (T n)} (h : DivisionData χ ρ) (p : ℕ) :
    ProPOver.{u,v} p χ.ker (divisionKernel ρ) ↔ LevelProP p χ ρ := by
  letI := h.finite
  letI := h.compact
  exact proPOver_iff_levels χ ρ h.descending h.kerOpen h.kerClosed

variable {K : Type*} [Field K] [NumberField K] {L : Type u}
    [Field L] [Algebra K L] [IsGalois K L] [CharZero L]

theorem absolute_degree_fixedField (H : Subgroup (L ≃ₐ[K] L))
    (hclosed : IsClosed (H : Set (L ≃ₐ[K] L))) :
    Module.finrank ℚ (fixedField H) = Module.finrank ℚ K * H.index := by
  rw [index_eq_finrank_fixedField H hclosed, Module.finrank_mul_finrank]

/-- Use the CM theorem for the actual fixed field of the defining subgroup.
The predicate CM identifies the torsion tower of a positive-dimensional
CM abelian variety over that fixed field. -/
theorem numberField_rasmussen_tamagawa {p : ℕ} [Fact p.Prime]
    {T : ℕ → Type v} [Zero (T 0)] [Nontrivial (T 0)]
    (χ : (L ≃ₐ[K] L) →* (ZMod p)ˣ)
    (ρ : ∀ n, (L ≃ₐ[K] L) →* Equiv.Perm (T n)) (hdata : DivisionData χ ρ)
    (hp : ProPOver.{u,v} p χ.ker (divisionKernel ρ))
    (g d extensionBound primeBound : ℕ) (hd : Module.finrank ℚ K ≤ d)
    (lombardo : ℕ → ℕ → ℕ) (noGeometricCMFactor : Prop)
    (CM : ∀ H : Subgroup (L ≃ₐ[K] L), ℕ → ∀ X : ℕ → Type w,
      (∀ n, H →* Equiv.Perm (X n)) → Prop)
    (hfactor : ¬ noGeometricCMFactor →
      Nonempty (CMFactor ρ (fun H m X σ =>
        IsClosed (H : Set (L ≃ₐ[K] L)) ∧ DivisionData (χ.comp H.subtype) σ ∧ CM H m X σ)
        g extensionBound))
    (hprime : noGeometricCMFactor → ∀ x : T 0, x ≠ 0 →
      (∃ h : ℕ, ∀ s ∈ Subgroup.derivedSeries (L ≃ₐ[K] L) h, ρ 0 s x = x) → p ≤ primeBound)
    (hLombardo : ∀ H : Subgroup (L ≃ₐ[K] L), IsClosed (H : Set (L ≃ₐ[K] L)) →
      FiniteDimensional K (fixedField H) → ∀ b : ℕ, Module.finrank ℚ (fixedField H) ≤ b →
      ∀ m : ℕ, 0 < m → ∀ (X : ℕ → Type w) (σ : ∀ n, H →* Equiv.Perm (X n)),
      CM H m X σ → ProPOver.{u,w} p (χ.comp H.subtype).ker (divisionKernel σ) →
      p ≤ lombardo b m) :
    p ≤ divisionPrimeBound g d extensionBound primeBound lombardo := by
  classical
  letI := hdata.finite 0
  apply rasmussen_tamagawa χ ((hdata.proP_iff p).mp hp) (Module.finrank ℚ K)
    d primeBound hd lombardo (¬ noGeometricCMFactor) hfactor
  · exact fun h => hprime (not_not.mp h)
  · rintro H hf b hb m hm X σ ⟨hclosed, hX, hcm⟩ hpro
    apply hLombardo H hclosed (finiteDimensional_fixedField_of_finiteIndex H hclosed hf)
      b _ m hm X σ hcm ((hX.proP_iff p).mpr hpro)
    rwa [absolute_degree_fixedField H hclosed]

end Q473.Division
