import ExactJoinFirst19Member

namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact Q473.PrimeBridge

/-- CE74, lines 301–324 and 457. A tower which changes arbitrarily late
has a prime and a simple rational constituent with solvable residual image. -/
theorem changing_layers_iff_solvable_constituent {g d : ℕ}
    (analytic : GeometricUniformisation) (i : Member g d)
    (faltings : TateSemisimplicity)
    (refs : ∀ p : ℕ, ∀ [Fact p.Prime], FreeLieReferences p)
    (huryn : HurynFixedVariety) :
    (∀ n, ∃ k ≥ n, layers i.variety k ≠ layers i.variety n) ↔
      ∃ p : ℕ, ∃ hp : p.Prime,
        letI : Fact p.Prime := ⟨hp⟩
        ∃ W, ∃ hw : simpleUnder (rationalAction (actualImage analytic p i)) ⊤ W,
          Group.IsSolvable (residualImage (actualImage analytic p i) W hw.2.1) := by
  classical
  have criterion := (member_fixed_laws analytic i faltings refs huryn).2.2
  constructor
  · intro changes
    by_contra absent
    have stable := criterion.mpr (by
      intro p inst W hw solv
      exact absent ⟨p, inst.out, W, hw, solv⟩)
    obtain ⟨n, fixed⟩ := stable
    obtain ⟨k, hk, ne⟩ := changes n
    exact ne (fixed k hk)
  · rintro ⟨p, hp, witness⟩ n
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨W, hw, solv⟩ := witness
    by_contra absent
    have fixed : ∀ k ≥ n, layers i.variety k = layers i.variety n := by
      intro k hk
      by_contra ne
      exact absent ⟨k, hk, ne⟩
    exact criterion.mp ⟨n, fixed⟩ p W hw solv

end Q473Plus
