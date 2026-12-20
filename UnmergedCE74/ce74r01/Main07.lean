import SurfaceFiveFromOne
namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact Matrix Filter

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem surface_five_avoids_bounded_periods {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (C : LayerCoordinates 5 (Fin 4) A.Points)
    (sub : (LayerCoordinates.representation (Gal K) C).range ≤ standardFour ℤ_[5])
    (op : IsOpen {g : standardFour ℤ_[5] | g.val ∈ (LayerCoordinates.representation (Gal K) C).range})
    (analytic : GeometricUniformisation) (ref : FreeLieReferences 5)
    (bound : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
      ∀ s : ℕ, 0 < s → s ≤ bound → ∃ h : ℕ, 0 < h ∧
        (Nat.log 5 (Nat.card (PrimaryTower B.variety 5 (h+s))) : ℤ) - (4:ℤ)*r*2^(h+s) ≠
        (Nat.log 5 (Nat.card (PrimaryTower B.variety 5 h)) : ℤ) - (4:ℤ)*r*2^h := by
  filter_upwards [surface_period_five_from_one C sub op analytic ref (bound + 2) (by omega)]
    with r hr
  obtain ⟨E, hE, inst, B, _, periods⟩ := hr
  refine ⟨E, hE, inst, B, ?_⟩
  intro s hs hbound
  by_contra! heq
  have hd := (periods s).mp heq
  rw [Nat.add_sub_cancel] at hd
  have hlo := Nat.le_of_dvd hs hd
  have grow : ∀ n : ℕ, n < 5 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have hg := grow bound
  omega

end Q473Plus.Surface


