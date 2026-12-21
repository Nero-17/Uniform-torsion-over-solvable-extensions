import TateNative90Tower
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] (p m : ℕ)

theorem lowerSurjective90 : Function.Surjective (lower90 (M := M) p m) := by
  intro q
  refine Quot.inductionOn q ?_
  intro x
  exact ⟨Quot.mk _ x, rfl⟩

theorem lowerTwo90 : Function.Surjective
    ((lower90 (M := M) p m) ∘ (lower90 p (m+1))) :=
  (lowerSurjective90 p m).comp (lowerSurjective90 p (m+1))

theorem liftCoordinates90
    (F : ∀ k : ℕ, Quot (multiple90 (M := M) p k) ≃ Quot (multiple90 (M := N) p k))
    (comm : ∀ k q, F k (lower90 p k q) = lower90 p k (F (k+1) q))
    (v : Quot (multiple90 (M := N) p m)) :
    ∃ q, lower90 p m q = (F m).symm v ∧ lower90 p m (F (m+1) q) = v := by
  obtain ⟨q, hq⟩ := lowerSurjective90 p m ((F m).symm v)
  refine ⟨q, hq, ?_⟩
  rw [← comm, hq, Equiv.apply_symm_apply]
end Q473Plus.Effect.RankTables
