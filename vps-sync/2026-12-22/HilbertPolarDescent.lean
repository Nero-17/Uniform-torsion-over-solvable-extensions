import HilbertPointEquality
import Q473Plus.Effect.EffectiveDescent

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- Descend the hyperplane map along the given multiplication morphism.
The fibre check is made only on geometric points of its kernel pair. -/
theorem hilbert_polar_descent {A S D : Scheme.{0}}
    (h : A ⟶ S) (d : D ⟶ S) [IsSeparated d]
    (m : A ⟶ A) [EffectiveEpi m] (hm : m ≫ h = h)
    [IsReduced (pullback m m)] (φ : A ⟶ D) (hφ : φ ≫ d = h)
    (points : ∀ (L : Type) [Field L] [IsAlgClosed L]
      (x y : Spec (.of L) ⟶ A), x ≫ m = y ≫ m → x ≫ φ = y ≫ φ) :
    ∃! ψ : A ⟶ D, m ≫ ψ = φ ∧ ψ ≫ d = h := by
  have same : pullback.fst m m ≫ φ = pullback.snd m m ≫ φ := by
    refine hilbertPointEquality d _ _ ?_ ?_
    · rw [Category.assoc,Category.assoc,hφ]
      have eq := congrArg (fun u => u ≫ h) (pullback.condition (f := m) (g := m))
      simpa only [Category.assoc,hm] using eq
    · intro L _ _ z
      rw [← Category.assoc,← Category.assoc]
      apply points L
      rw [Category.assoc,Category.assoc,pullback.condition]
  have compat {T : Scheme.{0}} (x y : T ⟶ A) (eq : x ≫ m = y ≫ m) :
      x ≫ φ = y ≫ φ := by
    have hxy := congrArg (fun u => pullback.lift x y eq ≫ u) same
    simpa only [← Category.assoc,pullback.lift_fst,pullback.lift_snd] using hxy
  let ψ := EffectiveEpi.desc m φ compat
  have fac : m ≫ ψ = φ := EffectiveEpi.fac m φ compat
  refine ⟨ψ,⟨fac,?_⟩,fun g hg => EffectiveEpi.uniq m φ compat g hg.1⟩
  apply (cancel_epi m).mp
  rw [← Category.assoc,fac,hφ,hm]

end Q473Plus.Effect.Payload
