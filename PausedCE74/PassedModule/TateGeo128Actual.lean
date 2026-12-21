import TateGeo124
import TateGeo128

namespace Q473Plus.Cad.LevelThree

theorem actual_exponent128 (K : Type) [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (z : AlgebraicClosure K) (hz : z ^ p = 1) (hne : z ≠ 1) :
    ∃ e : (n : ℕ) → ZMod (p^(n+1)) ≃+ Additive (rootsOfUnity (p^(n+1)) (AlgebraicClosure K)),
      (((e 0 1).toMul.val : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) = z ∧
      ∀ (σ : Field.absoluteGaloisGroup K) (n : ℕ),
        (e n).symm (rootAction128 σ.toRingEquiv p (n+1) (e n 1)) =
          ZMod.castHom (pow_dvd_pow p (Nat.le_succ (n+1))) (ZMod (p^(n+1)))
            ((e (n+1)).symm (rootAction128 σ.toRingEquiv p (n+1+1) (e (n+1) 1))) := by
  obtain ⟨e, he, compat⟩ := compatibleCoordinates124 K z hz hne
  refine ⟨e, he, ?_⟩
  intro σ n
  have step : rootDown91 p (n+1) (e (n+1) 1) = e n 1 := by
    apply (e n).symm.injective
    rw [compat, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, map_one]
  have h := compat n (rootAction128 σ.toRingEquiv p (n+1+1) (e (n+1) 1))
  rw [rootAction128_down, step] at h
  exact h

end Q473Plus.Cad.LevelThree
