import TateGeo3

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

private theorem geo42_card_le {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {N d : ℕ} [NeZero N] (e : Y ≃+ (Fin d → ZMod N))
    (b : X → Y →+ ZMod N) (sep : Function.Injective b) :
    Nat.card X ≤ Nat.card Y := by
  classical
  let v (i : Fin d) := e.symm (Pi.single i 1)
  let f (x : X) (i : Fin d) := b x (v i)
  have inj : Function.Injective f := by
    intro x y h
    apply sep
    apply AddMonoidHom.ext
    intro z
    have expansion : z = ∑ i, (e z i).val • v i := by
      apply e.injective
      rw [map_sum]
      ext j
      simp [v, map_nsmul, Finset.sum_apply, Pi.single_apply,
        ← Nat.cast_smul_eq_nsmul (R := ZMod N), smul_eq_mul]
    conv_lhs => rw [expansion]
    conv_rhs => rw [expansion]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_nsmul, map_nsmul, show b x (v i) = b y (v i) from congrFun h i]
  exact (Nat.card_le_card_of_injective f inj).trans_eq (Nat.card_congr e.toEquiv).symm

theorem geo42PerfectDimension {K : Type} [Field K] [NumberField K]
    (A B : AbelianVariety K) (analytic : GeometricUniformisation)
    (N : ℕ) (hN : 1 < N)
    (pair : ↥(division A.Points N) →+ ↥(division B.Points N) →+ ZMod N)
    (left : Function.Injective pair) (right : Function.Injective pair.flip) :
    Nat.card ↥(division A.Points N) = Nat.card ↥(division B.Points N) ∧
      A.dim = B.dim := by
  letI : NeZero N := ⟨by omega⟩
  have pos : 0 < N := by omega
  obtain ⟨ι, a, _⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 A
  obtain ⟨κ, b, _⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 B
  have eq := le_antisymm (geo42_card_le (B.divisionEquiv κ b N pos) pair left)
    (geo42_card_le (A.divisionEquiv ι a N pos) pair.flip right)
  refine ⟨eq, ?_⟩
  rw [(A.division_card_eq ι a N pos).2, (B.division_card_eq κ b N pos).2] at eq
  have ex := (pow_right_strictMono₀ hN).injective eq
  omega

end Q473Plus.Effect.RankTables
