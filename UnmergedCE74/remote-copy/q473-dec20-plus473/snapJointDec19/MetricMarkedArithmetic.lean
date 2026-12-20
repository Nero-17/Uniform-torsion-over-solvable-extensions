import MetricLevelIndex
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables
theorem metric_equal_of_generators {H T ι : Type}
    [AddCommGroup H] [AddCommGroup T]
    (basis : ι → H) (span : AddSubgroup.closure (Set.range basis) = ⊤)
    (f g : H →+ T) (agree : ∀ j, f (basis j) = g (basis j)) :
    ∀ x, f x = g x := by
  have h : AddSubgroup.closure (Set.range basis) ≤ (f - g).ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    change f (basis j) - g (basis j) = 0
    exact sub_eq_zero.mpr (agree j)
  rw [span] at h
  intro x
  exact sub_eq_zero.mp (show f x - g x = 0 from h (AddSubgroup.mem_top x))

theorem metric_polar_equivariance {K D : Type} [Field K] [AddCommGroup D]
    (X : AbelianVariety K) (p : X.Points ≃+ D)
    (action : Field.absoluteGaloisGroup K → D → D)
    (overK : ∀ a x, p (a • x) = action a (p x)) (y : X.Points →+ X.Points) :
    (∀ (a : Field.absoluteGaloisGroup K) (x : X.Points), (p.toAddMonoidHom.comp y) (a • x) =
      action a ((p.toAddMonoidHom.comp y) x)) ↔
    (∀ (a : Field.absoluteGaloisGroup K) (x : X.Points), y (a • x) = a • y x) := by
  constructor
  · intro h a x
    apply p.injective
    exact (h a x).trans (overK a (y x)).symm
  · intro h a x
    exact (congrArg (fun z => p z) (h a x)).trans (overK a (y x))

theorem metric_marked_degree_tower {K L k : Type} [Field K] [Field L] [Field k]
    [NumberField K] [NumberField L] [NumberField k]
    [Algebra K L] [FiniteDimensional K L] [Algebra k L] [FiniteDimensional k L]
    {d n : ℕ} (hK : Module.finrank ℚ K ≤ d) (hL : Module.finrank K L ≤ n) :
    Module.finrank k L ≤ d*n := by
  calc
    Module.finrank k L ≤ Module.finrank ℚ k * Module.finrank k L :=
      Nat.le_mul_of_pos_left _ (Module.finrank_pos : 0 < Module.finrank ℚ k)
    _ = Module.finrank ℚ L := Module.finrank_mul_finrank ℚ k L
    _ = Module.finrank ℚ K * Module.finrank K L := (Module.finrank_mul_finrank ℚ K L).symm
    _ ≤ d * n := Nat.mul_le_mul hK hL

theorem metric_marked_index_bound {K : Type} [Field K] (X : AbelianVariety K) (N r : ℕ)
    [NeZero N] [Finite ↥(division X.Points N)]
    (e : ↥(division X.Points N) ≃ (Fin r → ZMod N)) :
    (metricLevelStabilizer X N).index ≤ (N^r)^(N^r) := by
  have h := (metric_level_index X N).2
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod N),
    ZMod.card] at h
  exact h
end Q473Plus.Effect.RankTables
