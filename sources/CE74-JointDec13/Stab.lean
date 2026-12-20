import Q473.Variety.Open
import Q473.Variety.Exact
import ExactJoinTerminal19PowerPoints
import MetricMarkingFixed

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

variable {K : Type} [Field K] (A : AbelianVariety K) (N : ℕ)

private noncomputable def tower74_act (σ : Field.absoluteGaloisGroup K)
    (x : ↥(division A.Points N)) : ↥(division A.Points N) :=
  ⟨σ • x.val, by
    change N • (σ • x.val) = 0
    rw [← smul_comm, show N • x.val = 0 from x.property, smul_zero]⟩

noncomputable def tower74_rep : Field.absoluteGaloisGroup K →* Equiv.Perm ↥(division A.Points N) where
  toFun σ :=
    { toFun := tower74_act A N σ
      invFun := tower74_act A N σ⁻¹
      left_inv := fun x => Subtype.ext (inv_smul_smul σ x.val)
      right_inv := fun x => Subtype.ext (smul_inv_smul σ x.val) }
  map_one' := Equiv.ext fun x => Subtype.ext (one_smul (Field.absoluteGaloisGroup K) x.val)
  map_mul' σ τ := Equiv.ext fun x => Subtype.ext (mul_smul σ τ x.val)

theorem tower74_apply (σ : Field.absoluteGaloisGroup K) (x : ↥(division A.Points N)) :
    (tower74_rep A N σ x).val = σ • x.val := rfl

theorem tower74_ker : (tower74_rep A N).ker = metricLevelStabilizer A N := by
  ext σ
  change tower74_rep A N σ = 1 ↔ _
  constructor
  · intro h x
    rw [← tower74_apply A N σ x, h]
    rfl
  · intro h
    exact Equiv.ext fun x => Subtype.ext (h x)

theorem tower74_open [NumberField K] (analytic : GeometricUniformisation)
    (X : AbelianVariety K) (n : ℕ) [NeZero n] :
    IsOpen ((tower74_rep X n).ker : Set (Field.absoluteGaloisGroup K)) := by
  obtain ⟨ι, u, _⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 X
  let e := (X.divisionEquiv ι u n (Nat.pos_of_ne_zero (NeZero.ne n))).toEquiv
  letI : Finite ↥(division X.Points n) := Finite.of_injective e e.injective
  have eq : (metricLevelStabilizer X n : Set (Field.absoluteGaloisGroup K)) =
      ⋂ x : ↥(division X.Points n), {σ : Field.absoluteGaloisGroup K | σ • x.val = x.val} := by
    ext σ
    rw [Set.mem_iInter]
    rfl
  rw [tower74_ker, eq]
  exact isOpen_iInter_of_finite fun x => X.point_stabilizer_isOpen x.val

end Q473Plus.Effect.RankTables
