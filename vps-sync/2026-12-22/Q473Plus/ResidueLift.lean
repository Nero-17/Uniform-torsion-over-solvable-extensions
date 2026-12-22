import Q473Plus.BaseChange

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety Matrix
noncomputable section

variable {R U V W : Type} [CommRing R] [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq U] [DecidableEq V] [DecidableEq W]

def joinResidueColumns (A : Matrix W U R) (B : Matrix W V R) : Matrix W (U ⊕ V) R :=
  Matrix.of fun i => Sum.elim (A i) (B i)

theorem joinResidueColumns_intertwine {A : Matrix W U R} {B : Matrix W V R}
    {u : Matrix.GeneralLinearGroup U R} {v : Matrix.GeneralLinearGroup V R}
    {w : Matrix.GeneralLinearGroup W R}
    (ha : A * u.val = w.val * A) (hb : B * v.val = w.val * B) :
    joinResidueColumns A B * (addBlock u v).val = w.val * joinResidueColumns A B := by
  ext i j
  cases j with
  | inl j =>
    simpa [Matrix.mul_apply,Fintype.sum_sum_type,joinResidueColumns,addBlock]
      using congrFun (congrFun ha i) j
  | inr j =>
    simpa [Matrix.mul_apply,Fintype.sum_sum_type,joinResidueColumns,addBlock]
      using congrFun (congrFun hb i) j

variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]
local notation "Columns" => Matrix (FourPairs (Fin (2*g))) (Fin (2*g)) ℤ_[p]

def fourPairColumns (A B : Fin 4 → Columns) :=
  joinResidueColumns (A 0) (joinResidueColumns (B 0)
    (joinResidueColumns (joinResidueColumns (A 1) (B 1))
      (joinResidueColumns (joinResidueColumns (A 2) (B 2))
        (joinResidueColumns (A 3) (B 3)))))

theorem residue_lift_of_columns (analytic : GeometricUniformisation) (i : Member g d)
    (dual : Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {k : Type} [Field k] [NumberField k] [Algebra k i.K]
    (τ : (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) →* Ambient)
    (A B : Fin 4 → Columns) (basis : IsUnit (fourPairColumns A B))
    (original : ∀ (s : Gal i.K) j, A j * (tateRep analytic p i s).val =
      (τ (residueRestriction k i.K s)).val * A j)
    (adjoint : ∀ (s : Gal i.K) j, B j * (dual s).val =
      (τ (residueRestriction k i.K s)).val * B j) :
    ∃ (f : i.K →ₐ[k] AlgebraicClosure k)
      (a : AlgebraicClosure i.K ≃+* AlgebraicClosure k) (b : Ambient),
      (∀ z, a (algebraMap i.K _ z) = f z) ∧
      ∀ (s : AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K)
        (v : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k),
        (∀ z, a (s z) = v (a z)) → b * zarhinRep analytic i dual s = τ v * b := by
  let w := residueEmbeddingPair k i.K
  refine ⟨w.val.1,w.val.2,basis.unit,w.property,?_⟩
  intro s v h
  rw [← residueRestriction_unique k i.K s v h]
  apply Units.ext
  change (basis.unit : Ambient).val * (zarhinRep analytic i dual s).val =
    (τ (residueRestriction k i.K s)).val * (basis.unit : Ambient).val
  rw [basis.unit_spec]
  have pair (j : Fin 4) := joinResidueColumns_intertwine (original s j) (adjoint s j)
  exact joinResidueColumns_intertwine (original s 0)
    (joinResidueColumns_intertwine (adjoint s 0)
      (joinResidueColumns_intertwine (pair 1) (joinResidueColumns_intertwine (pair 2) (pair 3))))

end
end Q473Plus


