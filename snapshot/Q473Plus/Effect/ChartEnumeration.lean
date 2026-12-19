import Q473Plus.Effect.CertifiedTupleThreshold
import Q473Plus.Effect.AtlasEnumeration
namespace Q473Plus.Effect
open Atlas
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}

def chartExpression (x : Fin n → R) : Formula K (Fin n) → R
  | .coeff a => algebraMap K R a
  | .var i => x i
  | .sub u v => chartExpression x u - chartExpression x v
  | .add u v => chartExpression x u + chartExpression x v
  | .mul u v => chartExpression x u * chartExpression x v

def chartEnum [Encodable K] (x : Fin n → R) (k : ℕ) : R :=
  chartExpression x ((Encodable.decode (α := Formula K (Fin n)) k).getD (.coeff 0))

theorem chartEnum_onto [Encodable K] (x : Fin n → R)
    (full : Algebra.adjoin K (Set.range x) = ⊤) :
    Function.Surjective (chartEnum (K := K) x) := by
  intro y
  have mem : y ∈ Algebra.adjoin K (Set.range x) := by rw [full]; trivial
  have rep : ∃ p : Formula K (Fin n), chartExpression x p = y := by
    induction mem using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact ⟨.var i,rfl⟩
    | algebraMap a => exact ⟨.coeff a,rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨u,rfl⟩ := ha
      obtain ⟨v,rfl⟩ := hb
      exact ⟨.add u v,rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨u,rfl⟩ := ha
      obtain ⟨v,rfl⟩ := hb
      exact ⟨.mul u v,rfl⟩
  obtain ⟨p,rfl⟩ := rep
  exact ⟨Encodable.encode p,by simp [chartEnum]⟩

theorem chart_finite (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤) :
    Algebra.FiniteType K R := by
  classical
  exact ⟨Finset.univ.image x,by simpa using full⟩
end Q473Plus.Effect
