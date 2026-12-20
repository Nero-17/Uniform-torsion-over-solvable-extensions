import Q473Plus.Lie.RawTree
import Q473Plus.Lie.IntegralTree

namespace Q473Plus.Lie.Greenberg.RawOps
open ApproxTree MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {C W D σ : Type} [Encodable C] [Encodable W] [Finite σ]
    [DecidableEq (MvPolynomial σ ℤ)]
    {o : RawOps C} {e : C → MvPolynomial σ ℤ} {decode : W → D}
    {test : List C → C → W → Bool}
    {good : Finset (MvPolynomial σ ℤ) → MvPolynomial σ ℤ → D → Bool}

theorem finite_lift_terminates (h : o.Models e)
    (ht : ∀ F q d, test F q d = true ↔ good (inputs e F) (e q) (decode d) = true)
    (hw : ∀ F q d, good F q d = true → ∃ w, decode w = d)
    (base : List C)
    (gen : ∀ F : Finset (MvPolynomial σ ℤ), inputs e base ⊆ F →
      (rational (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) F).IsPrime →
      ∃ q d, algebraMap _ (MvPolynomial σ ℚ) q ∉
        rational (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) F ∧ good F q d = true) :
    ∃ u, o.verify test (o.nat 1) base u = true := by
  obtain ⟨v,hv⟩ := integral_tree good 1 (inputs e base) (fun F sub hp _ => gen F sub hp)
  obtain ⟨u,hu⟩ := lift_verified h hw _ _ _ hv
  refine ⟨u,(verify_spec h ht _ _ _).mpr ?_⟩
  rw [hu,h.nat,Nat.cast_one]
  exact hv

def liftPrecision (o : RawOps C) (test : List C → C → W → Bool) (base : List C)
    (ex : ∃ u, o.verify test (o.nat 1) base u = true) : ℕ :=
  threshold (o.search test (o.nat 1) base ex).val

theorem liftPrecision_checked (h : o.Models e)
    (ht : ∀ F q d, test F q d = true ↔ good (inputs e F) (e q) (decode d) = true)
    (base : List C) (ex : ∃ u, o.verify test (o.nat 1) base u = true) :
    0 < liftPrecision o test base ex ∧
    ∃ T, check good 1 (inputs e base) T = true ∧
      threshold T = liftPrecision o test base ex := by
  let u := o.search test (o.nat 1) base ex
  have hv := (verify_spec h ht _ _ _).mp u.property
  rw [h.nat,Nat.cast_one] at hv
  exact ⟨positive u.val,_,hv,cost_eq e decode u.val⟩

end Q473Plus.Lie.Greenberg.RawOps
