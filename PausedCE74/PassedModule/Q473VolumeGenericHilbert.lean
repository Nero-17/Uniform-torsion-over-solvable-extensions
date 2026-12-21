import Q473VolumeGenericRestriction
import Q473Plus.Volume.HilbertLoss

open CategoryTheory AlgebraicGeometry Module Filter Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Effect.Payload

theorem volume_generic_hilbert {ι : Type} {r : ℕ} (m : ℕ → ℕ)
    (Y : ∀ k, Resolution ι (m k))
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of ℂ)) (D : X.Modules)
    (tr : letI := baseField π
          Algebra.trdeg ℂ X.functionField = (r+1 : ℕ))
    (e : ∀ k, stalkSpace (linePower D (m k)) (genericPoint X) ≃ₗ[X.functionField] X.functionField)
    (sectionOf : ∀ k, (Y k).regular → Γ(linePower D (m k), ⊤))
    {F : Type} [Field F] [Algebra ℂ F] (P : ℕ → Submodule ℂ F)
    {L : ℕ → Type} [∀ k, AddCommGroup (L k)] [∀ k, Module ℂ (L k)]
    (g : ∀ k, L k →ₗ[ℂ] P k) (hg : ∀ k, Function.Injective (g k))
    (pull : ∀ k, P k →ₗ[ℂ] (Y k).M) (regular : ∀ k t, pull k t ∈ (Y k).regular)
    (incl : F →+* X.functionField) (read : ∀ k, (Y k).M → X.functionField)
    (unit : ℕ → X.functionFieldˣ)
    (compat : ∀ k t, read k (pull k t) = (unit k : X.functionField) * incl t.val)
    {A B : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module ℂ (B k)]
    (H : ∀ k, MemberRestriction (A k) (B k))
    (p : Polynomial ℝ) (hd : p.natDegree ≤ r)
    (hilbert : ∀ᶠ k in atTop, (finrank ℂ (H k).Ample : ℝ) = p.eval (m k : ℝ))
    (growth : ∀ C : ℝ, ∀ N : ℕ, ∃ k ≥ N, 0 < m k ∧
      C < (finrank ℂ (L k) : ℝ) / (m k : ℝ)^r) :
    letI := baseField π
    ∀ germ : ∀ k, (Y k).regular →ₗ[ℂ] X.functionField,
      (∀ k s, germ k s = e k (genericValue (linePower D (m k)) (sectionOf k s))) →
      (∀ k t, germ k ⟨pull k t, regular k t⟩ = read k (pull k t)) →
      ∀ embed : ∀ k, LinearMap.range (germ k) →ₗ[ℂ] B k,
      (∀ k (h : LinearMap.range (germ k)), h.val ≠ 0 → (H k).restrict (embed k h) = 0 →
        IntermediateField.adjoin ℂ
          (Set.range fun t : LinearMap.range (germ k) => t.val / h.val) = ⊤) →
      ratioDimension π D = (r+1 : ℕ) := by
  letI := baseField π
  intro germ eval agree embed generate
  obtain ⟨N, hN⟩ := eventually_atTop.1 hilbert
  obtain ⟨k, hk, pos, large⟩ := growth (∑ i ∈ Finset.range (r+1), |p.coeff i|) N
  have bound : (finrank ℂ (H k).W : ℝ) ≤ p.eval (m k : ℝ) := by
    rw [← hN k hk]
    exact_mod_cast LinearMap.finrank_le_finrank_of_injective (H k).avoid
  have strict := (bound.trans (hilbert_upper_power p hd
    (by exact_mod_cast (show 1 ≤ m k from pos)))).trans_lt
      ((lt_div_iff₀ (by positivity : 0 < (m k : ℝ)^r)).mp large)
  have small : finrank ℂ (H k).W < finrank ℂ (L k) := by exact_mod_cast strict
  exact volume_generic_restriction (Y k) π D pos tr (e k) (sectionOf k) (P k)
    (g k) (hg k) (pull k) (regular k) incl (read k) (unit k) (compat k) small
    (germ k) (eval k) (agree k) ((H k).restrict.comp (embed k)) (generate k)

#print axioms volume_generic_hilbert
end Q473Plus.Effect.Payload
