import Q473Plus.Effect.PowerGrowth
namespace Q473Plus.Effect.Payload
open Filter CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K J : Type} [Field K]
  (π : X ⟶ Spec (CommRingCat.of K)) (D : X.Modules) (U : J → X.Opens) [∀ i, Nonempty (U i)]
  (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
  (hp : ∀ i, genericPoint X ∈ U i) (t : J → X.functionFieldˣ)
  (norm : ∀ i k, (t i : X.functionField) • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      (t k : X.functionField) • D.presheaf.germ _ _ (hp k) (frameOfIso D (U k) (f k)))

def globalDimension (M : X.Modules) :=
  letI := globalScalars π M
  Module.finrank K Γ(M,⊤)

def bigLine : Prop :=
  ∃ d : ℕ, topologicalKrullDim X = d ∧
    ∃ C : ℕ, ∃ᶠ n : ℕ in atTop, n^d ≤ C * globalDimension π
      ((fun M => tensorLine M D)^[n] (SheafOfModules.unit X.ringCatSheaf))

include norm in
theorem big_of_ratios (cover : iSup U = ⊤) {d m : ℕ} (i : J)
    (dim : topologicalKrullDim X = d) (hd : 0 < d) (hm : 0 < m)
    (finite : ∀ n, letI := globalScalars π (linePower D n)
      FiniteDimensional K Γ(linePower D n,⊤))
    (s : Γ(linePower D m,⊤)) (nz : s ≠ 0) (w : Fin d → Γ(linePower D m,⊤))
    (z : Fin d → X.functionField)
    (ratio : ∀ q, (linePower D m).presheaf.germ ⊤ (genericPoint X) trivial (w q) =
      z q • (linePower D m).presheaf.germ ⊤ (genericPoint X) trivial s)
    (hz : letI := baseField π
          AlgebraicIndependent K z) : bigLine π D := by
  letI := baseField π
  obtain ⟨u,hu,can,forms⟩ := generic_forms π D U f hp t norm cover i s nz w z ratio
  refine ⟨d,dim,(m*d)^d,frequently_atTop.mpr ?_⟩
  intro r
  refine ⟨m*(d*r),le_trans (Nat.le_mul_of_pos_left r hd)
    (Nat.le_mul_of_pos_left _ hm),?_⟩
  rw [← power_eq]
  conv_lhs => rw [← mul_assoc,mul_pow]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ r) d).trans
    (power_growth π D U f hp t norm cover i z u hu can forms r hz (finite _)))
end
end Q473Plus.Effect.Payload
