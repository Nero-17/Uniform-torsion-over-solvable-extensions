import Q473Plus.Effect.RankDomain
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K]
namespace Ranked
theorem domain_power (P : Ranked K → Prop) (a : Subtype P) [Smooth a.val.family.π] [IrreducibleSpace a.val.family.B]
    (n r d : ℕ) (hr : a.val.r = r+1) (hd : a.val.d = d+1)
    (dim : topologicalKrullDim a.val.family.B ≤ d)
    (U : Set ↥(a.val.family.powers.W n)) (op : IsOpen U) (ne : U.Nonempty)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W n,
      z ≫ a.val.family.powers.q n ≫ a.val.family.t = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ U)
    (D : ℕ → ℕ) (bound : ∀ i < n, topologicalKrullDim (a.val.family.powers.W i) < D i)
    (irr : ∀ i < n, ∀ b, IrreducibleSpace ↥(a.val.family.powers.p i ⁻¹' {b}))
    (fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(a.val.family.powers.p i ⁻¹' {b}) ≤ r) 
    (closedBase : ∀ V : ∀ i, Set ↥(a.val.family.powers.W i), ∀ op ne,
      P (a.val.baseChild V d hd dim op ne).val)
    (closedFibre : ∀ V : ∀ i, Set ↥(a.val.family.powers.W i), ∀ i < n, ∀ bd op proj irr' dim',
      P (a.val.fibreChild V r hr i (D i) bd op proj irr' dim').val) :
    ∃ s : Strata (Smaller (measure P) a), ∀ k, a.val.family.occurs k →
      Represents (fun c : Smaller (measure P) a => c.val.val.family.occurs) s k := by
  obtain ⟨V,_,ho,proj,rep⟩ := power_decomposition a.val.family n U op ne avoid
  let base := a.val.baseChild V d hd dim (ho 0 (Nat.zero_le _)).1 (ho 0 (Nat.zero_le _)).2
  let f := fun i => if h : i < n then
    a.val.fibreChild V r hr i (D i) (lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) (bound i h))
      (ho _ h).1 (proj i h) (fun b _ => irr i h b) (fun b _ => fib i h b) else base
  apply restrict_power P a n base f (closedBase V _ _)
  · intro i hi
    dsimp only [f]
    rw [dite_eq_left hi]
    exact closedFibre V i hi _ _ _ _ _
  apply rep (fun c : Smaller rank a.val => c.val.family) base f rfl
  intro i hi
  dsimp only [f]
  rw [dite_eq_left hi]
  rfl
end Ranked
end Q473Plus.Effect.Payload.GeometricFamily
