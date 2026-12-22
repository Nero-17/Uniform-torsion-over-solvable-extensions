import Q473Plus.Effect.StepGeometry
import Q473Plus.Effect.DescendOpen
import Q473Plus.Effect.VerifiedCount
import Q473Plus.Effect.RankComplete
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)

open CategoryTheory.Limits
theorem descended_projection (a : Subtype P) [Smooth a.val.family.π]
    [IrreducibleSpace a.val.family.B]
    (n r d : ℕ) (hr : a.val.r = r+1) (hd : a.val.d = d+1)
    (dim : topologicalKrullDim a.val.family.B ≤ d)
    {L : Type} [Field L] (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}}
    (j : Y ⟶ pullback (a.val.family.powers.q n ≫ a.val.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (Z : Set T) (closed : IsClosed Z) (proper : Zᶜ.Nonempty)
    (cover : ∀ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ →
      y (IsLocalRing.closedPoint L) ∈ Z)
    (D : ℕ → ℕ) (bound : ∀ i < n, topologicalKrullDim (a.val.family.powers.W i) < D i)
    (irr : ∀ i < n, ∀ b, IrreducibleSpace ↥(a.val.family.powers.p i ⁻¹' {b}))
    (fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(a.val.family.powers.p i ⁻¹' {b}) ≤ r)
    (baseOK : ∀ V ho hn, P (a.val.baseChild V d hd dim ho hn).val)
    (fibOK : ∀ V i bd ho proj hi hf, i < n →
      P (a.val.fibreChild V r hr i (D i) bd ho proj hi hf).val) :
    ∃ n b f, geometricStep P a (.projection n b f) ∧ Candidate.decreases (measure P) a (.projection n b f) = true := by
  obtain ⟨U,op,ne,avoid⟩ := power_open (a.val.family.powers.q n ≫ a.val.family.t)
    f j p t compat Z closed proper cover
  obtain ⟨V,top,ho,proj,_⟩ := power_decomposition.{0} a.val.family n U op ne avoid
  let base : Smaller (measure P) a :=
    ⟨⟨_,baseOK V (ho 0 (Nat.zero_le _)).1 (ho 0 (Nat.zero_le _)).2⟩,
      (a.val.baseChild V d hd dim (ho 0 (Nat.zero_le _)).1 (ho 0 (Nat.zero_le _)).2).property⟩
  let part : Fin n → Smaller (measure P) a := fun i =>
    let bd : topologicalKrullDim ↥(V i.val) < D i.val :=
      lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) (bound i.val i.isLt)
    let child := a.val.fibreChild V r hr i.val (D i.val) bd (ho _ i.isLt).1 (proj _ i.isLt)
      (fun b _ => irr _ i.isLt b) (fun b _ => fib _ i.isLt b)
    ⟨⟨child.val,fibOK V i.val bd (ho _ i.isLt).1 (proj _ i.isLt)
      (fun b _ => irr _ i.isLt b) (fun b _ => fib _ i.isLt b) i.isLt⟩,child.property⟩
  refine ⟨n,base.val, (fun i => (part i).val),?_,?_⟩
  · refine ⟨V,rfl,fun _ => rfl,?_⟩
    rw [top]
    exact avoid
  · rw [Candidate.decreases,Bool.and_eq_true_iff]
    exact ⟨Candidate.drops_complete (measure P) base.property,
      decide_eq_true (fun i => Candidate.drops_complete (measure P) (part i).property)⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked


