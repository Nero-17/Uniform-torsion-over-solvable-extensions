import Q473StrataSameG
import Q473StrataTreeE
import SearchOpenTransfer
import AtlasSourceIntegral

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5000

theorem sameSmoothDenseDimension {k : Type} [Field k] [CharZero k]
    (a : Ranked k) (ha : AtlasLocal a) [IsIntegral a.family.B]
    {m : ℕ} (dense : Dense a.family.base)
    (refs : SchemeCitations)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ n, Tree c.val n)
    (gi : GeometricallyIntegral a.family.π)
    (sd : SmoothOfRelativeDimension m a.family.π)
    (fibre : ∀ x, topologicalKrullDim ↥(a.family.π ⁻¹' {x}) < a.r) :
    (∃ n, Tree a n) ∨
    ∃ (V : a.family.B.Opens) (b : Ranked k), Nonempty V ∧ IsAffineOpen V ∧
      b.family = a.family.rebase V.ι ∧ b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b ∧
      Smooth b.family.t ∧ GeometricallyIntegral b.family.t ∧
      (∃ y, (a.family.rebase V.ι).valid y ∧ a.family.valid (y ≫ V.ι)) ∧ GeometricallyIntegral b.family.π ∧
      SmoothOfRelativeDimension m b.family.π ∧
      (∀ x, topologicalKrullDim ↥(b.family.π ⁻¹' {x}) < b.r) ∧
      (∀ (j : ℕ) (L : Type) [Field L] [Algebra k L],
        IsIntegral (pullback (b.family.powers.q j ≫ b.family.t)
          (Spec.map (CommRingCat.ofHom (algebraMap k L))))) ∧
      Smooth (b.family.π ≫ b.family.t) ∧
      topologicalKrullDim ↥((V : Set ↥a.family.B)ᶜ) < (a.d.pred : ℕ) ∧
      (∀ s : Γ(a.family.B, V), s ≠ 0 →
        topologicalKrullDim ↥((a.family.B.basicOpen s : Set ↥a.family.B)ᶜ) < (a.d.pred : ℕ) ∧
        ∃ p : Strata (Smaller (measure (fun _ : Ranked k => True)) ⟨a,trivial⟩),
          handles ⟨a,trivial⟩ {a.family with base := a.family.base ∩
            (a.family.B.basicOpen s : Set ↥a.family.B)ᶜ} p ∧
          ∀ c ∈ Machine.support p, ∃ n, Tree c.val.val n) ∧
      (∀ n, Tree b n → ∃ q, Tree a (max n q)) := by
  have h := ha.dim
  rw [dense.closure_eq] at h
  let f : a.family.B → ↥(Set.univ : Set ↥a.family.B) := fun x => ⟨x,Set.mem_univ _⟩
  have emb : Topology.IsInducing f := by
    apply Topology.IsInducing.subtypeVal.of_comp_iff.mp
    exact Topology.IsInducing.id
  have hd : topologicalKrullDim a.family.B < a.d :=
    lt_of_le_of_lt emb.topologicalKrullDim_le h
  have nonneg : 0 ≤ topologicalKrullDim a.family.B := by
    unfold topologicalKrullDim
    letI : Nonempty (IrreducibleCloseds ↥a.family.B) :=
      ⟨⟨Set.univ,⟨Set.univ_nonempty,PreirreducibleSpace.isPreirreducible_univ⟩,isClosed_univ⟩⟩
    exact Order.krullDim_nonneg
  have pos : 0 < a.d := by exact_mod_cast lt_of_le_of_lt nonneg hd
  have bd : topologicalKrullDim a.family.B ≤ (a.d.pred : ℕ) := by
    generalize topologicalKrullDim a.family.B = z at hd ⊢
    cases z with
    | bot => exact bot_le
    | coe z =>
      cases z with
      | top => simp at hd
      | coe n =>
        have hn : n < a.d := by exact_mod_cast hd
        exact_mod_cast Nat.le_pred_of_lt hn
  exact sameSmoothPrincipalDimension a ha bd (Nat.pred_lt pos.ne') refs ih gi sd fibre

#print axioms sameSmoothDenseDimension
end Q473Plus.Effect.Payload.GeometricFamily.Ranked


