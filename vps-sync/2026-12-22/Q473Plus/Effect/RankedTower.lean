import Q473Plus.Effect.BuildTower
import Q473Plus.Effect.DimensionDrop
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K]

structure Ranked (K : Type) [Field K] where
  family : GeometricFamily K
  r : ℕ
  d : ℕ
  base_dim : topologicalKrullDim ↥family.base < d
  fibre_dim : ∀ b ∈ family.base,
    topologicalKrullDim ↥(Subtype.val ⁻¹' family.total : Set ↥(family.π ⁻¹' {b})) < r

def Ranked.rank (A : Ranked K) := (A.r,A.d)

namespace Ranked
variable (A : Ranked K) (V : ∀ i, Set ↥(A.family.powers.W i))

noncomputable def baseChild [IrreducibleSpace A.family.B] (d : ℕ) (eq : A.d = d+1)
    (dim : topologicalKrullDim A.family.B ≤ d)
    (op : IsOpen (V 0)) (ne : (V 0).Nonempty) : Smaller rank A := by
  let W := inv (A.family.powers.q 0) ⁻¹' V 0
  have hn : W.Nonempty := by
    obtain ⟨x,hx⟩ := ne
    refine ⟨A.family.powers.q 0 x,?_⟩
    change inv (A.family.powers.q 0) (A.family.powers.q 0 x) ∈ V 0
    rw [← Scheme.Hom.comp_apply,IsIso.hom_inv_id]; exact hx
  have drop := complement_dim_lt dim (op.preimage (inv (A.family.powers.q 0)).continuous) hn
  refine ⟨⟨A.family.powers.basePart V,A.r,d,?_,?_⟩,?_⟩
  · have h : Topology.IsInducing (Set.inclusion (show A.family.base ∩ Wᶜ ⊆ Wᶜ from Set.inter_subset_right)) := by
      constructor; exact (induced_compose (f := Set.inclusion (show A.family.base ∩ Wᶜ ⊆ Wᶜ from Set.inter_subset_right)) (g := (Subtype.val : ↥(Wᶜ : Set ↥A.family.B) → ↥A.family.B))).symm
    exact lt_of_le_of_lt h.topologicalKrullDim_le drop
  · exact fun b hb => A.fibre_dim b hb.1
  · exact Prod.Lex.right _ (show d < A.d by omega)

noncomputable def fibreChild (r : ℕ) (eq : A.r = r+1) (i d : ℕ)
    (bd : topologicalKrullDim ↥(V i) < d)
    (op : IsOpen (V (i+1))) (proj : V i = A.family.powers.p i '' V (i+1))
    (irr : ∀ b ∈ V i, IrreducibleSpace ↥(A.family.powers.p i ⁻¹' {b}))
    (dim : ∀ b ∈ V i, topologicalKrullDim ↥(A.family.powers.p i ⁻¹' {b}) ≤ r) :
    Smaller rank A := by
  refine ⟨⟨A.family.powers.fibrePart V i,r,d,bd,?_⟩,?_⟩
  · intro b hb
    have := irr b hb
    exact fibre_dim_lt _ (dim b hb) op (proj ▸ (show b ∈ V i from hb))
  · exact Prod.Lex.left _ _ (show r < A.r by omega)

theorem power_split [Smooth A.family.π] [IrreducibleSpace A.family.B]
    (n r d : ℕ) (hr : A.r = r+1) (hd : A.d = d+1)
    (dim : topologicalKrullDim A.family.B ≤ d)
    (U : Set ↥(A.family.powers.W n)) (op : IsOpen U) (ne : U.Nonempty)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ A.family.powers.W n,
      z ≫ A.family.powers.q n ≫ A.family.t = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ U)
    (D : ℕ → ℕ) (bound : ∀ i < n, topologicalKrullDim (A.family.powers.W i) < D i)
    (irr : ∀ i < n, ∀ b, IrreducibleSpace ↥(A.family.powers.p i ⁻¹' {b}))
    (fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(A.family.powers.p i ⁻¹' {b}) ≤ r) :
    ∃ s : Strata (Smaller rank A), ∀ k, A.family.occurs k →
      Represents (fun c : Smaller rank A => c.val.family.occurs) s k := by
  obtain ⟨V,_,ho,proj,rep⟩ := power_decomposition A.family n U op ne avoid
  let base := A.baseChild V d hd dim (ho 0 (Nat.zero_le _)).1 (ho 0 (Nat.zero_le _)).2
  let f := fun i => if h : i < n then
    A.fibreChild V r hr i (D i) (lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) (bound i h))
      (ho _ h).1 (proj i h) (fun b _ => irr i h b) (fun b _ => fib i h b) else base
  refine ⟨.power n base f,rep (fun c : Smaller rank A => c.val.family) base f rfl ?_⟩
  intro i hi
  dsimp only [f]
  rw [dite_eq_left hi]
  rfl
end Ranked
end Q473Plus.Effect.Payload.GeometricFamily
