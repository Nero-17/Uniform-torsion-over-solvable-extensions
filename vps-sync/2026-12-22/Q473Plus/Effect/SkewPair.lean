import Q473Plus.Effect.SkewLevel
import Q473Plus.Effect.SkewReduction
namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.Main Q473.ModelBridge Q473.DepthBridge
variable {K : Type} [Field K] {A : AbelianVariety K}
    {R V : Type} [Ring R] [StarRing R] [AddCommGroup V] [Module R V] {L : Subring R}

theorem skew_pair (P : BinaryProduct A A) (N : ℕ) (ident : ↥(groundOrder A) ≃+* ↥L)
    (hs : ∀ z ∈ L, star z ∈ L)
    (D₀ : AddSubgroup (V × ↥(division A.Points N)))
    (onto : ∀ x, ∃ v, (v,x) ∈ D₀)
    (single : ∀ v x y, (v,x) ∈ D₀ → (v,y) ∈ D₀ → x = y)
    (act : ∀ z : L, ∀ v x, (v,x) ∈ D₀ → (z.val • v,groundLevel N ident z x) ∈ D₀) :
    let Z := skewLevel P N ident hs
    let σ := divisionGalois P.variety N
    let D := pairReduction D₀ (divisionPair P.points N)
    (∀ z a x, σ a (Z z x) = Z z (σ a x)) ∧
    (∀ x, ∃ v, (v,x) ∈ D) ∧
    (∀ v x y, (v,x) ∈ D → (v,y) ∈ D → x = y) ∧
    (∀ z : L, ∀ (v : V × V) x, (v,x) ∈ D →
      ((z.val • v.2, -(star z.val • v.1)),Z z x) ∈ D) :=
  ⟨skewLevel_galois P N ident hs,
    pairReduction_onto D₀ _ onto,
    pairReduction_single D₀ _ single,
    pairReduction_skew D₀ _ L hs _ _ act (skewLevel_apply P N ident hs)⟩
end Q473Plus.Effect.RankTables
