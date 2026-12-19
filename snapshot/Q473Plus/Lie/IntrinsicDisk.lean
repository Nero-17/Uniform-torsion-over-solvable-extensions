import Q473Plus.Lie.FixedDisk
import Q473Plus.Lie.PullSeries
namespace Q473Plus.Lie
open Q473Plus.Exact NormedSpace
variable {p : ℕ} [Fact p.Prime] {T V : Type} [NormedRing T] [NormedAlgebra ℚ_[p] T]
    [Module ℤ_[p] T] [IsScalarTower ℤ_[p] ℚ_[p] T]
    [Module.IsTorsionFree ℤ_[p] T] [ContinuousSMul ℤ_[p] T]
    [CompleteSpace T] [IsUltrametricDist T]
    [AddCommGroup V] [Module ℤ_[p] V] [Module.Finite ℤ_[p] V] [TopologicalSpace V]
theorem intrinsic_disk
    (A : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (B : T →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] T)
    (br : ∀ x y, B x y = x*y-y*x)
    (ι : V →ₗ[ℤ_[p]] T) (emb : Topology.IsEmbedding ι)
    (rep : ∀ x y, B (ι x) (ι y) = ι (A x y))
    (power : ∀ x y, A x y ∈ scaled (p : ℤ_[p]) 12 ⊤)
    (bound : ∀ x, ‖ι x‖ ≤ ((p : ℝ)⁻¹)^2)
    (small : ∀ x, ι x ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    (ref : FreeLieReferences p) :
    ∃ I J : Type, ∀ x y : V,
      (∃ (z t : V) (f : I → V), exp (ι z) = exp (ι x) * exp (ι y) ∧
        (2 : ℤ_[p]) • t = A x y ∧ HasSum f (z - (x+y) - t) ∧
        ∀ i, higherWord A p (Submodule.span ℤ_[p] {x,y}) 0 (f i)) ∧
      (∃ (z : V) (f : J → V), exp (ι z) = exp (ι x) * exp (ι y) * exp (-ι x) * exp (-ι y) ∧
        HasSum f (z - A x y) ∧
        ∀ i, higherWord A p (Submodule.span ℤ_[p] {x,y}) 0 (f i)) := by
  let P := LinearMap.range ι
  have fg : P.FG := by
    rw [show P = LinearMap.range ι from rfl,← Submodule.map_top]
    exact Module.Finite.fg_top.map _
  have jac (x y z : T) : B x (B y z) = B (B x y) z + B y (B x z) := by
    simp only [br]
    noncomm_ring
  have pow : ∀ a ∈ P, ∀ b ∈ P, B a b ∈ scaled (p : ℤ_[p]) 12 P := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    obtain ⟨c,_,hc⟩ := power a b
    change (p : ℤ_[p])^12 • c = A a b at hc
    refine ⟨ι c,⟨c,rfl⟩,?_⟩
    change (p : ℤ_[p])^12 • ι c = B (ι a) (ι b)
    rw [rep,← hc,map_smul]
  have hr := lt_of_le_of_lt bot_le (Metric.mem_eball.mp (small 0))
  obtain ⟨I,J,disk⟩ := fixed_disk hr B br P fg pow
    (by rintro _ ⟨x,rfl⟩; exact bound x) (by rintro _ ⟨x,rfl⟩; exact small x) ref
  refine ⟨I,J,?_⟩
  intro x y
  obtain ⟨⟨_,t,f,⟨z,rfl⟩,he,ht,hs,hf⟩,⟨_,g,⟨w,rfl⟩,hw,sg,hg⟩⟩ :=
    disk (ι x) ⟨x,rfl⟩ (ι y) ⟨y,rfl⟩
  obtain ⟨u,F,hu,sF,hF⟩ := pull_product A B ι emb.injective rep jac power emb x y z t f ht hs hf
  obtain ⟨G,sG,hG⟩ := pull_commutator A B ι emb.injective rep jac power emb x y w g sg hg
  exact ⟨⟨z,u,F,he,hu,sF,hF⟩,⟨w,G,hw,sG,hG⟩⟩
end Q473Plus.Lie
