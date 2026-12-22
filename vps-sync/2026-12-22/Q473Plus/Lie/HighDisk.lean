import Q473Plus.Exact.FreeDynkin
import Q473Plus.Lie.PairPrimary
namespace Q473Plus.Lie
open Q473Plus.Exact NormedSpace Filter Topology
variable {p : ℕ} [Fact p.Prime] {A : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]
    [Module.IsTorsionFree ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    [CompleteSpace A] [NonarchimedeanAddGroup A]

theorem high_disk (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (P : Submodule ℤ_[p] A) (fg : P.FG)
    (power : ∀ x ∈ P, ∀ y ∈ P, B x y ∈ scaled (p : ℤ_[p]) 12 P)
    (F : FormalMultilinearSeries ℚ_[p] (A × A) A)
    (hd : dynkinExpansion B F) :
    ∃ I : Type, ∀ x ∈ P, ∀ y ∈ P,
      let a := fun n => F n (fun _ => (x,y))
      Summable a ∧ (∀ n, a n ∈ P) ∧
      ∃ f : I → A, HasSum f (∑' n, a n) ∧
        ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i) := by
  obtain ⟨count,word,hw⟩ := hd
  refine ⟨Σ n, Fin (count n),?_⟩
  intro x hx y hy a
  let f := fun i : Σ n, Fin (count n) => (word i.1 i.2).value B x y
  obtain ⟨hs,hh⟩ := dynkinTail B jac P fg power x y hx hy f Sigma.fst
    (finiteDegree count) (fun i => (word i.1 i.2).value_spec B x y)
  have e (n : ℕ) : a n = ∑' i : Sigma.fst ⁻¹' {n}, f i.val := by
    unfold a
    rw [hw,← (degreeEquiv count n).symm.tsum_eq (fun i => f i.val),tsum_fintype]
    rfl
  have high := hs.tsum_fiberwise Sigma.fst
  rw [← funext e] at high
  refine ⟨high.summable,?_,f,by rwa [high.tsum_eq],hh⟩
  have sub : layer B P 1 ≤ P := by
    rw [layer]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,w,hw,rfl⟩
    obtain ⟨u,hu,e⟩ := power v hv w hw
    exact e ▸ P.smul_mem ((p : ℤ_[p])^12) hu
  intro n
  unfold a
  rw [hw]
  apply P.sum_mem
  intro i _
  obtain ⟨v,hv,w,hw,l,hl,m,j,k,d,hj,hd,hk,hkj,h3,eq,term⟩ := pair_word hx hy (hh ⟨n,i⟩)
  have pos : 0 < (m.map Nat.factorial).prod := by
    clear hj eq
    induction m with
    | nil => simp
    | cons n m ih => exact Nat.mul_pos (Nat.factorial_pos n) ih
  obtain ⟨u,hu⟩ := padicFactor (p := p) d (by rw [eq]; positivity)
  obtain ⟨z,hz,ez⟩ := word_depth p B P jac power hv hw l hl m hj hd hk hkj h3 eq u hu
    (smul_right_injective A (pow_ne_zero _ (NeZero.ne _))) _ term
  change f ⟨n,i⟩ ∈ P
  rw [← ez]
  exact P.smul_mem _ (sub hz)
end Q473Plus.Lie
