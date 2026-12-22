import Q473Plus.Effect.PolarReflection
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.PrimeBridge
variable {K : Type} [Field K] [NumberField K] {D : Type} [AddCommGroup D]

theorem geometric_hom_cancel (analytic : GeometricUniformisation) (A : AbelianVariety K)
    {n : ℕ} (hn : 0 < n) (f g : A.Points →+ D)
    (eq : ∀ x, n • f x = n • g x) : f = g := by
  obtain ⟨ι,e,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 A
  ext x
  obtain ⟨y,rfl⟩ := A.divisible_of_uniformisation ι e n hn x
  exact (map_nsmul f n y).trans ((eq y).trans (map_nsmul g n y).symm)

theorem projective_polar_cancel (analytic : GeometricUniformisation) (A : AbelianVariety K)
    {E : Type} [Ring E] [StarRing E]
    (identify : E ≃+* ↥(geometricEndRing A))
    (μ : A.Points →+ D) (dual : ↥(geometricEndRing A) → D → D)
    (adj : ∀ f x, dual (identify f) (μ x) = μ ((identify (star f)).val x))
    (B C : E) (u : (↥(geometricEndRing A))ˣ)
    {N : ℕ} (hn : 0 < N)
    (eq : ∀ x, (2*N) • μ ((identify B).val x) =
      (2*N) • dual u.val (μ ((identify C).val (u.val.val x)))) :
    ∀ x, μ ((identify B).val x) = dual u.val (μ ((identify C).val (u.val.val x))) := by
  obtain ⟨z,hz⟩ := identify.surjective u.val
  have aux (x : A.Points) : dual u.val (μ x) = μ ((identify (star z)).val x) :=
    (congrArg (fun r => dual r (μ x)) hz.symm).trans (adj z x)
  have h := geometric_hom_cancel analytic A (show 0 < 2*N by omega)
    (μ.comp (identify B).val)
    (μ.comp ((identify (star z)).val.comp ((identify C).val.comp u.val.val)))
    (fun x => (eq x).trans (congrArg (fun y : D => (2*N) • y) (aux _)))
  intro x
  rw [aux]
  exact DFunLike.congr_fun h x
end Q473Plus.Effect.RankTables
