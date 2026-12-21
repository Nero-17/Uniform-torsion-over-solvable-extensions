import Q473Plus.Cad.BettiCharts
import Q473Plus.Cad.ChartClasses
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus.Cad

theorem betti_cover_common_bound {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C X A : Type} [TopologicalSpace C] [NoetherianSpace C] [Group A]
    {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]
    {pt : X → C} {M : X → Subgroup A}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    [IsGalois K k] {J : Type} [Finite J] (U : J → Set C)
    (cover : ∀ x, ∃ j, pt x ∈ U j)
    (charts : ∀ j, BettiCharts p I (fun x : ↥(pt ⁻¹' U j) => pt x.val)
      (fun x => M x.val) t K)
    (lang : Uniform) (ht : AlgebraicIndepOn ℚ id t)
    (d : ℕ) (hk : Module.rank (IntermediateField.adjoin ℚ t) K ≤ d) :
    ∃ R : Set (Subgroup A), R.Finite ∧ FiniteClasses M univ ∧
      ∀ Y : Set X, ∃ T : Set (Subgroup A), T ⊆ R ∧ T.Finite ∧ T.ncard ≤ R.ncard ∧
        ∀ x ∈ Y, ∃ H ∈ T, ∃ a : A, M x = H.map (MulAut.conj a).toMonoidHom := by
  classical
  have localClasses (j : J) :
      FiniteClasses (fun x : ↥(pt ⁻¹' U j) => M x.val) univ :=
    chart_classes p I (fun x : ↥(pt ⁻¹' U j) => pt x.val)
      (fun x => M x.val) lang t ht K ((charts j).toTower.toCharts d hk)
  unfold FiniteClasses at localClasses
  choose R fin reps using localClasses
  have finiteUnion : (⋃ j, R j).Finite := Set.finite_iUnion fin
  have allReps (x : X) : ∃ H ∈ ⋃ j, R j, ∃ a : A,
      M x = H.map (MulAut.conj a).toMonoidHom := by
    obtain ⟨j,hj⟩ := cover x
    obtain ⟨H,hH,e⟩ := reps j ⟨x,hj⟩ (Set.mem_univ _)
    exact ⟨H,Set.mem_iUnion.mpr ⟨j,hH⟩,e⟩
  refine ⟨_,finiteUnion,⟨_,finiteUnion,fun x _ => allReps x⟩,?_⟩
  intro Y
  let T := {H ∈ ⋃ j, R j | ∃ x ∈ Y, ∃ a : A, M x = H.map (MulAut.conj a).toMonoidHom}
  have sub : T ⊆ ⋃ j, R j := fun _ h => h.1
  refine ⟨T,sub,finiteUnion.subset sub,Set.ncard_le_ncard sub finiteUnion,?_⟩
  intro x hx
  obtain ⟨H,hH,e⟩ := allReps x
  exact ⟨H,⟨hH,x,hx,e⟩,e⟩

end Q473Plus.Cad
