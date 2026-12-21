import Q473Plus.Cad.NumberFieldCad
import Q473Plus.Cad.BettiCharts
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus.Cad
theorem betti_compact_representatives {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C X A : Type} [TopologicalSpace C] [NoetherianSpace C]
    [IrreducibleSpace C] [Group A] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {pt : X → C} {M : X → Subgroup A}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    [IsGalois K k] (charts : BettiCharts p I pt M t K)
    (lang : Uniform) (ht : AlgebraicIndepOn ℚ id t)
    (d : ℕ) (hk : Module.rank (IntermediateField.adjoin ℚ t) K ≤ d) :
    ∃ (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])) (f : G →* A)
      (Z : Set C) (n : ℕ) (R : Set (Subgroup G)), CompactSpace G ∧
      IsClosed Z ∧ Z ≠ univ ∧ R.Finite ∧
      (∀ H ∈ R, IsOpen (H : Set G) ∧ H.index ≤ n) ∧
      (∀ x, pt x ∉ Z → ∃ H ∈ R, ∃ a : A,
        M x = (H.map f).map (MulAut.conj a).toMonoidHom) ∧
      FiniteClasses M {x | pt x ∉ Z} := by
  classical
  have whole : IsIrreducible ((⊤ : Closeds C) : Set C) := by
    change IsIrreducible (Set.univ : Set C)
    exact ⟨Set.univ_nonempty, PreirreducibleSpace.isPreirreducible_univ⟩
  obtain ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,opens,cover⟩ :=
    (charts.toTower.toCharts d hk) ⊤ whole
  obtain ⟨r,hr,n,good,fin⟩ := principal_open_images G dom D hd L hc hs lang t ht K base cover
  obtain ⟨V,hv,⟨z,_,hz⟩,mem⟩ := opens r hr
  have reps : ∀ x, pt x ∉ Vᶜ → ∃ H ∈ L '' {y | base y r ≠ 0}, ∃ a : A,
      M x = (H.map f).map (MulAut.conj a).toMonoidHom := by
    intro x hx
    obtain ⟨h,ne⟩ := mem x ⟨Set.mem_univ _,not_not.mp hx⟩
    exact ⟨_,⟨⟨x,h⟩,ne,rfl⟩,tr ⟨x,h⟩⟩
  refine ⟨G,f,Vᶜ,n,_,compact,hv.isClosed_compl,?_,fin,?_,reps,?_⟩
  · intro e
    exact (show z ∈ Vᶜ by rw [e]; trivial) hz
  · rintro _ ⟨x,hx,rfl⟩
    exact good x hx
  · refine ⟨_,fin.image (fun H => H.map f),fun x hx => ?_⟩
    obtain ⟨H,hH,conj⟩ := reps x hx
    exact ⟨_,⟨H,hH,rfl⟩,conj⟩

end Q473Plus.Cad
