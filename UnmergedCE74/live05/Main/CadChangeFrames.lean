import Q473Plus.Cad.BettiCharts

namespace Q473Plus.Cad
open Set TopologicalSpace

theorem BettiCharts.change_frames
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C X : Type} [TopologicalSpace C] [NoetherianSpace C]
    {A : Type} [Group A] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {pt : X → C} {M N : X → Subgroup A}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (charts : BettiCharts p I pt M t K)
    (frames : ∀ x, ∃ b : A, N x = (M x).map (MulAut.conj b).toMonoidHom) :
    BettiCharts p I pt N t K := by
  intro Z hz
  obtain ⟨U,R,cr,dom,count,G,cg,D,f,L,base,hD,hL,cover,images,opens,towers⟩ :=
    charts Z hz
  refine ⟨U,R,cr,dom,count,G,cg,D,f,L,base,hD,hL,cover,?_,opens,towers⟩
  intro x
  obtain ⟨a,ha⟩ := images x
  obtain ⟨b,hb⟩ := frames x.val
  refine ⟨b * a, ?_⟩
  have comp : (MulAut.conj b).toMonoidHom.comp (MulAut.conj a).toMonoidHom =
      (MulAut.conj (b * a)).toMonoidHom := by
    ext y
    simp [MulAut.conj_apply, mul_assoc]
  rw [hb, ha, Subgroup.map_map, comp]

end Q473Plus.Cad
