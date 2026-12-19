import Q473.Division.WeilGalois

/-! Transport of the cyclotomic kernel and of the action on all division
layers through the same algebraic closure isomorphism. -/

noncomputable section
open Q473.Variety IntermediateField
namespace Q473.Division

/-- A finite quotient with open kernel on the target pulls back to a
finite quotient with the same image on the source. -/
theorem proPOver_of_surjective {G D : Type} [Group G] [Group D]
    [TopologicalSpace G] [TopologicalSpace D] {p : ℕ}
    {H N : Subgroup G} {H' N' : Subgroup D} (f : G →* D)
    (hf : Continuous f) (hs : Function.Surjective f)
    (hH : ∀ x, x ∈ H ↔ f x ∈ H') (hN : ∀ x, x ∈ N → f x ∈ N')
    (hpro : ProPOver.{0,0} p H N) : ProPOver.{0,0} p H' N' := by
  let u : H →* H' := (f.comp H.subtype).codRestrict H' (fun x => (hH x.val).mp x.property)
  have hu : Continuous u := (hf.comp continuous_subtype_val).subtype_mk
    (fun x : H => (hH x.val).mp x.property)
  have surj : Function.Surjective u := by
    intro y
    obtain ⟨x, hx⟩ := hs y.val
    exact ⟨⟨x, (hH x).mpr (hx.symm ▸ y.property)⟩, Subtype.ext hx⟩
  intro B _ _ π hop hker
  have hi : N.subgroupOf H ≤ (π.comp u).ker := by
    intro x hx
    exact hker (show u x ∈ N'.subgroupOf H' from hN x.val hx)
  have hp := hpro B (π.comp u) (hop.preimage hu) hi
  have heq : (π.comp u).range = π.range := by
    apply Subgroup.ext
    intro b
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨u x, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := surj y
      exact ⟨x, rfl⟩
  rwa [heq] at hp

variable {K : Type} [Field K] [NumberField K] (H : Subgroup (Field.absoluteGaloisGroup K))
    [NumberField (fixedField H)] (Y : AbelianVariety (fixedField H)) (p : ℕ) [Fact p.Prime]

theorem weilAction_cyclotomic (s : H) :
    s ∈ ((primeCyclotomic K p).comp H.subtype).ker ↔
      weilAction H s ∈ (primeCyclotomic (fixedField H) p).ker := by
  change s.val ∈ (primeCyclotomic K p).ker ↔ _
  rw [mem_ker_primeCyclotomic_iff, mem_ker_primeCyclotomic_iff]
  constructor
  · intro h x hx
    apply (weilClosure H).injective
    rw [weilClosure_action]
    exact h _ (by rw [← map_pow, hx, map_one])
  · intro h y hy
    obtain ⟨x, rfl⟩ := (weilClosure H).surjective y
    have hx : x ^ p = 1 := (weilClosure H).injective (by rw [map_pow, hy, map_one])
    rw [← weilClosure_action, h x hx]

theorem weilAction_division (s : H) :
    s ∈ fixedModelKernel H Y p ↔
      weilAction H s ∈ divisionKernel (torsionAction Y p) := by
  constructor
  · intro hs
    unfold divisionKernel
    refine Subgroup.mem_iInf.mpr (fun n => MonoidHom.mem_ker.mpr ?_)
    apply Equiv.ext
    intro x
    have hx : p^(n+1) • (weilPoints H Y).symm x.val = 0 := by
      rw [← map_nsmul, x.property, map_zero]
    have heq := weilPoints_action H Y s ((weilPoints H Y).symm x.val)
    rw [hs n _ hx, AddEquiv.apply_symm_apply] at heq
    exact Subtype.ext heq.symm
  · intro hs n x hx
    unfold divisionKernel at hs
    have hfix : torsionAction Y p n (weilAction H s) = 1 :=
      MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hs n)
    have hz : p^(n+1) • weilPoints H Y x = 0 := by rw [← map_nsmul, hx, map_zero]
    apply (weilPoints H Y).injective
    rw [weilPoints_action]
    exact congrArg (fun t : Equiv.Perm (geomLayer Y.Points p n) =>
      (t ⟨weilPoints H Y x, hz⟩).val) hfix

theorem rasmussenTamagawa_of_fixed (hc : IsClosed (H : Set (Field.absoluteGaloisGroup K)))
    (hroots : fixedModelKernel H Y p ≤ ((primeCyclotomic K p).comp H.subtype).ker)
    (hpro : ProPOver.{0,0} p ((primeCyclotomic K p).comp H.subtype).ker
      (fixedModelKernel H Y p)) : RasmussenTamagawaCondition Y p := by
  constructor
  · apply IntermediateField.fixedField_le
    intro t ht
    obtain ⟨s, rfl⟩ := weilAction_surjective H hc t
    exact (weilAction_cyclotomic H p s).mp (hroots ((weilAction_division H Y p s).mpr ht))
  · exact proPOver_of_surjective (weilActionHom H) (continuous_weilAction H)
      (weilAction_surjective H hc) (weilAction_cyclotomic H p)
      (fun s => (weilAction_division H Y p s).mp) hpro

end Q473.Division
