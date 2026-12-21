import CadGenericMark

namespace Q473Plus.Cad

variable {X Y Ω ι G H : Type} [TopologicalSpace Y] [Field Ω] [Group G] [Group H]

theorem GenericCoordinates.reframe473 {pt : X → Y} {i : ι}
    {f : G →* Frames ι H} (data : GenericCoordinates (Ω := Ω) pt i f)
    (b : ι → H) :
    GenericCoordinates (Ω := Ω) pt i
      ((MulAut.conj (⟨b, 1⟩ : Frames ι H)).toMonoidHom.comp f) := by
  let u : Frames ι H := ⟨b, 1⟩
  let f' := (MulAut.conj u).toMonoidHom.comp f
  have mul (g : G) : f' g * u = u * f g := by
    change u * f g * u⁻¹ * u = u * f g
    rw [inv_mul_cancel_right]
  have perm (g : G) (j : ι) : f' g • j = f g • j := by
    have eq := congrArg (fun v : Frames ι H => v • j) (mul g)
    simp only [mul_smul] at eq
    exact eq
  have stalk (g : G) :
      (frameStalk ι H).act (f' g) i =
        b (f g • i) * (frameStalk ι H).act (f g) i * (b i)⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq).mpr
    have eq := congrArg (fun v => (frameStalk ι H).act v i) (mul g)
    simp only [(frameStalk ι H).mul] at eq
    exact eq
  obtain ⟨R,A,rr,dom,char,ra,alg,ft,v,g,ρ,surj,hc,hd,compat,point⟩ := data
  refine ⟨R,A,rr,dom,char,ra,alg,ft,v,g,(MulAut.conj (b i)).toMonoidHom.comp ρ,
    (MulAut.conj (b i)).surjective.comp surj,hc,hd,compat,?_⟩
  intro L a ha
  obtain ⟨γ,coords,inj,mark,act,rep⟩ := point a ha
  refine ⟨γ,coords,inj,mark,?_,?_⟩
  · intro s j r
    change coords (f' (γ s) • j) r = _
    rw [perm]
    exact act s j r
  · intro s
    change (frameStalk ι H).act (f' (γ s)) i =
      MulAut.conj (b i) (ρ (s.restrictScalars (FractionRing R)))
    rw [stalk, ← rep s]
    exact generic_mark_frame473 (algebraMap R (FractionRing R)) coords inj i
      (fun r => (mark r).trans (ha r)) (s.restrictScalars (FractionRing R))
      (f (γ s)) (act s i) b

end Q473Plus.Cad
