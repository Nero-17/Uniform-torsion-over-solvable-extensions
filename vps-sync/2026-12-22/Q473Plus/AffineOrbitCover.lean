import Q473Plus.InvariantLift
import Q473Plus.Cad.InvariantOrbit
namespace Q473Plus
variable {G X Y k : Type} [Group G] [Finite G] [MulAction G X] [Field k] [Algebra ℚ k] [IsAlgClosed k]
def AffineOrbitCover (G k : Type) [Group G] [MulAction G X] [Field k] [Algebra ℚ k] (q : X → Y) : Prop :=
  ∀ y : Y, ∃ (U : Set Y) (_ : y ∈ U) (R : Type) (_ : CommRing R) (_ : Algebra ℚ R)
    (_ : Algebra.FiniteType ℚ R) (σ : G →* (R ≃ₐ[ℚ] R))
    (a : (q ⁻¹' U) ≃ (R →ₐ[ℚ] k)) (b : U ≃ (invariantAlgebra σ →ₐ[ℚ] k)),
    (∀ (x : ↥(q ⁻¹' U)) r, b ⟨q x.val,x.property⟩ r = a x r.val) ∧
    (∀ (x : ↥(q ⁻¹' U)) (g : G), ∃ h : q (g • x.val) ∈ U,
      ∀ r, a ⟨g • x.val,h⟩ r = a x (σ g⁻¹ r))

theorem AffineOrbitCover.orbit {q : X → Y} (h : AffineOrbitCover G k q) :
    Function.Surjective q ∧ ∀ x z, q x = q z ↔ ∃ g : G, g • x = z := by
  constructor
  · intro y
    obtain ⟨U,hy,R,rr,ar,ft,σ,a,b,hq,_⟩ := h y
    obtain ⟨v,hv⟩ := invariant_lift σ (b ⟨y,hy⟩)
    let x := a.symm v
    refine ⟨x.val,?_⟩
    have he : b ⟨q x.val,x.property⟩ = b ⟨y,hy⟩ := by
      apply AlgHom.ext
      intro r
      rw [hq,show a x = v from a.apply_symm_apply _,hv]
    exact congrArg Subtype.val (b.injective he)
  intro x z
  obtain ⟨U,hx,R,rr,ar,ft,σ,a,b,hq,move⟩ := h (q x)
  let u : ↥(q ⁻¹' U) := ⟨x,hx⟩
  constructor
  · intro eq
    let v : ↥(q ⁻¹' U) := ⟨z,show q z ∈ U from eq ▸ hx⟩
    have hbase : (⟨q u.val,u.property⟩ : U) = ⟨q v.val,v.property⟩ := Subtype.ext eq
    obtain ⟨g,hg⟩ := Cad.invariant_orbit σ (a u) (a v) (fun r =>
      (hq u r).symm.trans ((congrArg (fun t => b t r) hbase).trans (hq v r)))
    obtain ⟨hm,he⟩ := move u g⁻¹
    refine ⟨g⁻¹,?_⟩
    have ht : a ⟨g⁻¹ • u.val,hm⟩ = a v := by
      apply AlgHom.ext
      intro r
      rw [he,inv_inv,hg]
    exact congrArg Subtype.val (a.injective ht)
  · rintro ⟨g,rfl⟩
    obtain ⟨hm,he⟩ := move u g
    let v : ↥(q ⁻¹' U) := ⟨g • u.val,hm⟩
    have ht : b ⟨q u.val,u.property⟩ = b ⟨q v.val,v.property⟩ := by
      apply AlgHom.ext
      intro r
      rw [hq,hq,show a v r.val = _ from he r.val,r.property]
    exact congrArg Subtype.val (b.injective ht)
end Q473Plus
