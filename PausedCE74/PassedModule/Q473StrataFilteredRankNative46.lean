import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
noncomputable def filteredEquivNative46 {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (q : V →ₗ[K] W) (P S : Submodule K V) (hle : S ≤ P)
    (hex : ∀ p ∈ P, ∃ s ∈ S, q s = q p)
    (hu : ∀ x ∈ S, ∀ y ∈ S, q x = q y → x = y) :
    S ≃ₗ[K] P.map q := by
  let f : S →ₗ[K] P.map q := (q.comp S.subtype).codRestrict (P.map q)
    (fun x => ⟨x.val,hle x.property,rfl⟩)
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    apply Subtype.ext
    exact hu x.val x.property y.val y.property (congrArg Subtype.val h)
  · rintro ⟨z,p,hp,rfl⟩
    obtain ⟨s,hs,he⟩ := hex p hp
    exact ⟨⟨s,hs⟩,Subtype.ext he⟩

theorem filteredRankNative46 {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (q : V →ₗ[K] W) (P S : Submodule K V) (hle : S ≤ P)
    (hex : ∀ p ∈ P, ∃ s ∈ S, q s = q p)
    (hu : ∀ x ∈ S, ∀ y ∈ S, q x = q y → x = y) :
    Module.finrank K ↥(P.map q) = Module.finrank K ↥S :=
  (filteredEquivNative46 q P S hle hex hu).finrank_eq.symm

#print axioms filteredRankNative46
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
