import FiberGlue193
import RectangleCover193
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem fiberInverse193 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ {T : Scheme.{0}} (q : T ⟶ B) {κ : Type} (V : κ → T.Opens),
    (∀ t : T, ∃ k, t ∈ V k) →
    let Y : Scheme.{0} := pullback f q
    let g : Y ⟶ X := pullback.fst f q
    let r : Y ⟶ T := pullback.snd f q
    let O : Y.Opens := g ⁻¹ᵁ (⟨(d.ker.support : Set X)ᶜ, d.ker.isClosed_supportSet.isOpen_compl⟩ : X.Opens)
    let W := fun b : ι × κ => g ⁻¹ᵁ (U b.1).1 ⊓ r ⁻¹ᵁ V b.2
    let L := fun b : ι × κ => Y.basicOpen
      ((g.appLE (U b.1).1 (W b) inf_le_left).hom (chart_eval24 i b.1 H))
    ∃ sub : ∀ b, L b ≤ O, ∀ a : Γ(Y,O), ∀ t : ∀ b, Γ(Y,L b),
      (∀ b, (Y.presheaf.map (homOfLE (sub b)).op).hom a * t b = 1) →
      ∃! z : Γ(Y,O), a * z = 1 := by
  intro U H power T q κ V hv Y g r O W L
  obtain ⟨_,sub,cov⟩ := rectangleCover193 d i f N hN F a power g r V hv
  refine ⟨sub,?_⟩
  intro a t ht
  have invUnique {R : Type*} [CommRing R] {x y z : R} (hy : x*y = 1) (hz : x*z = 1) : y = z := by
    calc
      y = y * (x*z) := by rw [hz,mul_one]
      _ = (x*y)*z := by ring
      _ = z := by rw [hy,one_mul]
  have loc (b : ι × κ) (A : Y.Opens) (ha : A ≤ L b) :
      (Y.presheaf.map (homOfLE (ha.trans (sub b))).op).hom a *
        (Y.presheaf.map (homOfLE ha).op).hom (t b) = 1 := by
    have e : Y.presheaf.map (homOfLE (sub b)).op ≫ Y.presheaf.map (homOfLE ha).op =
        Y.presheaf.map (homOfLE (ha.trans (sub b))).op := by
      rw [← Functor.map_comp]
      rfl
    have he := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) a
    rw [← he]
    change (Y.presheaf.map (homOfLE ha).op).hom
      ((Y.presheaf.map (homOfLE (sub b)).op).hom a) * _ = _
    rw [← map_mul, ht b, map_one]
  obtain ⟨z,hz,_⟩ := openGlue135 O L sub cov t (fun b c =>
    invUnique (loc b (L b ⊓ L c) inf_le_left) (loc c (L b ⊓ L c) inf_le_right))
  have h : a*z = 1 := by
    apply openDetect135 O L sub cov
    intro b
    rw [map_mul, hz b, ht b, map_one]
  exact ⟨z,h,fun _ hw => invUnique hw h⟩
end Cartier473
