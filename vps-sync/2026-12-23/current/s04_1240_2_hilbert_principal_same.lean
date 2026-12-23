import s04_1240_2_hilbert_faithfully_flat
import s04_1240_1_pair_a
import HilbertDivisionLift

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Q473Plus.Effect.Payload
namespace Q473.LocalLaws1240.Torsion

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {K : Type} [Field K] [CharZero K] {S A B : Scheme.{0}} {p : A ⟶ S} {r : B ⟶ S}

private theorem liftGeometric (f : A ⟶ A) [Etale f] [IsFinite f] (hs : Surjective f)
    (L : Type) [Field L] [IsAlgClosed L] (x : Spec (.of L) ⟶ A) :
    ∃ y : Spec (.of L) ⟶ A, y ≫ f = x := by
  obtain ⟨⟨z,a⟩,rfl⟩ := (Scheme.SpecToEquivOfField L A).symm.surjective x
  obtain ⟨y,rfl⟩ := hs.surj z
  algebraize [(f.residueFieldMap y).hom, a.hom]
  let v : A.residueField y →ₐ[A.residueField (f y)] L := IsSepClosed.lift
  have fac : f.residueFieldMap y ≫ CommRingCat.ofHom v.toRingHom = a := by
    ext1
    exact v.comp_algebraMap
  refine ⟨Spec.map (CommRingCat.ofHom v.toRingHom) ≫ A.fromSpecResidueField y, ?_⟩
  simp [Scheme.SpecToEquivOfField, ← fac]

theorem hilbert_principal_same (π : S ⟶ Spec (.of K)) [Smooth π]
    [IsProper p] [Smooth p] [GeometricallyConnected p] [IsSeparated r] [Smooth r]
    (G : Ops p) (N : ℕ) (φ ψ : A ⟶ B)
    [IsFinite (pullback.snd (m G N) G.e)] [Etale (pullback.snd (m G N) G.e)]
    (laws : ∀ (T : Scheme.{0}) (t : T ⟶ S), Laws G t)
    (hψ : ψ ≫ r = p) (fac : m G N ≫ ψ = φ)
    (lam : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      Pt p b ≃ Pt r b)
    (polar : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S)
      (x : Pt p b), x.val ≫ φ = (lam L b (timesPt G x (2*N))).val) :
    (∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S)
      (x : Pt p b), x.val ≫ ψ = (lam L b x).val) ∧ IsIso ψ := by
  obtain ⟨hs, hf, _, he, _, _⟩ := hilbert_faithfully_flat π G N laws
  haveI : IsFinite (m G N) := hf
  haveI : Etale (m G N) := he
  have hm : m G N ≫ p = p := Over.w (overMultiplication G N)
  have point (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S)
      (x : Pt p b) : x.val ≫ ψ = (lam L b x).val := by
    obtain ⟨y,hy⟩ := liftGeometric (m G N) hs L x.val
    have hb : y ≫ p = b := by rw [← hm, ← Category.assoc, hy, x.property]
    let z : Pt p b := ⟨y,hb⟩
    have hz : timesPt G z (2*N) = x := Subtype.ext ((eval G N z).symm.trans hy)
    have h := polar L b z
    rw [hz] at h
    rw [← hy, Category.assoc, fac]
    exact h
  refine ⟨point, ?_⟩
  haveI : IsProper (ψ ≫ r) := by rw [hψ]; infer_instance
  haveI : IsProper ψ := IsProper.of_comp ψ r
  haveI : AlgebraicGeometry.IsReduced A := Q473Plus.Effect.RankTables.smoothReduced (p ≫ π)
  apply Q473.Graph1240.smoothIso ψ (r ≫ π)
  intro L _ _
  have eq : (fun x : Spec (.of L) ⟶ A => x ≫ ψ) =
      ⇑(hilbertFibreAssembly p r (lam L)) := by
    funext x
    exact point L (x ≫ p) ⟨x,rfl⟩
  rw [eq]
  exact (hilbertFibreAssembly p r (lam L)).bijective

end Q473.LocalLaws1240.Torsion
