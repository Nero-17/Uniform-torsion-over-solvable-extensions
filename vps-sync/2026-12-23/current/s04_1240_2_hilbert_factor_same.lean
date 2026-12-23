import s04_1240_2_hilbert_fiber_polarization
import s04_1240_2_hilbert_translation_equalizes
import s04_1240_2_hilbert_faithfully_flat

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473.LocalLaws1240.Torsion

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {K : Type} [Field K] {S A B : Scheme.{0}} {p : A ⟶ S} {r : B ⟶ S}

theorem hilbert_factor_same (π : S ⟶ Spec (CommRingCat.of K)) [Smooth π]
    [IsProper p] [Smooth p] [GeometricallyConnected p] [IsSeparated r]
    (G : Ops p) (H : Ops r) (N : ℕ) (φ : A ⟶ B)
    [IsFinite (pullback.snd (m G N) G.e)] [Etale (pullback.snd (m G N) G.e)]
    (lawsG : ∀ (T : Scheme.{0}) (t : T ⟶ S), Laws G t)
    (lawsH : ∀ (T : Scheme.{0}) (t : T ⟶ S), Laws H t)
    (hφ : φ ≫ r = p)
    (hadd : G.M ≫ φ = Translation.pairMap φ hφ ≫ H.M)
    (polar : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      ∃ lam : Pt p b → Pt r b, lam (unitPt G b) = unitPt H b ∧
        ∀ x : Pt p b, x.val ≫ φ = (lam (timesPt G x (2*N))).val) :
    (∃! ψ : Over.mk p ⟶ Over.mk r, ψ.left ≫ r = p ∧ m G N ≫ ψ.left = φ) ∧
    (∃! ψ : A ⟶ B, ψ ≫ r = p ∧ m G N ≫ ψ = φ) := by
  haveI : AlgebraicGeometry.IsReduced S := Q473Plus.Effect.RankTables.smoothReduced π
  have hker := (fiber_polarization G H N φ hφ polar).1
  have hpair := Translation.translation_equalizes G H φ hφ lawsG lawsH hadd N hker
  let q := overMultiplication G N
  let e : Over.mk p ⟶ Over.mk r := Over.homMk φ hφ
  haveI : EffectiveEpi q := (hilbert_faithfully_flat π G N lawsG).2.2.2.2.1
  have rel : ∀ {Z : Over S} (a b : Z ⟶ Over.mk p), a ≫ q = b ≫ q → a ≫ e = b ≫ e := by
    intro Z a b hab
    have h : a.left ≫ m G N = b.left ≫ m G N :=
      congrArg (fun t : Z ⟶ Over.mk p => t.left) hab
    apply Over.OverMorphism.ext
    change a.left ≫ φ = b.left ≫ φ
    simpa only [← Category.assoc, pullback.lift_fst, pullback.lift_snd] using
      congrArg (fun w => pullback.lift a.left b.left h ≫ w) hpair
  let ψ := EffectiveEpi.desc q e rel
  have fac : m G N ≫ ψ.left = φ :=
    congrArg (fun t : Over.mk p ⟶ Over.mk r => t.left) (EffectiveEpi.fac q e rel)
  have unique (v : Over.mk p ⟶ Over.mk r) (hv : m G N ≫ v.left = φ) : v = ψ :=
    EffectiveEpi.uniq q e rel v (Over.OverMorphism.ext hv)
  refine ⟨⟨ψ, ⟨Over.w ψ, fac⟩, fun v hv => unique v hv.2⟩,
    ⟨ψ.left, ⟨Over.w ψ, fac⟩, ?_⟩⟩
  intro v hv
  exact congrArg (fun t : Over.mk p ⟶ Over.mk r => t.left)
    (unique (Over.homMk v hv.1) hv.2)

#print axioms hilbert_factor_same
end Q473.LocalLaws1240.Torsion
