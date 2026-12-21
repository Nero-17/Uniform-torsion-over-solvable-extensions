import Legendre473SecantTwoProjections

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

private theorem chartSpecBase473 {A K : Type} [CommRing A] [CommRing K]
    [Algebra ℚ A] [Algebra ℚ K] (p : A →ₐ[ℚ] K) :
    Spec.map (CommRingCat.ofHom p.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℚ A)) =
    Spec.map (CommRingCat.ofHom (algebraMap ℚ K)) := by
  have h : CommRingCat.ofHom (algebraMap ℚ A) ≫ CommRingCat.ofHom p.toRingHom =
      CommRingCat.ofHom (algebraMap ℚ K) := by
    ext x
    exact p.commutes x
  rw [← Spec.map_comp, h]

variable {K : Type} [Field K] [Algebra ℚ K] {b c : Bool}

theorem chartPairBaseCompat473 (p : Chart b →ₐ[ℚ] K) (q : Chart c →ₐ[ℚ] K) :
    Spec.map (CommRingCat.ofHom p.toRingHom) ≫ chartPairBase b =
      Spec.map (CommRingCat.ofHom q.toRingHom) ≫ chartPairBase c :=
  (chartSpecBase473 p).trans (chartSpecBase473 q).symm

def chartPairFieldPoint473 (p : Chart b →ₐ[ℚ] K) (q : Chart c →ₐ[ℚ] K) :
    Spec (.of K) ⟶ pullback (chartPairBase b) (chartPairBase c) :=
  pullback.lift _ _ (chartPairBaseCompat473 p q)

theorem chartPairUniqueLift473 (p : Chart b →ₐ[ℚ] K) (q : Chart c →ₐ[ℚ] K) :
    ∃ i, ∃! a : Spec (.of K) ⟶ (chartPairPullbackCover b c).X i,
      a ≫ (chartPairPullbackCover b c).f i = chartPairFieldPoint473 p q := by
  obtain ⟨i, a, hl, hr⟩ := secantTwoProjections473 b c (K := K)
    (Spec.map (CommRingCat.ofHom p.toRingHom))
    (Spec.map (CommRingCat.ofHom q.toRingHom)) (chartPairBaseCompat473 p q)
  have ha : a ≫ (chartPairSecantCover b c).f i ≫ (chartPairIso b c).inv =
      chartPairFieldPoint473 p q := by
    unfold chartPairFieldPoint473
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact hl
    · rw [pullback.lift_snd]
      exact hr
  refine ⟨i, a, ha, ?_⟩
  intro a' ha'
  exact (cancel_mono ((chartPairPullbackCover b c).f i)).mp (ha'.trans ha.symm)

end Q473.Legendre473
