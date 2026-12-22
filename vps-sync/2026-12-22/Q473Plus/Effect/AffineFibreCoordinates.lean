import Q473Plus.Effect.OpenChart
import Q473Plus.Effect.GeometricFamily
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

theorem fibre_coordinates (F : GeometricFamily K) {b : Spec (CommRingCat.of K) ⟶ F.B}
    (hb : F.valid b) (j : Spec (CommRingCat.of R) ⟶ F.X) [IsOpenImmersion j]
    (base : j ≫ (F.π ≫ F.t) = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (w : R) (onPatch : ∀ y : F.points b, y.val (IsLocalRing.closedPoint K) ∈ patchOpen j w)
    {n : ℕ} (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤) :
    ∃ e : F.points b ↪ (Fin n → K), ∀ y, ∀ f ∈ RingHom.ker (aeval (R := K) x),
      aeval (e y) f = 0 := by
  have fac (y : F.points b) : ∃ v : R →ₐ[K] K,
      Spec.map (CommRingCat.ofHom v.toRingHom) ≫ j = y.val ∧ v w ≠ 0 := by
    apply patch_factor (F.π ≫ F.t) j base y.val _ w (onPatch y)
    rw [← Category.assoc,y.property.1,hb.1]
    exact (Spec.map_id _).symm
  choose v hv using fac
  have ev (y : F.points b) : aeval (R := K) (fun i => v y (x i)) =
      (v y).comp (aeval x) := by ext; simp
  let E := fun y : F.points b => fun i => v y (x i)
  have inj : Function.Injective E := by
    intro y z he
    have eq : (v y).comp (aeval x) = (v z).comp (aeval x) := by
      rw [← ev,← ev]
      exact congrArg (fun a : Fin n → K => aeval (R := K) a) he
    have h : v y = v z := by
      apply AlgHom.ext
      intro r
      rw [Algebra.adjoin_range_eq_range_aeval] at full
      have hr : r ∈ (aeval (R := K) x).range := by rw [full]; trivial
      obtain ⟨f,rfl⟩ := hr
      exact DFunLike.congr_fun eq f
    apply Subtype.ext
    exact (hv y).1.symm.trans (by rw [h]; exact (hv z).1)
  refine ⟨⟨E,inj⟩,?_⟩
  intro y f hf
  change aeval (R := K) (fun i => v y (x i)) f = 0
  rw [ev,AlgHom.comp_apply,show aeval (R := K) x f = 0 from hf,map_zero]
open CategoryTheory.Limits
theorem pullback_fibre_coordinates (F : GeometricFamily K)
    (b : Spec (CommRingCat.of K) ⟶ F.B)
    (j : Spec (CommRingCat.of R) ⟶ pullback F.π b) [IsOpenImmersion j]
    (base : j ≫ pullback.snd F.π b = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (w : R) (onPatch : ∀ y : F.points b,
       (pullback.lift y.val (𝟙 _) (y.property.1.trans (Category.id_comp b).symm) :
         Spec (CommRingCat.of K) ⟶ pullback F.π b) (IsLocalRing.closedPoint K) ∈ patchOpen j w)
    {n : ℕ} (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤) :
    ∃ e : F.points b ↪ (Fin n → K), ∀ y, ∀ f ∈ RingHom.ker (aeval (R := K) x),
      aeval (e y) f = 0 := by
  let G : GeometricFamily K := ⟨pullback F.π b,Spec (CommRingCat.of K),
    pullback.snd F.π b,𝟙 _,Set.univ,patchOpen j w⟩
  let u : Spec (CommRingCat.of K) ⟶ G.B := 𝟙 _
  have valid : G.valid u := ⟨Category.id_comp _,Set.mem_univ _⟩
  let lift : F.points b → G.points u := fun y =>
    ⟨pullback.lift y.val (𝟙 _) (y.property.1.trans (Category.id_comp b).symm),
     pullback.lift_snd _ _ _,onPatch y⟩
  have inj : Function.Injective lift := by
    intro y z eq
    apply Subtype.ext
    have e := congrArg (fun a : G.points u => a.val ≫ pullback.fst F.π b) eq
    simpa only [lift,pullback.lift_fst] using e
  have comp : j ≫ (G.π ≫ G.t) = Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
    change j ≫ (pullback.snd F.π b ≫ 𝟙 _) = _
    rw [Category.comp_id,base]
  obtain ⟨e,he⟩ := fibre_coordinates G valid j comp w (fun y => y.property.2) x full
  exact ⟨(⟨lift,inj⟩ : F.points b ↪ G.points u).trans e,fun y => he (lift y)⟩
end Q473Plus.Effect.Payload.GeometricFamily
