import NumericScalar
import Q473Plus.Effect.CoordinateCut
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {K R Ω I : Type} [Field K] [CommRing R] [Algebra K R] [Field Ω] [Algebra K Ω]
  {T : Scheme.{0}} [IsIntegral T] (g : T ⟶ projective I)
  (u : Spec (CommRingCat.of R) ⟶ T) (v : R →ₐ[K] Ω)

theorem numericOverlap (k i : live g) (hk : ⊤ ≤ u ⁻¹ᵁ projectiveOpen g k)
    (nz : v (chartScalar u hk (allRatio g i.val k)) ≠ 0) :
    chartPoint u v (IsLocalRing.closedPoint Ω) ∈ projectiveOpen g i := by
  let y := chartPoint u v
  let s := allRatio g i.val k
  have h := in_chart u v hk
  have he : y ⁻¹ᵁ T.basicOpen s = PrimeSpectrum.basicOpen (chartScalar y h s) := by
    unfold chartScalar
    rw [Scheme.preimage_basicOpen,← basicOpen_eq_of_affine']
    unfold Scheme.Hom.appLE
    rw [ConcreteCategory.comp_apply,Scheme.basicOpen_res]
    simp
  have hv : chartScalar y h s = v (chartScalar u hk s) := affine_value u v hk s
  have mem : IsLocalRing.closedPoint Ω ∈ y ⁻¹ᵁ T.basicOpen s := by
    rw [he,hv]
    change v (chartScalar u hk s) ∉ nonunits Ω
    exact fun h' => h' (isUnit_iff_ne_zero.mpr nz)
  unfold s allRatio at mem
  rw [← Scheme.preimage_basicOpen,← coord_cut] at mem
  exact mem.2

theorem numericTransport {V : T.Opens} {y z : Spec (CommRingCat.of Ω) ⟶ T} (eq : y = z)
    (hy : ⊤ ≤ y ⁻¹ᵁ V) (hz : ⊤ ≤ z ⁻¹ᵁ V) (s : Γ(T,V)) :
    chartScalar y hy s = chartScalar z hz s := by subst z; rfl

set_option backward.isDefEq.respectTransparency false in
theorem numericCrossForward (k i : live g) (hk : ⊤ ≤ u ⁻¹ᵁ projectiveOpen g k)
    (av : IsAffineOpen (projectiveOpen g i)) [Algebra K Γ(T,projectiveOpen g i)]
    (w : Γ(T,projectiveOpen g i) →ₐ[K] Ω) (eq : chartPoint u v = chartPoint av.fromSpec w)
    (b : I) :
    v (chartScalar u hk (allRatio g i.val k)) * w (allRatio g b i) =
      v (chartScalar u hk (allRatio g b k)) := by
  have hi := in_chart av.fromSpec w av.fromSpec_preimage_self.ge
  have hj : ⊤ ≤ (chartPoint u v) ⁻¹ᵁ projectiveOpen g i := by rw [eq]; exact hi
  have H := numericScalarRatio g (chartPoint u v) b i k hj (in_chart u v hk)
  have aux (a : Γ(T,projectiveOpen g k)) :
      chartScalar (chartPoint u v) (in_chart u v hk) a = v (chartScalar u hk a) :=
    affine_value u v hk a
  have hw (a : Γ(T,projectiveOpen g i)) :
      chartScalar (chartPoint av.fromSpec w) hi a = w a :=
    (affine_value av.fromSpec w av.fromSpec_preimage_self.ge a).trans
      (congrArg w (numericSpecScalar av a))
  rw [aux,aux,numericTransport eq hj hi,hw] at H
  exact H
end Q473Plus.Effect.Payload
