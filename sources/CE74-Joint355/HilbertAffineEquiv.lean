import HilbertAffineImage
import HilbertAffineCoordinates

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry MvPolynomial

theorem hilbert_affine_equiv {K A L : Type} [Field K] [CommRing A] [Algebra K A]
    [Field L] [Algebra K L] {n : ℕ} (x : Fin n → A)
    (full : Algebra.adjoin K (Set.range x) = ⊤)
    (eqns : Finset (MvPolynomial (Fin n) K))
    (presentation : Ideal.span (eqns : Set (MvPolynomial (Fin n) K)) =
      RingHom.ker (aeval (R := K) x)) :
    ∃ E : markedPoints (Spec.map (CommRingCat.ofHom (algebraMap K A))) L ≃
      {z : Fin n → L // ∀ e ∈ eqns, aeval z e = 0},
      ∀ y i, (E y).val i = (Spec.preimage y.val).hom (x i) := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap K A))
  obtain ⟨coord,values,sound⟩ :=
    hilbert_affine_coordinates (L := L) p (𝟙 _) (Category.id_comp _) x full
  have val (y : markedPoints p L) (i : Fin n) :
      coord y i = (Spec.preimage y.val).hom (x i) := by
    simpa using values y i
  let F : markedPoints p L → {z : Fin n → L // ∀ e ∈ eqns, aeval z e = 0} :=
    fun y => ⟨coord y, fun e he => sound y e (by rw [← presentation]; exact Ideal.subset_span he)⟩
  have inj : Function.Injective F := by
    intro y z h
    exact coord.injective (congrArg
      (fun w : {z : Fin n → L // ∀ e ∈ eqns, aeval z e = 0} => w.val) h)
  have onto : Function.Surjective F := by
    intro z
    have ker : RingHom.ker (aeval (R := K) x) ≤ RingHom.ker (aeval (R := K) z.val) := by
      rw [← presentation, Ideal.span_le]
      exact fun e he => RingHom.mem_ker.mpr (z.property e he)
    obtain ⟨y,hy⟩ := hilbert_affine_image x full z.val
      (fun e he => RingHom.mem_ker.mp (ker he))
    exact ⟨y,Subtype.ext (funext fun i => (val y i).trans (hy i))⟩
  exact ⟨Equiv.ofBijective F ⟨inj,onto⟩,val⟩

end Q473Plus.Effect.Payload
