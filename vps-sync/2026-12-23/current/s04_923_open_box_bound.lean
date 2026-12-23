import s04_923_specialize_lm
import s04_923_standard_span
import s04_923_standard_box

namespace Q473.CE74.Standard923
open MvPolynomial
open scoped Classical

theorem open_box_bound {R K σ : Type*} [CommRing R] [IsDomain R] [Field K] [Finite σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ R)) (H : Finset (MvPolynomial σ R))
    (hI : ∀ f ∈ H, f ∈ I) (hne : ∀ f ∈ H, f ≠ 0)
    (hp : Q473.StandardBox923.pure (H.image m.degree)) :
    ∃ a : R, a ≠ 0 ∧ ∀ b : R →+* K, b a ≠ 0 →
      let J := Ideal.map (MvPolynomial.map b) I
      Module.Finite K (MvPolynomial σ K ⧸ J) ∧
      Ring.KrullDimLE 0 (MvPolynomial σ K ⧸ J) ∧
      Module.finrank K (MvPolynomial σ K ⧸ J) ≤
        (Q473.StandardBox923.enumerate (H.image m.degree)).card := by
  obtain ⟨a, ha, hall⟩ := specialize_lm (K := K) m I H hI hne
  refine ⟨a, ha, ?_⟩
  intro b hb
  let J := Ideal.map (MvPolynomial.map b) I
  let B := Q473.StandardBox923.enumerate (H.image m.degree)
  let inc : standard m J → ↥B := fun d =>
    ⟨d.val, (Q473.StandardBox923.mem_enumerate _ hp d.val).mpr
      ((hall b hb).2 d.property)⟩
  have hinj : Function.Injective inc := by
    intro x y h
    have hv := congrArg (fun z : ↥B => z.val) h
    exact Subtype.ext hv
  letI : Fintype (standard m J) := Fintype.ofInjective inc hinj
  obtain ⟨hfin, hbound⟩ := standard_bound m J
  letI : Module.Finite K (MvPolynomial σ K ⧸ J) := hfin
  letI : IsArtinianRing (MvPolynomial σ K ⧸ J) := isArtinian_of_tower K inferInstance
  refine ⟨hfin, inferInstance, hbound.trans ?_⟩
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective inc hinj

end Q473.CE74.Standard923
