import s04_923_chart_eval
import s04_923_fibre_glue
import s04_923_initial_dim
import s04_923_standard_span

namespace Q473.CE74.StrataImage923

open ChartEval923 MvPolynomial
noncomputable section

variable {R K ι Y T : Type*} [CommRing R] [Field K] [Fintype ι] [Fintype T]
  {σ : ι → Type*} [∀ i, Finite (σ i)]
  (I : ∀ i, Ideal (MvPolynomial (σ i) R))
  (b : Y → R →+* K) (X : Y → Type*)
  (f : ∀ y i, U (b y) I i → X y)

def total (y : Y) (z : Σ i, U (b y) I i) : X y := f y z.1 z.2

def imageEquiv (y : Y) :
    ↥(⋃ i, Set.range (f y i)) ≃ Quotient (Setoid.ker (total I b X f y)) := by
  refine (Set.equivOfEq ?_).trans (Setoid.quotientKerEquivRange (total I b X f y)).symm
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i, z, rfl⟩
    exact ⟨⟨i, z⟩, rfl⟩
  · rintro ⟨⟨i, z⟩, rfl⟩
    exact ⟨i, z, rfl⟩

theorem strata_image_max
    (m : ∀ i, MonomialOrder (σ i)) (t : Y → T)
    (L : T → ∀ i, Ideal (MvPolynomial (σ i) K))
    (E : T → ∀ i, Finset (σ i →₀ ℕ))
    (table : ∀ s i d, d ∈ E s i ↔ monomial d (1 : K) ∉ L s i)
    (fixed : ∀ y i, Q473.CE74.Standard923.initial (m i) (J (b y) I i) = L (t y) i)
    (y : Y) :
    Finite ↥(⋃ i, Set.range (f y i)) ∧
    Nat.card ↥(⋃ i, Set.range (f y i)) ≤ ∑ i, (E (t y) i).card ∧
    (∑ i, (E (t y) i).card) ≤ Finset.univ.sup (fun s => ∑ i, (E s i).card) ∧
    ((∀ x : X y, ∃ i, x ∈ Set.range (f y i)) →
      Finite (X y) ∧ Nat.card (X y) ≤ ∑ i, (E (t y) i).card ∧
      Nat.card (X y) ≤ Finset.univ.sup (fun s => ∑ i, (E s i).card)) := by
  classical
  have std (i : ι) :
      Q473.CE74.Standard923.standard (m i) (J (b y) I i) = (E (t y) i : Set (σ i →₀ ℕ)) := by
    unfold Q473.CE74.Standard923.standard
    rw [fixed y i]
    exact Set.ext fun d => (table (t y) i d).symm
  have fd (i : ι) : Module.Finite K (MvPolynomial (σ i) K ⧸ J (b y) I i) := by
    have hfin : (Q473.CE74.Standard923.standard (m i) (J (b y) I i)).Finite := by
      rw [std i]
      exact Finset.finite_toSet _
    letI := hfin.fintype
    exact (Q473.CE74.Standard923.standard_bound (m i) (J (b y) I i)).1
  have dim (i : ι) : Ring.KrullDimLE 0 (MvPolynomial (σ i) K ⧸ J (b y) I i) := by
    letI := fd i
    letI : IsArtinianRing (MvPolynomial (σ i) K ⧸ J (b y) I i) :=
      IsArtinianRing.of_finite K _
    infer_instance
  have rank (i : ι) :
      Module.finrank K (MvPolynomial (σ i) K ⧸ J (b y) I i) = (E (t y) i).card := by
    letI := fd i
    rw [Q473.InitialDim923.finrank_eq (m i), Q473.InitialDim923.standard_eq,
      std i, Set.ncard_coe_finset]
  obtain ⟨hQ, hbound⟩ := FibreGlue923.glued_bound (b y) I dim
    (Setoid.ker (total I b X f y))
  let e := imageEquiv I b X f y
  have hu := e.finite_iff.mpr hQ
  have hc : Nat.card ↥(⋃ i, Set.range (f y i)) ≤ ∑ i, (E (t y) i).card := by
    rw [Nat.card_congr e]
    exact hbound.trans_eq (Finset.sum_congr rfl fun i _ => rank i)
  have hm : (∑ i, (E (t y) i).card) ≤ Finset.univ.sup (fun s => ∑ i, (E s i).card) :=
    Finset.le_sup (f := fun s => ∑ i, (E s i).card) (Finset.mem_univ (t y))
  refine ⟨hu, hc, hm, fun cover => ?_⟩
  have hall : (⋃ i, Set.range (f y i)) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (cover x)
  let a := (Set.equivOfEq hall).trans (Equiv.Set.univ (X y))
  have hx := (Nat.card_congr a).symm.trans_le hc
  exact ⟨a.finite_iff.mp hu, hx, hx.trans hm⟩

end
end Q473.CE74.StrataImage923
