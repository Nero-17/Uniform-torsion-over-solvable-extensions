import Q473Plus.Effect.OrbitQuery
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Nullstellensatz
namespace Q473Plus.Effect.Atlas.Query
set_option linter.style.haveILetI false
open MvPolynomial PrimeSpectrum Topology
noncomputable section
variable {K I Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}
def evalPoint (K : Type) [Field K] [Algebra K Ω] (x : I → Ω) :
    PrimeSpectrum (MvPolynomial I K) := ⟨RingHom.ker (aeval (R := K) x).toRingHom, RingHom.ker_isPrime _⟩

def forgetVars (K I : Type) [Field K] (n : ℕ) :
    MvPolynomial I K →+* MvPolynomial (Fin n ⊕ I) K := (MvPolynomial.rename Sum.inr).toRingHom

lemma forget_fp [Finite I] : (forgetVars K I n).FinitePresentation := by
  apply RingHom.FinitePresentation.of_finiteType.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K (MvPolynomial I K))
  have h : (forgetVars K I n).comp (algebraMap K (MvPolynomial I K)) =
      algebraMap K (MvPolynomial (Fin n ⊕ I) K) := by
    exact (MvPolynomial.rename (R := K) (Sum.inr : I → Fin n ⊕ I)).comp_algebraMap
  rw [h]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

lemma forget_point (x : I → Ω) (y : Fin n → Ω) :
    comap (forgetVars K I n) (evalPoint K (Sum.elim y x)) = evalPoint K x := by
  have h : (aeval (R := K) (Sum.elim y x)).comp (MvPolynomial.rename Sum.inr) = aeval x := by
    ext i
    simp
  apply PrimeSpectrum.ext
  change RingHom.ker ((aeval (R := K) (Sum.elim y x)).comp (MvPolynomial.rename Sum.inr)).toRingHom = _
  rw [h]
  rfl

def fibrePoly (p : Ideal (MvPolynomial I K)) [p.IsPrime] :
    MvPolynomial (Fin n ⊕ I) K →+* MvPolynomial (Fin n) p.ResidueField :=
  (MvPolynomial.map (algebraMap _ p.ResidueField)).comp (sumAlgEquiv K (Fin n) I).toRingEquiv.toRingHom

set_option maxHeartbeats 1000000 in
lemma lift_point [IsAlgClosed Ω] (x : I → Ω)
    (q : PrimeSpectrum (MvPolynomial (Fin n ⊕ I) K))
    (hq : comap (forgetVars K I n) q = evalPoint K x)
    (f : MvPolynomial (Fin n ⊕ I) K) (hf : f ∉ q.asIdeal) :
    ∃ y : Fin n → Ω, q.asIdeal ≤ (evalPoint K (Sum.elim y x)).asIdeal ∧
      f ∉ (evalPoint K (Sum.elim y x)).asIdeal := by
  let p := (evalPoint K x).asIdeal
  let φ := (aeval (R := K) x).toRingHom
  have good : p.primeCompl ≤ (IsUnit.submonoid Ω).comap φ := by
    intro a ha
    exact isUnit_iff_ne_zero.mpr (show φ a ≠ 0 from ha)
  letI : Algebra p.ResidueField Ω := (Ideal.ResidueField.lift p φ le_rfl good).toAlgebra
  have hx (a : MvPolynomial I K) :
      algebraMap p.ResidueField Ω (algebraMap _ p.ResidueField a) = aeval x a :=
    Ideal.ResidueField.lift_algebraMap p φ le_rfl good a
  let ψ := Ideal.ResidueField.map p q.asIdeal (forgetVars K I n) (congrArg asIdeal hq.symm)
  letI : Algebra p.ResidueField q.asIdeal.ResidueField := ψ.toAlgebra
  let z := fun i : Fin n => algebraMap (MvPolynomial (Fin n ⊕ I) K) q.asIdeal.ResidueField (X (.inl i))
  let g := fibrePoly (n := n) p
  have hq' (a : MvPolynomial I K) :
      algebraMap p.ResidueField q.asIdeal.ResidueField (algebraMap _ p.ResidueField a) =
        algebraMap _ q.asIdeal.ResidueField (forgetVars K I n a) :=
    Ideal.ResidueField.map_algebraMap p q.asIdeal _ (congrArg asIdeal hq.symm) a
  have hz : (aeval (R := p.ResidueField) z).toRingHom.comp g =
      algebraMap _ q.asIdeal.ResidueField := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [g,fibrePoly,forgetVars] using hq' (C a)
    · rintro (i|i)
      · simp [g,fibrePoly,z]
      · simpa [g,fibrePoly,forgetVars] using hq' (X i)
  have hy (y : Fin n → Ω) : (aeval (R := p.ResidueField) y).toRingHom.comp g =
      (aeval (R := K) (Sum.elim y x)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [g,fibrePoly] using hx (C a)
    · rintro (i|i)
      · simp [g,fibrePoly]
      · simpa [g,fibrePoly] using hx (X i)
  let P := RingHom.ker (aeval (R := p.ResidueField) z).toRingHom
  haveI : P.IsPrime := RingHom.ker_isPrime _
  have he (a) : g a ∈ P ↔ a ∈ q.asIdeal := by
    change a ∈ RingHom.ker ((aeval (R := p.ResidueField) z).toRingHom.comp g) ↔ _
    rw [hz,Ideal.ker_algebraMap_residueField]
  have nh : g f ∉ MvPolynomial.vanishingIdeal p.ResidueField (MvPolynomial.zeroLocus Ω P) := by
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
    exact mt (he f).mp hf
  rw [MvPolynomial.mem_vanishingIdeal_iff] at nh
  push Not at nh
  obtain ⟨y,ym,yn⟩ := nh
  refine ⟨y,?_,?_⟩
  · intro a ha
    change a ∈ RingHom.ker (aeval (R := K) (Sum.elim y x)).toRingHom
    rw [← hy]
    exact ym _ ((he a).mpr ha)
  · change f ∉ RingHom.ker (aeval (R := K) (Sum.elim y x)).toRingHom
    rw [← hy]
    exact yn

lemma project_exists [IsAlgClosed Ω] (x : I → Ω)
    {s : Set (PrimeSpectrum (MvPolynomial (Fin n ⊕ I) K))} (hs : IsConstructible s) :
    evalPoint K x ∈ comap (forgetVars K I n) '' s ↔
      ∃ y : Fin n → Ω, evalPoint K (Sum.elim y x) ∈ s := by
  obtain ⟨S,rfl⟩ := exists_constructibleSetData_iff.mpr hs
  constructor
  · rintro ⟨q,hq,he⟩
    simp only [ConstructibleSetData.toSet,Set.mem_iUnion] at hq ⊢
    obtain ⟨C,hC,hg,hf⟩ := hq
    have nz : C.f ∉ q.asIdeal := fun h => hf (Set.singleton_subset_iff.mpr h)
    obtain ⟨y,le,ne⟩ := lift_point x q he C.f nz
    refine ⟨y,C,hC,?_,fun h => ne (h (Set.mem_singleton _))⟩
    exact fun _ ha => le (hg ha)
  · rintro ⟨y,hy⟩
    exact ⟨_,hy,forget_point x y⟩

def Represented (c : I → K) {J : Type} (q : Query I J) : Prop :=
  ∃ s : Set (PrimeSpectrum (MvPolynomial J K)), IsConstructible s ∧
    ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (x : J → L),
      holds c q x ↔ evalPoint K x ∈ s

lemma represented_test (c : I → K) {J : Type} (t : Test I J) : Represented c (.atom t) := by
  induction t with
  | zero f =>
    refine ⟨(basicOpen (f.poly c) : Set _)ᶜ,
      ((isCompact_basicOpen _).isConstructible (basicOpen _).isOpen).compl, ?_⟩
    intro L _ _ _ x
    exact (not_not (a := aeval x (f.poly c) = 0)).symm
  | neg a ih =>
    obtain ⟨s,hs,h⟩ := ih
    exact ⟨sᶜ,hs.compl,fun L _ _ _ x => not_congr (h L x)⟩
  | conj a b ha hb =>
    obtain ⟨s,hs,h⟩ := ha
    obtain ⟨t,ht,g⟩ := hb
    exact ⟨s ∩ t,hs.inter ht,fun L _ _ _ x => and_congr (h L x) (g L x)⟩
  | disj a b ha hb =>
    obtain ⟨s,hs,h⟩ := ha
    obtain ⟨t,ht,g⟩ := hb
    exact ⟨s ∪ t,hs.union ht,fun L _ _ _ x => or_congr (h L x) (g L x)⟩

theorem represented_query (c : I → K) {J : Type} (q : Query I J) :
    [Finite J] → Represented c q := by
  induction q with
  | atom t => intro; exact represented_test c t
  | both a b ha hb =>
    intro inst
    obtain ⟨s,hs,h⟩ := ha
    obtain ⟨t,ht,g⟩ := hb
    exact ⟨s ∩ t,hs.inter ht,fun L _ _ _ x => and_congr (h L x) (g L x)⟩
  | imp a b ha hb =>
    intro inst
    obtain ⟨s,hs,h⟩ := ha
    obtain ⟨t,ht,g⟩ := hb
    refine ⟨sᶜ ∪ t,hs.compl.union ht,?_⟩
    intro L _ _ _ x
    rw [holds, h L x, g L x, imp_iff_not_or]
    rfl
  | some n a ha =>
    intro inst
    obtain ⟨s,hs,h⟩ := ha
    refine ⟨_,isConstructible_comap_image forget_fp hs,?_⟩
    intro L _ _ _ x
    rw [holds,project_exists x hs]
    exact exists_congr fun y => h L _
  | all n a ha =>
    intro inst
    obtain ⟨s,hs,h⟩ := ha
    refine ⟨_,(isConstructible_comap_image forget_fp hs.compl).compl,?_⟩
    intro L _ _ _ x
    rw [holds,Set.mem_compl_iff,project_exists x hs.compl,not_exists]
    exact forall_congr' fun y => (h L _).trans not_not.symm

theorem lefschetz_query (c : I → K) (Ω L : Type) [Field Ω] [Field L]
    [Algebra K Ω] [Algebra K L] [IsAlgClosed Ω] [IsAlgClosed L] (q : Query I Empty) :
    holds c q (Empty.elim : Empty → Ω) ↔ holds c q (Empty.elim : Empty → L) := by
  obtain ⟨s,_,h⟩ := represented_query c q
  rw [h Ω,h L]
  have eq : evalPoint K (Empty.elim : Empty → Ω) = evalPoint K (Empty.elim : Empty → L) := by
    apply PrimeSpectrum.ext
    ext p
    obtain ⟨a,rfl⟩ := MvPolynomial.isEmptyRingEquiv K Empty |>.symm.surjective p
    change aeval (Empty.elim : Empty → Ω) (C a) = 0 ↔ aeval (Empty.elim : Empty → L) (C a) = 0
    simp
  rw [eq]

end
end Q473Plus.Effect.Atlas.Query

