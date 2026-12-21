import MainAffineCover132
import BranchCharts111
namespace Q473Plus.Effect.FiniteProof
open Extend19 Leaf19 Payload Degree SearchProgramRoot Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    (rows : List (wideNode J D × wideNode J D × List (wideNode J D)))
    (old : List (wideNode J D × ℕ × wideNode J D))
    (tables : List (List (wideNode J D × ℕ × wideNode J D)))

    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {x : WidthKey I D}
open Strat22 Strat23Support

open MvPolynomial
set_option backward.isDefEq.respectTransparency false
open Topology TopologicalSpace
open Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 2200000
open CategoryTheory
local notation "dispatch42" => inputDispatch J E D (wideStart J)
local notation "cross50" => (fun a u t => project19Check (projectionLookup68 rows) a u t || branches19Check (branchLookup80 (branchCommon83 tables.flatten)) a u t)
local notation "verify42" => rootCheck dispatch42 (wideRules J D
  (wideInsideCheck J D eB eX F (PathScalars40.scalars F) f N z P rep) cross50)
local notation "good42" => entryGood dispatch42 (fun w : wideNode J D =>
  Good (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N w))
local notation "rank42" => entryRank dispatch42 (fun w : wideNode J D =>
  size (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N w))

open Machine
local notation "actual46" => wideOccurs J F (PathScalars40.scalars F) f N
local notation "root46" => nativeRootOccurs
  (fun i => List.map (decodeEquation (PathScalars40.enumerate (F 0))) (E i)) D actual46

open AlgebraicGeometry

variable
    (validRows : ∀ a b fs, (a,b,fs) ∈ rows →
      ProjectionRow68 J F (PathScalars40.scalars F) f N a b fs)
    (valid : ∀ table ∈ tables, ∀ a d b, (a,d,b) ∈ table → Branches19Tables (wideOccurs J F (PathScalars40.scalars F) f N) a d b)
local notation "inside97" => wideInsideCheck J D eB eX F (PathScalars40.scalars F) f N z P rep
local notation "old97" => parseCode (registryVerify75 J D dispatch42 inside97 (branchLookup80 old) rows)
local notation "new97" => parseCode verify42
local notation "recode97" => branchCode97 J D dispatch42 inside97 rows tables.flatten



open AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false in
theorem mainLocalPoints132 {K L T : Type} [Field K] [Field L] [Algebra K L]
    (A : Set (MvPolynomial T K)) (R : CommRingCat.{0}) [Algebra K R]
    (e : R ≃ₐ[K] (MvPolynomial T K ⧸ Ideal.span A))
    (p : Spec R ⟶ Spec (CommRingCat.of K))
    (base : p = Spec.algebraMap K R) :
    ∃ param : Degree.points A L → {g : Spec (CommRingCat.of L) ⟶ Spec R //
      g ≫ p = Spec.algebraMap K L}, Function.Surjective param := by
  subst p
  have van (y : Degree.points A L) (a : MvPolynomial T K) (ha : a ∈ Ideal.span A) :
      MvPolynomial.aeval y.val a = 0 := by
    have h : Ideal.span A ≤ RingHom.ker (MvPolynomial.aeval y.val).toRingHom :=
      Ideal.span_le.mpr (fun _ hm => y.property _ hm)
    exact h ha
  let v (y : Degree.points A L) : R →ₐ[K] L :=
    (Ideal.Quotient.liftₐ (Ideal.span A) (MvPolynomial.aeval y.val)
      (van y)).comp e.toAlgHom
  refine ⟨fun y => ⟨Spec.map (CommRingCat.ofHom (v y).toRingHom), ?_⟩, ?_⟩
  · unfold Spec.algebraMap
    rw [← Spec.map_comp]
    apply congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of L => Spec.map f)
    ext x
    exact (v y).commutes x
  intro g
  obtain ⟨φ, hφ : Spec.map φ = g.val⟩ := Spec.homEquiv.symm.surjective g.val
  have hg := g.property
  rw [← hφ] at hg
  unfold Spec.algebraMap at hg
  rw [← Spec.map_comp] at hg
  have hh : CommRingCat.ofHom (algebraMap K R) ≫ φ = CommRingCat.ofHom (algebraMap K L) :=
    Spec.homEquiv.symm.injective hg
  have comm : ∀ x : K, φ.hom (algebraMap K R x) = algebraMap K L x := by
    intro x
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) x
  let ψ : R →ₐ[K] L := { φ.hom with commutes' := comm }
  let q := ψ.comp e.symm.toAlgHom
  let r := q.comp (Ideal.Quotient.mkₐ K (Ideal.span A))
  let y : T → L := fun j => r (MvPolynomial.X j)
  have hy : MvPolynomial.aeval y = r := by
    ext j
    simp [y]
  have hz : ∀ a ∈ A, MvPolynomial.aeval y a = 0 := by
    intro a ha
    rw [hy]
    change q (Ideal.Quotient.mk (Ideal.span A) a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ha), map_zero]
  have hv : v ⟨y,hz⟩ = ψ := by
    ext x
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (e x)
    change (Ideal.Quotient.liftₐ (Ideal.span A) (MvPolynomial.aeval y)
      (van ⟨y,hz⟩)) (e x) = ψ x
    rw [← ha]
    change MvPolynomial.aeval y a = ψ x
    rw [hy]
    change ψ (e.symm (Ideal.Quotient.mk (Ideal.span A) a)) = ψ x
    rw [ha, e.symm_apply_apply]
  refine ⟨⟨y,hz⟩, Subtype.ext ?_⟩
  change Spec.map (CommRingCat.ofHom (v ⟨y,hz⟩).toRingHom) = g.val
  rw [hv]
  exact hφ

include validRows in
theorem mainSchemeBound132
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of (F 0)))
    (R : I → CommRingCat.{0}) [∀ i, Algebra (F 0) (R i)]
    (U : ∀ i, Spec (R i) ⟶ X) [∀ i, IsOpenImmersion (U i)]
    (cover : ∀ x : X, ∃ i, x ∈ Set.range (U i))
    (base : ∀ i, U i ≫ π = Spec.algebraMap (F 0) (R i))
    (presentation : ∀ i, R i ≃ₐ[F 0] (MvPolynomial (J i) (F 0) ⧸
      Ideal.span {p | p ∈ List.map (decodeEquation (PathScalars40.enumerate (F 0))) (E i)}))
    (family : I × Fin D → List (wideNode J D × ℕ × wideNode J D))
    (ok : ∀ i a d b, (a,d,b) ∈ family i → Branches19Tables actual46 a d b)
    (h : ∀ i, CanPost (parseCode (registryVerify75 J D dispatch42 inside97
      (branchLookup80 (family i)) rows)) (Sum.inl (label i))) :
    ∃ B : ℕ, ∀ (L : Type) [Field L] [Algebra (F 0) L] [FiniteDimensional (F 0) L],
      Module.finrank (F 0) L ≤ D →
      Finite {g : Spec (CommRingCat.of L) ⟶ X // g ≫ π = Spec.algebraMap (F 0) L} ∧
      Nat.card {g : Spec (CommRingCat.of L) ⟶ X // g ≫ π = Spec.algebraMap (F 0) L} ≤ B := by
  obtain ⟨B,hb⟩ := branchCharts111 (F := F) (J := J) (E := E) (D := D)
    (f := f) (N := N) (eB := eB) (eX := eX) (z := z) (P := P) (rep := rep)
    (rows := rows) (validRows := validRows) family ok h
  refine ⟨B, ?_⟩
  intro L _ _ _ hd
  let A := fun i => {p | p ∈ List.map (decodeEquation (PathScalars40.enumerate (F 0))) (E i)}
  choose param surj using fun i => mainLocalPoints132 (L := L) (A i) (R i)
    (presentation i) (U i ≫ π) (base i)
  obtain ⟨chart,hchart⟩ := mainAffineCover132 π U cover L (fun i => Degree.points (A i) L) param surj
  exact hb L hd _ chart hchart
#print axioms mainSchemeBound132
end Q473Plus.Effect.FiniteProof
