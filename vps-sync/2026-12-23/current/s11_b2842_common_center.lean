import s11_b2842_1_pair_a
import s11_b2842_1_pair_b
import s11_b2842_centercomp

noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open Q473.B2842A Q473.DifferentialExpansion2842

namespace Q473.CommonCenter2842

variable (K A : Type) [Field K] [CommRing A] [Algebra K A] (n m : ℕ)

abbrev T := PiTensorProduct A (fun _ : Fin m => Forms K A n)

def term (v : Fin m → Fin n → A) : T K A n m :=
  PiTensorProduct.tprod A (s := fun _ : Fin m => Forms K A n)
    (fun j => basic K A n (v j))

def Common (ξ : Fin (n+1) → T K A n m) : Prop :=
  ∃ (t : ℕ) (a : Fin (n+1) → Fin t → A) (v : Fin t → Fin m → Fin n → A),
    ∀ i, (∑ j, a i j • term K A n m (v j)) = ξ i

theorem common_expansion (ξ : Fin (n+1) → T K A n m) : Common K A n m ξ := by
  classical
  choose c hc using fun i => expansion K A n m (ξ i)
  let S := Finset.univ.biUnion fun i => (c i).support
  let e : Fin (Fintype.card ↥S) ≃ ↥S := (Fintype.equivFin ↥S).symm
  refine ⟨_, fun i j => c i (e j).val, fun j => (e j).val, ?_⟩
  intro i
  have hs : (c i).support ⊆ S :=
    fun _ hv => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩
  let F := fun v => c i v • term K A n m v
  calc
    _ = ∑ j : ↥S, F j.val := Fintype.sum_equiv e _ _ (fun j => rfl)
    _ = ∑ v ∈ S, F v := Finset.sum_attach S F
    _ = (c i).sum (fun v a => a • term K A n m v) :=
      (Finsupp.sum_of_support_subset (c i) hs (fun v a => a • term K A n m v)
        (by simp)).symm
    _ = ξ i := hc i

variable {K} {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of K))

@[instance_reducible] def stalkAlg (x : X) : Algebra K (X.presheaf.stalk x) :=
  ((X.presheaf.germ ⊤ x trivial).hom.comp (baseRing π ⊤)).toAlgebra

abbrev LocalT (x : X) (r s : ℕ) :=
  letI := stalkAlg π x
  T K (X.presheaf.stalk x) r s

set_option backward.isDefEq.respectTransparency false in
theorem common_center [IsProper π] (O : ValuationSubring X.functionField)
    (ξ : ∀ x : X, Fin (n+1) → LocalT π x n m) :
    letI := baseField π
    (∀ a : K, algebraMap K X.functionField a ∈ O) →
    ∃ g : Spec (CommRingCat.of O) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap O X.functionField)) ≫ g =
        X.fromSpecStalk (genericPoint X) ∧
      let x := g (closedPoint O)
      letI := stalkAlg π x
      let f := (algebraMap O X.functionField).comp (Scheme.stalkClosedPointTo g).hom
      Function.Injective (Scheme.stalkClosedPointTo g).hom ∧
      Function.Injective f ∧
      (∀ a : K, f (algebraMap K (X.presheaf.stalk x) a) = algebraMap K X.functionField a) ∧
      Common K (X.presheaf.stalk x) n m (ξ x) := by
  letI := baseField π
  intro ho
  obtain ⟨g, hg, hi⟩ := proper_center π O ho
  let x := g (closedPoint O)
  letI := stalkAlg π x
  refine ⟨g, hg, hi, ?_, ?_, common_expansion K (X.presheaf.stalk x) n m (ξ x)⟩
  · intro a b hab
    exact hi (Subtype.ext hab)
  · intro a
    exact Q473Center.center_germ g (CommRingCat.ofHom (algebraMap O X.functionField))
      hg (U := ⊤) trivial (baseRing π ⊤ a)

end Q473.CommonCenter2842
