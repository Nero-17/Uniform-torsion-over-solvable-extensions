import AtlasSourceGenericGI
import Mathlib.Topology.Constructible

namespace Q473Plus.CE74.Spread968
open CategoryTheory AlgebraicGeometry Topology Set

theorem clearFinite {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] {ι : Type*} (s : Finset ι)
    (a b : ι → R) (h : ∀ i ∈ s, algebraMap R S (a i) = algebraMap R S (b i)) :
    ∃ d : M, ∀ i ∈ s, (d : R) * a i = (d : R) * b i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert j t _ ih =>
    obtain ⟨c,hc⟩ := (IsLocalization.eq_iff_exists M S).mp (h j (Finset.mem_insert_self _ _))
    obtain ⟨d,hd⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨c*d, fun i hi => ?_⟩
    change (c : R) * (d : R) * a i = (c : R) * (d : R) * b i
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [mul_comm (c : R) (d : R), mul_assoc, hc, mul_assoc]
    · rw [mul_assoc, hd i hi, mul_assoc]

variable {B : Type*} [TopologicalSpace B] {η : B}

theorem constantNear (hg : Dense ({η} : Set B)) {s : Set B} (hs : IsConstructible s) :
    ∃ U : Set B, IsOpen U ∧ η ∈ U ∧ ∀ x ∈ U, (x ∈ s ↔ η ∈ s) := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U ho _ =>
    by_cases h : η ∈ U
    · exact ⟨U,ho,h,fun _ hx => iff_of_true hx h⟩
    · refine ⟨univ,isOpen_univ,mem_univ _,fun x _ => iff_of_false (fun hx => ?_) h⟩
      obtain ⟨y,hy,hη⟩ := hg.inter_open_nonempty U ho ⟨x,hx⟩
      exact h ((Set.mem_singleton_iff.mp hη) ▸ hy)
  | union s _ t _ ih ik =>
    obtain ⟨U,ho,hu,he⟩ := ih
    obtain ⟨V,hp,hv,hf⟩ := ik
    exact ⟨U ∩ V,ho.inter hp,⟨hu,hv⟩,fun x hx => or_congr (he x hx.1) (hf x hx.2)⟩
  | compl s _ ih =>
    obtain ⟨U,ho,hu,he⟩ := ih
    exact ⟨U,ho,hu,fun x hx => not_congr (he x hx)⟩

theorem commonOpen (hg : Dense ({η} : Set B)) {ι : Type*} (s : Finset ι)
    (test : ι → Set B) (hc : ∀ i ∈ s, IsConstructible (test i))
    (ht : ∀ i ∈ s, η ∈ test i) :
    ∃ U : Set B, IsOpen U ∧ η ∈ U ∧ Dense U ∧ ∀ x ∈ U, ∀ i ∈ s, x ∈ test i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨univ,isOpen_univ,mem_univ _,dense_univ,by simp⟩
  | @insert j t _ ih =>
    obtain ⟨V,ho,hv,he⟩ := constantNear hg (hc j (by simp))
    obtain ⟨U,hp,hu,_,hf⟩ := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
      (fun i hi => ht i (Finset.mem_insert_of_mem hi))
    refine ⟨V ∩ U,ho.inter hp,⟨hv,hu⟩,hg.mono (singleton_subset_iff.mpr ⟨hv,hu⟩),?_⟩
    intro x hx i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (he x hx.1).mpr (ht _ (by simp))
    · exact hf x hx.2 i hi

theorem geometricFibreOfHypersurfaceOpen
    {H U X : Scheme.{0}} [IsReduced X] {K : Type} [Field K]
    (p : X ⟶ Spec (CommRingCat.of K)) (i : U ⟶ X) [QuasiCompact i] [IsDominant i]
    (e : H ≅ U) (q : H ⟶ Spec (CommRingCat.of K))
    [GeometricallyIntegral q] (hcomm : e.hom ≫ i ≫ p = q) :
    GeometricallyIntegral p := by
  haveI : GeometricallyIntegral ((e.hom ≫ i) ≫ p) := by
    rw [Category.assoc, hcomm]
    infer_instance
  exact Q473Plus.Dominance.geometricallyIntegral_of_dense (e.hom ≫ i) p

end Q473Plus.CE74.Spread968
