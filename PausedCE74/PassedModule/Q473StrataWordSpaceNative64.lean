import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial
variable {K ι A : Type*} [Field K] [CommRing A] [Algebra K A]

def wordSpaceNative64 (K : Type*) [Field K] [Algebra K A] (x : ι → A) (d : ℕ) : Submodule K A :=
  Submodule.span K {a : A | ∃ w : List ι, w.length ≤ d ∧ (w.map x).prod = a}

theorem wordMonoNative64 (x : ι → A) {d e : ℕ} (h : d ≤ e) :
    wordSpaceNative64 K x d ≤ wordSpaceNative64 K x e := by
  apply Submodule.span_mono
  rintro a ⟨w,hw,rfl⟩
  exact ⟨w,hw.trans h,rfl⟩

theorem wordMulNative64 (x : ι → A) {n m : ℕ} {a b : A}
    (ha : a ∈ wordSpaceNative64 K x n) (hb : b ∈ wordSpaceNative64 K x m) :
    a * b ∈ wordSpaceNative64 K x (n+m) := by
  unfold wordSpaceNative64 at ha hb ⊢
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u,hu,rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨v,hv,rfl⟩ := hb
      apply Submodule.subset_span
      refine ⟨u ++ v,?_,?_⟩
      · rw [List.length_append]
        exact Nat.add_le_add hu hv
      · rw [List.map_append,List.prod_append]
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add b c _ _ ihb ihc => rw [mul_add]; exact Submodule.add_mem _ ihb ihc
    | smul r b _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a c _ _ iha ihc => rw [add_mul]; exact Submodule.add_mem _ iha ihc
  | smul r a _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih

theorem quotientWordsNative64 (I : Ideal (MvPolynomial ι K)) :
    ∀ a : MvPolynomial ι K ⧸ I, ∃ d,
      a ∈ wordSpaceNative64 K (fun i => Ideal.Quotient.mk I (X i)) d := by
  let q := Ideal.Quotient.mkₐ K I
  let x : ι → MvPolynomial ι K ⧸ I := fun i => q (X i)
  intro a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  change ∃ d, q p ∈ wordSpaceNative64 K x d
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,?_⟩
    have one : (1 : MvPolynomial ι K ⧸ I) ∈ wordSpaceNative64 K x 0 :=
      Submodule.subset_span ⟨[],by simp,by simp⟩
    change q (algebraMap K (MvPolynomial ι K) c) ∈ _
    rw [q.commutes]
    simpa only [Algebra.smul_def,mul_one] using (wordSpaceNative64 K x 0).smul_mem c one
  | add p r hp hr =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨e,he⟩ := hr
    refine ⟨max d e,?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (wordMonoNative64 x (le_max_left d e) hd)
      (wordMonoNative64 x (le_max_right d e) he)
  | mul_X p i hp =>
    obtain ⟨d,hd⟩ := hp
    refine ⟨d+1,?_⟩
    rw [map_mul]
    exact wordMulNative64 x hd (show x i ∈ wordSpaceNative64 K x 1 from
      Submodule.subset_span ⟨[i],by simp,by simp⟩)

#print axioms quotientWordsNative64
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
