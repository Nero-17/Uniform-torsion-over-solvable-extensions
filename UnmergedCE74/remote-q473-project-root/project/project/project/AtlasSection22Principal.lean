import AtlasSectionTangentLift19
import AtlasSourceAway
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {L R : Type} [Field L] [CommRing R] [Algebra L R] {b : ℕ}

def principalList22 (E : List (Formula L (Fin b))) (u : Formula L (Fin b)) :
    List (Formula L (Fin (b+1))) :=
  .sub (.mul (.var 0) (u.relabel Fin.succ)) (.coeff 1) ::
    E.map (fun p => p.relabel Fin.succ)

theorem principalMap22 {T : Type} [CommRing T] [Algebra L T]
    (g : R →ₐ[L] T) (x : Fin b → R) (p : Formula L (Fin b)) :
    g (chartExpression x p) = chartExpression (fun i => g (x i)) p := by
  induction p <;> simp_all [chartExpression]

theorem principalEval22 {T : Type} [CommRing T] [Algebra L T]
    (z : Fin (b+1) → T) (p : Formula L (Fin b)) :
    chartExpression z (p.relabel Fin.succ) = chartExpression (fun i => z i.succ) p := by
  induction p <;> simp_all [Formula.relabel,chartExpression]

theorem principalVanish22 {T : Type} [CommRing T] [Algebra L T]
    (z : Fin (b+1) → T) (E : List (Formula L (Fin b))) (u : Formula L (Fin b)) :
    (∀ p ∈ principalList22 E u, chartExpression z p = 0) ↔
    z 0 * chartExpression (fun i => z i.succ) u = 1 ∧
    ∀ p ∈ E, chartExpression (fun i => z i.succ) p = 0 := by
  simp [principalList22,chartExpression,principalEval22,sub_eq_zero]

theorem principalRel22 {S : Type} [CommRing S] [Algebra L S]
    (y : Fin b → S) (E : List (Formula L (Fin b)))
    (zero : ∀ p ∈ E, chartExpression y p = 0)
    (lift : ∀ (T : Type) [CommRing T] [Algebra L T] (z : Fin b → T),
      (∀ p ∈ E, chartExpression z p = 0) → ∃ φ : S →ₐ[L] T, ∀ i, φ (y i) = z i) :
    relations y E := by
  let I := Ideal.span ((fun p : Formula L (Fin b) => p.poly id) '' {p | p ∈ E})
  let T := MvPolynomial (Fin b) L ⧸ I
  let q : MvPolynomial (Fin b) L →ₐ[L] T := Ideal.Quotient.mkₐ L I
  let z := fun i : Fin b => q (MvPolynomial.X i)
  have eq : aeval z = q := by ext i; simp [z]
  have hz (p : Formula L (Fin b)) (hp : p ∈ E) : chartExpression z p = 0 := by
    rw [← expression_aeval,eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨p,hp,rfl⟩)
  obtain ⟨φ,hφ⟩ := lift T z hz
  have eq' : φ.comp (aeval y) = q := by ext i; simp [hφ,z]
  apply le_antisymm
  · intro p hp
    have h : aeval y p = (0 : S) := RingHom.mem_ker.mp hp
    have hq : q p = 0 := by rw [← eq',AlgHom.comp_apply,h,map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq
  · apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    exact RingHom.mem_ker.mpr ((expression_aeval y p).trans (zero p hp))

theorem section_principal22 (S : Type) [CommRing S] [Algebra L S] [Algebra R S]
    [IsScalarTower L R S] (x : Fin b → R) (E : List (Formula L (Fin b)))
    (u : Formula L (Fin b)) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x E) [IsLocalization.Away (chartExpression x u) S] :
    ∃ y : Fin (b+1) → S, (∀ j : Fin b, y j.succ = algebraMap R S (x j)) ∧
      y 0 * algebraMap R S (chartExpression x u) = 1 ∧
      Algebra.adjoin L (Set.range y) = ⊤ ∧ relations y (principalList22 E u) := by
  let a := chartExpression x u
  let g := IsScalarTower.toAlgHom L R S
  have unit : IsUnit (algebraMap R S a) := IsLocalization.Away.algebraMap_isUnit a
  obtain ⟨v,hv⟩ := unit
  let y : Fin (b+1) → S := Fin.cons (↑v⁻¹ : S) (fun i => g (x i))
  have yi (i : Fin b) : y i.succ = g (x i) := by simp [y]
  have inv : y 0 * algebraMap R S a = 1 := by rw [← hv]; simp [y]
  refine ⟨y,yi,inv,?_,?_⟩
  · let A := Algebra.adjoin L (Set.range y)
    have mem (r : R) : g r ∈ A := by
      have hr : r ∈ Algebra.adjoin L (Set.range x) := by rw [full]; trivial
      induction hr using Algebra.adjoin_induction with
      | mem r h =>
        obtain ⟨i,rfl⟩ := h
        exact Algebra.subset_adjoin ⟨i.succ,yi i⟩
      | algebraMap l => rw [g.commutes]; exact A.algebraMap_mem l
      | add r s _ _ h k => rw [map_add]; exact A.add_mem h k
      | mul r s _ _ h k => rw [map_mul]; exact A.mul_mem h k
    apply top_unique
    intro s _
    obtain ⟨n,r,hr⟩ := IsLocalization.Away.surj a s
    have hy : y 0 ∈ A := Algebra.subset_adjoin (Set.mem_range_self 0)
    have hh : s = algebraMap R S r * y 0 ^ n := by
      rw [← hr,mul_assoc,← mul_pow,mul_comm _ (y 0),inv,one_pow,mul_one]
    rw [hh]
    exact A.mul_mem (mem r) (A.pow_mem hy n)
  · apply principalRel22
    · rw [principalVanish22,funext yi,← principalMap22 g x]
      refine ⟨inv,fun p hp => ?_⟩
      have h : p.poly id ∈ RingHom.ker (aeval (R := L) x).toRingHom := by
        rw [rel]; exact Ideal.subset_span ⟨p,hp,rfl⟩
      have hz := (expression_aeval x p).symm.trans (RingHom.mem_ker.mp h)
      rw [← principalMap22 g x,hz,map_zero]
    · intro T _ _ z hz
      obtain ⟨hu,hE⟩ := (principalVanish22 z E u).mp hz
      obtain ⟨f,hf⟩ := tangent_lift19 x full E rel (fun i => z i.succ) hE
      have e : f a = chartExpression (fun i => z i.succ) u := by
        unfold a
        rw [principalMap22 f x,funext hf]
      rw [← e] at hu
      have hfu : IsUnit (f a) := ⟨⟨f a,z 0,(mul_comm _ _).trans hu,hu⟩,rfl⟩
      let φ : S →ₐ[L] T := IsLocalization.Away.liftAlgHom a (f := f) hfu
      have comp (r : R) : φ (algebraMap R S r) = f r :=
        IsLocalization.Away.lift_eq a (g := f.toRingHom) hfu r
      refine ⟨φ,?_⟩
      intro j
      cases j using Fin.cases with
      | zero =>
        apply hfu.mul_right_cancel
        rw [hu,← comp,← map_mul,inv,map_one]
      | succ i =>
        rw [yi]
        exact (comp (x i)).trans (hf i)
#print axioms section_principal22
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
