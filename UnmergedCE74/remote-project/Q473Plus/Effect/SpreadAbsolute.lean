import Q473Plus.Effect.BoundedEnum
import Q473Plus.Effect.IrredSplit
import Q473Plus.Effect.SpreadSplit
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {A J : Type} [CommRing A] [IsDomain A] [Finite J]
theorem degree_field {k L : Type} [Field k] [Field L] [Algebra k L] (p : MvPolynomial J k) :
    (MvPolynomial.map (algebraMap k L) p).totalDegree = p.totalDegree := by
  by_cases h : p = 0
  · simp [h]
  obtain ⟨a,ha,u⟩ := totalDegree_open p h
  exact u _ ((map_ne_zero_iff _ (algebraMap k L).injective).mpr ha)

set_option maxHeartbeats 1000000
theorem spread_absolute (K Ω : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (F : MvPolynomial J A) (pos : 0 < F.totalDegree)
    (irr : Irreducible (MvPolynomial.map (algebraMap K Ω) (MvPolynomial.map (algebraMap A K) F))) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k L : Type) [Field k] [Field L] [Algebra k L]
      (f : A →+* k), f a ≠ 0 →
      Irreducible (MvPolynomial.map (algebraMap k L) (MvPolynomial.map f F)) := by
  have gen := (degree_field (L := Ω) (MvPolynomial.map (algebraMap A K) F)).trans
    (totalDegree_fraction K F)
  have no := (irred_iff_no_split _ (gen.symm ▸ pos : 0 <
    (MvPolynomial.map (algebraMap K Ω) (MvPolynomial.map (algebraMap A K) F)).totalDegree)).mp irr
  let P := fun (d : ℕ) (k : Type) [Field k] (f : A →+* k) =>
    ∀ (L : Type) [Field L] [Algebra k L], (MvPolynomial.map f F).totalDegree = F.totalDegree →
    0 < d → ¬ ∃ p q : MvPolynomial J L, p.totalDegree = d ∧ q.totalDegree = F.totalDegree-d ∧
      p*q = MvPolynomial.map (algebraMap k L) (MvPolynomial.map f F)
  have per : ∀ d < F.totalDegree, ∃ a : A, a ≠ 0 ∧
      ∀ (k : Type) [Field k] (f : A →+* k), f a ≠ 0 → P d k f := by
    intro d hd
    by_cases hp : 0 < d
    · obtain ⟨_,⟨D⟩⟩ := exists_bounded_enum J d
      obtain ⟨_,⟨E⟩⟩ := exists_bounded_enum J (F.totalDegree-d)
      obtain ⟨_,⟨T⟩⟩ := exists_bounded_enum J (d+(F.totalDegree-d))
      have eq : F.totalDegree = d+(F.totalDegree-d) := by omega
      obtain ⟨u,hu,s⟩ := spread_no_split K Ω D E T F eq
        (no d _ hp (by omega) (gen.trans eq))
      exact ⟨u,hu,fun k _ f hf L _ _ e _ => s k L f hf e⟩
    exact ⟨1,one_ne_zero,fun _ _ _ _ _ _ _ _ h => False.elim (hp h)⟩
  obtain ⟨u,hu,s⟩ := finite_open (P := P) F.totalDegree per
  obtain ⟨v,hv,t⟩ := totalDegree_open F (by intro h; simp [h] at pos)
  refine ⟨u*v,mul_ne_zero hu hv,?_⟩
  intro k L _ _ _ f hf
  rw [map_mul] at hf
  have eq := t f (right_ne_zero_of_mul hf)
  have sp := (degree_field (L := L) (MvPolynomial.map f F)).trans eq
  apply (irred_iff_no_split _ (by rw [sp]; exact pos)).mpr
  intro d e hd he de
  rw [sp] at de
  have ee : e = F.totalDegree-d := by omega
  rw [ee]
  exact s k f (left_ne_zero_of_mul hf) d (by omega) L eq hd
#print axioms spread_absolute
end Q473Plus.Effect.Atlas.Query
