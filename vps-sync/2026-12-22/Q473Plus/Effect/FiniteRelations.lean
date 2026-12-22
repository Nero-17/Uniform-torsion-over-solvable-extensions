import Q473Plus.Effect.PatchRelations
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}

theorem formula_surj (p : MvPolynomial (Fin n) K) :
    ∃ f : Formula K (Fin n), f.poly id = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨.coeff a,rfl⟩
  | add p q hp hq =>
    obtain ⟨f,rfl⟩ := hp
    obtain ⟨g,rfl⟩ := hq
    exact ⟨.add f g,rfl⟩
  | mul_X p i hp =>
    obtain ⟨f,rfl⟩ := hp
    exact ⟨.mul f (.var i),rfl⟩

theorem finite_relations (x : Fin n → R) :
    ∃ eqs : List (Formula K (Fin n)), relations x eqs := by
  classical
  let I := RingHom.ker (aeval (R := K) x).toRingHom
  have fg : I.FG := isNoetherian_def.mp inferInstance I
  obtain ⟨s,hs⟩ := fg
  choose f hf using fun p : MvPolynomial (Fin n) K => formula_surj p
  refine ⟨s.toList.map f,?_⟩
  change I = _
  refine hs.symm.trans ?_
  congr 1
  ext p
  simp only [Set.mem_image,Set.mem_setOf_eq,List.mem_map,Finset.mem_toList]
  constructor
  · intro h
    exact ⟨f p,⟨p,h,rfl⟩,hf p⟩
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    rw [hf]
    exact hq
end Q473Plus.Effect.Payload
