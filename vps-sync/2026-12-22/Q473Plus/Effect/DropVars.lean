import Q473Plus.Effect.PatchRelations
import Q473Plus.Effect.PadCoordinates
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {l n : ℕ}

def dropVars (u : Fin n → Option (Fin l)) : Formula K (Fin n) → Formula K (Fin l)
  | .coeff a => .coeff a
  | .var i => (u i).elim (.coeff 0) Formula.var
  | .add a b => .add (dropVars u a) (dropVars u b)
  | .sub a b => .sub (dropVars u a) (dropVars u b)
  | .mul a b => .mul (dropVars u a) (dropVars u b)

theorem drop_poly (u : Fin n → Option (Fin l)) (p : Formula K (Fin n)) :
    (dropVars u p).poly id =
      aeval (R := K) (fun i => (u i).elim 0 (X : Fin l → MvPolynomial (Fin l) K)) (p.poly id) := by
  induction p with
  | var i => cases h : u i <;> simp [dropVars,Formula.poly,h]
  | _ => simp_all [dropVars,Formula.poly]

theorem drop_relations (u : Fin n → Option (Fin l)) (s : Fin l → Fin n)
    (inv : ∀ i, u (s i) = some i) (x : Fin l → R)
    (eqs : List (Formula K (Fin n))) (rel : relations (fun i => (u i).elim 0 x) eqs) :
    relations x (eqs.map (dropVars u)) := by
  let f := aeval (R := K) (fun i => (u i).elim 0 (X : Fin l → MvPolynomial (Fin l) K))
  let q := aeval (R := K) x
  have comp : q.comp f = aeval (R := K) (fun i => (u i).elim 0 x) := by
    ext i
    cases h : u i <;> simp [q,f,h]
  have sectionEq : f.comp (rename s) = AlgHom.id K _ := by
    ext i
    simp [f,inv]
  have ker : RingHom.ker q.toRingHom =
      Ideal.map f.toRingHom (RingHom.ker (q.comp f).toRingHom) := by
    apply le_antisymm
    · intro a ha
      have e : f (rename s a) = a := DFunLike.congr_fun sectionEq a
      have mem : rename s a ∈ RingHom.ker (q.comp f).toRingHom := by
        change q (f (rename s a)) = 0
        rw [e]; exact ha
      exact e ▸ (Ideal.mem_map_of_mem f.toRingHom mem : f (rename s a) ∈ _)
    · exact Ideal.map_le_iff_le_comap.mpr fun _ h => h
  rw [comp,rel,Ideal.map_span] at ker
  unfold relations
  refine ker.trans ?_
  congr 1
  rw [Set.image_image]
  ext a
  simp only [Set.mem_image,Set.mem_setOf_eq,List.mem_map]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,drop_poly u p⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨p,hp,(drop_poly u p).symm⟩
end Q473Plus.Effect.Payload
