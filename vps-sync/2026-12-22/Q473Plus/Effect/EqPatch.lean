import Q473Plus.Effect.PatchRelations
namespace Q473Plus.Effect.Payload
open Atlas
variable {K R L : Type} [Field K] [NumberField K] [DecidableEq K]
    [CommRing R] [Algebra K R] [Field L] [Algebra K L] {n : ℕ}
    (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)

abbrev EqPatch := ℕ × List Poly
def holds (p : EqPatch) (β : L) (xs : List L) : Prop :=
  xs.length = p.1 ∧ ∀ f ∈ p.2, eval β xs f = 0

def equations (eqs : List (Formula K (Fin n))) : EqPatch :=
  (n,eqs.map (compile α gen))

theorem encoded_patch (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (eqs : List (Formula K (Fin n))) (rel : relations x eqs) (xs : List L) :
    holds (equations α gen eqs) (algebraMap K L α) xs ↔
      ∃ v : R →ₐ[K] L, List.ofFn (fun i => v (x i)) = xs := by
  constructor
  · rintro ⟨hl,h⟩
    change xs.length = n at hl
    let y : Fin n → L := fun i => xs[i.val]'(by rw [hl];exact i.isLt)
    have e : List.ofFn y = xs := by
      apply List.ext_getElem
      · simp [hl]
      intro i h₁ h₂
      simp [y]
    obtain ⟨v,hv⟩ := (patch_points x full eqs rel y).mp (by
      intro f hf
      rw [← eval_compile α gen y f,e]
      exact h _ (List.mem_map.mpr ⟨f,hf,rfl⟩))
    exact ⟨v,by rw [show (fun i => v (x i)) = y from funext hv,e]⟩
  · rintro ⟨v,rfl⟩
    refine ⟨List.length_ofFn,?_⟩
    intro p hp
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
    rw [eval_compile]
    exact (patch_points x full eqs rel _).mpr ⟨v,fun _ => rfl⟩ f hf

theorem outside_nonzero (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (eqs : List (Formula K (Fin n))) (rel : relations x eqs) (xs : List L)
    (hx : holds (equations α gen eqs) (algebraMap K L α) xs) (p : Poly)
    (nz : eval (algebraMap K L α) xs p ≠ 0) :
    evaluateRing α (List.ofFn x) p ≠ 0 := by
  obtain ⟨v,rfl⟩ := (encoded_patch α gen x full eqs rel xs).mp hx
  intro e
  have h := evaluateRing_map α (List.ofFn x) p v
  rw [e,map_zero,List.map_ofFn] at h
  exact nz h.symm
end Q473Plus.Effect.Payload
