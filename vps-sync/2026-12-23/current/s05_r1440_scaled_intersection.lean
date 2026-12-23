import s05_kernel_pair_b

namespace Q473.CE74.ScaledIntersection
open KernelPairB
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
    (E : Submodule ℤ V) (S : Submodule ℚ V)

def incl : (E × E) →+ (V × V) :=
  E.subtype.toAddMonoidHom.prodMap E.subtype.toAddMonoidHom

def O2 : AddSubgroup (E × E) :=
  (S.prod S).toAddSubgroup.comap (incl E)

def embed (a : O2 E S × O2 E S) : (V × V) × (V × V) :=
  (incl E a.1.val, incl E a.2.val)

def U (p : ℕ) (ZV : (V × V) →ₗ[ℚ] (V × V)) (a : (E × E) × (E × E)) :
    (V × V) × (V × V) :=
  ((p : ℚ)⁻¹ • incl E a.1, ZV ((p : ℚ)⁻¹ • incl E a.1) + (p : ℚ) • incl E a.2)

theorem intersection (p : ℕ) (hp : p.Prime)
    (Z : (E × E) →ₗ[ℤ] (E × E)) (ZV : (V × V) →ₗ[ℚ] (V × V))
    (agree : ∀ x, ZV (incl E x) = incl E (Z x)) :
    (fun z : (V × V) × (V × V) => (p : ℚ) • z) ''
      (Set.range (U E p ZV) ∩ (↑((S.prod S).prod (S.prod S)) : Set ((V × V) × (V × V)))) =
    embed E S '' (↑(reduction (O2 E S) Z.toAddMonoidHom p).ker :
      Set (O2 E S × O2 E S)) := by
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let T := (S.prod S).prod (S.prod S)
  have calcU (x v : E × E) :
      (p : ℚ) • U E p ZV (x,v) = (incl E x, incl E (Z x + (p ^ 2) • v)) := by
    apply Prod.ext
    · change (p : ℚ) • ((p : ℚ)⁻¹ • incl E x) = incl E x
      exact smul_inv_smul₀ hn _
    · change (p : ℚ) • (ZV ((p : ℚ)⁻¹ • incl E x) + (p : ℚ) • incl E v) = _
      rw [smul_add, ← map_smul, smul_inv_smul₀ hn, agree]
      change incl E (Z x) + (p : ℚ) • (p : ℚ) • incl E v = incl E (Z x + (p ^ 2) • v)
      rw [map_add, map_nsmul, smul_smul, ← pow_two, ← Nat.cast_pow,
        Nat.cast_smul_eq_nsmul]
  apply Set.Subset.antisymm
  · rintro _ ⟨z, ⟨⟨⟨x,v⟩, rfl⟩, hz⟩, rfl⟩
    have hs : (p : ℚ) • U E p ZV (x,v) ∈ T := T.smul_mem (p : ℚ) hz
    rw [calcU] at hs
    change incl E x ∈ S.prod S ∧ incl E (Z x + (p ^ 2) • v) ∈ S.prod S at hs
    refine ⟨(⟨x, hs.1⟩, ⟨Z x + (p ^ 2) • v, hs.2⟩), ?_, ?_⟩
    · exact (scaled_iff (O2 E S) Z.toAddMonoidHom p _).mpr ⟨x, v, rfl⟩
    · exact (calcU x v).symm
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨x, v, h⟩ := (scaled_iff (O2 E S) Z.toAddMonoidHom p a).mp ha
    have he : (p : ℚ) • U E p ZV (x,v) = embed E S a := by
      rw [calcU]
      exact congrArg (fun b : (E × E) × (E × E) => (incl E b.1, incl E b.2)) h
    refine ⟨U E p ZV (x,v), ⟨⟨(x,v), rfl⟩, ?_⟩, he⟩
    have hm : embed E S a ∈ T := ⟨a.1.property, a.2.property⟩
    rw [← he] at hm
    have hi := T.smul_mem (p : ℚ)⁻¹ hm
    rw [inv_smul_smul₀ hn] at hi
    exact hi

end
end Q473.CE74.ScaledIntersection
