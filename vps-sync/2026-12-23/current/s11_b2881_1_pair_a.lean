import Mathlib
namespace Q473.CE74.Comparison2881

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D]

def tors (x : A) : Prop := ∃ n : ℕ, 0 < n ∧ n • x = 0

theorem tors_iff (e : A ≃+ B) (x : A) : tors (e x) ↔ tors x := by
  unfold tors
  constructor
  · rintro ⟨n,hn,h⟩
    exact ⟨n,hn,e.injective (by rw [map_nsmul,h,map_zero])⟩
  · rintro ⟨n,hn,h⟩
    exact ⟨n,hn,by rw [← map_nsmul,h,map_zero]⟩

/-- Present the two integral lattices by their canonical projections.
No choices of splittings or compatible bases are required. -/
theorem descend (e : A ≃+ B) (q : A →+ C) (r : B →+ D)
    (sq : Function.Surjective q) (sr : Function.Surjective r)
    (kq : ∀ x, q x = 0 ↔ tors x) (kr : ∀ y, r y = 0 ↔ tors y) :
    ∃ u : C ≃+ D, ∀ x, u (q x) = r (e x) := by
  have rel (x y : A) : r (e x) = r (e y) ↔ q x = q y := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, kr, tors_iff, ← kq, map_sub, sub_eq_zero]
  let s : C → A := fun c => Classical.choose (sq c)
  have hs (c : C) : q (s c) = c := Classical.choose_spec (sq c)
  let f : C → D := fun c => r (e (s c))
  have hf (x : A) : f (q x) = r (e x) := (rel _ _).mpr (hs _)
  have bij : Function.Bijective f := by
    constructor
    · intro c d h
      exact (hs c).symm.trans (((rel (s c) (s d)).mp h).trans (hs d))
    · intro d
      obtain ⟨b,rfl⟩ := sr d
      obtain ⟨a,rfl⟩ := e.surjective b
      exact ⟨q a,hf a⟩
  have add : ∀ c d, f (c+d) = f c + f d := by
    intro c d
    obtain ⟨x,rfl⟩ := sq c
    obtain ⟨y,rfl⟩ := sq d
    rw [← map_add, hf, hf, hf, map_add, map_add]
  exact ⟨{ toEquiv := Equiv.ofBijective f bij, map_add' := add }, hf⟩

/-- The comparison identities for trace/cup product and the Lefschetz
power on representatives descend simultaneously. Primitive means that
the Lefschetz image vanishes modulo torsion. -/
theorem compatible {U V R : Type*} [AddCommGroup U] [AddCommGroup V]
    (e : A ≃+ B) (q : A →+ C) (r : B →+ D)
    (sq : Function.Surjective q) (sr : Function.Surjective r)
    (kq : ∀ x, q x = 0 ↔ tors x) (kr : ∀ y, r y = 0 ↔ tors y)
    (P : C → C → R) (Q : D → D → R)
    (cupTrace : ∀ x y, Q (r (e x)) (r (e y)) = P (q x) (q y))
    (L : A →+ U) (M : B →+ V) (higher : U ≃+ V)
    (lefschetz : ∀ x, M (e x) = higher (L x)) :
    ∃ u : C ≃+ D, (∀ x, u (q x) = r (e x)) ∧
      (∀ c d, Q (u c) (u d) = P c d) ∧
      ∀ c, (∃ x, q x = c ∧ tors (L x)) ↔
        ∃ y, r y = u c ∧ tors (M y) := by
  obtain ⟨u,hu⟩ := descend e q r sq sr kq kr
  refine ⟨u,hu,?_,?_⟩
  · intro c d
    obtain ⟨x,rfl⟩ := sq c
    obtain ⟨y,rfl⟩ := sq d
    rw [hu,hu,cupTrace]
  · intro c
    constructor
    · rintro ⟨x,rfl,h⟩
      exact ⟨e x,(hu x).symm,by rwa [lefschetz,tors_iff]⟩
    · rintro ⟨y,hy,h⟩
      obtain ⟨x,rfl⟩ := e.surjective y
      exact ⟨x,u.injective ((hu x).trans hy),by rwa [lefschetz,tors_iff] at h⟩

end Q473.CE74.Comparison2881
