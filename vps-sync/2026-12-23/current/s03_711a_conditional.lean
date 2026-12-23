import Mathlib

namespace Q473.CE74.Quotient711a

variable {A B : Type*} [CommRing A] [CommRing B]

-- A is O modulo p^m. The two deep summands of P vanish here.
theorem reduceP (p : A) (m : ℕ) (hp : p ^ m = 0)
    (w x y : A × A) (c : A) :
    c • w + p ^ m • x + p ^ (2*m) • y = c • w := by
  rw [two_mul, pow_add, hp]
  simp

-- H, E12, E21 and the scalar part respectively.
def block (a b c t : A) (x : A × A) : A × A :=
  (a*x.1 + b*x.2 + t*x.1, c*x.1 - a*x.2 + t*x.2)

def act (i : B →+* A) (p ω U v sv : A) (L : ℕ)
    (a b c d e f g : B) : A × A :=
  U • block (i a) (i b) (i c) 0 (v,0) +
  p^L • block (i d) (i e) (i f) (p*ω*i g) (sv,0)

def lists (i : B →+* A) (p ω r : A) (L : ℕ) (a c d f g : B) : A × A :=
  (i a + p^L*r*i d + p^(L+1)*ω*r*i g, i c + p^L*r*i f)

theorem normalized (i : B →+* A) (p ω : A) (u v : Aˣ) (N L : ℕ)
    (sv : A) (hs : sv = (u : A) * (v : A)) (a b c d e f g : B) :
    act i p ω ((u : A)^N) v sv L a b c d e f g =
      ((u : A)^N * (v : A)) •
        lists i p ω (↑(u ^ (1 - (N : ℤ))) : A) L a c d f g := by
  have hr : (u : A)^N * (↑(u ^ (1 - (N : ℤ))) : A) = (u : A) := by
    have h : u ^ N * u ^ (1 - (N : ℤ)) = u := by
      rw [← zpow_natCast, ← zpow_add, show (N : ℤ) + (1 - (N : ℤ)) = 1 by ring,
        zpow_one]
    simpa using congrArg (fun z : Aˣ => (z : A)) h
  subst sv
  apply Prod.ext <;> simp [act, block, lists, pow_succ]
  · linear_combination -(v : A) * (p^L*i d + p^L*p*ω*i g) * hr
  · linear_combination -(v : A) * p^L * i f * hr

-- Every choice of the five independent coefficients lifts, with both
-- upper-right entries zero. The imaginary scalar affects only coordinate one.
theorem image_iff (i : B →+* A) (p ω : A) (u v : Aˣ) (N L : ℕ)
    (sv : A) (hs : sv = (u : A) * (v : A)) (y : A × A) :
    (∃ a b c d e f g, act i p ω ((u : A)^N) v sv L a b c d e f g = y) ↔
    (∃ a c d f g, ((u : A)^N * (v : A)) •
        lists i p ω (↑(u ^ (1 - (N : ℤ))) : A) L a c d f g = y) := by
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    exact ⟨a,c,d,f,g,(normalized i p ω u v N L sv hs a b c d e f g).symm.trans h⟩
  · rintro ⟨a,c,d,f,g,h⟩
    exact ⟨a,0,c,d,0,f,g,(normalized i p ω u v N L sv hs a 0 c d 0 f g).trans h⟩

theorem bottom (U : Aˣ) (t x y : A) :
    U.val • block 1 0 0 0 (t * (↑(U⁻¹) * x), 0) +
    U.val • block 0 0 1 0 (t * (↑(U⁻¹) * y), 0) = (t*x,t*y) := by
  apply Prod.ext <;> simp [block]
  · linear_combination t*x * U.val_inv
  · linear_combination t*y * U.val_inv

theorem difference_image {X Y : Type*} (D F : X → Y) (e : Equiv.Perm X)
    (h : ∀ x, D x = F (e x)) : Set.range D = Set.range F := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨e x,(h x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨e.symm x, by simp [h]⟩

end Q473.CE74.Quotient711a
