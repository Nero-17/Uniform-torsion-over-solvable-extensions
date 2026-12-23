import Mathlib

namespace Q473.CE74.FirstInverse

variable {Ω X Y I : Type*} [Field Ω] [LinearOrder I]
variable {U J : I → Type*}

/-- Chart coordinates and denominator indices may vary with the chart. -/
structure Atlas (Ω X Y I : Type*) [Field Ω] (U J : I → Type*) where
  R : X → Y → Prop
  P : (i : I) → X → U i → Prop
  point : (i : I) → U i → Y
  f : (i : I) → X → U i → J i → Ω
  cover : ∀ x y, R x y ↔ ∃ i u, P i x u ∧ point i u = y
  inj : ∀ i x u w, P i x u → P i x w → point i u = point i w → u = w
  nz : ∀ i x u, P i x u → ∀ j, f i x u j ≠ 0

variable (A : Atlas Ω X Y I U J) (x : X)

structure Code where
  i : I
  u : U i
  v : J i → Ω
  valid : A.P i x u
  first : ∀ k, k < i → ∀ w, A.P k x w → A.point k w ≠ A.point i u
  inverse : ∀ j, A.f i x u j * v j = 1

def decode (c : Code A x) : {y // A.R x y} :=
  ⟨A.point c.i c.u, (A.cover x _).mpr ⟨c.i, c.u, c.valid, rfl⟩⟩

theorem decode_injective : Function.Injective (decode A x) := by
  rintro ⟨i,u,v,hu,hi,hv⟩ ⟨k,w,z,hw,hk,hz⟩ h
  have eq : A.point i u = A.point k w := congrArg Subtype.val h
  have ik : i = k := by
    rcases lt_trichotomy i k with lt | same | gt
    · exact (hk i lt u hu eq).elim
    · exact same
    · exact (hi k gt w hw eq.symm).elim
  subst k
  have uw := A.inj i x u w hu hw eq
  subst w
  have vz : v = z := by
    funext j
    exact mul_left_cancel₀ (A.nz i x u hu j) ((hv j).trans (hz j).symm)
  subst z
  rfl

variable [Fintype I]

theorem decode_surjective : Function.Surjective (decode A x) := by
  classical
  intro y
  let S := Finset.univ.filter (fun i => ∃ u, A.P i x u ∧ A.point i u = y.val)
  have mem (i : I) : i ∈ S ↔ ∃ u, A.P i x u ∧ A.point i u = y.val := by
    simp [S]
  have ne : S.Nonempty := by
    obtain ⟨i,hi⟩ := (A.cover x y.val).mp y.property
    exact ⟨i, (mem i).mpr hi⟩
  let i := S.min' ne
  obtain ⟨u,hu,eq⟩ := (mem i).mp (Finset.min'_mem S ne)
  have first : ∀ k, k < i → ∀ w, A.P k x w → A.point k w ≠ A.point i u := by
    intro k hlt w hw he
    have hk : k ∈ S := (mem k).mpr ⟨w,hw,he.trans eq⟩
    exact (not_le_of_gt hlt) (Finset.min'_le S k hk)
  refine ⟨⟨i,u,fun j => (A.f i x u j)⁻¹,hu,first,?_⟩, Subtype.ext eq⟩
  exact fun j => mul_inv_cancel₀ (A.nz i x u hu j)

noncomputable def encode : {y // A.R x y} ≃ Code A x :=
  (Equiv.ofBijective (decode A x) ⟨decode_injective A x, decode_surjective A x⟩).symm

theorem encode_projection (y : {y // A.R x y}) :
    (x, A.point (encode A x y).i (encode A x y).u) = (x, y.val) := by
  have h : decode A x (encode A x y) = y := (encode A x).symm_apply_apply y
  exact congrArg (fun z : {y // A.R x y} => (x, z.val)) h

theorem decode_projection (c : Code A x) :
    (x, ((encode A x).symm c).val) = (x, A.point c.i c.u) := rfl

theorem distinct_samples (b : ℕ) :
    Nonempty (Fin (b + 1) ↪ {y // A.R x y}) ↔
    Nonempty (Fin (b + 1) ↪ Code A x) := by
  constructor
  · rintro ⟨s⟩
    exact ⟨s.trans (encode A x).toEmbedding⟩
  · rintro ⟨s⟩
    exact ⟨s.trans (encode A x).symm.toEmbedding⟩

end Q473.CE74.FirstInverse
