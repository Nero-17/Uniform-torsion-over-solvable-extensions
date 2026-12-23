import Mathlib

namespace Q473.CE74.OrbitCenter
variable {Ray Cone Point : Type*}

def infiniteBoundary (finiteMonodromy : Ray → Prop) (divisor : Ray → Set Point) :
    Set Point := {p | ∃ r, ¬ finiteMonodromy r ∧ p ∈ divisor r}

theorem center_avoids (orbit : Cone → Set Point) (face : Cone → Cone → Prop)
    (generators : Cone → Set Ray) (divisor : Ray → Set Point)
    (finiteMonodromy : Ray → Prop)
    (orbitClosure : ∀ r, divisor r = {p | ∃ σ, r ∈ generators σ ∧ p ∈ orbit σ})
    (disjointOrbits : ∀ {p σ τ}, p ∈ orbit σ → p ∈ orbit τ → σ = τ)
    (support : Cone) (center : Point) (centerOrbit : center ∈ orbit support)
    (finiteFace : Cone) (contained : face support finiteFace)
    (faceRays : ∀ {σ τ}, face σ τ → generators σ ⊆ generators τ)
    (finiteRays : ∀ r ∈ generators finiteFace, finiteMonodromy r) :
    center ∉ infiniteBoundary finiteMonodromy divisor := by
  rintro ⟨r, hinfinite, hr⟩
  rw [orbitClosure r] at hr
  obtain ⟨σ, hrσ, hc⟩ := hr
  have he : σ = support := disjointOrbits hc centerOrbit
  subst σ
  exact hinfinite (finiteRays r (faceRays contained hrσ))

theorem all_centers_avoid {V : Type*} (orbit : Cone → Set Point)
    (generators : Cone → Set Ray) (divisor : Ray → Set Point)
    (finiteMonodromy : Ray → Prop)
    (orbitClosure : ∀ r, divisor r = {p | ∃ σ, r ∈ generators σ ∧ p ∈ orbit σ})
    (disjointOrbits : ∀ {p σ τ}, p ∈ orbit σ → p ∈ orbit τ → σ = τ)
    (support : V → Cone) (center : V → Point)
    (centerOrbit : ∀ v, center v ∈ orbit (support v))
    (finiteRays : ∀ v, ∀ r ∈ generators (support v), finiteMonodromy r) :
    Set.range center ⊆ (infiniteBoundary finiteMonodromy divisor)ᶜ := by
  rintro _ ⟨v,rfl⟩
  exact center_avoids orbit Eq generators divisor finiteMonodromy orbitClosure
    disjointOrbits (support v) (center v) (centerOrbit v) (support v) rfl
    (by intro σ τ h; subst τ; exact Set.Subset.rfl) (finiteRays v)
end Q473.CE74.OrbitCenter
#print axioms Q473.CE74.OrbitCenter.all_centers_avoid
