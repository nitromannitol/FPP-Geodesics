/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Events
public import AhlbergHoffman.Infra.Analytic

/-!
# Measurability and the class of rays of a compatible family

For the rooted selection in the ideal cut lemma, meeting a fixed ideal prefix is an analytic projection,
so it is measurable for the completed measure. For the application of the late-witness lemma, the class
consisting of the rays of a Borel family has a Borel graph. Its covariance, tail closure, and
sector membership follow from the corresponding family properties. These facts do not assert
the existence or compatibility of the rooted infimum.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.Ideal

variable {G FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ}

/-- The class of all rooted rays of a Borel environmental family has a Borel graph. -/
theorem measurableSet_familyRays (hGm : Measurable G) :
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | ∃ x, p.2 = G p.1 x} := by
  apply Transfer.measurableSet_some
  intro x
  have hx : Measurable (fun p : Config × (ℕ → ℤ × ℤ) => G p.1 x) :=
    ((measurable_pi_apply x).comp hGm).comp measurable_fst
  exact measurableSet_eq_fun measurable_snd hx

/-- Covariance of the family gives exactly the covariance hypothesis on the class in the late-witness lemma. -/
theorem familyRays_covariant {ω : Config}
    (hGc : ∀ x z, G (latticeShift z ω) x = fun k => G ω (x + z) k - z)
    (z : ℤ × ℤ) (g : ℕ → ℤ × ℤ) :
    (∃ x, g = G (latticeShift z ω) x) ↔
      ∃ x, (fun k => g k + z) = G ω x := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x + z, ?_⟩
    funext k
    rw [hGc]
    exact sub_add_cancel _ _
  · rintro ⟨x, hx⟩
    refine ⟨x - z, ?_⟩
    funext k
    have hk := congrFun hx k
    rw [hGc, sub_add_cancel]
    exact eq_sub_iff_add_eq.mpr hk

/-- Compatibility supplies the tail-closure hypothesis required by the late-witness lemma. -/
theorem familyRays_tail {ω : Config}
    (hcompat : ∀ x i k, G ω (G ω x i) k = G ω x (i + k))
    {g : ℕ → ℤ × ℤ} (hg : ∃ x, g = G ω x) (i : ℕ) :
    ∃ x, (fun k => g (i + k)) = G ω x := by
  obtain ⟨x, rfl⟩ := hg
  exact ⟨G ω x i, funext fun k => (hcompat x i k).symm⟩

/-- Rooted sector membership gives exactly the class-sector hypothesis in the late-witness lemma. -/
theorem familyRays_sector {ω : Config}
    (hgeo : ∀ x, G ω x ∈ rays ω x)
    (hsector : ∀ x, EndsIcc (FL ω x) (FU ω x) (G ω x))
    {g : ℕ → ℤ × ℤ} (hg : ∃ x, g = G ω x) :
    g ∈ rays ω (g 0) ∧ EndsIcc (FL ω (g 0)) (FU ω (g 0)) g := by
  obtain ⟨x, rfl⟩ := hg
  rw [(hgeo x).1]
  exact ⟨hgeo x, hsector x⟩

/-- The origin event of the late-witness lemma for the family class is precisely the selected ray's property event. -/
theorem familyRays_origin_iff {ω : Config}
    (hroot : ∀ x, G ω x 0 = x) (Pr : Set (ℕ → ℤ × ℤ)) :
    (∃ g ∈ {g | ∃ x, g = G ω x}, g 0 = 0 ∧ g ∈ Pr) ↔ G ω 0 ∈ Pr := by
  constructor
  · rintro ⟨g, ⟨x, rfl⟩, hx, hPr⟩
    have hx0 : x = 0 := (hroot x).symm.trans hx
    simpa only [hx0] using hPr
  · intro hPr
    exact ⟨G ω 0, ⟨0, rfl⟩, hroot 0, hPr⟩

end AhlbergHoffman.A2.PartB.Ideal
