/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Segments

/-!
# Ranges of bigeodesics with coalescing arms

Deterministic ingredients of `range_eq_of_coalescing_arms` (Part IV, Section 5.3).
On a metric configuration, two bigeodesic segments between the same two vertices are geodesic walks and so
coincide; hence every vertex of one segment is a vertex of the other. Taking the segments between remote common
vertices on the two tails exhausts the range of each bigeodesic.
-/

public section

open SimpleGraph

namespace AhlbergHoffman.A2.EndBoundary

/-- Coalescence is symmetric. -/
theorem coalescingArms_coalesce_symm {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) : Coalesce h g := by
  obtain ⟨i, j, hij⟩ := hc
  exact ⟨j, i, fun k => (hij k).symm⟩

/-- Two bigeodesic segments of a metric configuration with the same endpoints visit the same vertices: if
`q a = q' a'` and `q b = q' b'`, then every `q m` with `a ≤ m ≤ b` is a vertex of `q'`. -/
theorem coalescingArms_mem_range_of_common_ends {ω : Config} (hω : IsMetricConfig ω)
    {q q' : ℤ → ℤ × ℤ} (hbi : IsBigeodesic ω q) (hbi' : IsBigeodesic ω q') {a b a' b' : ℤ}
    (hab : a ≤ b) (hab' : a' ≤ b') (ha : q a = q' a') (hb : q b = q' b') {m : ℤ} (hm₁ : a ≤ m)
    (hm₂ : m ≤ b) : ∃ m' : ℤ, q m = q' m' := by
  have hgeo : IsGeodesic ω (PartC.RowVelocity.segment hbi a b hab) :=
    PartC.RowVelocity.segment_isGeodesic hbi a b hab
  have hgeo' : IsGeodesic ω ((PartC.RowVelocity.segment hbi' a' b' hab').copy ha.symm hb.symm) :=
    PartC.RowVelocity.geodesic_copy _ _ (PartC.RowVelocity.segment_isGeodesic hbi' a' b' hab')
  have heq : PartC.RowVelocity.segment hbi a b hab =
      (PartC.RowVelocity.segment hbi' a' b' hab').copy ha.symm hb.symm :=
    (hω.2.2 (q a) (q b)).unique hgeo hgeo'
  have hlen : (b - a).toNat = (b' - a').toNat := by
    have h := congrArg Walk.length heq
    simpa only [Walk.length_copy, PartC.RowVelocity.segment_length] using h
  refine ⟨a' + (((m - a).toNat : ℕ) : ℤ), ?_⟩
  have h1 := PartC.RowVelocity.segment_getVert hbi a b hab (k := (m - a).toNat) (by omega)
  have h2 := PartC.RowVelocity.segment_getVert hbi' a' b' hab' (k := (m - a).toNat) (by omega)
  have h3 : q m = q (a + (((m - a).toNat : ℕ) : ℤ)) := by
    congr 1
    omega
  rw [h3, ← h1, heq, Walk.getVert_copy, h2]

/-- The range of a bigeodesic is contained in the range of a second bigeodesic whose forward and backward arms
coalesce with those of the first, on a metric configuration. -/
theorem coalescingArms_range_subset {ω : Config} (hω : IsMetricConfig ω) {q q' : ℤ → ℤ × ℤ}
    (hbi : IsBigeodesic ω q) (hbi' : IsBigeodesic ω q')
    (hf : Coalesce (fun k : ℕ => q k) (fun k : ℕ => q' k))
    (hb : Coalesce (fun k : ℕ => q (-(k : ℤ))) (fun k : ℕ => q' (-(k : ℤ)))) :
    Set.range q ⊆ Set.range q' := by
  obtain ⟨i, j, hij⟩ := hf
  obtain ⟨i', j', hij'⟩ := hb
  rintro _ ⟨m, rfl⟩
  have e1 : q (i + m.natAbs) = q' (j + m.natAbs) := by
    simpa only [Nat.cast_add] using hij m.natAbs
  have e2 : q (-(i' + m.natAbs)) = q' (-(j' + m.natAbs)) := by
    simpa only [Nat.cast_add] using hij' m.natAbs
  obtain ⟨m', hm'⟩ := coalescingArms_mem_range_of_common_ends hω hbi hbi'
    (a := -((i' : ℤ) + m.natAbs)) (b := (i : ℤ) + m.natAbs)
    (a' := -((j' : ℤ) + m.natAbs)) (b' := (j : ℤ) + m.natAbs)
    (by omega) (by omega) e2 e1 (m := m) (by omega) (by omega)
  exact ⟨m', hm'.symm⟩

end AhlbergHoffman.A2.EndBoundary
