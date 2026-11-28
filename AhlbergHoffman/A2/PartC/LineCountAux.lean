/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Shape.Radial
public import AhlbergHoffman.Bridge.Shift
public import AhlbergHoffman.Infra.Shape.Unique

/-!
# Estimates for geodesic intersections with a line window

Measurability, translation covariance, lattice-point counts, and an expected-count estimate used
by the line-intersection corollary.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartC

local instance countable_gridWalk (u v : ℤ × ℤ) : Countable (grid.Walk u v) :=
  SimpleGraph.Walk.support_injective.countable

/-- The event that a geodesic from `u` to `v` visits `z`. -/
def geoVertexEvent (z u v : ℤ × ℤ) : Set Config :=
  {ω | ∃ p : grid.Walk u v, IsGeodesic ω p ∧ z ∈ p.support}

theorem measurableSet_geoVertexEvent (z u v : ℤ × ℤ) :
    MeasurableSet (geoVertexEvent z u v) := by
  classical
  have hgeo (p : grid.Walk u v) : MeasurableSet {ω : Config | IsGeodesic ω p} := by
    change MeasurableSet {ω : Config | walkCost ω p = passageTime ω u v}
    exact measurableSet_eq_fun (Shape.measurable_walkCost p) (Shape.measurable_passageTime u v)
  have heq : geoVertexEvent z u v =
      ⋃ p : grid.Walk u v, {ω : Config | z ∈ p.support ∧ IsGeodesic ω p} := by
    ext ω
    simp only [geoVertexEvent, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨p, hp, hz⟩
      exact ⟨p, hz, hp⟩
    · rintro ⟨p, hz, hp⟩
      exact ⟨p, hp, hz⟩
  rw [heq]
  exact MeasurableSet.iUnion fun p => by
    by_cases hz : z ∈ p.support
    · simpa [hz] using hgeo p
    · simp [hz]

private theorem latticeShift_eq_comp_edgeShift (z : ℤ × ℤ) (ω : Config) :
    latticeShift z ω = ω ∘ Bridge.edgeShift z := by
  funext e
  apply congrArg ω
  apply Subtype.ext
  rfl

private theorem walkCost_latticeShift (z : ℤ × ℤ) (ω : Config) {u v : ℤ × ℤ}
    (p : grid.Walk u v) :
    walkCost (latticeShift z ω) p =
      walkCost ω (Bridge.walkEquivOfIso (Bridge.shiftIso z) u v p) := by
  rw [latticeShift_eq_comp_edgeShift]
  exact Bridge.walkCost_comp_edgeShift ω z p

private theorem isGeodesic_latticeShift_iff (z : ℤ × ℤ) (ω : Config) {u v : ℤ × ℤ}
    (p : grid.Walk u v) :
    IsGeodesic (latticeShift z ω) p ↔
      IsGeodesic ω (Bridge.walkEquivOfIso (Bridge.shiftIso z) u v p) := by
  unfold IsGeodesic
  rw [walkCost_latticeShift, AhlbergHoffman.A2.passageTime_latticeShift]
  simp only [Bridge.shiftIso_apply]

/-- Translation of a geodesic event, with the environment translated along with its endpoints. -/
theorem geoVertexEvent_translate (v z : ℤ × ℤ) :
    geoVertexEvent z 0 v = latticeShift z ⁻¹' geoVertexEvent 0 (-z) (v - z) := by
  classical
  ext ω
  constructor
  · rintro ⟨p, hp, hz⟩
    let e := Bridge.walkEquivOfIso (Bridge.shiftIso z) (-z) (v - z)
    have h0 : Bridge.shiftIso z (-z) = (0 : ℤ × ℤ) := by
      simp [Bridge.shiftIso_apply]
    have hv : Bridge.shiftIso z (v - z) = v := by
      simp [Bridge.shiftIso_apply]
    let p' : grid.Walk (Bridge.shiftIso z (-z)) (Bridge.shiftIso z (v - z)) :=
      p.copy h0.symm hv.symm
    let q : grid.Walk (-z) (v - z) := e.symm p'
    have heq : e q = p' := Equiv.apply_symm_apply e p'
    have hp' : IsGeodesic ω p' := by
      unfold IsGeodesic at hp ⊢
      rw [Glue.walkCost_copy]
      simpa [h0, hv] using hp
    have hq : IsGeodesic (latticeShift z ω) q := by
      apply (isGeodesic_latticeShift_iff z ω q).2
      rw [heq]
      exact hp'
    refine ⟨q, hq, ?_⟩
    have hs := Bridge.support_walkEquivOfIso (Bridge.shiftIso z) q
    have hmem : z ∈ (e q).support := by
      rw [heq, SimpleGraph.Walk.support_copy]
      exact hz
    rw [hs, List.mem_map] at hmem
    rcases hmem with ⟨a, ha, hza⟩
    have ha0 : a = 0 := by
      have h : a + z = z := by simpa [Bridge.shiftIso_apply] using hza
      have : a + z = 0 + z := by simpa using h
      exact add_right_cancel this
    simpa [ha0] using ha
  · rintro ⟨p, hp, hz⟩
    let e := Bridge.walkEquivOfIso (Bridge.shiftIso z) (-z) (v - z)
    have h0 : Bridge.shiftIso z (-z) = (0 : ℤ × ℤ) := by
      simp [Bridge.shiftIso_apply]
    have hv : Bridge.shiftIso z (v - z) = v := by
      simp [Bridge.shiftIso_apply]
    let p' : grid.Walk (Bridge.shiftIso z (-z)) (Bridge.shiftIso z (v - z)) := e p
    have hq : IsGeodesic ω p' := by
      simpa [p'] using (isGeodesic_latticeShift_iff z ω p).1 hp
    let q : grid.Walk 0 v := p'.copy h0 hv
    have hq' : IsGeodesic ω q := by
      unfold IsGeodesic at hq ⊢
      rw [Glue.walkCost_copy]
      simpa [h0, hv] using hq
    refine ⟨q, hq', ?_⟩
    have hs := Bridge.support_walkEquivOfIso (Bridge.shiftIso z) p
    have hz' : z ∈ (e p).support := by
      rw [hs, List.mem_map]
      exact ⟨0, hz, by simp [Bridge.shiftIso_apply]⟩
    have hz'' : z ∈ p'.support := by simpa [p'] using hz'
    simpa [q, SimpleGraph.Walk.support_copy] using hz''

theorem measure_geoVertexEvent_eq_shifted (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsTranslationInvariant P) (v z : ℤ × ℤ) :
    P (geoVertexEvent z 0 v) = P (geoVertexEvent 0 (-z) (v - z)) := by
  rw [geoVertexEvent_translate]
  calc
    P (latticeShift z ⁻¹' geoVertexEvent 0 (-z) (v - z)) =
        P.map (latticeShift z) (geoVertexEvent 0 (-z) (v - z)) := by
          symm
          exact Measure.map_apply (measurable_latticeShift z)
            (measurableSet_geoVertexEvent 0 (-z) (v - z))
    _ = P (geoVertexEvent 0 (-z) (v - z)) := by
      congr 1
      exact (hP z).map_eq

/-- The deterministic set in the fixed line window. -/
noncomputable def lineWindowFinset (M : ℝ) (v : ℤ × ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact (Shape.box (Nat.ceil (max 0 (M * ‖toPlane v‖)))).filter fun z =>
    (∃ t : ℝ, toPlane z = t • toPlane v) ∧
      |(z.1 : ℝ)| ≤ M * ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ M * ‖toPlane v‖

private def lineCoordinate (v z : ℤ × ℤ) : ℤ :=
  if v.1 = 0 then z.2 else z.1

private theorem lineCoordinate_injective {v : ℤ × ℤ} (hv : v ≠ 0) :
    Set.InjOn (lineCoordinate v) {z : ℤ × ℤ | ∃ t : ℝ, toPlane z = t • toPlane v} := by
  intro z hz w hw hcoord
  rcases hz with ⟨s, hs⟩
  rcases hw with ⟨t, ht⟩
  by_cases hv₁ : v.1 = 0
  · have hv₂ : v.2 ≠ 0 := by
      intro h
      apply hv
      exact Prod.ext hv₁ h
    have hcoord' : z.2 = w.2 := by simpa [lineCoordinate, hv₁] using hcoord
    have hsz : (z.2 : ℝ) = s * (v.2 : ℝ) := by
      have h := congrArg (fun x : Plane => x 1) hs
      simpa [Shape.toPlane_apply_one, PiLp.smul_apply] using h
    have htz : (w.2 : ℝ) = t * (v.2 : ℝ) := by
      have h := congrArg (fun x : Plane => x 1) ht
      simpa [Shape.toPlane_apply_one, PiLp.smul_apply] using h
    have hv₂' : (v.2 : ℝ) ≠ 0 := by exact_mod_cast hv₂
    have hst : s = t := by
      apply (mul_right_cancel₀ hv₂')
      calc
        s * (v.2 : ℝ) = (z.2 : ℝ) := hsz.symm
        _ = (w.2 : ℝ) := by exact_mod_cast hcoord'
        _ = t * (v.2 : ℝ) := htz
    have hz₁ : (z.1 : ℝ) = s * (v.1 : ℝ) := by
      have h := congrArg (fun x : Plane => x 0) hs
      simpa [Shape.toPlane_apply_zero, PiLp.smul_apply] using h
    have hw₁ : (w.1 : ℝ) = t * (v.1 : ℝ) := by
      have h := congrArg (fun x : Plane => x 0) ht
      simpa [Shape.toPlane_apply_zero, PiLp.smul_apply] using h
    have hz₁' : (z.1 : ℝ) = (w.1 : ℝ) := by
      calc
        (z.1 : ℝ) = s * (v.1 : ℝ) := hz₁
        _ = t * (v.1 : ℝ) := by rw [hst]
        _ = (w.1 : ℝ) := hw₁.symm
    have hz₁'' : z.1 = w.1 := by exact_mod_cast hz₁'
    exact Prod.ext hz₁'' hcoord'
  · have hcoord' : z.1 = w.1 := by simpa [lineCoordinate, hv₁] using hcoord
    have hsz : (z.1 : ℝ) = s * (v.1 : ℝ) := by
      have h := congrArg (fun x : Plane => x 0) hs
      simpa [Shape.toPlane_apply_zero, PiLp.smul_apply] using h
    have htz : (w.1 : ℝ) = t * (v.1 : ℝ) := by
      have h := congrArg (fun x : Plane => x 0) ht
      simpa [Shape.toPlane_apply_zero, PiLp.smul_apply] using h
    have hv₁' : (v.1 : ℝ) ≠ 0 := by exact_mod_cast hv₁
    have hst : s = t := by
      apply (mul_right_cancel₀ hv₁')
      calc
        s * (v.1 : ℝ) = (z.1 : ℝ) := hsz.symm
        _ = (w.1 : ℝ) := by exact_mod_cast hcoord'
        _ = t * (v.1 : ℝ) := htz
    have hz₂ : (z.2 : ℝ) = s * (v.2 : ℝ) := by
      have h := congrArg (fun x : Plane => x 1) hs
      simpa [Shape.toPlane_apply_one, PiLp.smul_apply] using h
    have hw₂ : (w.2 : ℝ) = t * (v.2 : ℝ) := by
      have h := congrArg (fun x : Plane => x 1) ht
      simpa [Shape.toPlane_apply_one, PiLp.smul_apply] using h
    have hz₂' : (z.2 : ℝ) = (w.2 : ℝ) := by
      calc
        (z.2 : ℝ) = s * (v.2 : ℝ) := hz₂
        _ = t * (v.2 : ℝ) := by rw [hst]
        _ = (w.2 : ℝ) := hw₂.symm
    have hz₂'' : z.2 = w.2 := by exact_mod_cast hz₂'
    exact Prod.ext hcoord' hz₂''

theorem lineWindowFinset_mem {M : ℝ} {v z : ℤ × ℤ} (hM : 0 ≤ M) :
    z ∈ lineWindowFinset M v ↔
      (∃ t : ℝ, toPlane z = t • toPlane v) ∧
        |(z.1 : ℝ)| ≤ M * ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ M * ‖toPlane v‖ := by
  classical
  simp only [lineWindowFinset, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    apply Shape.mem_box
    have hA : 0 ≤ M * ‖toPlane v‖ := mul_nonneg hM (norm_nonneg _)
    have hceil : M * ‖toPlane v‖ ≤ (Nat.ceil (max 0 (M * ‖toPlane v‖)) : ℝ) := by
      calc
        M * ‖toPlane v‖ ≤ max 0 (M * ‖toPlane v‖) := le_max_right _ _
        _ ≤ (Nat.ceil (max 0 (M * ‖toPlane v‖)) : ℝ) := Nat.le_ceil _
    have h1 : |(z.1 : ℝ)| ≤ (Nat.ceil (max 0 (M * ‖toPlane v‖)) : ℝ) := h.2.1.trans hceil
    have h2 : |(z.2 : ℝ)| ≤ (Nat.ceil (max 0 (M * ‖toPlane v‖)) : ℝ) := h.2.2.trans hceil
    have hi1 : |z.1| ≤ (Nat.ceil (max 0 (M * ‖toPlane v‖)) : ℤ) := by exact_mod_cast h1
    have hi2 : |z.2| ≤ (Nat.ceil (max 0 (M * ‖toPlane v‖)) : ℤ) := by exact_mod_cast h2
    have hn1 : z.1.natAbs ≤ Nat.ceil (max 0 (M * ‖toPlane v‖)) := by
      rw [Int.abs_eq_natAbs] at hi1
      exact_mod_cast hi1
    have hn2 : z.2.natAbs ≤ Nat.ceil (max 0 (M * ‖toPlane v‖)) := by
      rw [Int.abs_eq_natAbs] at hi2
      exact_mod_cast hi2
    simpa [Shape.supNorm, max_le_iff] using And.intro hn1 hn2

theorem card_lineWindowFinset_le {M : ℝ} {v : ℤ × ℤ} (hM : 0 ≤ M) (hv : v ≠ 0) :
    (lineWindowFinset M v).card ≤ 2 * Nat.ceil (M * ‖toPlane v‖) + 1 := by
  classical
  let F := lineWindowFinset M v
  let R := Nat.ceil (M * ‖toPlane v‖)
  let J : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hA : 0 ≤ M * ‖toPlane v‖ := mul_nonneg hM (norm_nonneg _)
  have hceil : M * ‖toPlane v‖ ≤ (R : ℝ) := by
    simpa [R, max_eq_right hA] using (Nat.le_ceil (M * ‖toPlane v‖))
  have hmaps : ∀ z ∈ F, lineCoordinate v z ∈ J := by
    intro z hz
    have hz' := (lineWindowFinset_mem hM).1 hz
    by_cases hfirst : v.1 = 0
    · have habs : |(z.2 : ℝ)| ≤ (R : ℝ) := hz'.2.2.trans hceil
      rw [Finset.mem_Icc, lineCoordinate, ite_eq_left hfirst]
      rcases abs_le.mp habs with ⟨hlo, hhi⟩
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    · have habs : |(z.1 : ℝ)| ≤ (R : ℝ) := hz'.2.1.trans hceil
      rw [Finset.mem_Icc, lineCoordinate, ite_eq_right hfirst]
      rcases abs_le.mp habs with ⟨hlo, hhi⟩
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hinj : Set.InjOn (lineCoordinate v) (F : Set (ℤ × ℤ)) := by
    intro z hz w hw heq
    apply lineCoordinate_injective hv
    · exact ((lineWindowFinset_mem hM).1 (Finset.mem_coe.mp hz)).1
    · exact ((lineWindowFinset_mem hM).1 (Finset.mem_coe.mp hw)).1
    · exact heq
  have hcard := Finset.card_le_card_of_injOn (f := lineCoordinate v) hmaps hinj
  have hJ : J.card = 2 * R + 1 := by
    change (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1
    rw [Int.card_Icc]
    have : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
    exact congrArg id this
  change F.card ≤ 2 * R + 1
  rw [← hJ]
  exact hcard

private theorem card_filter_lineCoordinate_Icc {v : ℤ × ℤ} (hv : v ≠ 0)
    (F : Finset (ℤ × ℤ)) (hline : ∀ z ∈ F, ∃ t : ℝ, toPlane z = t • toPlane v)
    (p : (ℤ × ℤ) → Prop) [DecidablePred p] {a b : ℤ}
    (hrange : ∀ z ∈ F, p z → lineCoordinate v z ∈ Finset.Icc a b) :
    (F.filter p).card ≤ (Finset.Icc a b).card := by
  classical
  have hmaps : ∀ z ∈ F.filter p, lineCoordinate v z ∈ Finset.Icc a b := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzF, hp⟩
    exact hrange z hzF hp
  have hinj : Set.InjOn (lineCoordinate v) (F.filter p : Set (ℤ × ℤ)) := by
    intro z hz w hw heq
    apply lineCoordinate_injective hv
    · exact hline z (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).1
    · exact hline w (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).1
    · exact heq
  exact Finset.card_le_card_of_injOn (f := lineCoordinate v) hmaps hinj

/-- A line window has at most `4 R + 2` vertices within lattice-coordinate distance `R`
of either endpoint. -/
theorem card_lineWindow_near_endpoints_le {M : ℝ} {v : ℤ × ℤ} (hM : 0 ≤ M)
    (hv : v ≠ 0) (R : ℕ) :
    ((lineWindowFinset M v).filter fun z =>
      min (max |z.1| |z.2|) (max |(v - z).1| |(v - z).2|) < (R : ℤ)).card ≤ 4 * R + 2 := by
  classical
  let F := lineWindowFinset M v
  let near0 : (ℤ × ℤ) → Prop := fun z => max |z.1| |z.2| < (R : ℤ)
  let nearV : (ℤ × ℤ) → Prop := fun z => max |(v - z).1| |(v - z).2| < (R : ℤ)
  let bad : (ℤ × ℤ) → Prop := fun z => min (max |z.1| |z.2|)
    (max |(v - z).1| |(v - z).2|) < (R : ℤ)
  let A := F.filter near0
  let B := F.filter nearV
  let D := F.filter bad
  have hline : ∀ z ∈ F, ∃ t : ℝ, toPlane z = t • toPlane v := by
    intro z hz
    exact ((lineWindowFinset_mem hM).1 hz).1
  have hsub : D ⊆ A ∪ B := by
    intro z hz
    have hbad : bad z := (Finset.mem_filter.mp hz).2
    have hmin : min (max |z.1| |z.2|) (max |(v - z).1| |(v - z).2|) < (R : ℤ) := hbad
    rw [min_lt_iff] at hmin
    rcases hmin with h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, h⟩))
  have hA : A.card ≤ 2 * R + 1 := by
    have hrange : ∀ z ∈ F, near0 z →
        lineCoordinate v z ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
      intro z hz hp
      change max |z.1| |z.2| < (R : ℤ) at hp
      by_cases hv₁ : v.1 = 0
      · rw [lineCoordinate, ite_eq_left hv₁]
        have hle : |z.2| < (R : ℤ) := lt_of_le_of_lt (le_max_right _ _) hp
        have habs := abs_lt.mp hle
        exact Finset.mem_Icc.mpr ⟨le_of_lt habs.1, le_of_lt habs.2⟩
      · rw [lineCoordinate, ite_eq_right hv₁]
        have hle : |z.1| < (R : ℤ) := lt_of_le_of_lt (le_max_left _ _) hp
        have habs := abs_lt.mp hle
        exact Finset.mem_Icc.mpr ⟨le_of_lt habs.1, le_of_lt habs.2⟩
    have hcount := card_filter_lineCoordinate_Icc hv F hline near0
      (a := -(R : ℤ)) (b := (R : ℤ)) hrange
    have hinterval : (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 := by
      rw [Int.card_Icc]
      have hnat : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
      exact hnat
    calc
      A.card = (F.filter near0).card := by rfl
      _ ≤ (Finset.Icc (-(R : ℤ)) (R : ℤ)).card := hcount
      _ = 2 * R + 1 := hinterval
  have hB : B.card ≤ 2 * R + 1 := by
    have hrange : ∀ z ∈ F, nearV z →
        lineCoordinate v z ∈ Finset.Icc (lineCoordinate v v - (R : ℤ))
          (lineCoordinate v v + (R : ℤ)) := by
      intro z hz hp
      change max |(v - z).1| |(v - z).2| < (R : ℤ) at hp
      by_cases hv₁ : v.1 = 0
      ·
        have hle : |(v - z).2| < (R : ℤ) := lt_of_le_of_lt (le_max_right _ _) hp
        have habs := abs_lt.mp hle
        have habs' : -(R : ℤ) < v.2 - z.2 ∧ v.2 - z.2 < (R : ℤ) := by
          simpa using habs
        have hbounds : v.2 - (R : ℤ) ≤ z.2 ∧ z.2 ≤ v.2 + (R : ℤ) := by omega
        have hmem : z.2 ∈ Finset.Icc (v.2 - (R : ℤ)) (v.2 + (R : ℤ)) :=
          Finset.mem_Icc.mpr hbounds
        simpa [lineCoordinate, hv₁] using hmem
      ·
        have hle : |(v - z).1| < (R : ℤ) := lt_of_le_of_lt (le_max_left _ _) hp
        have habs := abs_lt.mp hle
        have habs' : -(R : ℤ) < v.1 - z.1 ∧ v.1 - z.1 < (R : ℤ) := by
          simpa using habs
        have hbounds : v.1 - (R : ℤ) ≤ z.1 ∧ z.1 ≤ v.1 + (R : ℤ) := by omega
        have hmem : z.1 ∈ Finset.Icc (v.1 - (R : ℤ)) (v.1 + (R : ℤ)) :=
          Finset.mem_Icc.mpr hbounds
        simpa [lineCoordinate, hv₁] using hmem
    have hcount := card_filter_lineCoordinate_Icc hv F hline nearV
      (a := lineCoordinate v v - (R : ℤ)) (b := lineCoordinate v v + (R : ℤ)) hrange
    have hinterval :
        (Finset.Icc (lineCoordinate v v - (R : ℤ))
          (lineCoordinate v v + (R : ℤ))).card = 2 * R + 1 := by
      rw [Int.card_Icc]
      have hnat :
          ((lineCoordinate v v + (R : ℤ)) + 1 -
            (lineCoordinate v v - (R : ℤ))).toNat = 2 * R + 1 := by omega
      exact hnat
    calc
      B.card = (F.filter nearV).card := by rfl
      _ ≤ (Finset.Icc (lineCoordinate v v - (R : ℤ))
        (lineCoordinate v v + (R : ℤ))).card := hcount
      _ = 2 * R + 1 := hinterval
  have hD : D.card ≤ A.card + B.card := by
    calc
      D.card ≤ (A ∪ B).card := Finset.card_le_card hsub
      _ ≤ A.card + B.card := Finset.card_union_le A B
  calc
    D.card ≤ A.card + B.card := hD
    _ ≤ (2 * R + 1) + (2 * R + 1) := Nat.add_le_add hA hB
    _ = 4 * R + 2 := by omega

/-- The expected number of geodesic visits in a finite line window is the sum of the visit
probabilities of its lattice vertices. -/
theorem lintegral_lineWindow_geoSet_eq_sum (P : Measure Config) [IsProbabilityMeasure P]
    {M : ℝ} {v : ℤ × ℤ} :
    ∫⁻ ω, ((({z : ℤ × ℤ | ω ∈ geoVertexEvent z 0 v ∧
      z ∈ lineWindowFinset M v}.encard : ℕ∞) : ℝ≥0∞)) ∂P =
      ∑ z ∈ lineWindowFinset M v, P (geoVertexEvent z 0 v) := by
  classical
  let F := lineWindowFinset M v
  have hset (ω : Config) :
      {z : ℤ × ℤ | ω ∈ geoVertexEvent z 0 v ∧ z ∈ F} =
        (F.filter fun z => ω ∈ geoVertexEvent z 0 v : Finset (ℤ × ℤ)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨hz, hF⟩
      exact ⟨hF, hz⟩
    · rintro ⟨hF, hz⟩
      exact ⟨hz, hF⟩
  have hcard (ω : Config) :
      (({z : ℤ × ℤ | ω ∈ geoVertexEvent z 0 v ∧ z ∈ F}.encard : ℕ∞) : ℝ≥0∞) =
        ((F.filter fun z => ω ∈ geoVertexEvent z 0 v).card : ℝ≥0∞) := by
    rw [hset ω, Set.encard_coe_eq_coe_finsetCard]
    norm_cast
  have hpoint (ω : Config) :
      ((F.filter fun z => ω ∈ geoVertexEvent z 0 v).card : ℝ≥0∞) =
        ∑ z ∈ F, (geoVertexEvent z 0 v).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    calc
      ((F.filter fun z => ω ∈ geoVertexEvent z 0 v).card : ℝ≥0∞) =
          ∑ z ∈ F.filter (fun z => ω ∈ geoVertexEvent z 0 v), (1 : ℝ≥0∞) := by simp
      _ = ∑ z ∈ F, if ω ∈ geoVertexEvent z 0 v then 1 else 0 := by
        rw [Finset.sum_filter]
      _ = ∑ z ∈ F, (geoVertexEvent z 0 v).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
        simp [Set.indicator]
  calc
    ∫⁻ ω, ((({z : ℤ × ℤ | ω ∈ geoVertexEvent z 0 v ∧
      z ∈ lineWindowFinset M v}.encard : ℕ∞) : ℝ≥0∞)) ∂P =
        ∫⁻ ω, ∑ z ∈ F, (geoVertexEvent z 0 v).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
          refine lintegral_congr_ae ?_
          exact ae_of_all _ fun ω => (hcard ω).trans (hpoint ω)
    _ = ∑ z ∈ F, ∫⁻ ω, (geoVertexEvent z 0 v).indicator
        (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
          rw [lintegral_finsetSum F (by
            intro z hz
            exact measurable_const.indicator (measurableSet_geoVertexEvent z 0 v))]
    _ = ∑ z ∈ F, P (geoVertexEvent z 0 v) := by
          apply Finset.sum_congr rfl
          intro z hz
          exact lintegral_indicator_one (measurableSet_geoVertexEvent z 0 v)

/-- A uniform bound away from the endpoints gives a corresponding expected-count bound. -/
theorem lintegral_lineWindow_geoSet_le (P : Measure Config) [IsProbabilityMeasure P]
    {M : ℝ} {v : ℤ × ℤ} (R : ℕ) (s : ℝ≥0∞)
    (hgood : ∀ z ∈ lineWindowFinset M v,
      ¬ min (max |z.1| |z.2|) (max |(v - z).1| |(v - z).2|) < (R : ℤ) →
      P (geoVertexEvent z 0 v) ≤ s) :
    ∫⁻ ω, ((({z : ℤ × ℤ | ω ∈ geoVertexEvent z 0 v ∧
      z ∈ lineWindowFinset M v}.encard : ℕ∞) : ℝ≥0∞)) ∂P ≤
        (((lineWindowFinset M v).filter fun z =>
          min (max |z.1| |z.2|) (max |(v - z).1| |(v - z).2|) < (R : ℤ)).card : ℝ≥0∞) +
          (lineWindowFinset M v).card * s := by
  classical
  rw [lintegral_lineWindow_geoSet_eq_sum P]
  let F := lineWindowFinset M v
  let bad : (ℤ × ℤ) → Prop := fun z =>
    min (max |z.1| |z.2|) (max |(v - z).1| |(v - z).2|) < (R : ℤ)
  have hsplit := Finset.sum_filter_add_sum_filter_not F bad (fun z => P (geoVertexEvent z 0 v))
  have hbad :
      ∑ z ∈ F.filter bad, P (geoVertexEvent z 0 v) ≤
        (F.filter bad).card := by
    calc
      ∑ z ∈ F.filter bad, P (geoVertexEvent z 0 v) ≤
          ∑ z ∈ F.filter bad, (1 : ℝ≥0∞) := by
            apply Finset.sum_le_sum
            intro z hz
            calc
              P (geoVertexEvent z 0 v) ≤ P Set.univ := measure_mono (Set.subset_univ _)
              _ = 1 := measure_univ
      _ = (F.filter bad).card := by simp
  have hgood' :
      ∑ z ∈ F.filter (fun z => ¬ bad z), P (geoVertexEvent z 0 v) ≤
        (F.filter (fun z => ¬ bad z)).card * s := by
    calc
      ∑ z ∈ F.filter (fun z => ¬ bad z), P (geoVertexEvent z 0 v) ≤
          ∑ z ∈ F.filter (fun z => ¬ bad z), s := by
            apply Finset.sum_le_sum
            intro z hz
            exact hgood z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
      _ = (F.filter (fun z => ¬ bad z)).card * s := by simp [nsmul_eq_mul]
  have hcard : (F.filter (fun z => ¬ bad z)).card ≤ F.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hcard' :
      (F.filter (fun z => ¬ bad z)).card * s ≤ F.card * s := by
    gcongr
  calc
    ∑ z ∈ F, P (geoVertexEvent z 0 v) =
        (∑ z ∈ F.filter bad, P (geoVertexEvent z 0 v)) +
          ∑ z ∈ F.filter (fun z => ¬ bad z), P (geoVertexEvent z 0 v) := hsplit.symm
    _ ≤ (F.filter bad).card + (F.filter (fun z => ¬ bad z)).card * s := add_le_add hbad hgood'
    _ ≤ (F.filter bad).card + F.card * s := add_le_add (le_refl _) hcard'

end AhlbergHoffman.A2.PartC
