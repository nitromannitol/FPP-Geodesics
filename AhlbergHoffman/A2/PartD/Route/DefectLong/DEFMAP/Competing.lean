/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFMAP.Select
public import AhlbergHoffman.A2.PartD.Route.RayMeasurability
public import AhlbergHoffman.A2.PartC.LinesAux.Calibration.Busemann
public import AhlbergHoffman.R418.Rayb.Cocycle

/-! # Measurability of the competing event and a measurable low-defect witness -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartD

/-- The defect of a vertex for the Busemann function `familyBusemann G ω`. -/
noncomputable def defmapD (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (v : ℤ × ℤ) (ω : Config)
    (z : ℤ × ℤ) : ℝ := (passageTime ω v z : ℝ) - R418.familyBusemann G ω v z

/-- Rays from `v` with prefix `P` and all defects at most `δ / 2`. -/
def defmapS (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (δ : ℝ) (v : ℤ × ℤ) (P : List (ℤ × ℤ))
    (ω : Config) : Set (ℕ → ℤ × ℤ) :=
  {g | g ∈ rays ω v ∧ (∀ i (hi : i < P.length), g (i + 1) = P[i]) ∧
    ∀ j, defmapD G v ω (g j) ≤ δ / 2}

theorem defmapD_measurable {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G) (v z : ℤ × ℤ) :
    Measurable (fun ω => defmapD G v ω z) :=
  (Shape.measurable_passageTime_real v z).sub (PartC.Calibration.measurable_familyBusemann hG v z)

theorem defmapS_step {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {δ : ℝ} {v : ℤ × ℤ} {P : List (ℤ × ℤ)}
    {ω : Config} {g : ℕ → ℤ × ℤ} (hg : g ∈ defmapS G δ v P ω) :
    g 0 = v ∧ ∀ k, ∃ d : Fin 4, g (k + 1) = g k + unitVec d := by
  refine ⟨hg.1.1, fun k => ?_⟩
  obtain ⟨hadj, -⟩ := hg.1.2
  have := hadj k
  rw [Glue.grid_eq_squareLattice] at this
  exact adj_iff_exists_unitVec.1 this

theorem defmapS_closed {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {δ : ℝ} {v : ℤ × ℤ} {P : List (ℤ × ℤ)}
    (ω : Config) (w : ℕ → ℤ × ℤ) (h : ∀ n, DefmapExt (defmapS G δ v P) n w ω) :
    w ∈ defmapS G δ v P ω := by
  refine ⟨R418.Trap.mem_rays_of_approx fun k => ?_, fun i hi => ?_, fun j => ?_⟩
  · obtain ⟨g, hg, hgw⟩ := h k
    obtain ⟨p, hp, hlen, hget⟩ := R418.Trap.exists_walk_of_ray hg.1 k
    exact ⟨g k, p, hp, hlen.symm.le, fun i hi => by rw [hget i hi, hgw i hi]⟩
  · obtain ⟨g, hg, hgw⟩ := h (i + 1)
    rw [← hgw (i + 1) le_rfl]
    exact hg.2.1 i hi
  · obtain ⟨g, hg, hgw⟩ := h j
    rw [← hgw j le_rfl]
    exact hg.2.2 j

/-- Finite-walk characterization of the prefix extendibility inside `defmapS`. -/
theorem defmapS_exists_iff (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (δ : ℝ) (v : ℤ × ℤ)
    (P : List (ℤ × ℤ)) (ω : Config) (n : ℕ) (q : Fin (n + 1) → ℤ × ℤ) :
    (∃ g ∈ defmapS G δ v P ω, ∀ i : Fin (n + 1), g i = q i) ↔
      ∀ N, max n P.length ≤ N → ∃ z, ∃ p : grid.Walk v z, IsGeodesic ω p ∧
        (N ≤ p.length ∧ ((∀ i : Fin (n + 1), p.getVert i = q i) ∧
          (∀ i (hi : i < P.length), p.getVert (i + 1) = P[i]))) ∧
        ∀ i ≤ N, defmapD G v ω (p.getVert i) ≤ δ / 2 := by
  constructor
  · rintro ⟨g, hg, hgq⟩ N hN
    obtain ⟨p, hp, hlen, hget⟩ := R418.Trap.exists_walk_of_ray hg.1 N
    have h1 := le_max_left n P.length
    have h2 := le_max_right n P.length
    refine ⟨g N, p, hp, ⟨hlen.symm.le, fun i => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
    · rw [hget i (by omega), hgq i]
    · rw [hget (i + 1) (by omega)]
      exact hg.2.1 i hi
    · rw [hget i hi]
      exact hg.2.2 i
  · intro h
    classical
    have hw : ∀ N, ∃ z, ∃ p : grid.Walk v z, IsGeodesic ω p ∧ N ≤ p.length ∧
        ((∀ i : Fin (n + 1), p.getVert i = q i) ∧
          (∀ i (hi : i < P.length), p.getVert (i + 1) = P[i])) ∧
        ∀ i ≤ max (max n P.length) N, defmapD G v ω (p.getVert i) ≤ δ / 2 := by
      intro N
      obtain ⟨z, p, hp, ⟨hlen, hpre⟩, hdef⟩ := h (max (max n P.length) N) (le_max_left _ _)
      exact ⟨z, p, hp, (le_max_right _ _).trans hlen, hpre, hdef⟩
    choose z p hp hlen hpre hdef using hw
    let f : ℕ → ℕ → ℤ × ℤ := fun N i => (p N).getVert i
    have hf : ∀ N, f N ∈ R418.Trap.pathBox v := fun N => R418.Trap.getVert_mem_pathBox (p N)
    obtain ⟨g, -, φ, hφ, hconv⟩ := (R418.Trap.isCompact_pathBox v).tendsto_subseq hf
    have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
    have hagree (k : ℕ) : ∀ᶠ j in atTop, R418.Trap.Agree k (f (φ j)) g :=
      hconv.eventually (R418.Trap.agree_mem_nhds g k)
    have hmem : g ∈ rays ω v := by
      apply R418.Trap.mem_rays_of_approx
      intro k
      obtain ⟨j, hj⟩ := ((hagree k).and (hφtop.eventually_ge_atTop k)).exists
      exact ⟨z (φ j), p (φ j), hp (φ j), hj.2.trans (hlen (φ j)), fun i hi => hj.1 i hi⟩
    refine ⟨g, ⟨hmem, fun i hi => ?_, fun j => ?_⟩, fun i => ?_⟩
    · obtain ⟨j, hj⟩ := (hagree (i + 1)).exists
      rw [← hj (i + 1) le_rfl]
      exact (hpre (φ j)).2 i hi
    · obtain ⟨m, hm⟩ := ((hagree j).and (hφtop.eventually_ge_atTop j)).exists
      rw [← hm.1 j le_rfl]
      exact hdef (φ m) j (hm.2.trans (le_max_right _ _))
    · obtain ⟨j, hj⟩ := (hagree i).exists
      rw [← hj i (by omega)]
      exact (hpre (φ j)).1 i

theorem defmapS_measurableSet_exists {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G)
    (δ : ℝ) (v : ℤ × ℤ) (P : List (ℤ × ℤ)) (n : ℕ) (q : Fin (n + 1) → ℤ × ℤ) :
    MeasurableSet {ω : Config | ∃ g ∈ defmapS G δ v P ω, ∀ i : Fin (n + 1), g i = q i} := by
  classical
  have hwalk (N : ℕ) (z : ℤ × ℤ) (p : grid.Walk v z) :
      MeasurableSet {ω : Config | IsGeodesic ω p ∧ (N ≤ p.length ∧
        ((∀ i : Fin (n + 1), p.getVert i = q i) ∧
          (∀ i (hi : i < P.length), p.getVert (i + 1) = P[i]))) ∧
        ∀ i ≤ N, defmapD G v ω (p.getVert i) ≤ δ / 2} := by
    have hgeo : MeasurableSet {ω : Config | IsGeodesic ω p} := by
      change MeasurableSet {ω : Config | walkCost ω p = passageTime ω v z}
      exact measurableSet_eq_fun (Shape.measurable_walkCost p) (Shape.measurable_passageTime v z)
    have hconst : MeasurableSet {_ω : Config | N ≤ p.length ∧
        ((∀ i : Fin (n + 1), p.getVert i = q i) ∧
          (∀ i (hi : i < P.length), p.getVert (i + 1) = P[i]))} := MeasurableSet.const _
    have hdef : MeasurableSet {ω : Config | ∀ i ≤ N, defmapD G v ω (p.getVert i) ≤ δ / 2} := by
      have : {ω : Config | ∀ i ≤ N, defmapD G v ω (p.getVert i) ≤ δ / 2} =
          ⋂ i ∈ Finset.range (N + 1), {ω : Config | defmapD G v ω (p.getVert i) ≤ δ / 2} := by
        ext ω
        simp only [mem_ofPred_eq, mem_iInter, Finset.mem_range]
        exact ⟨fun h i hi => h i (by omega), fun h i hi => h i (by omega)⟩
      rw [this]
      exact Finset.measurableSet_biInter _ fun i _ =>
        measurableSet_le (defmapD_measurable hG v _) measurable_const
    exact hgeo.inter (hconst.inter hdef)
  have hExists (N : ℕ) : MeasurableSet {ω : Config |
      ∃ z, ∃ p : grid.Walk v z, IsGeodesic ω p ∧ (N ≤ p.length ∧
        ((∀ i : Fin (n + 1), p.getVert i = q i) ∧
          (∀ i (hi : i < P.length), p.getVert (i + 1) = P[i]))) ∧
        ∀ i ≤ N, defmapD G v ω (p.getVert i) ≤ δ / 2} := by
    rw [show {ω : Config | ∃ z, ∃ p : grid.Walk v z, IsGeodesic ω p ∧ (N ≤ p.length ∧
        ((∀ i : Fin (n + 1), p.getVert i = q i) ∧
          (∀ i (hi : i < P.length), p.getVert (i + 1) = P[i]))) ∧
        ∀ i ≤ N, defmapD G v ω (p.getVert i) ≤ δ / 2} =
      ⋃ z, ⋃ p : grid.Walk v z, {ω : Config | IsGeodesic ω p ∧ (N ≤ p.length ∧
        ((∀ i : Fin (n + 1), p.getVert i = q i) ∧
          (∀ i (hi : i < P.length), p.getVert (i + 1) = P[i]))) ∧
        ∀ i ≤ N, defmapD G v ω (p.getVert i) ≤ δ / 2} by ext ω; simp]
    exact MeasurableSet.iUnion fun z => MeasurableSet.iUnion (hwalk N z)
  have heq : {ω : Config | ∃ g ∈ defmapS G δ v P ω, ∀ i : Fin (n + 1), g i = q i} =
      {ω : Config | ∀ N, max n P.length ≤ N → ∃ z, ∃ p : grid.Walk v z, IsGeodesic ω p ∧
        (N ≤ p.length ∧ ((∀ i : Fin (n + 1), p.getVert i = q i) ∧
          (∀ i (hi : i < P.length), p.getVert (i + 1) = P[i]))) ∧
        ∀ i ≤ N, defmapD G v ω (p.getVert i) ≤ δ / 2} := by
    exact Set.ext fun ω => defmapS_exists_iff G δ v P ω n q
  rw [heq, Set.ofPred_forall]
  exact MeasurableSet.iInter fun N => by
    by_cases hN : max n P.length ≤ N
    · simpa [hN] using hExists N
    · simp [hN]

theorem defmapS_measurableSet_nonempty {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G)
    (δ : ℝ) (v : ℤ × ℤ) (P : List (ℤ × ℤ)) :
    MeasurableSet {ω : Config | ∃ g, g ∈ defmapS G δ v P ω} := by
  have := defmapS_measurableSet_exists hG δ v P 0 (fun _ => v)
  convert this using 1
  ext ω
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, hg, fun i => by
      have : (i : ℕ) = 0 := by omega
      rw [this]
      exact (defmapS_step hg).1⟩
  · rintro ⟨g, hg, -⟩
    exact ⟨g, hg⟩

/-- The competing event as an intersection of three measurable events. -/
theorem competingEvent_eq (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (δ : ℝ) (v' : ℤ × ℤ)
    (P Q : List (ℤ × ℤ)) :
    competingEvent G δ v' P Q =
      {ω | IsBusemann ω (G ω 0) (R418.familyBusemann G ω)} ∩
        {ω | ∃ g, g ∈ defmapS G δ v' P ω} ∩ {ω | G ω v' ∈ cyl ω v' Q} := by
  ext ω
  constructor
  · rintro ⟨B, hB, ⟨g, hgc, hd⟩, hQ⟩
    obtain rfl : B = R418.familyBusemann G ω :=
      funext fun x => funext fun y => ((hB x y).limUnder_eq).symm
    exact ⟨⟨hB, g, hgc.1, hgc.2, fun j => hd j⟩, hQ⟩
  · rintro ⟨⟨hB, g, hgr, hgp, hgd⟩, hQ⟩
    exact ⟨R418.familyBusemann G ω, hB, ⟨g, ⟨hgr, hgp⟩, fun j => hgd j⟩, hQ⟩

theorem measurableSet_isBusemann_familyBusemann {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : Measurable G) :
    MeasurableSet {ω | IsBusemann ω (G ω 0) (R418.familyBusemann G ω)} := by
  have hT : ∀ x n, Measurable (fun ω => (passageTime ω x (G ω 0 n) : ℝ)) := by
    intro x n
    have hm : Measurable (fun p : Config × (ℤ × ℤ) => (passageTime p.1 x p.2 : ℝ)) :=
      measurable_from_prod_countable_left fun z => Shape.measurable_passageTime_real x z
    exact hm.comp (measurable_id.prodMk ((measurable_pi_apply n).comp
      ((measurable_pi_apply 0).comp hG)))
  have heq : {ω | IsBusemann ω (G ω 0) (R418.familyBusemann G ω)} =
      ⋂ x : ℤ × ℤ, ⋂ y : ℤ × ℤ, {ω | ∃ c, Tendsto (fun k => (passageTime ω x (G ω 0 k) : ℝ) -
        passageTime ω y (G ω 0 k)) atTop (𝓝 c)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h x y
      exact ⟨_, h x y⟩
    · intro h x y
      obtain ⟨c, hc⟩ := h x y
      have : R418.familyBusemann G ω x y = c := hc.limUnder_eq
      rw [this]
      exact hc
  rw [heq]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
    MeasureTheory.StronglyMeasurable.measurableSet_exists_tendsto fun k =>
      ((hT x k).sub (hT y k)).stronglyMeasurable

theorem measurableSet_mem_cyl_family {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G)
    (v' : ℤ × ℤ) (Q : List (ℤ × ℤ)) : MeasurableSet {ω | G ω v' ∈ cyl ω v' Q} := by
  have h1 : MeasurableSet {ω : Config | G ω v' ∈ rays ω v'} := by
    have hm : Measurable (fun ω : Config => (ω, G ω v')) :=
      measurable_id.prodMk ((measurable_pi_apply v').comp hG)
    exact hm (measurableSet_setOf_mem_rays v')
  have h2 : MeasurableSet {ω : Config | ∀ i (hi : i < Q.length), G ω v' (i + 1) = Q[i]} := by
    have : {ω : Config | ∀ i (hi : i < Q.length), G ω v' (i + 1) = Q[i]} =
        ⋂ i : Fin Q.length, {ω : Config | G ω v' ((i : ℕ) + 1) = Q[(i : ℕ)]} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩
    rw [this]
    exact MeasurableSet.iInter fun i =>
      (((measurable_pi_apply ((i : ℕ) + 1)).comp ((measurable_pi_apply v').comp hG))
        (measurableSet_singleton Q[(i : ℕ)]))
  exact h1.inter h2

/-- **Measurability of the competing event.** -/
theorem measurableSet_competingEvent_proof {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G)
    (δ : ℝ) (v' : ℤ × ℤ) (P Q : List (ℤ × ℤ)) :
    MeasurableSet (competingEvent G δ v' P Q) := by
  rw [competingEvent_eq]
  exact ((measurableSet_isBusemann_familyBusemann hG).inter
    (defmapS_measurableSet_nonempty hG δ v' P)).inter (measurableSet_mem_cyl_family hG v' Q)

/-- **A measurable low-defect witness.** -/
theorem exists_measurable_witness_proof {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G)
    (δ : ℝ) (v' : ℤ × ℤ) (P Q : List (ℤ × ℤ)) :
    ∃ w : Config → ℕ → ℤ × ℤ, (∀ k, Measurable fun ω => w ω k) ∧
      ∀ ω ∈ competingEvent G δ v' P Q, ∃ B, IsBusemann ω (G ω 0) B ∧ w ω ∈ cyl ω v' P ∧
        ∀ j, defect ω B v' (w ω) j ≤ δ / 2 := by
  obtain ⟨w, hw, hsel⟩ := exists_measurable_selection_of_closed (defmapS G δ v' P) v'
    (fun ω g hg => defmapS_step hg) (fun ω w h => defmapS_closed ω w h)
    (fun n q => defmapS_measurableSet_exists hG δ v' P n q)
  refine ⟨w, hw, fun ω hω => ?_⟩
  rw [competingEvent_eq] at hω
  obtain ⟨⟨hB, hne⟩, -⟩ := hω
  obtain ⟨hr, hp, hd⟩ := hsel ω hne
  exact ⟨R418.familyBusemann G ω, hB, ⟨hr, hp⟩, fun j => hd j⟩

end AhlbergHoffman.A2.PartD
