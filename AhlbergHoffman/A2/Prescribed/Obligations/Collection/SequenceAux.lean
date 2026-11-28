/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelClosed
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.EndTranslate
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.SequenceCalibrated
public import AhlbergHoffman.A2.Faces.Obligations.Calibration.Merger

/-!
# Helpers for the deterministic-sequence assertion of `lem:collection`

Helpers for `exists_coalescingFamily_of_tendsto` (Part III, Lemma 2.1 and Section 2):

* the filter `map z atTop` of a sequence escaping to infinity lies below `cofinite`;
* on a metric configuration the trivial prefix at the origin is feasible along such a filter;
* the almost sure closure `J_h ⊆ J_{h+1}` for all prescriptions and sites, in the form consumed by
  the end selector;
* the limit of the differences `T(x, z_i) - T(y, z_i)` is additive and dominated;
* a joint prefix limit along the terminals is calibrated by the limit field;
* a represented end calibrated by a dominated cocycle is unique;
* covariance of a calibrated end family.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- A sequence of sites with sup norm tending to infinity tends to the cofinite filter. -/
theorem sequence_map_le_cofinite (z : ℕ → ℤ × ℤ)
    (hz : Tendsto (fun i => max |(z i).1| |(z i).2|) atTop atTop) :
    Filter.map z atTop ≤ cofinite := by
  intro s hs
  rw [Filter.mem_cofinite] at hs
  obtain ⟨R, hR⟩ := (hs.image fun w : ℤ × ℤ => max |w.1| |w.2|).bddAbove
  refine Filter.mem_map.2 ?_
  filter_upwards [hz.eventually_gt_atTop R] with i hi
  by_contra hmem
  exact absurd (hR ⟨z i, hmem, rfl⟩) (not_le.2 hi)

/-- On a metric configuration the trivial prefix at the origin is feasible along a nontrivial
filter below `cofinite`. -/
theorem sequence_trivial_feasible {F : Filter (ℤ × ℤ)} [F.NeBot] (hF : F ≤ cofinite) {ω : Config}
    (hω : IsMetricConfig ω) :
    ∃ᶠ z in F, ∃ p : grid.Walk 0 z, IsGeodesic ω p ∧
      (⟨0, SimpleGraph.Walk.nil⟩ : Σ a : ℤ × ℤ, grid.Walk 0 a).2.length < p.length ∧
        ∀ l ≤ (⟨0, SimpleGraph.Walk.nil⟩ : Σ a : ℤ × ℤ, grid.Walk 0 a).2.length,
          p.getVert l = (⟨0, SimpleGraph.Walk.nil⟩ : Σ a : ℤ × ℤ, grid.Walk 0 a).2.getVert l := by
  have hev : ∀ᶠ z in F, z ≠ 0 := hF (Filter.eventually_cofinite_ne 0)
  refine hev.frequently.mono fun z hz => ?_
  obtain ⟨p, hp, -⟩ := hω.2.2 0 z
  refine ⟨p, hp, ?_, ?_⟩
  · exact Nat.pos_of_ne_zero fun h0 => hz (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
  · intro l hl
    have : l = 0 := Nat.le_zero.1 hl
    subst this
    simp

/-- The closure event of the level sets: for every prescription containing the trivial path at `a`
and every site `v`, `J_h ⊆ J_{h+1}` at all integer levels `h`, where `J_h` is the level set of
`exists_borel_endSelector`. -/
@[expose] def SeqLevelClosed (F : Filter (ℤ × ℤ)) (δ : ℝ) (ω : Config) : Prop :=
  ∀ (a : ℤ × ℤ) (L : List (Σ u : ℤ × ℤ, grid.Walk u a)),
    (⟨a, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u a) ∈ L →
    ∀ (v : ℤ × ℤ) (J : ℤ → Set Config),
      (∀ h : ℤ, J h = {ω | ∃ (a' : ℤ × ℤ) (W : grid.Walk a a'), ∃ᶠ z in F,
        (∀ x ∈ L, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ (x.2.append W).length < p.length ∧
          ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l) ∧
        ENNReal.ofReal ((passageTime ω a z : ℝ) + (h : ℝ) * δ) ≤
          deletedPassageTime ω {f | f ∈ W.edges} v z}) →
      ∀ h : ℤ, ω ∈ J h → ω ∈ J (h + 1)

/-- Almost surely the level sets are nested, for every prescription and site at once. -/
theorem sequence_ae_levelClosed (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (hTmono : Antitone T) (hF : F ≤ cofinite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ ω ∂P, SeqLevelClosed F δ ω := by
  obtain ⟨δ, hδ, hclosed⟩ := ae_level_subset_level_succ P hP F T hT hTmono hF
  refine ⟨δ, hδ, ?_⟩
  unfold SeqLevelClosed
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun L => ?_
  by_cases hnil : (⟨a, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u a) ∈ L
  · have hv := ae_all_iff.2 fun v : ℤ × ℤ => hclosed a L hnil v
      (fun h => {ω | ∃ (a' : ℤ × ℤ) (W : grid.Walk a a'), ∃ᶠ z in F,
        (∀ x ∈ L, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ (x.2.append W).length < p.length ∧
          ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l) ∧
        ENNReal.ofReal ((passageTime ω a z : ℝ) + (h : ℝ) * δ) ≤
          deletedPassageTime ω {f | f ∈ W.edges} v z}) (fun _ => rfl)
    filter_upwards [hv] with ω hω _ v J hJ h hωJ
    rw [hJ (h + 1)]
    rw [hJ h] at hωJ
    exact hω v h hωJ
  · exact Filter.Eventually.of_forall fun _ h => (hnil h).elim

/-- A property holding almost surely holds almost surely at every lattice shift. -/
theorem sequence_ae_forall_latticeShift {P : Measure Config} (hinv : IsTranslationInvariant P)
    {Q : Config → Prop} (hQ : ∀ᵐ ω ∂P, Q ω) : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Q (latticeShift x ω) := by
  rw [ae_all_iff]
  intro x
  exact (hinv x).quasiMeasurePreserving.ae hQ

/-- The limit of the differences `T(x, z_i) - T(y, z_i)` is an additive cocycle. -/
theorem sequence_isCocycle (ω : Config) (z : ℕ → ℤ × ℤ) (b : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hb : ∀ x y : ℤ × ℤ, Tendsto (fun i => (passageTime ω x (z i) : ℝ) - passageTime ω y (z i))
      atTop (𝓝 (b x y))) : IsCocycle b := by
  intro x y w
  have h : Tendsto (fun i => (passageTime ω x (z i) : ℝ) - passageTime ω w (z i)) atTop
      (𝓝 (b x y + b y w)) :=
    ((hb x y).add (hb y w)).congr fun i => by ring
  exact tendsto_nhds_unique (hb x w) h

/-- The limit of the differences `T(x, z_i) - T(y, z_i)` is dominated by the passage time. -/
theorem sequence_isDominated (ω : Config) (z : ℕ → ℤ × ℤ) (b : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hb : ∀ x y : ℤ × ℤ, Tendsto (fun i => (passageTime ω x (z i) : ℝ) - passageTime ω y (z i))
      atTop (𝓝 (b x y))) : IsDominated ω b := by
  intro x y
  refine le_of_tendsto (hb x y).abs (Filter.Eventually.of_forall fun i => ?_)
  have h1 := AhlbergHoffman.Shape.passageTime_triangle ω x y (z i)
  have h2 := AhlbergHoffman.Shape.passageTime_triangle ω y x (z i)
  rw [AhlbergHoffman.Shape.passageTime_symm ω y x] at h2
  have h1' : (passageTime ω x (z i) : ℝ) ≤ passageTime ω x y + passageTime ω y (z i) := by
    exact_mod_cast h1
  have h2' : (passageTime ω y (z i) : ℝ) ≤ passageTime ω x y + passageTime ω x (z i) := by
    exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- A joint prefix limit along terminals tending to the sequence filter is calibrated by the limit
field of the differences. -/
theorem sequence_calibrates_of_joint (ω : Config) (z : ℕ → ℤ × ℤ) (b : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hb : ∀ x y : ℤ × ℤ, Tendsto (fun i => (passageTime ω x (z i) : ℝ) - passageTime ω y (z i))
      atTop (𝓝 (b x y)))
    (H : ℤ × ℤ → ℕ → ℤ × ℤ) (ζ : ℕ → ℤ × ℤ) (hζ : Tendsto ζ atTop (Filter.map z atTop))
    (hjoint : ∀ (y : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop,
      ∃ p : grid.Walk y (ζ k), IsGeodesic ω p ∧ m < p.length ∧ ∀ l ≤ m, p.getVert l = H y l)
    (y : ℤ × ℤ) : Calibrates ω b (H y) := by
  refine calibrates_of_isGeodesicPrefixLimit ω z b hb y (H y) ?_
  intro m
  refine Filter.frequently_atTop.2 fun N => ?_
  have hmem : (z '' Ici N) ∈ Filter.map z atTop :=
    Filter.mem_map.2 (Filter.mem_of_superset (Filter.Ici_mem_atTop N) fun j hj => ⟨j, hj, rfl⟩)
  obtain ⟨k, hk1, hk2⟩ := ((hζ.eventually hmem).and (hjoint y m)).exists
  obtain ⟨j, hj, hjk⟩ := hk1
  obtain ⟨p, hp, hpm, hpl⟩ := hk2
  refine ⟨j, hj, ?_⟩
  have key : ∀ w : ℤ × ℤ, w = z j → ∀ q : grid.Walk y w, IsGeodesic ω q → m < q.length →
      (∀ l ≤ m, q.getVert l = H y l) →
      ∃ q' : grid.Walk y (z j), IsGeodesic ω q' ∧ m < q'.length ∧ ∀ l ≤ m, q'.getVert l = H y l := by
    rintro w rfl q hq hm hl
    exact ⟨q, hq, hm, hl⟩
  exact key (ζ k) hjk.symm p hp hpm hpl

/-- A represented end calibrated by a dominated cocycle on a metric configuration is unique. -/
theorem sequence_end_unique (ω : Config) (hω : IsMetricConfig ω) (b : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hb : IsCocycle b) (hdom : IsDominated ω b) (H H' : ℤ × ℤ → ℕ → ℤ × ℤ)
    (hH : IsRepresentedEnd ω H) (hH' : IsRepresentedEnd ω H')
    (hcal : ∀ x, Calibrates ω b (H x)) (hcal' : ∀ x, Calibrates ω b (H' x)) : H' = H := by
  funext x
  by_contra hne
  obtain ⟨k, hk⟩ := (AhlbergHoffman.A2.Faces.calibration_merger ω hω H hH b hb hdom hcal).2.2 x
    (H' x) (hH'.1 x) hne
  have h0 : H' x 0 = x := (hH'.1 x).1
  have := hcal' x 0 k (Nat.zero_le k)
  rw [h0] at this
  linarith

/-- Covariance of a calibrated end family at one lattice shift: if the family is a represented end
calibrated by the field at both `ω` and `θ_a ω`, and the field is covariant, then the family at
`θ_a ω` is the translate of the family at `ω`. -/
theorem sequence_covariant_of_calibrated (ω : Config) (a : ℤ × ℤ)
    (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (b : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hmet : IsMetricConfig (latticeShift a ω)) (hbc : IsCocycle (b (latticeShift a ω)))
    (hdom : IsDominated (latticeShift a ω) (b (latticeShift a ω)))
    (hrep' : IsRepresentedEnd (latticeShift a ω) (G (latticeShift a ω)))
    (hcal' : ∀ x, Calibrates (latticeShift a ω) (b (latticeShift a ω)) (G (latticeShift a ω) x))
    (hrep : IsRepresentedEnd ω (G ω)) (hcal : ∀ x, Calibrates ω (b ω) (G ω x))
    (hbcov : ∀ x y : ℤ × ℤ, b (latticeShift a ω) x y = b ω (x + a) (y + a)) (x : ℤ × ℤ) :
    G (latticeShift a ω) x = fun k => G ω (x + a) k - a := by
  have hsh : latticeShift (-a) (latticeShift a ω) = ω := by
    rw [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero]
  have hrep2 : IsRepresentedEnd (latticeShift (-a) (latticeShift a ω)) (G ω) := by
    rw [hsh]
    exact hrep
  have hK := (isRepresentedEnd_translate (latticeShift a ω) (-a) (G ω) hrep2).1
  have e : ∀ g : ℤ × ℤ, -a + g + a = g := fun g => by abel
  have hcalK : ∀ y, Calibrates (latticeShift a ω) (b (latticeShift a ω))
      ((fun y k => -a + G ω (y - -a) k) y) := by
    intro y i k hik
    show b (latticeShift a ω) (-a + G ω (y - -a) i) (-a + G ω (y - -a) k) =
      (passageTime (latticeShift a ω) (-a + G ω (y - -a) i) (-a + G ω (y - -a) k) : ℝ)
    rw [hbcov, passageTime_latticeShift, e, e]
    exact hcal (y - -a) i k hik
  have huniq := sequence_end_unique (latticeShift a ω) hmet (b (latticeShift a ω)) hbc hdom
    (fun y k => -a + G ω (y - -a) k) (G (latticeShift a ω)) hK hrep' hcalK hcal'
  rw [congrFun huniq x]
  funext k
  simp only [sub_neg_eq_add, neg_add_eq_sub]

end AhlbergHoffman.A2.Prescribed
