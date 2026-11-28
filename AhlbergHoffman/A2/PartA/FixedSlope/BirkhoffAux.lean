/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.MetricAux
public import AhlbergHoffman.A2.PartA.SlopeSymmetryAux
public import AhlbergHoffman.A2.Shape.ShiftZpow
public import AhlbergHoffman.Bridge.IsoWalk
public import AhlbergHoffman.Infra.Ergodic.TwoSided

/-!
# Two-sided Birkhoff asymptotics for a fixed half-plane boundary
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

private theorem fixed_normal_smul_tau (n : Z2) (j : ℤ) :
    normalCoord n (j • fixedTau n) = 0 := by
  simp [normalCoord, fixedTau]
  ring

private theorem fixed_halfPlane_translate (n a : Z2) (j : ℤ) :
    ∀ z : Z2, z ∈ fixedHalfPlane n a ↔ z + j • fixedTau n ∈ fixedHalfPlane n a := by
  intro z
  simp only [fixedHalfPlane, Set.mem_ofPred_eq]
  rw [show normalCoord n (z + j • fixedTau n) =
      normalCoord n z + normalCoord n (j • fixedTau n) by
    simp [normalCoord, Prod.fst_add, Prod.snd_add, fixedTau]
    ring]
  rw [fixed_normal_smul_tau, add_zero]

private theorem fixed_walkCost_latticeShift (z : Z2) (ω : Config) {x y : Z2}
    (q : grid.Walk x y) :
    walkCost (latticeShift z ω) q = walkCost ω (q.map (gridTranslate z).toHom) := by
  have h := walkCost_map_configMap (gridTranslate z) ω q
  have hc : configMap (gridTranslate z) ω = latticeShift z ω := by
    rfl
  rw [hc] at h
  exact h.symm

private def fixedAdmissibleWalkShift {H : Set Z2} (z : Z2)
    (hH : ∀ x : Z2, x ∈ H ↔ x + z ∈ H) (x y : H) :
    {q : grid.Walk (x : Z2) (y : Z2) // ∀ w ∈ q.support, w ∈ H} ≃
      {q : grid.Walk ((⟨(gridTranslate z).toHom (x : Z2), by
          have hx := (hH (x : Z2)).1 x.property
          change (x : Z2) + z ∈ H
          exact hx⟩ : H) : Z2)
        ((⟨(gridTranslate z).toHom (y : Z2), by
          have hy := (hH (y : Z2)).1 y.property
          change (y : Z2) + z ∈ H
          exact hy⟩ : H) : Z2) //
        ∀ w ∈ q.support, w ∈ H} where
  toFun q := ⟨Bridge.walkEquivOfIso (gridTranslate z) (x : Z2) (y : Z2) q.1, by
    intro w hw
    rw [Bridge.support_walkEquivOfIso] at hw
    rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
    simpa [gridTranslate] using (hH v).1 (q.2 v hv)⟩
  invFun q := ⟨(Bridge.walkEquivOfIso (gridTranslate z) (x : Z2) (y : Z2)).symm q.1, by
    intro w hw
    have hw' : w ∈ (q.1.map (gridTranslate z).symm.toHom).support := by
      simpa [Bridge.walkEquivOfIso, SimpleGraph.Walk.support_copy] using hw
    rw [SimpleGraph.Walk.support_map] at hw'
    rcases List.mem_map.mp hw' with ⟨v, hv, rfl⟩
    apply (hH ((gridTranslate z).symm v)).2
    simpa [gridTranslate, Equiv.addRight_symm] using q.2 v hv⟩
  left_inv q := by
    apply Subtype.ext
    exact (Bridge.walkEquivOfIso (gridTranslate z) (x : Z2) (y : Z2)).left_inv q.1
  right_inv q := by
    apply Subtype.ext
    exact (Bridge.walkEquivOfIso (gridTranslate z) (x : Z2) (y : Z2)).right_inv q.1

private theorem fixed_restrictedTime_latticeShift {H : Set Z2} (z : Z2)
    (hH : ∀ x : Z2, x ∈ H ↔ x + z ∈ H) (ω : Config) (x y : H) :
    fixedRestrictedTime (latticeShift z ω) H x y =
      fixedRestrictedTime ω H
        (⟨(gridTranslate z).toHom (x : Z2), by
          simpa [gridTranslate] using (hH (x : Z2)).1 x.property⟩ : H)
        (⟨(gridTranslate z).toHom (y : Z2), by
          simpa [gridTranslate] using (hH (y : Z2)).1 y.property⟩ : H) := by
  classical
  let e := fixedAdmissibleWalkShift z hH x y
  apply le_antisymm
  · apply le_iInf
    intro q
    let q₀ := e.symm q
    calc
      fixedRestrictedTime (latticeShift z ω) H x y ≤
          (walkCost (latticeShift z ω) q₀.1 : ℝ≥0∞) := iInf_le _ q₀
      _ = (walkCost ω q.1 : ℝ≥0∞) := by
        have hcost := fixed_walkCost_latticeShift z ω q₀.1
        have hmap : Bridge.walkEquivOfIso (gridTranslate z) (x : Z2) (y : Z2) q₀.1 = q.1 := by
          exact congrArg Subtype.val (e.apply_symm_apply q)
        rw [Bridge.walkEquivOfIso_apply] at hmap
        rw [hcost, hmap]
  · apply le_iInf
    intro q
    let q₁ := e q
    calc
      fixedRestrictedTime ω H
          (⟨(gridTranslate z).toHom (x : Z2), by
            have hx := (hH (x : Z2)).1 x.property
            change (x : Z2) + z ∈ H
            exact hx⟩ : H)
          (⟨(gridTranslate z).toHom (y : Z2), by
            have hy := (hH (y : Z2)).1 y.property
            change (y : Z2) + z ∈ H
            exact hy⟩ : H) ≤
          (walkCost ω q₁.1 : ℝ≥0∞) := iInf_le _ q₁
      _ = (walkCost (latticeShift z ω) q.1 : ℝ≥0∞) := by
        have hcost := fixed_walkCost_latticeShift z ω q.1
        have hmap : Bridge.walkEquivOfIso (gridTranslate z) (x : Z2) (y : Z2) q.1 = q₁.1 := rfl
        rw [Bridge.walkEquivOfIso_apply] at hmap
        rw [← hmap, ← hcost]

private theorem fixed_boundary_param_translate (n a : Z2)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p) (j : ℤ) :
    (p j : Z2) = (p 0 : Z2) + j • fixedTau n := by
  rw [hp j, hp 0]
  simp [fixedBoundaryPoint, add_assoc]

private theorem measurable_fixedRestrictedTime (H : Set Z2) (x y : H) :
    Measurable (fun ω => fixedRestrictedTime ω H x y) := by
  change Measurable (fun ω =>
    ⨅ q : {q : grid.Walk (x : Z2) (y : Z2) // ∀ z ∈ q.support, z ∈ H},
      (walkCost ω q.1 : ℝ≥0∞))
  apply Measurable.iInf
  intro q
  exact Measurable.coe_nnreal_ennreal (AhlbergHoffman.Shape.measurable_walkCost q.1)

private theorem integrable_listEdgeCost (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (es : List Edge) :
    Integrable (fun ω => (es.map fun e => (ω e : ℝ)).sum) P := by
  induction es with
  | nil =>
      simp
  | cons e es ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (AhlbergHoffman.A2.integrable_weight hP.moment e).add ih

private theorem coe_dartCost_sum (ω : Config) : ∀ ds : List grid.Dart,
    (↑((ds.map fun d => ω ⟨d.edge, d.edge_mem⟩).sum) : ℝ) =
      (ds.map fun d => (ω ⟨d.edge, d.edge_mem⟩ : ℝ)).sum
  | [] => by simp
  | d :: ds => by simp [coe_dartCost_sum ω ds]

private theorem integrable_walkCost (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {x y : Z2} (q : grid.Walk x y) :
    Integrable (fun ω => (walkCost ω q : ℝ)) P := by
  let es : List Edge := q.darts.map fun d => ⟨d.edge, d.edge_mem⟩
  have hI := integrable_listEdgeCost P hP es
  have hEq : (fun ω => (walkCost ω q : ℝ)) =
      fun ω => (es.map fun e => (ω e : ℝ)).sum := by
    funext ω
    change (↑((q.darts.map fun d => ω ⟨d.edge, d.edge_mem⟩).sum) : ℝ) = _
    rw [coe_dartCost_sum]
    simp [es, List.map_map, Function.comp_def]
  rw [hEq]
  exact hI

private theorem fixed_boundary_connector (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p) :
    ∃ q : grid.Walk (p 0 : Z2) (p 1 : Z2),
      ∀ z ∈ q.support, z ∈ fixedHalfPlane n a := by
  have hn' : n = (1, 0) ∨ n = (0, 1) ∨ n = (-1, 0) ∨ n = (0, -1) ∨
      n = (1, 1) ∨ n = (1, -1) ∨ n = (-1, 1) ∨ n = (-1, -1) := by
    simpa [eightNormals] using hn
  let x : Z2 := p 0
  let y : Z2 := p 1
  have hx : x = fixedBoundaryPoint n a 0 := hp 0
  have hy : y = fixedBoundaryPoint n a 1 := hp 1
  let q : Planar.squareLattice.Walk x y :=
    (Planar.hWalk x.2 x.1 y.1).append (Planar.vWalk y.1 x.2 y.2)
  have hq : ∀ z ∈ q.support, z ∈ fixedHalfPlane n a := by
    intro z hz
    rw [SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz
    · obtain ⟨hz₂, hz₁⟩ := Planar.mem_support_hWalk hz
      rcases hn' with h | h | h | h | h | h | h | h
      all_goals cases h
      all_goals simp only [fixedHalfPlane, normalCoord, fixedBoundaryPoint, fixedTau,
        cutThickness, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Set.mem_ofPred_eq, Int.reduceEq, or_self, or_false, false_or, ite_true,
        ite_false] at hx hy ⊢
      all_goals omega
    · obtain ⟨hz₁, hz₂⟩ := Planar.mem_support_vWalk hz
      have hz' : z ∈ (Planar.vWalk y.1 x.2 y.2).support := by
        simpa [q] using hz
      obtain ⟨hz₁, hz₂⟩ := Planar.mem_support_vWalk hz'
      rcases hn' with h | h | h | h | h | h | h | h
      all_goals cases h
      all_goals simp only [fixedHalfPlane, normalCoord, fixedBoundaryPoint, fixedTau,
        cutThickness, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Set.mem_ofPred_eq, Int.reduceEq, or_self, or_false, false_or, ite_true,
        ite_false] at hx hy ⊢
      all_goals omega
  rw [Glue.grid_eq_squareLattice]
  exact ⟨q, by simpa [x, y] using hq⟩

private theorem fixed_boundary_increment_latticeShift (n a : Z2)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    (j : ℤ) (ω : Config) :
    fixedRestrictedTime (latticeShift (j • fixedTau n) ω) (fixedHalfPlane n a)
        (p 0) (p 1) =
      fixedRestrictedTime ω (fixedHalfPlane n a) (p j) (p (j + 1)) := by
  let H := fixedHalfPlane n a
  have hH : ∀ x : Z2, x ∈ H ↔ x + j • fixedTau n ∈ H := by
    intro x
    exact fixed_halfPlane_translate n a j x
  have hu :
      (⟨(gridTranslate (j • fixedTau n)).toHom (p 0 : Z2), by
        simpa [gridTranslate] using (hH (p 0 : Z2)).1 (p 0).property⟩ : H) = p j := by
    apply Subtype.ext
    change (p 0 : Z2) + j • fixedTau n = (p j : Z2)
    exact (fixed_boundary_param_translate n a p hp j).symm
  have hv :
      (⟨(gridTranslate (j • fixedTau n)).toHom (p 1 : Z2), by
        simpa [gridTranslate] using (hH (p 1 : Z2)).1 (p 1).property⟩ : H) = p (j + 1) := by
    apply Subtype.ext
    change (p 1 : Z2) + j • fixedTau n = (p (j + 1) : Z2)
    rw [fixed_boundary_param_translate n a p hp 1,
      fixed_boundary_param_translate n a p hp (j + 1)]
    apply Prod.ext <;> simp [fixedTau, add_smul] <;> ring
  have hcov := fixed_restrictedTime_latticeShift (H := H) (j • fixedTau n) hH ω (p 0) (p 1)
  rw [← hu, ← hv]
  exact hcov

private theorem fixed_latticeShift_zpow (n : Z2) (j : ℤ) (ω : Config) :
    latticeShift (j • fixedTau n) ω = ((Shape.shift (fixedTau n)).toEquiv ^ j) ω := by
  calc
    latticeShift (j • fixedTau n) ω = Shape.shift (j • fixedTau n) ω := by
      rw [AhlbergHoffman.A2.latticeShift_eq_shift]
    _ = ((Shape.shift (fixedTau n)).toEquiv ^ j) ω :=
      (AhlbergHoffman.A2.zpow_shift_apply' (fixedTau n) j ω).symm

private theorem fixedBoundarySum_nat (W : ℤ → ℝ) (r : ℕ) :
    fixedBoundarySum W (r : ℤ) = ∑ k ∈ Finset.range r, W (k : ℤ) := by
  simp [fixedBoundarySum]

private theorem fixedBoundarySum_neg_nat (W : ℤ → ℝ) (r : ℕ) :
    fixedBoundarySum W (-(r : ℤ)) =
      -∑ k ∈ Finset.range r, W (-(k : ℤ) - 1) := by
  by_cases hr : r = 0
  · subst r
    simp [fixedBoundarySum]
  · have hrpos : 0 < (r : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    simp [fixedBoundarySum, hr]

private theorem tendsto_cofinite_of_nat_sides {F : ℤ → ℝ}
    (hpos : Tendsto (fun r : ℕ => F (r : ℤ)) atTop (𝓝 0))
    (hneg : Tendsto (fun r : ℕ => F (-(r : ℤ))) atTop (𝓝 0)) :
    Tendsto F cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Npos, hNpos⟩ := (Metric.tendsto_atTop.mp hpos ε hε)
  obtain ⟨Nneg, hNneg⟩ := (Metric.tendsto_atTop.mp hneg ε hε)
  let N := max Npos Nneg
  have hfin : (Set.Icc (-(N : ℤ)) (N : ℤ)).Finite := Set.finite_Icc _ _
  filter_upwards [hfin.eventually_cofinite_notMem] with j hj
  have hjcases : j < -(N : ℤ) ∨ (N : ℤ) < j := by
    simpa only [Set.mem_Icc, not_and_or, not_le] using hj
  rcases hjcases with hjneg | hjpos
  · let r := (-j).toNat
    have hrnon : 0 ≤ -j := by omega
    have hrN : Nneg ≤ r := by
      have hcast : (Nneg : ℤ) ≤ (r : ℤ) := by
        rw [show (r : ℤ) = -j by simp [r, Int.toNat_of_nonneg hrnon]]
        have hNle : (N : ℤ) ≤ -j := by omega
        exact le_trans (by exact_mod_cast (le_max_right Npos Nneg)) hNle
      exact_mod_cast hcast
    have hjr : j = -(r : ℤ) := by simp [r, Int.toNat_of_nonneg hrnon]
    simpa [hjr] using hNneg r hrN
  · let r := j.toNat
    have hrnon : 0 ≤ j := by omega
    have hrN : Npos ≤ r := by
      have hcast : (Npos : ℤ) ≤ (r : ℤ) := by
        rw [show (r : ℤ) = j by simp [r, Int.toNat_of_nonneg hrnon]]
        have hNle : (N : ℤ) ≤ j := by omega
        exact le_trans (by exact_mod_cast (le_max_left Npos Nneg)) hNle
      exact_mod_cast hcast
    have hjr : j = (r : ℤ) := by simp [r, Int.toNat_of_nonneg hrnon]
    simpa [hjr] using hNpos r hrN

private theorem fixed_local_modulus {S : ℤ → ℝ} {m : ℝ}
    (hlim : Tendsto (fun j : ℤ => (S j - m * j) / |(j : ℝ)|) cofinite (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ J : ℝ, ∀ j k : ℤ,
      J ≤ |(j : ℝ)| → |((k - j : ℤ) : ℝ)| ≤ δ * |(j : ℝ)| →
        |S k - S j| ≤ ε * |(j : ℝ)| := by
  intro ε hε
  let η := ε / 8
  have hη : 0 < η := by dsimp [η]; positivity
  have hlim' := hlim
  rw [Int.cofinite_eq] at hlim'
  have htop : Tendsto (fun j : ℤ => (S j - m * j) / |(j : ℝ)|) atTop (𝓝 0) :=
    hlim'.mono_left le_sup_right
  have hbot : Tendsto (fun j : ℤ => (S j - m * j) / |(j : ℝ)|) atBot (𝓝 0) :=
    hlim'.mono_left le_sup_left
  have htopE : ∀ᶠ j : ℤ in atTop, abs (S j - m * j) / abs (j : ℝ) < η := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp htop η hη)
  have hbotE : ∀ᶠ j : ℤ in atBot, abs (S j - m * j) / abs (j : ℝ) < η := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hbot η hη)
  obtain ⟨Npos, hNpos⟩ := Filter.eventually_atTop.mp htopE
  obtain ⟨Nneg, hNneg⟩ := Filter.eventually_atBot.mp hbotE
  let R : ℝ := max (max (Npos : ℝ) (-(Nneg : ℝ))) 1
  have hRpos : (Npos : ℝ) ≤ R := by dsimp [R]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hRneg : -(Nneg : ℝ) ≤ R := by dsimp [R]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hRone : 1 ≤ R := by dsimp [R]; exact le_max_right _ _
  have hErr (t : ℤ) (ht : R ≤ |(t : ℝ)|) :
      abs (S t - m * t) / abs (t : ℝ) < η := by
    by_cases ht0 : 0 ≤ t
    · have htN : Npos ≤ t := by
        have hreal : (Npos : ℝ) ≤ (t : ℝ) := by
          calc
            (Npos : ℝ) ≤ R := hRpos
            _ ≤ |(t : ℝ)| := ht
            _ = (t : ℝ) := abs_of_nonneg (by exact_mod_cast ht0)
        exact_mod_cast hreal
      exact hNpos t htN
    · have htN : t ≤ Nneg := by
        have hreal : (t : ℝ) ≤ (Nneg : ℝ) := by
          have hneg : -(Nneg : ℝ) ≤ -(t : ℝ) := by
            calc
              -(Nneg : ℝ) ≤ R := hRneg
              _ ≤ |(t : ℝ)| := ht
              _ = -(t : ℝ) := abs_of_nonpos (by exact_mod_cast (le_of_not_ge ht0))
          linarith
        exact_mod_cast hreal
      exact hNneg t htN
  let δ := min (1 / 2) (ε / (8 * (|m| + 1)))
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδm : δ ≤ ε / (8 * (|m| + 1)) := min_le_right _ _
  have hmδ : |m| * δ ≤ ε / 8 := by
    calc
      |m| * δ ≤ |m| * (ε / (8 * (|m| + 1))) :=
        mul_le_mul_of_nonneg_left hδm (abs_nonneg m)
      _ = (ε / 8) * (|m| / (|m| + 1)) := by
        have hn : |m| + 1 ≠ 0 := by positivity
        field_simp
      _ ≤ ε / 8 := by
        have hfrac : |m| / (|m| + 1) ≤ 1 :=
          (div_le_one (by positivity)).2 (by linarith [abs_nonneg m])
        calc
          (ε / 8) * (|m| / (|m| + 1)) ≤ (ε / 8) * 1 :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = ε / 8 := by ring
  refine ⟨δ, hδpos, 2 * R, ?_⟩
  intro j k hj hk
  have hRnon : 0 ≤ R := le_trans (by norm_num) hRone
  have hjR : R ≤ |(j : ℝ)| := by linarith
  have hkR : R ≤ |(k : ℝ)| := by
    have htri : |(j : ℝ)| ≤ |((k - j : ℤ) : ℝ)| + |(k : ℝ)| := by
      have heq : (j : ℝ) = ((j - k : ℤ) : ℝ) + (k : ℝ) := by push_cast; ring
      calc
        |(j : ℝ)| = |((j - k : ℤ) : ℝ) + (k : ℝ)| := by rw [heq]
        _ ≤ |((j - k : ℤ) : ℝ)| + |(k : ℝ)| := abs_add_le _ _
        _ = |((k - j : ℤ) : ℝ)| + |(k : ℝ)| := by
          rw [show (j - k : ℤ) = -(k - j) by omega, Int.cast_neg, abs_neg]
    have hδhalf' : δ ≤ 1 / 2 := hδhalf
    have hJ : 2 * R ≤ |(j : ℝ)| := hj
    linarith only [htri, hk, hJ, mul_nonneg (sub_nonneg.2 hδhalf') (abs_nonneg (j : ℝ))]
  have hjpos : 0 < |(j : ℝ)| := lt_of_lt_of_le (by linarith) hjR
  have hkpos : 0 < |(k : ℝ)| := lt_of_lt_of_le (by linarith) hkR
  have hdecomp (t : ℤ) (ht : 0 < |(t : ℝ)|) :
      S t = m * t + ((S t - m * t) / |(t : ℝ)|) * |(t : ℝ)| := by
    field_simp [ne_of_gt ht]
    ring
  have hEj := hErr j hjR
  have hEk := hErr k hkR
  have hEjAbs : abs ((S j - m * j) / |(j : ℝ)|) < η := by
    simpa [abs_div, abs_of_nonneg (abs_nonneg _)] using hEj
  have hEkAbs : abs ((S k - m * k) / |(k : ℝ)|) < η := by
    simpa [abs_div, abs_of_nonneg (abs_nonneg _)] using hEk
  have hkUpper : |(k : ℝ)| ≤ (1 + δ) * |(j : ℝ)| := by
    have htri : |(k : ℝ)| ≤ |(j : ℝ)| + |((k - j : ℤ) : ℝ)| := by
      have heq : (k : ℝ) = (j : ℝ) + ((k - j : ℤ) : ℝ) := by push_cast; ring
      rw [heq]
      exact abs_add_le _ _
    linarith only [htri, hk]
  have htriangle :
      abs (m * (k - j) + ((S k - m * k) / |(k : ℝ)|) * |(k : ℝ)| -
          ((S j - m * j) / |(j : ℝ)|) * |(j : ℝ)|) ≤
        |m| * |((k - j : ℤ) : ℝ)| +
          abs ((S k - m * k) / |(k : ℝ)|) * |(k : ℝ)| +
          abs ((S j - m * j) / |(j : ℝ)|) * |(j : ℝ)| := by
    calc
      _ ≤ abs (m * (k - j) + ((S k - m * k) / |(k : ℝ)|) * |(k : ℝ)|) +
            abs (((S j - m * j) / |(j : ℝ)|) * |(j : ℝ)|) := by
        simpa [sub_eq_add_neg, abs_neg] using
          (abs_add_le (m * (k - j) + ((S k - m * k) / |(k : ℝ)|) * |(k : ℝ)|)
            (-(((S j - m * j) / |(j : ℝ)|) * |(j : ℝ)|)))
      _ ≤ (abs (m * (k - j)) +
            abs (((S k - m * k) / |(k : ℝ)|) * |(k : ℝ)|)) +
            abs (((S j - m * j) / |(j : ℝ)|) * |(j : ℝ)|) :=
        add_le_add (abs_add_le _ _) le_rfl
      _ = _ := by simp [abs_mul]
  have htermM : |m| * |((k - j : ℤ) : ℝ)| ≤ (ε / 8) * |(j : ℝ)| := by
    calc
      _ ≤ |m| * (δ * |(j : ℝ)|) := mul_le_mul_of_nonneg_left hk (abs_nonneg m)
      _ = (|m| * δ) * |(j : ℝ)| := by ring
      _ ≤ (ε / 8) * |(j : ℝ)| := mul_le_mul_of_nonneg_right hmδ (abs_nonneg _)
  have htermK :
      abs ((S k - m * k) / |(k : ℝ)|) * |(k : ℝ)| ≤ (3 * ε / 16) * |(j : ℝ)| := by
    calc
      _ ≤ η * |(k : ℝ)| := mul_le_mul_of_nonneg_right (le_of_lt hEkAbs) (abs_nonneg _)
      _ ≤ η * ((1 + δ) * |(j : ℝ)|) := mul_le_mul_of_nonneg_left hkUpper (le_of_lt hη)
      _ ≤ (3 * ε / 16) * |(j : ℝ)| := by
        have hcoef : η * (1 + δ) ≤ 3 * ε / 16 := by
          calc
            η * (1 + δ) ≤ (ε / 8) * (1 + 1 / 2) :=
              mul_le_mul_of_nonneg_left (by linarith [hδhalf]) (by dsimp [η]; positivity)
            _ = 3 * ε / 16 := by ring
        calc
          η * ((1 + δ) * |(j : ℝ)|) = (η * (1 + δ)) * |(j : ℝ)| := by ring
          _ ≤ (3 * ε / 16) * |(j : ℝ)| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  have htermJ :
      abs ((S j - m * j) / |(j : ℝ)|) * |(j : ℝ)| ≤ (ε / 8) * |(j : ℝ)| :=
    mul_le_mul_of_nonneg_right (le_of_lt hEjAbs) (abs_nonneg _)
  have hfinal : abs (m * (k - j) + ((S k - m * k) / |(k : ℝ)|) * |(k : ℝ)| -
        ((S j - m * j) / |(j : ℝ)|) * |(j : ℝ)|) ≤
      (ε / 8 + 3 * ε / 16 + ε / 8) * |(j : ℝ)| := by
    calc
      _ ≤ |m| * |((k - j : ℤ) : ℝ)| +
            abs ((S k - m * k) / |(k : ℝ)|) * |(k : ℝ)| +
            abs ((S j - m * j) / |(j : ℝ)|) * |(j : ℝ)| := htriangle
      _ ≤ (ε / 8) * |(j : ℝ)| + (3 * ε / 16) * |(j : ℝ)| +
            (ε / 8) * |(j : ℝ)| := add_le_add (add_le_add htermM htermK) htermJ
      _ = (ε / 8 + 3 * ε / 16 + ε / 8) * |(j : ℝ)| := by ring
  calc
    abs (S k - S j) =
        abs (m * (k : ℝ) + ((S k - m * k) / |(k : ℝ)|) * |(k : ℝ)| -
          (m * (j : ℝ) + ((S j - m * j) / |(j : ℝ)|) * |(j : ℝ)|)) := by
      congr 1
      conv_lhs => rw [hdecomp k hkpos, hdecomp j hjpos]
    _ = abs (m * (k - j) + ((S k - m * k) / |(k : ℝ)|) * |(k : ℝ)| -
          ((S j - m * j) / |(j : ℝ)|) * |(j : ℝ)|) := by
      congr 1
      field_simp [ne_of_gt hjpos, ne_of_gt hkpos]
      ring
    _ ≤ (ε / 8 + 3 * ε / 16 + ε / 8) * |(j : ℝ)| := hfinal
    _ ≤ ε * |(j : ℝ)| := by linarith only [mul_nonneg hε.le (abs_nonneg (j : ℝ))]

theorem fixed_restricted_birkhoff
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p) :
    Integrable (fun ω => (fixedRestrictedTime ω (fixedHalfPlane n a) (p 0) (p 1)).toReal) P ∧
    ∃ m : Config → ℝ, Measurable m ∧ ∀ᵐ ω ∂P,
      m ω = P[fun ω' => (fixedRestrictedTime ω' (fixedHalfPlane n a) (p 0) (p 1)).toReal |
        MeasurableSpace.invariants (latticeShift (fixedTau n))] ω ∧
      let S := fixedBoundarySum (fun j =>
        (fixedRestrictedTime ω (fixedHalfPlane n a) (p j) (p (j + 1))).toReal)
      Tendsto (fun j : ℤ => (S j - m ω * j) / |(j : ℝ)|) cofinite (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ J : ℝ, ∀ j k : ℤ,
          J ≤ |(j : ℝ)| → |((k - j : ℤ) : ℝ)| ≤ δ * |(j : ℝ)| →
            |S k - S j| ≤ ε * |(j : ℝ)| := by
  classical
  let H := fixedHalfPlane n a
  obtain ⟨q, hq⟩ := fixed_boundary_connector n hn a p hp
  have hcost : Integrable (fun ω => (walkCost ω q : ℝ)) P := integrable_walkCost P hP q
  have hle (ω : Config) :
      fixedRestrictedTime ω H (p 0) (p 1) ≤ (walkCost ω q : ℝ≥0∞) := by
    change (⨅ r : {r : grid.Walk (p 0 : Z2) (p 1 : Z2) //
      ∀ z ∈ r.support, z ∈ fixedHalfPlane n a},
        (walkCost ω r.1 : ℝ≥0∞)) ≤ _
    let qc : {r : grid.Walk (p 0 : Z2) (p 1 : Z2) //
        ∀ z ∈ r.support, z ∈ fixedHalfPlane n a} := ⟨q, hq⟩
    exact iInf_le (fun r : {r : grid.Walk (p 0 : Z2) (p 1 : Z2) //
      ∀ z ∈ r.support, z ∈ fixedHalfPlane n a} => (walkCost ω r.1 : ℝ≥0∞)) qc
  let f : Config → ℝ := fun ω => (fixedRestrictedTime ω H (p 0) (p 1)).toReal
  have hfmeas : Measurable f := by
    exact (measurable_fixedRestrictedTime H (p 0) (p 1)).ennreal_toReal
  have hnorm : ∀ᵐ ω ∂P, ‖f ω‖ ≤ (walkCost ω q : ℝ) := by
    filter_upwards [] with ω
    calc
      ‖f ω‖ = (fixedRestrictedTime ω H (p 0) (p 1)).toReal := by
        rw [Real.norm_eq_abs, abs_of_nonneg (ENNReal.toReal_nonneg)]
      _ ≤ (walkCost ω q : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono ENNReal.coe_ne_top (hle ω)
      _ = (walkCost ω q : ℝ) := rfl
  have hf : Integrable f P := hcost.mono' hfmeas.aestronglyMeasurable hnorm
  refine ⟨hf, ?_⟩
  let m : Config → ℝ := P[f | MeasurableSpace.invariants (latticeShift (fixedTau n))]
  have hm : Measurable m := by
    exact measurable_condExp_invariants (μ := P) (T := latticeShift (fixedTau n)) f
  let T : Config ≃ᵐ Config := Shape.shift (fixedTau n)
  have hT : MeasurePreserving (T : Config → Config) P P := by
    simpa [T, AhlbergHoffman.A2.latticeShift_eq_shift] using
      hP.ergodic.1 (fixedTau n)
  have hTs : MeasurePreserving (T.symm : Config → Config) P P := hT.symm T
  have hForward := AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp hT hf
  have hBackward := AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp hTs hf
  rw [AhlbergHoffman.invariants_symm] at hBackward
  have hshift : (T : Config → Config) = latticeShift (fixedTau n) := by
    exact (AhlbergHoffman.A2.latticeShift_eq_shift (fixedTau n)).symm
  have hmT : P[f | MeasurableSpace.invariants (T : Config → Config)] = m := by
    simp [m, hshift]
  have hmInv : m ∘ (T : Config → Config) = m := by
    rw [← hmT]
    exact condExp_invariants_comp (μ := P) (T := (T : Config → Config)) f
  have hmSymm (ω : Config) : m (T.symm ω) = m ω := by
    have h := congrFun hmInv (T.symm ω)
    simpa [Function.comp_apply] using h.symm
  have hBackwardAt : ∀ᵐ ω ∂P,
      Tendsto (fun r : ℕ => birkhoffAverage ℝ (T.symm : Config → Config) f r (T.symm ω))
        atTop (𝓝 (m ω)) := by
    filter_upwards [hTs.quasiMeasurePreserving.ae hBackward] with ω hω
    simpa [hmT, hmSymm ω] using hω
  refine ⟨m, hm, ?_⟩
  filter_upwards [hForward, hBackwardAt] with ω hωf hωb
  refine ⟨rfl, ?_⟩
  let W : ℤ → ℝ := fun j =>
    (fixedRestrictedTime ω H (p j) (p (j + 1))).toReal
  let S : ℤ → ℝ := fixedBoundarySum W
  change Tendsto (fun j : ℤ => (S j - m ω * j) / |(j : ℝ)|) cofinite (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ J : ℝ, ∀ j k : ℤ,
      J ≤ |(j : ℝ)| → |((k - j : ℤ) : ℝ)| ≤ δ * |(j : ℝ)| →
        |S k - S j| ≤ ε * |(j : ℝ)|
  have hW (j : ℤ) : W j = f (((T.toEquiv ^ j) ω)) := by
    calc
      W j = (fixedRestrictedTime (latticeShift (j • fixedTau n) ω) H (p 0) (p 1)).toReal :=
        congrArg ENNReal.toReal
          (fixed_boundary_increment_latticeShift n a p hp j ω).symm
      _ = f (((T.toEquiv ^ j) ω)) := by
        rw [fixed_latticeShift_zpow]
  have hSpos (r : ℕ) : S (r : ℤ) = birkhoffSum (T : Config → Config) f r ω := by
    change fixedBoundarySum W (r : ℤ) = _
    rw [fixedBoundarySum_nat]
    simp_rw [hW]
    unfold birkhoffSum
    apply Finset.sum_congr rfl
    intro k hk
    exact congrArg f (AhlbergHoffman.zpow_natCast_apply T k ω)
  have hbackpow (r : ℕ) :
      ((T.toEquiv ^ (-(r : ℤ) - 1)) ω) = (T.symm : Config → Config)^[r] (T.symm ω) := by
    have h := AhlbergHoffman.zpow_neg_natCast_apply T (r + 1) ω
    have hexp : -((r + 1 : ℕ) : ℤ) = -(r : ℤ) - 1 := by push_cast; ring
    rw [hexp] at h
    have hi : (T.symm : Config → Config)^[r + 1] ω =
        (T.symm : Config → Config)^[r] (T.symm ω) := by
      rw [show r + 1 = Nat.succ r by omega, Function.iterate_succ_apply]
    exact h.trans hi
  have hSneg (r : ℕ) :
      S (-(r : ℤ)) = -birkhoffSum (T.symm : Config → Config) f r (T.symm ω) := by
    change fixedBoundarySum W (-(r : ℤ)) = _
    rw [fixedBoundarySum_neg_nat]
    simp_rw [hW]
    unfold birkhoffSum
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    exact congrArg f (hbackpow k)
  have hratioF : Tendsto
      (fun r : ℕ => birkhoffSum (T : Config → Config) f r ω / (r : ℝ)) atTop (𝓝 (m ω)) := by
    have hωf' : Tendsto (fun r : ℕ => birkhoffAverage ℝ (T : Config → Config) f r ω)
        atTop (𝓝 (m ω)) := by simpa [hmT] using hωf
    exact hωf'.congr fun r => by
      simp [birkhoffAverage, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hratioB : Tendsto
      (fun r : ℕ => birkhoffSum (T.symm : Config → Config) f r (T.symm ω) / (r : ℝ))
      atTop (𝓝 (m ω)) := by
    exact hωb.congr fun r => by
      simp [birkhoffAverage, smul_eq_mul, div_eq_mul_inv, mul_comm]
  let F : ℤ → ℝ := fun j => (S j - m ω * j) / |(j : ℝ)|
  have hpos : Tendsto (fun r : ℕ => F (r : ℤ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun r : ℕ =>
        birkhoffSum (T : Config → Config) f r ω / (r : ℝ) - m ω) atTop (𝓝 0) := by
      simpa using hratioF.sub_const (m ω)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
    simp only [F]
    rw [hSpos r, abs_of_nonneg (by positivity)]
    field_simp [hrne]
    norm_cast
    ring_nf
  have hneg : Tendsto (fun r : ℕ => F (-(r : ℤ))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun r : ℕ =>
        -(birkhoffSum (T.symm : Config → Config) f r (T.symm ω) / (r : ℝ) - m ω))
        atTop (𝓝 0) := by
      simpa using (hratioB.sub_const (m ω)).neg
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
    simp only [F]
    rw [hSneg r, abs_of_nonpos (by exact_mod_cast (show -(r : ℤ) ≤ 0 by omega))]
    field_simp [hrne]
    push_cast
    ring_nf
  have hlim : Tendsto F cofinite (𝓝 0) := tendsto_cofinite_of_nat_sides hpos hneg
  exact ⟨by simpa [F, S, W] using hlim,
    by simpa [S, W] using fixed_local_modulus (S := S) (m := m ω) hlim⟩

end AhlbergHoffman.A2.PartA
