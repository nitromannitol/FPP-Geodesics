/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B08Order
public import AhlbergHoffman.A2.PartB.GapSetAux.Measurability
public import AhlbergHoffman.A2.PartB.GapSetAux.Translation
public import AhlbergHoffman.A2.PartB.IdealAux.Covariance
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Order
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily

/-!
# The rays strictly above one canonical end inside a reference sector (inward prefix density)
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartB.GapSetAux

/-- The rays of the reference sector `[Ga, FU]` strictly above `Ga` in the order cut at `FE`. -/
def upperRays (Ga FU FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) : Set (ℕ → ℤ × ℤ) :=
  {g | g ∈ rays ω (g 0) ∧ EndsIcc (Ga ω (g 0)) (FU ω (g 0)) g ∧
    EndsCCW (FE ω (g 0)) (Ga ω (g 0)) g}

theorem measurableSet_mem_upperRays {P : Measure Config}
    {Ga FU FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {a qU rE : Plane →L[ℝ] ℝ}
    (hGa : IsCanonicalFamily P Ga a) (hFU : IsCanonicalFamily P FU qU)
    (hFE : IsCanonicalFamily P FE rE) :
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ upperRays Ga FU FE p.1} := by
  have hsec := measurableSet_mem_sectorRays_at_start (α := Config × (ℕ → ℤ × ℤ))
    (w := Prod.fst) (g := Prod.snd) measurable_fst measurable_snd
    (measurable_canonicalFamily_at_start hGa) (measurable_canonicalFamily_at_start hFU)
  have hccw := AhlbergHoffman.A2.PartB.Transfer.measurableSet_endsCCW
    (measurable_canonicalFamily_at_start hFE) (measurable_canonicalFamily_at_start hGa)
    (measurable_snd : Measurable (fun p : Config × (ℕ → ℤ × ℤ) => p.2))
  have := hsec.inter hccw
  convert this using 1
  ext p
  simp only [upperRays, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]

/-- Almost surely, the ray class is covariant under lattice shifts. -/
theorem ae_upperRays_covariant (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga FU FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {a qU rE : Plane →L[ℝ] ℝ} (hGa : IsCanonicalFamily P Ga a)
    (hFU : IsCanonicalFamily P FU qU) (hFE : IsCanonicalFamily P FE rE) :
    ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ upperRays Ga FU FE (latticeShift z ω) ↔
      (fun k => g k + z) ∈ upperRays Ga FU FE ω := by
  have hmetric : ∀ᵐ ω ∂P, ∀ z, IsMetricConfig (latticeShift z ω) := by
    simp only [ae_all_iff]
    intro z
    exact (hP.ergodic.1 z).quasiMeasurePreserving.ae (ae_isMetricConfig P hP)
  have hrays {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}
      (hG : IsCanonicalFamily P G r) : ∀ᵐ ω ∂P, ∀ z x,
      G (latticeShift z ω) x ∈ rays (latticeShift z ω) x := by
    simp only [ae_all_iff]
    intro z
    simpa only [ae_all_iff] using (hP.ergodic.1 z).quasiMeasurePreserving.ae hG.1.2.1
  filter_upwards [hmetric, hrays hGa, hrays hFU, hrays hFE, hGa.1.2.2.1, hFU.1.2.2.1,
    hFE.1.2.2.1] with ω hmet hGaR hFUR hFER hGaC hFUC hFEC
  intro z g
  let x := g 0
  have hmetω : IsMetricConfig ω := by simpa only [latticeShift_zero] using hmet 0
  have hRay : g ∈ rays (latticeShift z ω) x ↔ (fun k => g k + z) ∈ rays ω (x + z) :=
    Ideal.mem_rays_latticeShift_iff z ω x g
  have hadd {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
      (hC : ∀ x z : ℤ × ℤ, G (latticeShift z ω) x = fun k => G ω (x + z) k - z) :
      (fun k => G (latticeShift z ω) x k + z) = G ω (x + z) := by
    rw [hC x z]; funext k; simp
  have hCa := hadd hGaC
  have hCu := hadd hFUC
  have hCe := hadd hFEC
  have hcoal : ∀ A B : ℕ → ℤ × ℤ, Coalesce (fun k => A k + z) (fun k => B k + z) ↔ Coalesce A B := by
    intro A B
    constructor
    · rintro ⟨i, j, h⟩; exact ⟨i, j, fun k => add_right_cancel (h k)⟩
    · rintro ⟨i, j, h⟩; exact ⟨i, j, fun k => by simp [h k]⟩
  change (g ∈ rays (latticeShift z ω) x ∧ EndsIcc (Ga (latticeShift z ω) x)
      (FU (latticeShift z ω) x) g ∧ EndsCCW (FE (latticeShift z ω) x) (Ga (latticeShift z ω) x) g) ↔
    ((fun k => g k + z) ∈ rays ω (x + z) ∧ EndsIcc (Ga ω (x + z)) (FU ω (x + z)) (fun k => g k + z) ∧
      EndsCCW (FE ω (x + z)) (Ga ω (x + z)) (fun k => g k + z))
  rw [← hCa, ← hCu, ← hCe]
  constructor
  · rintro ⟨hg, hicc, hccw⟩
    refine ⟨hRay.mp hg, ?_, ?_⟩
    · rcases hicc with h | h | h
      · exact Or.inl ((hcoal _ _).2 h)
      · exact Or.inr (Or.inl ((hcoal _ _).2 h))
      · exact Or.inr (Or.inr ((Ideal.endsCCW_add_iff hmetω (hmet z) (hGaR z x) hg (hFUR z x)).2 h))
    · exact (Ideal.endsCCW_add_iff hmetω (hmet z) (hFER z x) (hGaR z x) hg).2 hccw
  · rintro ⟨hg, hicc, hccw⟩
    have hg' : g ∈ rays (latticeShift z ω) x := hRay.mpr hg
    refine ⟨hg', ?_, ?_⟩
    · rcases hicc with h | h | h
      · exact Or.inl ((hcoal _ _).1 h)
      · exact Or.inr (Or.inl ((hcoal _ _).1 h))
      · exact Or.inr (Or.inr ((Ideal.endsCCW_add_iff hmetω (hmet z) (hGaR z x) hg' (hFUR z x)).1 h))
    · exact (Ideal.endsCCW_add_iff hmetω (hmet z) (hFER z x) (hGaR z x) hg').1 hccw

/-- The order of ends is unchanged by replacing each of the three rays by a coalescing ray. -/
theorem endsCCW_congr_coalesce_all {a a' b b' c c' : ℕ → ℤ × ℤ} (ha : Coalesce a a')
    (hb : Coalesce b b') (hc : Coalesce c c') : EndsCCW a b c ↔ EndsCCW a' b' c' := by
  have rot : ∀ x y z : ℕ → ℤ × ℤ, EndsCCW x y z ↔ EndsCCW y z x :=
    fun x y z => ⟨fun h => h.rotate, fun h => h.rotate.rotate⟩
  have e1 := AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux (h := b) (k := c) ha
  have e2 := AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux (h := c) (k := a') hb
  have e3 := AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux (h := a') (k := b') hc
  rw [e1, rot a' b c, e2, rot b' c a', e3, rot c' a' b']

/-- Almost surely, membership in the class depends only on the end. -/
theorem ae_upperRays_tail (P : Measure Config) [IsProbabilityMeasure P]
    {Ga FU FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {a qU rE : Plane →L[ℝ] ℝ} (hGa : IsCanonicalFamily P Ga a)
    (hFU : IsCanonicalFamily P FU qU) (hFE : IsCanonicalFamily P FE rE) :
    ∀ᵐ ω ∂P, ∀ g g' : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → g' ∈ rays ω (g' 0) → Coalesce g g' →
      (g ∈ upperRays Ga FU FE ω ↔ g' ∈ upperRays Ga FU FE ω) := by
  filter_upwards [hGa.1.2.2.2, hFU.1.2.2.2, hFE.1.2.2.2] with ω hGaC hFUC hFEC
  intro g g' hg hg' hco
  have cs : ∀ {f g : ℕ → ℤ × ℤ}, Coalesce f g → Coalesce g f :=
    fun h => AhlbergHoffman.A2.PartA.coalesce_symmetric h
  have ct : ∀ {f g h : ℕ → ℤ × ℤ}, Coalesce f g → Coalesce g h → Coalesce f h :=
    fun h1 h2 => AhlbergHoffman.A2.PartA.coalesce_trans h1 h2
  have hGa' := hGaC (g 0) (g' 0)
  have hFU' := hFUC (g 0) (g' 0)
  have hFE' := hFEC (g 0) (g' 0)
  have hicc : EndsIcc (Ga ω (g 0)) (FU ω (g 0)) g ↔ EndsIcc (Ga ω (g' 0)) (FU ω (g' 0)) g' := by
    have e1 : Coalesce g (Ga ω (g 0)) ↔ Coalesce g' (Ga ω (g' 0)) := by
      constructor
      · intro h; exact ct (ct (cs hco) h) hGa'
      · intro h; exact ct (ct hco h) (cs hGa')
    have e2 : Coalesce g (FU ω (g 0)) ↔ Coalesce g' (FU ω (g' 0)) := by
      constructor
      · intro h; exact ct (ct (cs hco) h) hFU'
      · intro h; exact ct (ct hco h) (cs hFU')
    have e3 := endsCCW_congr_coalesce_all hGa' hco hFU'
    exact or_congr e1 (or_congr e2 e3)
  have hccw : EndsCCW (FE ω (g 0)) (Ga ω (g 0)) g ↔ EndsCCW (FE ω (g' 0)) (Ga ω (g' 0)) g' :=
    endsCCW_congr_coalesce_all hFE' hGa' hco
  change (g ∈ rays ω (g 0) ∧ _ ∧ _) ↔ (g' ∈ rays ω (g' 0) ∧ _ ∧ _)
  exact and_congr (iff_of_true hg hg') (and_congr hicc hccw)

/-- Almost surely, the class is an upper ideal in the cut order. -/
theorem ae_upperRays_up (P : Measure Config) [IsProbabilityMeasure P]
    {Ga FU FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {a rE : Plane →L[ℝ] ℝ} (hGa : IsCanonicalFamily P Ga a)
    (hFE : IsCanonicalFamily P FE rE) :
    ∀ᵐ ω ∂P, ∀ g ∈ upperRays Ga FU FE ω, ∀ h : ℕ → ℤ × ℤ, h ∈ rays ω (h 0) →
      EndsIcc (Ga ω (h 0)) (FU ω (h 0)) h → EndsCCW (FE ω (g 0)) g h →
        h ∈ upperRays Ga FU FE ω := by
  filter_upwards [hGa.1.2.2.2, hFE.1.2.2.2] with ω hGaC hFEC
  intro g hg h hh hicc hgh
  refine ⟨hh, hicc, ?_⟩
  -- `G_a < g < h` in the order cut at `FE ω (g 0)`: transitivity of the cut order (root free).
  have h1 : EndsCCW (FE ω (g 0)) (Ga ω (g 0)) h :=
    (Transfer.endsCCW_trans_at_cut (E := g) hgh.rotate hg.2.2.rotate.rotate).rotate
  -- move the cut to `FE ω (h 0)` (all rays of `FE` coalesce)
  have h2 : EndsCCW (FE ω (h 0)) (Ga ω (g 0)) h :=
    (AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux (hFEC (g 0) (h 0))).1 h1
  -- move the lower end to `Ga ω (h 0)` (all rays of `Ga` coalesce)
  have h3 : EndsCCW (Ga ω (h 0)) h (FE ω (h 0)) :=
    (AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux (hGaC (g 0) (h 0))).1 h2.rotate
  exact h3.rotate.rotate

end AhlbergHoffman.A2.PartB.GapSetAux
