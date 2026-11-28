/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.RecordReturnsIntegrableAux
public import AhlbergHoffman.A2.PartE.Route.RecordBirkhoff
/-!
# Concatenating marked record blocks

Almost-sure facts persist along the induced orbit.
The covariance of the side rays gives covariance of their successor on the
liminf set, and hence covariance of every forward line segment.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedRecordAux

theorem ae_cond_iterates {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {U : Set α} (hU : NullMeasurableSet U ν) {I : α → α}
    (hI : AEMeasurable I (ν[|U])) (hmap : Measure.map I (ν[|U]) = ν[|U])
    {p : α → Prop} (hp : ∀ᵐ x ∂ν, x ∈ U → p x) :
    ∀ᵐ x ∂ν, x ∈ U → ∀ q : ℕ, (I^[q] x) ∈ U ∧ p (I^[q] x) := by
  have hc : ∀ᵐ x ∂(ν[|U]), x ∈ U ∧ p x := by
    filter_upwards [cond_absolutelyContinuous.ae_le hp, ae_cond_mem₀ hU] with x hx hmem
    exact ⟨hmem, hx hmem⟩
  have hmk : MeasurePreserving (hI.mk I) (ν[|U]) (ν[|U]) :=
    ⟨hI.measurable_mk, (Measure.map_congr hI.ae_eq_mk).symm.trans hmap⟩
  have hall : ∀ᵐ x ∂(ν[|U]), ∀ q : ℕ, I^[q] x ∈ U ∧ p (I^[q] x) := by
    apply ae_all_iff.2
    intro q
    filter_upwards [JumpDivergeAux.ae_iterate_eq_mk hI hmap,
      (hmk.iterate q).quasiMeasurePreserving.ae hc] with x hx hp
    rw [hx q]
    exact hp
  have hac : ν.restrict U ≪ ν[|U] :=
    Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top ν U))
  exact (ae_restrict_iff'₀ hU).1 (hac.ae_le hall)

theorem marked_induced_iterate (D : MarkedVarData) (U : Set (MarkedState D))
    (ξ : MarkedState D) (q : ℕ) :
    (PartE.inducedMap (markedStep D) U)^[q] ξ =
      markedIter D (PartE.returnIndex (markedStep D) (markedBack D) U ξ (q : ℤ)) ξ := by
  have hnat : ∀ q : ℕ,
      (PartE.inducedMap (markedStep D) U)^[q] ξ =
        (markedStep D)^[∑ i ∈ Finset.range q,
          PartE.returnTime (markedStep D) U ((PartE.inducedMap (markedStep D) U)^[i] ξ)] ξ := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Function.iterate_succ_apply']
      conv_rhs => rw [Finset.sum_range_succ, Nat.add_comm, Function.iterate_add_apply, ← ih]
      rfl
  have hn : PartE.returnIndex (markedStep D) (markedBack D) U ξ (q : ℤ) =
      ((∑ i ∈ Finset.range q, PartE.returnTime (markedStep D) U
        ((PartE.inducedMap (markedStep D) U)^[i] ξ) : ℕ) : ℤ) := by
    change (∑ i ∈ Finset.range q, (_ : ℤ)) = _
    rw [Nat.cast_sum]
  rw [hn, markedIter_natCast]
  exact hnat q

variable {C : Canon} {J : Chart} {O : OneSided} {D : MarkedVarData} {G : MarkedArrows}

theorem markedSideRay_succ_eq_markedLineSucc (σ : Bool) (ξ : MarkedState D) (n : ℤ)
    (h : markedSideDomain C J O D σ ξ) (k : ℕ) :
    markedSideRay C J O D G σ ξ n h (k + 1) =
      markedLineSucc C J O D G σ ξ h (markedSideRay C J O D G σ ξ n h k) := by
  rw [markedSideRay_eq_iterate, markedSideRay_eq_iterate, Function.iterate_succ_apply']

theorem markedLineVertex_succ (σ : Bool) (ξ : MarkedState D)
    (h : markedSideDomain C J O D σ ξ) (k : ℕ) :
    markedLineVertex C J O D G σ ξ h (k + 1) =
      markedLineSucc C J O D G σ ξ h (markedLineVertex C J O D G σ ξ h k) := by
  change (markedLineSucc C J O D G σ ξ h)^[k + 1] _ =
    markedLineSucc C J O D G σ ξ h ((markedLineSucc C J O D G σ ξ h)^[k] _)
  rw [Function.iterate_succ_apply']

theorem markedLineVertex_mem_liminf (σ : Bool) (ξ : MarkedState D)
    (h : markedSideDomain C J O D σ ξ) (h0 : markedW C J O D G σ ξ 0 ∈ markedLimInf C J O D G σ ξ)
    (k : ℕ) : markedLineVertex C J O D G σ ξ h k ∈ markedLimInf C J O D G σ ξ := by
  rw [mem_markedLimInf_iff_liminf σ ξ h] at h0 ⊢
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [markedLineVertex_succ]
    exact PartE.succ_mem_liminfTrajSet ih

theorem markedLineSucc_cov_of_sideRay (σ : Bool) (ξ ξ' : MarkedState D)
    (h : markedSideDomain C J O D σ ξ) (h' : markedSideDomain C J O D σ ξ')
    (n : ℤ) (z : Vertex)
    (hcov : ∀ m : ℤ, ∀ k : ℕ, markedSideRay C J O D G σ ξ' m h' k =
      markedSideRay C J O D G σ ξ (m + n) h k - z) {v : Vertex}
    (hv : v ∈ markedLimInf C J O D G σ ξ) :
    markedLineSucc C J O D G σ ξ' h' (v - z) = markedLineSucc C J O D G σ ξ h v - z := by
  obtain ⟨_, hev⟩ := hv
  obtain ⟨N, hN⟩ := hev.exists
  obtain ⟨k, hk⟩ := hN
  have heq (j : ℕ) : markedSideRay C J O D G σ ξ' (-(N : ℤ) - n) h' j =
      markedSideRay C J O D G σ ξ (-(N : ℤ)) h j - z := by
    simpa only [sub_add_cancel] using hcov (-(N : ℤ) - n) j
  have hv' : v - z = markedSideRay C J O D G σ ξ' (-(N : ℤ) - n) h' k := by rw [heq, hk]
  rw [hv', ← markedSideRay_succ_eq_markedLineSucc, heq, markedSideRay_succ_eq_markedLineSucc, hk]

theorem markedLineVertex_shift (σ : Bool) (ξ ξ' : MarkedState D)
    (h : markedSideDomain C J O D σ ξ) (h' : markedSideDomain C J O D σ ξ')
    (z : Vertex) (K : ℕ)
    (hmem : ∀ j : ℕ, markedLineVertex C J O D G σ ξ h j ∈ markedLimInf C J O D G σ ξ)
    (hcov : ∀ v ∈ markedLimInf C J O D G σ ξ,
      markedLineSucc C J O D G σ ξ' h' (v - z) = markedLineSucc C J O D G σ ξ h v - z)
    (h0 : markedLineVertex C J O D G σ ξ' h' 0 + z = markedLineVertex C J O D G σ ξ h K)
    (k : ℕ) : markedLineVertex C J O D G σ ξ' h' k + z =
      markedLineVertex C J O D G σ ξ h (K + k) := by
  induction k with
  | zero => simpa only [add_zero] using h0
  | succ k ih =>
    rw [markedLineVertex_succ, eq_sub_of_add_eq ih, hcov _ (hmem (K + k)),
      sub_add_cancel, ← markedLineVertex_succ, Nat.add_assoc]

theorem refDefect_shift {O : OneSided} (ι : Bool) {ρ : Slope} {ω : Config} (z : Vertex)
    (hcov : ∀ x y, refCocycle O ι ρ (latticeShift z ω) x y =
      refCocycle O ι ρ ω (x + z) (y + z))
    {x y x' y' : Vertex} (hx : x' + z = x) (hy : y' + z = y)
    (h' : grid.Adj x' y') (h : grid.Adj x y) :
    refDefect O ι ρ (latticeShift z ω) x' y' h' = refDefect O ι ρ ω x y h := by
  subst hx hy
  unfold refDefect
  have he : latticeShift z ω ⟨s(x', y'), h'⟩ = ω ⟨s(x' + z, y' + z), h⟩ := by
    show ω (edgeTranslate z ⟨s(x', y'), h'⟩) = _
    congr 1
  rw [he, hcov]

theorem sum_refDefect_markedLine (σ ι : Bool) (ξ : MarkedState D)
    (h : markedSideDomain C J O D σ ξ)
    (ha : Additive (D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h)))
    (hb : Additive (refCocycle O ι ξ.ρ ξ.ω))
    (ht : ∀ k, IsTightSuccessor ξ.ω (D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h))
      (markedLineVertex C J O D G σ ξ h k) (markedLineVertex C J O D G σ ξ h (k + 1)))
    (hc : ∀ m, (passageTime ξ.ω (markedW C J O D G σ ξ 0) (markedLineVertex C J O D G σ ξ h m) : ℝ) =
      D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (markedW C J O D G σ ξ 0)
        (markedLineVertex C J O D G σ ξ h m)) (m : ℕ) :
    (∑ k ∈ Finset.range m, refDefect O ι ξ.ρ ξ.ω
      (markedLineVertex C J O D G σ ξ h k) (markedLineVertex C J O D G σ ξ h (k + 1))
      (markedRay_adj G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (markedW C J O D G σ ξ 0) k)) =
      (passageTime ξ.ω (markedW C J O D G σ ξ 0) (markedLineVertex C J O D G σ ξ h m) : ℝ) -
        refCocycle O ι ξ.ρ ξ.ω (markedW C J O D G σ ξ 0) (markedLineVertex C J O D G σ ξ h m) := by
  have hterm : ∀ k, refDefect O ι ξ.ρ ξ.ω
      (markedLineVertex C J O D G σ ξ h k) (markedLineVertex C J O D G σ ξ h (k + 1))
      (markedRay_adj G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (markedW C J O D G σ ξ 0) k) =
      D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h)
        (markedLineVertex C J O D G σ ξ h k) (markedLineVertex C J O D G σ ξ h (k + 1)) -
      refCocycle O ι ξ.ρ ξ.ω (markedLineVertex C J O D G σ ξ h k) (markedLineVertex C J O D G σ ξ h (k + 1)) := by
    intro k
    obtain ⟨hk, heq⟩ := ht k
    change _ - _ = _ - _
    rw [heq]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_sub_distrib,
    sum_cocycle_path ha, sum_cocycle_path hb, hc]
  rfl

end MarkedRecordAux
end AhlbergHoffman.A2.PartF
