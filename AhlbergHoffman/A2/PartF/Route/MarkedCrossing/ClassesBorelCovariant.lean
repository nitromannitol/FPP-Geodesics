/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartE.Route.CrossIterCov
public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.VelocityMeasure
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionFibre

/-!
# Covariant marked crossing orbits

Deterministic slice bookkeeping for the covariance of the iterates.
Only the initial zero identity and composition of the parameter changes enter
in addition to the translated profile law along the orbit.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour PartB.CornerFlux.CrossingState
namespace MarkedCrossingAux

theorem slice_orbit (D : PartE.VarData) (ξ : PartE.CrossState D)
    (hzero : ∀ t ∈ Icc 0 (D.L ξ.ω), rParam D.L D.b ξ.ω 0 t = t)
    (hcomp : ∀ z w t, t ∈ Icc 0 (D.L ξ.ω) →
      rParam D.L D.b (latticeShift z ξ.ω) w (rParam D.L D.b ξ.ω z t) =
        rParam D.L D.b ξ.ω (z + w) t)
    (F T : PartE.CrossState D → PartE.CrossState D)
    (hFω : ∀ ξ, (F ξ).ω = ξ.ω) (hFt : ∀ ξ, (F ξ).t = ξ.t) (hFs : ∀ ξ, (F ξ).s = ξ.s)
    (hFo : ∀ ξ : PartE.CrossState D, IsOutgoing (Profile D.b ξ.ω ξ.t) ξ.s (F ξ).q (F ξ).i)
    (hcov : ∀ {ξ ξ' : PartE.CrossState D} {φ : ℝ → ℝ}, StrictMono φ → ∀ z : Vertex,
      (∀ x, Profile D.b ξ'.ω ξ'.t x = φ (Profile D.b ξ.ω ξ.t (x + z))) → ξ'.s = φ ξ.s →
      ξ.q = ξ'.q + z → ξ.i = ξ'.i → (F ξ').q = (F ξ).q - z ∧ (F ξ').i = (F ξ).i)
    (hT : ∀ (ζ : PartE.CrossState D) (h : Cur.TransAt D.L D.b (F ζ).q ζ.ω ζ.t),
      T ζ = translateState (F ζ).q ζ (F ζ).i h (hFo ζ))
    (hq : ξ.q = 0)
    (hG : ∀ n : ℕ, Cur.TransAt D.L D.b (F (T^[n] ξ)).q (T^[n] ξ).ω (T^[n] ξ).t) (n : ℕ) :
    (T^[n] ξ).q = 0 ∧ (T^[n] ξ).ω = latticeShift (F^[n] ξ).q ξ.ω ∧
      (T^[n] ξ).t = rParam D.L D.b ξ.ω (F^[n] ξ).q ξ.t ∧
        ∀ k : ℤ, (PartE.crossAt D (T^[n] ξ) k).q = (PartE.crossAt D (F^[n] ξ) k).q - (F^[n] ξ).q ∧
          (PartE.crossAt D (T^[n] ξ) k).i = (PartE.crossAt D (F^[n] ξ) k).i := by
  have hoc := orbit_edge_corr F T hFω hFt hFs hFo hcov hT ξ hq hG
  have hωt : ∀ n : ℕ, (T^[n] ξ).ω = latticeShift (F^[n] ξ).q ξ.ω ∧
      (T^[n] ξ).t = rParam D.L D.b ξ.ω (F^[n] ξ).q ξ.t := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      rw [hq, latticeShift_zero]
      exact ⟨rfl, (hzero ξ.t ⟨ξ.time_window.1.le, ξ.time_window.2.le⟩).symm⟩
    | succ n ih =>
      obtain ⟨hq0, hi, φ, hφ, hf, hs⟩ := hoc n
      have hFq : (F (T^[n] ξ)).q = (F (F^[n] ξ)).q - (F^[n] ξ).q :=
        (hcov hφ _ hf hs (by rw [hq0, zero_add]) hi.symm).1
      have hT' : T^[n + 1] ξ = translateState (F (T^[n] ξ)).q (T^[n] ξ) (F (T^[n] ξ)).i (hG n)
          (hFo (T^[n] ξ)) := by
        rw [Function.iterate_succ_apply']
        exact hT _ (hG n)
      rw [hT', Function.iterate_succ_apply' F]
      refine ⟨?_, ?_⟩
      · show latticeShift (F (T^[n] ξ)).q (T^[n] ξ).ω = _
        rw [ih.1, hFq, latticeShift_latticeShift]
        congr 1
        abel
      · show rParam D.L D.b (T^[n] ξ).ω (F (T^[n] ξ)).q (T^[n] ξ).t = _
        rw [ih.1, ih.2, hFq, hcomp _ _ _ ⟨ξ.time_window.1.le, ξ.time_window.2.le⟩]
        congr 1
        abel
  obtain ⟨hq0, hi, φ, hφ, hf, hs⟩ := hoc n
  exact ⟨hq0, (hωt n).1, (hωt n).2, fun k =>
    PartE.crossOrbit_crossAt_cov hφ _ hf hs (by rw [hq0, zero_add]) hi.symm k⟩

/-- The crossing part of a fixed marked slice; auxiliary fields do not enter crossings. -/
abbrev crossingSlice (D : MarkedVarData) (ρ : Slope) : PartE.VarData :=
  ⟨D.lAt ρ, D.bAt ρ, fun _ _ => 0, fun _ _ _ => 0⟩

/-- Inserting a mark commutes with every fixed-environment crossing. -/
theorem markedAt_mk (D : MarkedVarData) (ρ : Slope)
    (ξ : CrossingState (D.lAt ρ) (D.bAt ρ)) (n : ℤ) :
    markedAt D ⟨ρ, ξ⟩ n = ⟨ρ, PartE.crossAt (crossingSlice D ρ) ξ n⟩ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, markedAt_add, PartE.crossAt_add, ih,
      markedAt_one, PartE.crossAt_one]
    rfl
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), markedAt_add,
      PartE.crossAt_add, ih, markedAt_neg_one, PartE.crossAt_neg_one]
    rfl

/-- Inserting a mark commutes with iterating either translated crossing map. -/
theorem marked_iterate_mk (D : MarkedVarData) (ρ : Slope)
    (ξ : CrossingState (D.lAt ρ) (D.bAt ρ)) (n : ℕ) :
    (markedStep D)^[n] ⟨ρ, ξ⟩ = ⟨ρ, (PartE.crossStep (crossingSlice D ρ))^[n] ξ⟩ ∧
    (markedBack D)^[n] ⟨ρ, ξ⟩ = ⟨ρ, (PartE.crossBack (crossingSlice D ρ))^[n] ξ⟩ := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    constructor
    · rw [Function.iterate_succ_apply', ih.1, Function.iterate_succ_apply']
      rfl
    · rw [Function.iterate_succ_apply', ih.2, Function.iterate_succ_apply']
      rfl

/-- Slice bookkeeping for all integer translated iterates. -/
theorem slice_iter_cov (D : PartE.VarData) (ξ : PartE.CrossState D) (hq : ξ.q = 0)
    (hzero : ∀ t ∈ Icc 0 (D.L ξ.ω), rParam D.L D.b ξ.ω 0 t = t)
    (hcomp : ∀ z w t, t ∈ Icc 0 (D.L ξ.ω) →
      rParam D.L D.b (latticeShift z ξ.ω) w (rParam D.L D.b ξ.ω z t) =
        rParam D.L D.b ξ.ω (z + w) t)
    (hf : ∀ n : ℕ, Cur.TransAt D.L D.b
      (crossingPredecessor D.L D.b ((PartE.crossStep D)^[n] ξ)).q
        ((PartE.crossStep D)^[n] ξ).ω ((PartE.crossStep D)^[n] ξ).t)
    (hb : ∀ n : ℕ, Cur.TransAt D.L D.b
      (crossingSuccessor D.L D.b ((PartE.crossBack D)^[n] ξ)).q
        ((PartE.crossBack D)^[n] ξ).ω ((PartE.crossBack D)^[n] ξ).t) (j : ℤ) :
    (PartE.crossIter D j ξ).q = 0 ∧
    (PartE.crossIter D j ξ).ω = latticeShift (PartE.zPos D ξ j) ξ.ω ∧
    (PartE.crossIter D j ξ).t = rParam D.L D.b ξ.ω (PartE.zPos D ξ j) ξ.t ∧
    ∀ n : ℤ, (PartE.crossAt D (PartE.crossIter D j ξ) n).q =
      (PartE.crossAt D ξ (n + j)).q - PartE.zPos D ξ j ∧
      (PartE.crossAt D (PartE.crossIter D j ξ) n).i = (PartE.crossAt D ξ (n + j)).i := by
  have hz (n : ℤ) : PartE.zPos D ξ n = (PartE.crossAt D ξ n).q := by
    simp only [PartE.zPos, hq, sub_zero]
  rcases le_or_gt 0 j with hj | hj
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [PartE.crossIter_of_nonneg hj]
    obtain ⟨h0, h1, h2, h3⟩ := slice_orbit D ξ hzero hcomp
      (crossingPredecessor D.L D.b) (PartE.crossStep D)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun ζ => (crossingPredecessor D.L D.b ζ).outgoing)
      crossingPredecessor_cov (fun _ h => translatedPredecessor_of h) hq hf n
    have hall := And.intro h0 (And.intro h1 (And.intro h2 h3))
    simpa only [Int.toNat_natCast, PartE.crossIterCov_iterate_predecessor, hz,
      ← PartE.crossAt_add] using hall
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hj.le
    rw [PartE.crossIter_of_neg hj]
    obtain ⟨h0, h1, h2, h3⟩ := slice_orbit D ξ hzero hcomp
      (crossingSuccessor D.L D.b) (PartE.crossBack D)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun ζ => (crossingSuccessor D.L D.b ζ).outgoing)
      crossingSuccessor_cov (fun _ h => translatedSuccessor_of h) hq hb n
    have hall := And.intro h0 (And.intro h1 (And.intro h2 h3))
    simpa only [neg_neg, Int.toNat_natCast, PartE.crossOrbit_iterate_successor, hz,
      ← PartE.crossAt_add] using hall

/-- Integer iterates preserve insertion of the mark. -/
theorem markedIter_mk (D : MarkedVarData) (ρ : Slope)
    (ξ : CrossingState (D.lAt ρ) (D.bAt ρ)) (j : ℤ) :
    markedIter D j ⟨ρ, ξ⟩ = ⟨ρ, PartE.crossIter (crossingSlice D ρ) j ξ⟩ := by
  unfold markedIter PartE.crossIter
  split_ifs
  · exact (marked_iterate_mk D ρ ξ _).1
  · exact (marked_iterate_mk D ρ ξ _).2

/-- Coordinates of the marked orbit obtained from deterministic slice bookkeeping. -/
theorem marked_iter_coordinates {D : MarkedVarData} (ξ : MarkedState D) (hq : ξ.q = 0)
    (hzero : ∀ t ∈ Icc 0 (D.L ξ.ω ξ.ρ), rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω 0 t = t)
    (hcomp : ∀ z w t, t ∈ Icc 0 (D.L ξ.ω ξ.ρ) →
      rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) (latticeShift z ξ.ω) w
        (rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z t) =
        rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω (z + w) t)
    (hf : ∀ n : ℕ, ∀ ζ : MarkedState D, ζ = (markedStep D)^[n] ξ →
      Cur.TransAt (D.lAt ζ.ρ) (D.bAt ζ.ρ)
        (crossingPredecessor (D.lAt ζ.ρ) (D.bAt ζ.ρ) ζ.state).q ζ.ω ζ.t)
    (hb : ∀ n : ℕ, ∀ ζ : MarkedState D, ζ = (markedBack D)^[n] ξ →
      Cur.TransAt (D.lAt ζ.ρ) (D.bAt ζ.ρ)
        (crossingSuccessor (D.lAt ζ.ρ) (D.bAt ζ.ρ) ζ.state).q ζ.ω ζ.t) (j : ℤ) :
    (markedIter D j ξ).ω = latticeShift (markedZ D ξ j) ξ.ω ∧
    (markedIter D j ξ).ρ = ξ.ρ ∧ (markedIter D j ξ).q = 0 ∧
    (markedIter D j ξ).t = rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω (markedZ D ξ j) ξ.t ∧
    ∀ n : ℤ, markedZ D (markedIter D j ξ) n = markedZ D ξ (n + j) - markedZ D ξ j ∧
      markedXMinus D (markedIter D j ξ) n = markedXMinus D ξ (n + j) - markedZ D ξ j ∧
      markedXPlus D (markedIter D j ξ) n = markedXPlus D ξ (n + j) - markedZ D ξ j := by
  rcases ξ with ⟨ρ, ξ⟩
  change ξ.q = 0 at hq
  have hF (n : ℕ) := hf n _ (marked_iterate_mk D ρ ξ n).1.symm
  have hB (n : ℕ) := hb n _ (marked_iterate_mk D ρ ξ n).2.symm
  obtain ⟨h0, h1, h2, h3⟩ := slice_iter_cov (crossingSlice D ρ) ξ hq hzero hcomp hF hB j
  have hz (n : ℤ) : markedZ D ⟨ρ, ξ⟩ n = PartE.zPos (crossingSlice D ρ) ξ n := by
    unfold markedZ
    rw [markedAt_mk]
    rfl
  rw [markedIter_mk]
  refine ⟨?_, rfl, h0, ?_, fun n => ?_⟩
  · change (PartE.crossIter (crossingSlice D ρ) j ξ).ω = _
    rw [hz]
    exact h1
  · change (PartE.crossIter (crossingSlice D ρ) j ξ).t = _
    rw [hz]
    exact h2
  · obtain ⟨hqn, hin⟩ := h3 n
    simp only [markedZ, markedXMinus, markedXPlus]
    rw [markedAt_mk, markedAt_mk, markedAt_mk]
    dsimp only [MarkedState.q, MarkedState.i]
    rw [hqn, hin, h0, sub_zero, PartE.crossOrbit_corner_sub,
      PartE.crossOrbit_corner_sub]
    simp only [PartE.zPos]
    rw [hq]
    simp

/-- Covariance of the entire side ray follows from node-time and arrow covariance. -/
theorem marked_side_ray_shift {D : MarkedVarData} {C : Canon} {J : Chart} {O : OneSided}
    {G : MarkedArrows} {ξ η : MarkedState D} (z : Vertex)
    (hρ : η.ρ = ξ.ρ) (hω : η.ω = latticeShift z ξ.ω)
    (ht : η.t = rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z ξ.t)
    (hc : sSup (varNodes C J O (latticeShift z ξ.ω) ξ.ρ ∩
        Icc 0 (rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z ξ.t)) =
        rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z (sSup (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t)) ∧
      sInf (varNodes C J O (latticeShift z ξ.ω) ξ.ρ ∩
        Icc (rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z ξ.t) (D.L (latticeShift z ξ.ω) ξ.ρ)) =
        rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z
          (sInf (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ))))
    (hg : ∀ u ∈ varNodes C J O ξ.ω ξ.ρ, ∀ x,
      G (latticeShift z ξ.ω) ξ.ρ (rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z u) x =
        G ξ.ω ξ.ρ u (x + z))
    (n m : ℤ) (hm : markedXMinus D η n = markedXMinus D ξ m - z)
    (hp : markedXPlus D η n = markedXPlus D ξ m - z)
    (σ : Bool) (h : markedSideDomain C J O D σ ξ)
    (h' : markedSideDomain C J O D σ η) (k : ℕ) :
    markedSideRay C J O D G σ η n h' k = markedSideRay C J O D G σ ξ m h k - z := by
  cases σ
  · have hnode := (tPlus_mem D C J O ξ.ω ξ.ρ ξ.t h).1
    have harr := fun x => hg _ hnode x
    have hray := PartE.classBounds_fieldRay_shift (fun ω u => G ω ξ.ρ u) ξ.ω
      (tPlus D C J O ξ.ω ξ.ρ ξ.t h)
      (rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z (tPlus D C J O ξ.ω ξ.ρ ξ.t h))
      z harr (markedXMinus D ξ m - z) k
    simp only [markedSideRay, markedLeftRay, markedRay, tPlus]
    rw [hρ, hω, ht, hm]
    simp only [tPlus] at hray
    rw [hc.2]
    simpa only [sub_add_cancel] using hray
  · have hnode := (tMinus_mem C J O ξ.ω ξ.ρ ξ.t h).1
    have harr := fun x => hg _ hnode x
    have hray := PartE.classBounds_fieldRay_shift (fun ω u => G ω ξ.ρ u) ξ.ω
      (tMinus C J O ξ.ω ξ.ρ ξ.t h)
      (rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z (tMinus C J O ξ.ω ξ.ρ ξ.t h))
      z harr (markedXPlus D ξ m - z) k
    simp only [markedSideRay, markedRightRay, markedRay, tMinus]
    rw [hρ, hω, ht, hp]
    simp only [tMinus] at hray
    rw [hc.1]
    simpa only [sub_add_cancel] using hray

end MarkedCrossingAux

open MarkedCrossingAux in
theorem Route.F809 (hF803 : Stmt.F803) (hF804 : Stmt.F804) (hF805 : Stmt.F805)
    (hF802 : Stmt.F802) (hF719 : Stmt.F719) (hF720 : Stmt.F720)
    (hF741 : Stmt.F741) (hF747 : Stmt.F747) (hF801 : Stmt.F801) : Stmt.F809 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM
  let ν := markedMeasure P μ J O Ms Xb D M
  have hm := hF805 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hi := hF804 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hbound := hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hac : ν.map (fun ξ : MarkedState D => ξ.ω) ≪ P :=
    (Measure.absolutelyContinuous_of_le hbound.1).trans (withDensity_absolutelyContinuous _ _)
  have lift {p : Config → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ξ ∂ν, p ξ.ω :=
    ae_of_ae_map (measurable_marked_env D).aemeasurable (hac.ae_le hp)
  have ht := lift (hF803 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD)
  have hsigma := (hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  have hbase : ∀ᵐ ξ ∂ν, ξ ∈ markedSigma P μ J O Ms Xb D ∧
      Cur.TransAt (D.lAt ξ.ρ) (D.bAt ξ.ρ)
        (crossingPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).q ξ.ω ξ.t ∧
      Cur.TransAt (D.lAt ξ.ρ) (D.bAt ξ.ρ)
        (crossingSuccessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).q ξ.ω ξ.t := by
    filter_upwards [ht, ae_restrict_mem₀ hsigma] with ξ h hξ
    exact ⟨hξ, h ξ rfl hξ⟩
  obtain ⟨T, hT, heS, heR⟩ := OneCornerCrossingAux.exists_equiv_of_ae_inverse
    hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 (hi.mono fun ξ h => h.2.2)
  have hfS := OneCornerCrossingAux.ae_iterates_eq hT.quasiMeasurePreserving heS
  have hfR := OneCornerCrossingAux.ae_iterates_eq (hT.symm T).quasiMeasurePreserving heR
  have hforward := ae_all_iff.mpr (fun n : ℕ => (hT.iterate n).quasiMeasurePreserving.ae hbase)
  have hbackward := ae_all_iff.mpr (fun n : ℕ => ((hT.symm T).iterate n).quasiMeasurePreserving.ae hbase)
  have hb0 := lift (hF719 P hP hμ hQ hC hJ hO Ms Xb D hD 0)
  have hcomp := lift (ae_all_iff.mpr fun z : Vertex => ae_all_iff.mpr fun w : Vertex =>
    hF720 P hP hμ hQ hC hJ hO Ms Xb D hD z w)
  have htime := lift (ae_all_iff.mpr fun z : Vertex =>
    hF741 P hP hμ hQ hC hJ hO Ms Xb D hD z)
  have hgraph := lift (ae_all_iff.mpr fun z : Vertex =>
    hF747 P hP hμ hQ hC hJ hO Ms Xb D hD G hG z)
  filter_upwards [hbase, hfS, hfR, hforward, hbackward, hb0, hcomp, htime, hgraph]
    with ξ hξ hS hR hf hb hbi hcξ htξ hgξ j
  have hρ := hξ.1.2.1
  have hzero (t : ℝ) (ht : t ∈ Icc 0 (D.L ξ.ω ξ.ρ)) :
      rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω 0 t = t := by
    have hbij := (hbi ξ.ρ hρ).2.1
    simp only [latticeShift_zero] at hbij
    apply hbij.injOn (hbij.mapsTo ht) ht
    simpa only [latticeShift_zero, zero_add] using hcξ 0 0 ξ.ρ hρ t ht
  have hF (n : ℕ) (ζ : MarkedState D) (hζ : ζ = (markedStep D)^[n] ξ) :
      Cur.TransAt (D.lAt ζ.ρ) (D.bAt ζ.ρ)
        (crossingPredecessor (D.lAt ζ.ρ) (D.bAt ζ.ρ) ζ.state).q ζ.ω ζ.t := by
    subst ζ
    have hh := hf n
    rw [hS n] at hh
    exact hh.2.1
  have hB (n : ℕ) (ζ : MarkedState D) (hζ : ζ = (markedBack D)^[n] ξ) :
      Cur.TransAt (D.lAt ζ.ρ) (D.bAt ζ.ρ)
        (crossingSuccessor (D.lAt ζ.ρ) (D.bAt ζ.ρ) ζ.state).q ζ.ω ζ.t := by
    subst ζ
    have hh := hb n
    rw [hR n] at hh
    exact hh.2.2
  obtain ⟨hω, hρ', hq, ht', hn⟩ := marked_iter_coordinates ξ hξ.1.1 hzero
    (fun z w t ht => hcξ z w ξ.ρ hρ t ht) hF hB j
  refine ⟨hω, hρ', hq, fun n => ?_⟩
  obtain ⟨hz, hm, hp⟩ := hn n
  refine ⟨hz, hm, hp, fun σ h h' k => ?_⟩
  have hc := htξ (markedZ D ξ j) ξ.ρ hρ ξ.t ⟨ξ.time_window.1.le, ξ.time_window.2.le⟩
  exact marked_side_ray_shift (markedZ D ξ j) hρ' hω ht' ⟨hc.1, hc.2.1⟩
    (fun u hu x => (hgξ (markedZ D ξ j) ξ.ρ hρ u hu x).1)
    n (n + j) hm hp σ h h' k

end AhlbergHoffman.A2.PartF
