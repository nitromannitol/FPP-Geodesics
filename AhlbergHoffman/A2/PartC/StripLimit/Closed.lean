/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.StripLimit.Geometry
public import AhlbergHoffman.A2.PartC.StripLimit.MeasureLimit

/-! # Closed finite-segment constraints and infinite geodesics in the limit -/

@[expose] public noncomputable section

open Set SimpleGraph MeasureTheory Filter Classical
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC.StripLimit

def Matches (η : Vertex) (i a : ℤ) {u v : Vertex} (p : grid.Walk u v) (w : State) : Prop :=
  ∀ t ≤ p.length, path η w i (a + t) = p.getVert t

theorem isClopen_matches (η : Vertex) (i a : ℤ) {u v : Vertex} (p : grid.Walk u v) :
    IsClopen {w | Matches η i a p w} := by
  let f (w : State) (t : Fin (p.length + 1)) := path η w i (a + t)
  have hf : Continuous f := continuous_pi fun t => continuous_path η i (a + t)
  have he : {w | Matches η i a p w} = f ⁻¹' {g | ∀ t, g t = p.getVert t} := by
    ext w
    simp only [Matches, mem_ofPred_eq, mem_preimage]
    constructor
    · intro h t
      exact h t (by omega)
    · intro h t ht
      exact h ⟨t, by omega⟩
  rw [he]
  exact (isClopen_discrete _).preimage hf

theorem isClosed_segment (η : Vertex) (i a : ℤ) {u v : Vertex} (p : grid.Walk u v) :
    IsClosed {w : State | i ∈ active w → Matches η i a p w → IsGeodesic w.1 p} := by
  have he : {w : State | i ∈ active w → Matches η i a p w → IsGeodesic w.1 p} =
      {w : State | i ∈ active w}ᶜ ∪ {w | Matches η i a p w}ᶜ ∪
        Prod.fst ⁻¹' {ω | IsGeodesic ω p} := by
    ext w
    simp only [mem_ofPred_eq, mem_compl_iff, mem_union, mem_preimage]
    tauto
  rw [he]
  exact ((isClopen_active i).compl.isClosed.union (isClopen_matches η i a p).compl.isClosed).union
    ((Packing.isClosed_geodesic p).preimage continuous_fst)

theorem isClopen_adj (η : Vertex) (i n : ℤ) :
    IsClopen {w : State | i ∈ active w → grid.Adj (path η w i n) (path η w i (n + 1))} := by
  have he : {w : State | i ∈ active w → grid.Adj (path η w i n) (path η w i (n + 1))} =
      {w : State | i ∈ active w}ᶜ ∪
        (fun w => (path η w i n, path η w i (n + 1))) ⁻¹'
          {p : Vertex × Vertex | grid.Adj p.1 p.2} := by
    ext w
    simp only [mem_ofPred_eq, mem_compl_iff, mem_union, mem_preimage]
    tauto
  rw [he]
  exact (isClopen_active i).compl.union ((isClopen_discrete _).preimage
    ((continuous_path η i n).prodMk (continuous_path η i (n + 1))))

theorem eventually_endpoint_bounds {ξ : Vertex} {u v : ℕ → Vertex}
    (hu : Tendsto (fun k => dotZ ξ (u k)) atTop atBot)
    (hv : Tendsto (fun k => dotZ ξ (v k)) atTop atTop) (N : ℕ) :
    ∀ᶠ k in atTop, dotZ ξ (u k) < -((|ξ.1| + |ξ.2|) * N) ∧
      (|ξ.1| + |ξ.2|) * N < dotZ ξ (v k) :=
  (hu.eventually (eventually_lt_atBot _)).and (hv.eventually (eventually_gt_atTop _))

theorem lift_adj {ξ u v : Vertex} {ω : Config} (i n : ℤ)
    (hu : dotZ ξ u < -((|ξ.1| + |ξ.2|) * (n.natAbs + 1)))
    (hv : (|ξ.1| + |ξ.2|) * (n.natAbs + 1) < dotZ ξ v) :
    i ∈ active (lift ξ u v ω) →
      grid.Adj (path (rotZ ξ) (lift ξ u v ω) i n)
        (path (rotZ ξ) (lift ξ u v ω) i (n + 1)) := by
  intro hi
  obtain ⟨p, j, hj, -, -, -, -, hm, hlen⟩ := active_lift_spec hi
  obtain ⟨hl, hr⟩ := hlen (n.natAbs + 1) hu hv
  have hn : -(n.natAbs : ℤ) ≤ n ∧ n ≤ n.natAbs := by omega
  obtain ⟨q, hq, hqm, -⟩ := centered_interval p j n 1 (by omega) (by omega)
  have hadj := q.adj_getVert_succ (i := 0) (by omega)
  rw [hqm 0 (by omega), hqm 1 (by omega)] at hadj
  simpa only [Nat.cast_zero, Nat.cast_one, add_zero, hm] using hadj

theorem lift_segment {ξ u v x y : Vertex} {ω : Config} (i a : ℤ)
    (p : grid.Walk x y)
    (hu : dotZ ξ u < -((|ξ.1| + |ξ.2|) * (a.natAbs + p.length)))
    (hv : (|ξ.1| + |ξ.2|) * (a.natAbs + p.length) < dotZ ξ v) :
    i ∈ active (lift ξ u v ω) → Matches (rotZ ξ) i a p (lift ξ u v ω) →
      IsGeodesic ω p := by
  intro hi hp
  obtain ⟨r, j, hj, -, hr, -, -, hm, hlen⟩ := active_lift_spec hi
  obtain ⟨hl, hright⟩ := hlen (a.natAbs + p.length) hu hv
  obtain ⟨q, hq, hqm, hqgeo, -⟩ := centered_interval r j a p.length (by omega) (by omega)
  have hstart : centeredFiniteWalk r j a = x := by
    have hh := hp 0 (Nat.zero_le _)
    simpa only [Matches, Nat.cast_zero, add_zero, Walk.getVert_zero, hm] using hh
  have hend : centeredFiniteWalk r j (a + p.length) = y := by
    have hh := hp p.length le_rfl
    simpa only [Walk.getVert_length, hm] using hh
  have heq : q.copy hstart hend = p := by
    apply Walk.ext_getVert_le_length
    · simpa only [Walk.length_copy] using hq
    · intro t ht
      have ht' : t ≤ p.length := by simpa only [Walk.length_copy, hq] using ht
      rw [Walk.getVert_copy, hqm t ht', ← hm]
      exact hp t ht'
  rw [← heq]
  exact isGeodesic_copy _ _ (hqgeo ω hr)

theorem limit_bigeodesic {P : Measure Config} [IsProbabilityMeasure P]
    {ξ : Vertex} {u v : ℕ → Vertex}
    (hu : Tendsto (fun k => dotZ ξ (u k)) atTop atBot)
    (hv : Tendsto (fun k => dotZ ξ (v k)) atTop atTop)
    {ν : ProbabilityMeasure State}
    (hν : Tendsto (fun k => law P ξ (u k) (v k)) atTop (𝓝 ν)) :
    ∀ᵐ w ∂(ν : Measure State), ∀ i ∈ active w, IsBigeodesic w.1 (path (rotZ ξ) w i) := by
  have hadj : ∀ᵐ w ∂(ν : Measure State), ∀ i n : ℤ,
      i ∈ active w → grid.Adj (path (rotZ ξ) w i n) (path (rotZ ξ) w i (n + 1)) := by
    apply ae_all_iff.2
    intro i
    apply ae_all_iff.2
    intro n
    apply (mem_ae_iff_prob_eq_one (isClopen_adj (rotZ ξ) i n).isClosed.measurableSet).2
    apply WeakLimit.measure_eq_one_of_tendsto hν (isClopen_adj (rotZ ξ) i n).isClosed
    filter_upwards [eventually_endpoint_bounds hu hv (n.natAbs + 1)] with k hk
    change P.map (lift ξ (u k) (v k)) _ = 1
    rw [Measure.map_apply (measurable_lift _ _ _) (isClopen_adj _ _ _).isClosed.measurableSet]
    have he : lift ξ (u k) (v k) ⁻¹' {w | i ∈ active w →
        grid.Adj (path (rotZ ξ) w i n) (path (rotZ ξ) w i (n + 1))} = univ := by
      ext ω
      exact iff_true_intro (lift_adj i n hk.1 hk.2)
    rw [he, measure_univ]
  have hgeo : ∀ᵐ w ∂(ν : Measure State), ∀ i a : ℤ, ∀ p : Packing.WalkData,
      i ∈ active w → Matches (rotZ ξ) i a p.2.2 w → IsGeodesic w.1 p.2.2 := by
    apply ae_all_iff.2
    intro i
    apply ae_all_iff.2
    intro a
    apply ae_all_iff.2
    intro p
    apply (mem_ae_iff_prob_eq_one (isClosed_segment (rotZ ξ) i a p.2.2).measurableSet).2
    apply WeakLimit.measure_eq_one_of_tendsto hν (isClosed_segment (rotZ ξ) i a p.2.2)
    filter_upwards [eventually_endpoint_bounds hu hv (a.natAbs + p.2.2.length)] with k hk
    change P.map (lift ξ (u k) (v k)) _ = 1
    rw [Measure.map_apply (measurable_lift _ _ _) (isClosed_segment _ _ _ _).measurableSet]
    have he : lift ξ (u k) (v k) ⁻¹' {w | i ∈ active w →
        Matches (rotZ ξ) i a p.2.2 w → IsGeodesic w.1 p.2.2} = univ := by
      ext ω
      exact iff_true_intro (lift_segment i a p.2.2 hk.1 hk.2)
    rw [he, measure_univ]
  filter_upwards [hadj, hgeo] with w ha hg i hi a
  have hr : ∀ k : ℕ, grid.Adj (path (rotZ ξ) w i (a + k))
      (path (rotZ ξ) w i (a + (k + 1 : ℕ))) := by
    intro k
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using ha i (a + k) hi
  refine ⟨hr, fun b m => ?_⟩
  apply hg i (a + b) ⟨_, _, raySegment _ hr b m⟩ hi
  intro t ht
  have ht' : t ≤ m := by simpa only [Glue.length_raySegment] using ht
  change path (rotZ ξ) w i (a + b + t) =
    (raySegment (fun k => path (rotZ ξ) w i (a + k)) hr b m).getVert t
  rw [RowVelocity.getVert_raySegment _ _ b m t ht']
  congr 1
  simp only [Nat.cast_add, add_assoc]

end AhlbergHoffman.A2.PartC.StripLimit
