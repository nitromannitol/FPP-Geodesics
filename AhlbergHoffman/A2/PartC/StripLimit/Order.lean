/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.StripLimit.Forest

/-! # Order convexity from fixed-endpoint geodesic length tails -/

@[expose] public noncomputable section

open Set SimpleGraph MeasureTheory Filter Classical
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC.StripLimit

def shortGeodesic (x z : Vertex) (M : ℕ) : Set Config :=
  {ω | ∃ q : grid.Walk x z, q.length ≤ M ∧ IsGeodesic ω q}

theorem measurableSet_shortGeodesic (x z : Vertex) (M : ℕ) :
    MeasurableSet (shortGeodesic x z M) := by
  simp only [shortGeodesic, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter
    (Packing.isClosed_geodesic q).measurableSet

theorem shortGeodesic_mono (x z : Vertex) : Monotone (shortGeodesic x z) := by
  rintro M N hMN ω ⟨q, hq, hg⟩
  exact ⟨q, hq.trans hMN, hg⟩

theorem tendsto_shortGeodesic_compl (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (x z : Vertex) :
    Tendsto (fun M => P (shortGeodesic x z M)ᶜ) atTop (𝓝 0) := by
  have hz : P (⋂ M, (shortGeodesic x z M)ᶜ) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [ae_isMetricConfig P hP] with ω hω h
    obtain ⟨q, hq, -⟩ := hω.2.2 x z
    have hn := mem_iInter.1 h q.length
    exact hn ⟨q, le_rfl, hq⟩
  have hm := tendsto_measure_iInter_atTop
    (μ := P) (s := fun M => (shortGeodesic x z M)ᶜ)
    (fun M => (measurableSet_shortGeodesic x z M).compl.nullMeasurableSet)
    (fun M N h => compl_subset_compl.2 (shortGeodesic_mono x z h))
    ⟨0, measure_ne_top _ _⟩
  simpa only [hz, Function.comp_def] using hm

theorem centered_reaches_of_short {ω : Config} (hω : IsMetricConfig ω)
    {u v x z : Vertex} {p : grid.Walk u v} (hp : IsGeodesic ω p)
    {j : ℕ} (hj : j ≤ p.length) (hroot : p.getVert j = x) (hz : z ∈ p.support)
    {M : ℕ} (hshort : ω ∈ shortGeodesic x z M) :
    ∃ n : ℤ, n.natAbs ≤ M ∧ centeredFiniteWalk p j n = z := by
  obtain ⟨q, hqM, hq⟩ := hshort
  obtain ⟨b, hbz, hb⟩ := p.mem_support_iff_exists_getVert.1 hz
  have hcenter : centeredFiniteWalk p j ((b : ℤ) - j) = z := by
    rw [centeredFiniteWalk_eq_getVert p j (by omega)]
    have he : ((j : ℤ) + ((b : ℤ) - j)).toNat = b := by omega
    rwa [he]
  refine ⟨(b : ℤ) - j, ?_, hcenter⟩
  rcases le_total j b with hjb | hbj
  · let r := (finiteGeodesicSegment p j b hjb).copy hroot hbz
    have hr : IsGeodesic ω r :=
      isGeodesic_copy _ _ (isGeodesic_finiteGeodesicSegment hp hjb)
    have he : q = r := (hω.2.2 x z).unique hq hr
    have hl : q.length = b - j := by
      rw [he, Walk.length_copy, finiteGeodesicSegment_length hjb hb]
    omega
  · let r := (finiteGeodesicSegment p b j hbj).reverse.copy hroot hbz
    have hr : IsGeodesic ω r := isGeodesic_copy _ _
      (strip_isGeodesic_reverse (isGeodesic_finiteGeodesicSegment hp hbj))
    have he : q = r := (hω.2.2 x z).unique hq hr
    have hl : q.length = j - b := by
      rw [he, Walk.length_copy, Walk.length_reverse, finiteGeodesicSegment_length hbj hj]
    omega

def avoids (η : Vertex) (j : ℤ) (z : Vertex) (M : ℕ) (w : State) : Prop :=
  ∀ n : ℤ, n.natAbs ≤ M → path η w j n ≠ z

theorem isClopen_avoids (η : Vertex) (j : ℤ) (z : Vertex) (M : ℕ) :
    IsClopen {w | avoids η j z M w} := by
  have he : {w | avoids η j z M w} =
      ⋂ n ∈ Finset.Icc (-(M : ℤ)) M, {w : State | path η w j n ≠ z} := by
    ext w
    simp only [avoids, mem_iInter, mem_ofPred_eq, Finset.mem_Icc]
    constructor
    · intro h n hn
      exact h n (by omega)
    · intro h n hn
      exact h n (by omega)
  rw [he]
  exact isClopen_biInter_finset fun n _ => (isClopen_discrete {z}ᶜ).preimage
    (continuous_path η j n)

def bad (η : Vertex) (i j l n m : ℤ) (z : Vertex) (M : ℕ) (w : State) : Prop :=
  i ∈ active w ∧ j ∈ active w ∧ l ∈ active w ∧
    path η w i n = z ∧ path η w l m = z ∧ avoids η j z M w

theorem isClopen_bad (η : Vertex) (i j l n m : ℤ) (z : Vertex) (M : ℕ) :
    IsClopen {w | bad η i j l n m z M w} := by
  have he : {w | bad η i j l n m z M w} =
      {w | i ∈ active w} ∩ ({w | j ∈ active w} ∩ ({w | l ∈ active w} ∩
        ({w | path η w i n = z} ∩ ({w | path η w l m = z} ∩ {w | avoids η j z M w})))) := by
    ext w
    rfl
  rw [he]
  exact (isClopen_active i).inter ((isClopen_active j).inter ((isClopen_active l).inter
    (((isClopen_discrete {z}).preimage (continuous_path η i n)).inter
      (((isClopen_discrete {z}).preimage (continuous_path η l m)).inter
        (isClopen_avoids η j z M)))))

theorem lift_bad_mem_compl {ξ u v : Vertex} (hξ : IsPrimitiveVec ξ)
    (huv : dotZ ξ u < dotZ ξ v) {ω : Config} (hω : IsMetricConfig ω)
    {i j l n m : ℤ} (hij : i < j) (hjl : j < l) {z : Vertex} {M : ℕ}
    (h : bad (rotZ ξ) i j l n m z M (lift ξ u v ω)) :
    ω ∈ (shortGeodesic (j • rotZ ξ) z M)ᶜ := by
  let w := lift ξ u v ω
  obtain ⟨hi, hj, hl, hzi, hzl, havoid⟩ := h
  let p (a : ℤ) : grid.Walk (u + a • rotZ ξ) (v + a • rotZ ξ) :=
    (hω.2.2 _ _).choose
  have hp (a : ℤ) : IsGeodesic ω (p a) := (hω.2.2 _ _).choose_spec.1
  have hstr (a : ℤ) (ha : a ∈ active w) : ∀ z ∈ (p a).support, z ∈ strip ξ u v := by
    obtain ⟨r, b, -, -, hr, -, hstrip, -⟩ := active_lift_spec ha
    have he : r = p a := (hω.2.2 _ _).unique hr (hp a)
    simpa only [he] using hstrip
  have hmem (a t : ℤ) (ha : a ∈ active w) : path (rotZ ξ) w a t ∈ (p a).support := by
    obtain ⟨r, b, -, -, hr, -, -, hm, -⟩ := active_lift_spec ha
    have he : r = p a := (hω.2.2 _ _).unique hr (hp a)
    change ∀ n, path (rotZ ξ) w a n = centeredFiniteWalk r b n at hm
    rw [hm, ← he]
    unfold centeredFiniteWalk
    split_ifs <;> exact r.getVert_mem_support _
  have hmiddle : z ∈ (p j).support := by
    apply strip_interval_geodesic hω hξ huv p (fun a _ => hp a) hstr
      i hi j hj l hl hij hjl z
    · exact hzi ▸ hmem i n hi
    · exact hzl ▸ hmem l m hl
  obtain ⟨r, b, hb, -, hr, hroot, -, hm, -⟩ := active_lift_spec hj
  have he : r = p j := (hω.2.2 _ _).unique hr (hp j)
  intro hshort
  obtain ⟨t, ht, htz⟩ := centered_reaches_of_short hω hr hb hroot (he ▸ hmiddle) hshort
  exact havoid t ht ((hm t).trans htz)

theorem law_bad_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {ξ u v : Vertex} (hξ : IsPrimitiveVec ξ) (huv : dotZ ξ u < dotZ ξ v)
    {i j l : ℤ} (hij : i < j) (hjl : j < l) (n m : ℤ) (z : Vertex) (M : ℕ) :
    (law P ξ u v : Measure State) {w | bad (rotZ ξ) i j l n m z M w} ≤
      P (shortGeodesic (j • rotZ ξ) z M)ᶜ := by
  change P.map (lift ξ u v) _ ≤ _
  rw [Measure.map_apply (measurable_lift _ _ _) (isClopen_bad _ _ _ _ _ _ _ _).isClosed.measurableSet]
  apply measure_mono_ae
  filter_upwards [ae_isMetricConfig P hP] with ω hω h
  exact lift_bad_mem_compl hξ huv hω hij hjl h

theorem limit_order_at {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {ξ : Vertex} (hξ : IsPrimitiveVec ξ) {u v : ℕ → Vertex}
    (hu : Tendsto (fun k => dotZ ξ (u k)) atTop atBot)
    (hv : Tendsto (fun k => dotZ ξ (v k)) atTop atTop)
    {ν : ProbabilityMeasure State}
    (hν : Tendsto (fun k => law P ξ (u k) (v k)) atTop (𝓝 ν))
    {i j l : ℤ} (hij : i < j) (hjl : j < l) (n m : ℤ) (z : Vertex) :
    ∀ᵐ w ∂(ν : Measure State), i ∈ active w → j ∈ active w → l ∈ active w →
      path (rotZ ξ) w i n = z → path (rotZ ξ) w l m = z → z ∈ range (path (rotZ ξ) w j) := by
  let E : Set State := {w | i ∈ active w ∧ j ∈ active w ∧ l ∈ active w ∧
    path (rotZ ξ) w i n = z ∧ path (rotZ ξ) w l m = z ∧ z ∉ range (path (rotZ ξ) w j)}
  have hbound (M : ℕ) : (ν : Measure State) E ≤ P (shortGeodesic (j • rotZ ξ) z M)ᶜ := by
    have hm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν
      (E := {w | bad (rotZ ξ) i j l n m z M w})
      (by simp only [(isClopen_bad _ _ _ _ _ _ _ _).frontier_eq, measure_empty])
    have hlim : (ν : Measure State) {w | bad (rotZ ξ) i j l n m z M w} ≤
        P (shortGeodesic (j • rotZ ξ) z M)ᶜ := by
      apply le_of_tendsto hm
      filter_upwards [eventually_endpoint_bounds hu hv 0] with k hk
      have huv : dotZ ξ (u k) < dotZ ξ (v k) := by
        simp only [Nat.cast_zero, mul_zero, neg_zero] at hk
        exact lt_trans hk.1 hk.2
      exact law_bad_le P hP hξ huv hij hjl n m z M
    apply (measure_mono (show E ⊆ {w | bad (rotZ ξ) i j l n m z M w} from ?_)).trans hlim
    rintro w ⟨hi, hj, hl, hzi, hzl, hzj⟩
    exact ⟨hi, hj, hl, hzi, hzl, fun t _ he => hzj ⟨t, he⟩⟩
  have hz : (ν : Measure State) E = 0 := le_antisymm
    (ge_of_tendsto' (tendsto_shortGeodesic_compl P hP (j • rotZ ξ) z) hbound) bot_le
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz] with w hw hi hj hl hzi hzl
  by_contra hzj
  exact hw ⟨hi, hj, hl, hzi, hzl, hzj⟩

theorem limit_order {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {ξ : Vertex} (hξ : IsPrimitiveVec ξ) {u v : ℕ → Vertex}
    (hu : Tendsto (fun k => dotZ ξ (u k)) atTop atBot)
    (hv : Tendsto (fun k => dotZ ξ (v k)) atTop atTop)
    {ν : ProbabilityMeasure State}
    (hν : Tendsto (fun k => law P ξ (u k) (v k)) atTop (𝓝 ν)) :
    ∀ᵐ w ∂(ν : Measure State), ∀ i ∈ active w, ∀ j ∈ active w, ∀ l ∈ active w,
      i < j → j < l → ∀ z ∈ range (path (rotZ ξ) w i),
        z ∈ range (path (rotZ ξ) w l) → z ∈ range (path (rotZ ξ) w j) := by
  have hall : ∀ᵐ w ∂(ν : Measure State), ∀ i j l n m : ℤ, ∀ z : Vertex,
      i < j → j < l → i ∈ active w → j ∈ active w → l ∈ active w →
        path (rotZ ξ) w i n = z → path (rotZ ξ) w l m = z →
          z ∈ range (path (rotZ ξ) w j) := by
    apply ae_all_iff.2
    intro i
    apply ae_all_iff.2
    intro j
    apply ae_all_iff.2
    intro l
    apply ae_all_iff.2
    intro n
    apply ae_all_iff.2
    intro m
    apply ae_all_iff.2
    intro z
    by_cases hij : i < j
    · by_cases hjl : j < l
      · filter_upwards [limit_order_at hP hξ hu hv hν hij hjl n m z] with w hw _ _
        exact hw
      · exact ae_of_all _ fun _ _ h => (hjl h).elim
    · exact ae_of_all _ fun _ h => (hij h).elim
  filter_upwards [hall] with w hw i hi j hj l hl hij hjl z hzi hzl
  obtain ⟨n, hn⟩ := hzi
  obtain ⟨m, hm⟩ := hzl
  exact hw i j l n m z hij hjl hi hj hl hn hm

end AhlbergHoffman.A2.PartC.StripLimit
