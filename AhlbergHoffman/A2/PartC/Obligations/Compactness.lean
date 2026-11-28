/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartC.Defs
public import AhlbergHoffman.A2.PartC.CompactnessAux
public import AhlbergHoffman.A2.PartC.CompactnessAuxFinite
public import AhlbergHoffman.A2.PartC.ArmsAux
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily

import AhlbergHoffman.A2.PartC.CanonicalPrefixAux
import AhlbergHoffman.A2.PartA.Obligations.RayBasics
import AhlbergHoffman.A2.PartA.Obligations.Ancestry

/-!
# Two-sided compactness and closedness of bigeodesic arms

Closedness of the set of bigeodesic arms, their characterization by infinite ancestry, and the
cutoff statement for rays that are not arms. The last statement is the form in which the proof of
the midpoint theorem uses the last two for a canonical family (deterministic depth and radius
with high probability).
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartC

/-- **Closedness of bigeodesic arms**: on the metric event the set `𝓑_x(ω)` of forward arms of
bigeodesics through `x` is closed in the rooted ray space. -/
theorem isClosed_bigeodesicArms {ω : Config} (hω : IsMetricConfig ω) (x : ℤ × ℤ) :
    IsClosed (bigeodesicArms ω x) := by
  classical
  rw [← closure_subset_iff_isClosed]
  intro g hg
  let cylinder (n : ℕ) : Set (ℕ → ℤ × ℤ) := {f | ∀ i ≤ n, f i = g i}
  have hcylinder (n : ℕ) : cylinder n ∈ nhds g := by
    have heq : cylinder n = ⋂ i ∈ Finset.range (n + 1), {f : ℕ → ℤ × ℤ | f i = g i} := by
      ext f
      simp only [cylinder, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
      constructor <;> intro h i hi <;> exact h i (by omega)
    rw [heq, Filter.biInter_finset_mem]
    intro i hi
    exact (continuous_apply i).continuousAt.preimage_mem_nhds
      ((isOpen_discrete ({g i} : Set (ℤ × ℤ))).mem_nhds rfl)
  have happrox : ∀ n, ∃ f ∈ bigeodesicArms ω x, f ∈ cylinder n := by
    intro n
    obtain ⟨f, hf⟩ := (mem_closure_iff_nhds.mp hg) (cylinder n) (hcylinder n)
    exact ⟨f, hf.2, hf.1⟩
  choose gn hgn hprefix using happrox
  have hwitness : ∀ n, ∃ L : ℤ → ℤ × ℤ,
      IsBigeodesic ω L ∧ ∀ k : ℕ, L k = gn n k := by
    intro n
    obtain ⟨-, L, -, hbig, hfwd⟩ := hgn n
    exact ⟨L, hbig, hfwd⟩
  choose Ln hBigeo hforward using hwitness
  have hroot : ∀ n, Ln n 0 = x := by
    intro n
    calc
      Ln n 0 = gn n 0 := by simpa using hforward n 0
      _ = x := (hgn n).1
  obtain ⟨Llim, hlim, φ, hφ, hconv⟩ :=
    exists_tendsto_subseq_isBigeodesic (ω := ω) (x := x) Ln hroot hBigeo
  have hcoord (k : ℤ) : ∀ᶠ n in atTop, Ln (φ n) k = Llim k := by
    have heval : Tendsto (fun f : ℤ → ℤ × ℤ => f k) (nhds Llim) (nhds (Llim k)) :=
      (continuous_apply k).tendsto Llim
    exact (heval.comp hconv).eventually
      ((isOpen_discrete ({Llim k} : Set (ℤ × ℤ))).mem_nhds rfl)
  have hφle : ∀ n, n ≤ φ n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        have hlt : φ n < φ (n + 1) := hφ (by omega)
        omega
  have hforwardlim (k : ℕ) : Llim k = g k := by
    have hlarge : ∀ᶠ n in atTop, k ≤ φ n := by
      filter_upwards [Filter.eventually_ge_atTop k] with n hn
      exact hn.trans (hφle n)
    have hboth : ∀ᶠ n in atTop, k ≤ φ n ∧ Ln (φ n) (k : ℤ) = Llim k := by
      filter_upwards [hlarge, hcoord (k : ℤ)] with n hnk hcoordk
      exact ⟨hnk, hcoordk⟩
    obtain ⟨n, ⟨hnk, hcoordk⟩⟩ := hboth.exists
    calc
      Llim k = Ln (φ n) (k : ℤ) := hcoordk.symm
      _ = gn (φ n) k := hforward (φ n) k
      _ = g k := hprefix (φ n) k hnk
  rw [bigeodesicArms_eq_of_isMetricConfig hω x]
  refine ⟨?_, Llim, hlim, hforwardlim⟩
  calc
    g 0 = Llim 0 := (hforwardlim 0).symm
    _ = x := by
      have hzero := hcoord 0
      obtain ⟨n, hn⟩ := hzero.exists
      rw [← hn, hroot (φ n)]

/-- **Arms and infinite ancestry**: on the metric event, for a family of coalescing rays
from all vertices whose Busemann function has the family's first steps as its only tight successors, the
ray from `x` is a bigeodesic arm iff `x` has infinitely many ancestors. -/
theorem mem_bigeodesicArms_iff {ω : Config} (hω : IsMetricConfig ω) {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hH : ∀ z, H z ∈ rays ω z) (hcoal : ∀ y z, Coalesce (H y) (H z)) {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann ω (H 0) B) (huniq : ∀ y z, IsTightSuccessor ω B y z → z = H y 1) (x : ℤ × ℤ) :
    H x ∈ bigeodesicArms ω x ↔ (ancestors H x).Infinite := by
  constructor
  · intro hArms
    rw [bigeodesicArms_eq_of_isMetricConfig hω x] at hArms
    obtain ⟨hroot, L, hbig, hforward⟩ := hArms
    let F := raySuccessor H
    have hOrbit (y : ℤ × ℤ) (k : ℕ) : F^[k] y = H y k :=
      iterate_raySuccessor hH hcoal hB huniq y k
    have hBusemannHx : IsBusemann ω (H x) B :=
      R418.IsBusemann.of_coalesce hB (hcoal 0 x)
    have hlineCoal (t : ℤ) : Coalesce (fun k : ℕ => L (t + (k : ℤ))) (H x) :=
      coalesce_integer_shift_nat_arm hforward t
    have hlineTight (t : ℤ) : IsTightSuccessor ω B (L t) (L (t + 1)) := by
      have hlineCoalR : R418.Coalesce (H x) (fun k : ℕ => L (t + (k : ℤ))) := by
        obtain ⟨a, b, hab⟩ := hlineCoal t
        exact ⟨b, a, fun n => (hab n).symm⟩
      have hBline : IsBusemann ω (fun k : ℕ => L (t + (k : ℤ))) B :=
        R418.IsBusemann.of_coalesce hBusemannHx hlineCoalR
      have hstep := isTightSuccessor_of_isBusemann_ray (hbig t) hBline 0
      simpa using hstep
    have hlineStep (t : ℤ) : F (L t) = L (t + 1) := by
      exact (huniq (L t) (L (t + 1)) (hlineTight t)).symm
    have hLzero : L 0 = x := by
      change L ((0 : ℕ) : ℤ) = x
      rw [hforward 0]
      exact hroot
    have hback (j : ℕ) : F^[j] (L (-(j : ℤ))) = x := by
      induction j with
      | zero =>
          simpa using hLzero
      | succ j ih =>
          calc
            F^[j + 1] (L (-(j.succ : ℤ))) = F^[j] (F (L (-(j.succ : ℤ)))) := by
              rw [Function.iterate_succ_apply]
            _ = F^[j] (L (-(j : ℤ))) := by
              congr 1
              have hs : (-(j.succ : ℤ)) + 1 = -(j : ℤ) := by omega
              rw [hlineStep (-(j.succ : ℤ)), hs]
            _ = x := ih
    have hAncRange : Set.range (fun j : ℕ => L (-(j : ℤ))) ⊆ ancestors H x := by
      rintro y ⟨j, rfl⟩
      refine ⟨j, ?_⟩
      rw [← hOrbit (L (-(j : ℤ))) j]
      exact hback j
    have hLineInjective : Function.Injective L := (Glue.isLine_planar hω.1 hbig).injective
    have hBackInjective : Function.Injective (fun j : ℕ => L (-(j : ℤ))) := by
      intro a b hab
      exact_mod_cast (neg_injective (hLineInjective hab))
    exact (Set.infinite_range_of_injective hBackInjective).mono hAncRange
  · intro hx
    obtain ⟨L, hLineInjective, hbig, hroot, hforward⟩ :=
      exists_bigeodesic_extension_of_infinite_ancestors hω hH hcoal hB huniq x hx
    exact ⟨(hH x).1, L, hLineInjective, hbig, hforward⟩

/-- **Cutoff for rays that are not bigeodesic arms**: on the metric event, if a ray `g` from `x` is not a
bigeodesic arm, there are a depth `m₀ ≥ 1` and a radius `R₀` such that no geodesic `Geo(u, v)` through `x`
with both endpoints at `ℓ^∞`-distance at least `R₀` from `x` has `Geo(x, v)` starting with `g[0, m₀]`. -/
theorem exists_prefix_exclusion {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) (hgB : g ∉ bigeodesicArms ω x) :
    ∃ m₀ R₀ : ℕ, 1 ≤ m₀ ∧ ∀ u v : ℤ × ℤ, x ∈ geoSet ω u v →
      (R₀ : ℤ) ≤ max |(u - x).1| |(u - x).2| → (R₀ : ℤ) ≤ max |(v - x).1| |(v - x).2| →
        ∀ q : grid.Walk x v, IsGeodesic ω q → ¬ (m₀ ≤ q.length ∧ ∀ i ≤ m₀, q.getVert i = g i) := by
  classical
  have hopen : IsOpen (bigeodesicArms ω x)ᶜ :=
    isOpen_compl_iff.mpr (isClosed_bigeodesicArms hω x)
  obtain ⟨I, U, hU, hsubset⟩ := (isOpen_pi_iff.mp hopen) g hgB
  let m₀ := max 1 (I.sup id)
  have hm₀ : 1 ≤ m₀ := le_max_left _ _
  have hIbound {i : ℕ} (hi : i ∈ I) : i ≤ m₀ :=
    (Finset.le_sup (f := id) hi).trans (le_max_right _ _)
  have hprefixNoArms : ∀ f : ℕ → ℤ × ℤ, (∀ i ≤ m₀, f i = g i) →
      f ∉ bigeodesicArms ω x := by
    intro f hf hfarms
    have hfI : f ∈ Set.pi (I : Set ℕ) U := by
      intro i hi
      simpa [hf i (hIbound hi)] using (hU i hi).2
    exact (hsubset hfI) hfarms
  by_contra hnot
  have hbadR : ∀ R : ℕ, ∃ u v : ℤ × ℤ,
      x ∈ geoSet ω u v ∧
      (R : ℤ) ≤ max |(u - x).1| |(u - x).2| ∧
      (R : ℤ) ≤ max |(v - x).1| |(v - x).2| ∧
      ∃ q : grid.Walk x v, IsGeodesic ω q ∧ m₀ ≤ q.length ∧
        ∀ i ≤ m₀, q.getVert i = g i := by
    intro R
    by_contra hno
    apply hnot
    refine ⟨m₀, R, hm₀, ?_⟩
    intro u v hx hu hv q hq hqprefix
    exact hno ⟨u, v, hx, hu, hv, q, hq, hqprefix.1, hqprefix.2⟩
  choose u v hthrough hdu hdv q hq hqLength hqprefix using fun n => hbadR (n + 1)
  choose p hp hpSupport using fun n => AhlbergHoffman.A2.mem_geoSet.mp (hthrough n)
  have hindex (n : ℕ) : ∃ j : ℕ, (p n).getVert j = x ∧ j ≤ (p n).length :=
    SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hpSupport n)
  choose j hjroot hjle using hindex
  let q' (n : ℕ) : grid.Walk x (v n) :=
    ((p n).drop (j n)).copy (hjroot n) rfl
  have hq'geo (n : ℕ) : IsGeodesic ω (q' n) := by
    exact isGeodesic_copy (hjroot n) rfl
      (R418.Trap.isGeodesic_drop (hp n) (j n))
  have hqEq (n : ℕ) : q n = q' n := by
    obtain ⟨r, hr, hrunique⟩ := hω.2.2 x (v n)
    exact (hrunique (q n) (hq n)).trans (hrunique (q' n) (hq'geo n)).symm
  have hpPrefix (n i : ℕ) (hi : i ≤ m₀) :
      (p n).getVert (j n + i) = g i := by
    calc
      (p n).getVert (j n + i) = (q' n).getVert i := by
        simp [q', SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert]
      _ = (q n).getVert i := by rw [hqEq n]
      _ = g i := hqprefix n i hi
  have hqLen (n : ℕ) : (q n).length = (p n).length - j n := by
    rw [hqEq n]
    simp [q', SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length]
  have hleftLen (n : ℕ) : ((n + 1 : ℕ) : ℤ) ≤ (j n : ℤ) := by
    let r : grid.Walk x (u n) := ((p n).take (j n)).reverse.copy (hjroot n) rfl
    have hdist := supDist_le_walkLength r
    have hlen : r.length = j n := by
      simp [r, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse,
        SimpleGraph.Walk.take_length, min_eq_left (hjle n)]
    rw [hlen] at hdist
    exact (hdu n).trans hdist
  have hrightLen (n : ℕ) : ((n + 1 : ℕ) : ℤ) ≤
      ((p n).length : ℤ) - (j n : ℤ) := by
    have hdist := supDist_le_walkLength (q' n)
    rw [← hqEq n, hqLen n] at hdist
    have hdist' : max |(v n - x).1| |(v n - x).2| ≤
        ((p n).length : ℤ) - (j n : ℤ) := by
      rw [← Nat.cast_sub (hjle n)]
      exact hdist
    exact (hdv n).trans hdist'
  have hleft : ∀ K, ∀ᶠ n in atTop, K ≤ j n := by
    intro K
    filter_upwards [eventually_ge_atTop K] with n hn
    have h := hleftLen n
    omega
  have hright : ∀ K, ∀ᶠ n in atTop, K ≤ (p n).length - j n := by
    intro K
    filter_upwards [eventually_ge_atTop K] with n hn
    have h := hrightLen n
    have hjn := hjle n
    omega
  obtain ⟨L, hbig, _, hLprefix⟩ :=
    exists_bigeodesic_limit_of_finite_geodesics p j hjle hjroot hp hleft hright hpPrefix
  let g' : ℕ → ℤ × ℤ := fun k => L k
  have hg' : g' ∈ bigeodesicArms ω x := by
    rw [bigeodesicArms_eq_of_isMetricConfig hω x]
    refine ⟨?_, L, hbig, ?_⟩
    · change L 0 = x
      calc
        L 0 = g 0 := hLprefix 0 (Nat.zero_le m₀)
        _ = x := hg.1
    · intro k
      rfl
  have hg'prefix : ∀ i ≤ m₀, g' i = g i := by
    simpa [g'] using hLprefix
  exact (hprefixNoArms g' hg'prefix) hg'

/-- **Cutoff for canonical families**: under A2, for a
canonical family `G` and `ε > 0` there are a deterministic depth `m₀` and radius `R₀` such that, outside an
event of probability at most `ε`, no geodesic `Geo(u, v)` through `0` with `‖u‖_∞, ‖v‖_∞ ≥ R₀` has `Geo(0, v)`
starting with the first `m₀` edges of `G(0)`. -/
theorem exists_canonical_prefix_exclusion (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ R₀ : ℕ, 1 ≤ m₀ ∧
      P {ω | ∃ u v : ℤ × ℤ, (R₀ : ℤ) ≤ max |u.1| |u.2| ∧ (R₀ : ℤ) ≤ max |v.1| |v.2| ∧
        0 ∈ geoSet ω u v ∧ ∃ q : grid.Walk 0 v, IsGeodesic ω q ∧ m₀ ≤ q.length ∧
          ∀ i ≤ m₀, q.getVert i = G ω 0 i} ≤ ENNReal.ofReal ε := by
  classical
  rcases hG.1 with ⟨hGmeas, hGray, hGcov, hGcoal⟩
  let A : ℕ → Set Config := fun n => (canonicalPrefixBadEvent G n n)ᶜ
  have hAmeas (n : ℕ) : MeasurableSet (A n) := by
    exact (measurableSet_canonicalPrefixBadEvent G n n hGmeas).compl
  have hAmono : Monotone A := by
    intro n m hnm ω hω
    change ω ∉ canonicalPrefixBadEvent G n n at hω
    change ω ∉ canonicalPrefixBadEvent G m m
    intro hbad
    exact hω (canonicalPrefixBadEvent_mono G hnm hnm hbad)
  have hMetric := ae_isMetricConfig P hP
  have hAnc := AhlbergHoffman.A2.PartA.ae_finite_ancestors P hP hG.1
  have hUnionAE : ∀ᵐ ω ∂P, ω ∈ ⋃ n, A n := by
    filter_upwards [hMetric, hGray, hGcoal, hG.2, hAnc] with ω hω hRay hCoal hLinear hFinite
    obtain ⟨B, hB, -⟩ := hLinear
    have hA06 := AhlbergHoffman.A2.PartA.coalescing_family_busemann hω hRay hCoal hB
    rcases hA06 with ⟨_, _, huniqIff⟩
    have huniq : ∀ y z, IsTightSuccessor ω B y z → z = G ω y 1 := by
      intro y z hz
      exact (huniqIff y z).mp hz
    have hC09 := mem_bigeodesicArms_iff hω hRay hCoal hB huniq (0 : ℤ × ℤ)
    have hnot : G ω 0 ∉ bigeodesicArms ω 0 := by
      intro hArms
      exact (hFinite 0).not_infinite (hC09.mp hArms)
    obtain ⟨m, R, hm, hExcl⟩ := exists_prefix_exclusion hω (hRay 0) hnot
    let N := max m R
    have hmN : m ≤ N := le_max_left _ _
    have hRN : R ≤ N := le_max_right _ _
    have hRNcast : (R : ℤ) ≤ (N : ℤ) := by exact_mod_cast hRN
    have hGoodN : ω ∈ A N := by
      change ω ∉ canonicalPrefixBadEvent G N N
      intro hbad
      rcases hbad with ⟨u, v, hu, hv, hthrough, q, hq, hqlen, hprefix⟩
      have hshort : m ≤ q.length ∧ ∀ i ≤ m, q.getVert i = G ω 0 i := by
        refine ⟨hmN.trans hqlen, ?_⟩
        intro i hi
        exact hprefix i (hi.trans hmN)
      have hu' : (R : ℤ) ≤ max |(u - 0).1| |(u - 0).2| := by
        simpa using hRNcast.trans hu
      have hv' : (R : ℤ) ≤ max |(v - 0).1| |(v - 0).2| := by
        simpa using hRNcast.trans hv
      exact (hExcl u v hthrough hu' hv' q hq) hshort
    exact Set.mem_iUnion.mpr ⟨N, hGoodN⟩
  have hUnionMeas : MeasurableSet (⋃ n, A n) := MeasurableSet.iUnion hAmeas
  have hUnionMeasure : P (⋃ n, A n) = 1 :=
    (MeasureTheory.mem_ae_iff_prob_eq_one hUnionMeas).mp hUnionAE
  have hAcomplAnti : Antitone fun n => (A n)ᶜ := by
    intro n m hnm ω hω
    change ω ∉ A m at hω
    change ω ∉ A n
    intro hAn
    exact hω (hAmono hnm hAn)
  have hIntEq : (⋂ n, (A n)ᶜ) = (⋃ n, A n)ᶜ := by
    ext ω
    simp
  have hIntMeasure : P (⋂ n, (A n)ᶜ) = 0 := by
    calc
      P (⋂ n, (A n)ᶜ) = P (⋃ n, A n)ᶜ := by rw [hIntEq]
      _ = P univ - P (⋃ n, A n) :=
        measure_compl hUnionMeas (measure_ne_top P (⋃ n, A n))
      _ = 0 := by simp [hUnionMeasure]
  have hTailTendsto := tendsto_measure_iInter_atTop
    (μ := P) (s := fun n => (A n)ᶜ)
    (fun n => (hAmeas n).compl.nullMeasurableSet) hAcomplAnti
    ⟨0, measure_ne_top P ((A 0)ᶜ)⟩
  have hBadTendsto : Tendsto (fun n => P ((A n)ᶜ)) atTop (nhds 0) := by
    rw [hIntMeasure] at hTailTendsto
    exact hTailTendsto
  have hEventually := hBadTendsto.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hEventually
  let N := max N₀ 1
  have hBadSmall : P (canonicalPrefixBadEvent G N N) < ENNReal.ofReal ε := by
    have h := hN₀ N (le_max_left _ _)
    simpa [A, N] using h
  refine ⟨N, N, le_max_right _ _, ?_⟩
  change P (canonicalPrefixBadEvent G N N) ≤ ENNReal.ofReal ε
  exact le_of_lt hBadSmall

end AhlbergHoffman.A2.PartC
