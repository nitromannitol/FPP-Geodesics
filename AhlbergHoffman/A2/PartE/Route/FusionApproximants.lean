/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Core.CappedFusion
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.InteriorCylinder
public import AhlbergHoffman.A2.PartD.Route.CodedRays
public import AhlbergHoffman.A2.PartB.GapSetAux.B08Ideal
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Events
public import AhlbergHoffman.A2.PartC.RootedGapAux.Order
public import AhlbergHoffman.A2.PartE.Route.CappedClassBorel
public import AhlbergHoffman.A2.PartE.Route.CappedSelector

/-!
# Proof of the approximating capped classes

Proofs for the approximation part of the fusion proposition.

* `exists_cappedClass_approximating_route`: for an interior ray `h` of `L, U` a long prefix `Q` of `h` (beyond
  `n`, beyond the splitting indices of `h` from `L` and `U`, and beyond indices realizing the suprema `q_h^v(z)` up to
  `ε`), and rational caps in `(q_h^v(z), q_h^v(z) + ε)`, give a capped class containing `h`, avoiding the prefixes of
  `L` and `U`, whose members share the first `n + 1` vertices with `h` and satisfy `|q_f^v(z) - q_h^v(z)| < ε` on `Fs`
  (lower semicontinuity of `q` along prefixes, and the caps);
* `exists_cappedFusion_enumeration_route_of_selector`, with the selector `exists_cappedFusion_selector_route` as the hypothesis `h15`: the
  valid data `(v, Q, caps)` (nonempty capped class, prefix `Q` avoiding the prefixes of `G_a(v)` and `G_b(v)`, selected
  ray interior at `v`) are enumerated, an invalid index takes the least valid one (the pattern of
  `PartD.exists_allRootFamily_in_gap_proof`); a valid datum has its whole cylinder, and the all-root selected family,
  inside `𝒪_J` (`forall_endsCCW_of_mem_cyl` and coalescence of the boundary families); a valid datum exists when `𝒪_J`
  is nonempty by the previous item;
* `exists_fusion_approximants_route_of_selector`, with `h15`: the enumeration for the data given by the first item;
* `exists_cappedFusion_enumeration_route` and `exists_fusion_approximants_route`: the same with the
  selector `exists_cappedFusion_selector_route` in place of `h15`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-! ### Prefixes and cylinders -/

/-- A prefix of a path of length `N` determines its prefixes of every shorter length. -/
private theorem fusApprox_pathPrefix_take {g h : Ray} {k j : ℕ} (hjk : j ≤ k)
    (hgh : pathPrefix g k = pathPrefix h k) : pathPrefix g j = pathPrefix h j := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < k := by rw [length_pathPrefix] at h1; omega
  have := List.getElem_of_eq hgh (by rw [length_pathPrefix]; exact hi)
  simpa [getElem_pathPrefix] using this

/-- A member of the prefix cylinder of `h` of length `N` agrees with `h` up to index `N`. -/
private theorem fusApprox_agree_of_mem_cyl {ω : Config} {v : Vertex} {h g : Ray} {N : ℕ}
    (hh : h ∈ rays ω v) (hg : g ∈ cyl ω v (pathPrefix h N)) : ∀ i ≤ N, g i = h i := by
  intro i hi
  cases i with
  | zero => exact hg.1.1.trans hh.1.symm
  | succ i =>
    have := hg.2 i (by simpa [pathPrefix] using hi)
    rw [this]
    simp [pathPrefix]

/-! ### The cap data -/

/-- A long prefix cylinder of `h` with rational caps just above `q_h` contains `h`, and every member of the capped
class has Busemann values within `ε` of those of `h` on `Fs`. -/
private theorem fusApprox_exists_capData {ω : Config} {v : Vertex} {h : Ray} (hh : h ∈ rays ω v)
    (Fs : Finset Vertex) {ε : ℝ} (hε : 0 < ε) (N0 : ℕ) :
    ∃ (N : ℕ) (caps : List (Vertex × ℚ)), N0 ≤ N ∧ h ∈ cappedClass ω v (pathPrefix h N) caps [] ∧
      ∀ g ∈ cappedClass ω v (pathPrefix h N) caps [], ∀ z ∈ Fs, ∀ hg : g ∈ rays ω v,
        |rayBusemann ω g v z hg - rayBusemann ω h v z hh| < ε := by
  classical
  have key : ∀ z : Vertex, ∃ (c : ℚ) (m : ℕ),
      (rayBusemann ω h v z hh < c ∧ (c : ℝ) < rayBusemann ω h v z hh + ε) ∧
      rayBusemann ω h v z hh - ε < (passageTime ω v (h m) : ℝ) - passageTime ω z (h m) := by
    intro z
    obtain ⟨c, hc1, hc2⟩ :=
      exists_rat_btwn (show rayBusemann ω h v z hh < rayBusemann ω h v z hh + ε by linarith)
    obtain ⟨m, hm⟩ := exists_lt_of_lt_ciSup
      (f := fun k : ℕ => (passageTime ω v (h k) : ℝ) - passageTime ω z (h k))
      (show rayBusemann ω h v z hh - ε <
          ⨆ k : ℕ, ((passageTime ω v (h k) : ℝ) - passageTime ω z (h k)) by
        unfold rayBusemann
        linarith)
    exact ⟨c, m, ⟨hc1, hc2⟩, hm⟩
  choose c m hcm hm using key
  refine ⟨max N0 (Fs.sup m), Fs.toList.map fun z => (z, c z), le_max_left _ _, ?_, ?_⟩
  · refine ⟨⟨mem_cyl_pathPrefix hh _, fun c hc => absurd hc List.not_mem_nil⟩, fun hh' p hp => ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
    exact (hcm z).1.le
  · intro g hg z hz hgr
    obtain ⟨⟨hgc, -⟩, hcap⟩ := hg
    have hagree := fusApprox_agree_of_mem_cyl hh hgc
    have hmN : m z ≤ max N0 (Fs.sup m) := (Finset.le_sup (f := m) hz).trans (le_max_right _ _)
    have hlow := le_rayBusemann hgr (m z) (z := z)
    rw [hagree _ hmN] at hlow
    have hup := hcap hgr (z, c z) (List.mem_map.2 ⟨z, Finset.mem_toList.2 hz, rfl⟩)
    have h1 := hm z
    have h2 := (hcm z).2
    have h3 := (hcm z).1
    rw [abs_lt]
    constructor <;> linarith [hup]

/-! ### Approximation of an interior ray -/

/-- The deterministic content of the approximation property for one interior ray. -/
theorem exists_cappedClass_approximating_route {ω : Config} {v : Vertex} {L U h : Ray} (hL : L ∈ rays ω v)
    (hU : U ∈ rays ω v) (hh : h ∈ rays ω v) (hLhU : EndsCCW L h U) (n : ℕ) (Fs : Finset Vertex) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (Q : List Vertex) (caps : List (Vertex × ℚ)),
      Q ≠ pathPrefix L Q.length ∧ Q ≠ pathPrefix U Q.length ∧ h ∈ cappedClass ω v Q caps [] ∧
      ∀ f ∈ cappedClass ω v Q caps [], (∀ j ≤ n, f j = h j) ∧
        ∀ z ∈ Fs, ∀ hf : f ∈ rays ω v, |rayBusemann ω f v z hf - rayBusemann ω h v z hh| < ε := by
  obtain ⟨k, hkL, hkU⟩ := exists_pathPrefix_ne_of_endsCCW (hL.1.trans hh.1.symm) (hU.1.trans hh.1.symm) hLhU
  obtain ⟨N, caps, hN, hmem, hbus⟩ := fusApprox_exists_capData hh Fs hε (max n k)
  have hnN : n ≤ N := (le_max_left _ _).trans hN
  have hkN : k ≤ N := (le_max_right _ _).trans hN
  refine ⟨pathPrefix h N, caps, ?_, ?_, hmem, fun f hf => ⟨fun j hj => ?_, hbus f hf⟩⟩
  · intro heq
    rw [length_pathPrefix] at heq
    exact hkL (fusApprox_pathPrefix_take hkN heq)
  · intro heq
    rw [length_pathPrefix] at heq
    exact hkU (fusApprox_pathPrefix_take hkN heq)
  · exact fusApprox_agree_of_mem_cyl hh hf.1.1 j (hj.trans hnN)

/-! ### The enumeration of the valid data -/

/-- The datum `(v, Q, caps)` is valid at `ω`: the capped class is nonempty, `Q` differs from the prefixes of `G_a(v)`
and `G_b(v)` of its length, and the selected ray from `v` lies strictly between `G_a(v)` and `G_b(v)`. -/
private def fusApprox_Valid (Ga Gb : Config → Vertex → Ray)
    (Hsel : Vertex → List Vertex → List (Vertex × ℚ) → Config → Vertex → Ray) (ω : Config)
    (i : Vertex × List Vertex × List (Vertex × ℚ)) : Prop :=
  (cappedClass ω i.1 i.2.1 i.2.2 []).Nonempty ∧ i.2.1 ≠ pathPrefix (Ga ω i.1) i.2.1.length ∧
    i.2.1 ≠ pathPrefix (Gb ω i.1) i.2.1.length ∧
    EndsCCW (Ga ω i.1) (Hsel i.1 i.2.1 i.2.2 ω i.1) (Gb ω i.1)

/-- The nonemptiness test of the capped class is Borel (the prefix events for `n = 0`). -/
private theorem fusApprox_measurableSet_nonempty (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) :
    MeasurableSet {ω : Config | (cappedClass ω v Q caps []).Nonempty} := by
  have h := measurableSet_cappedClass_prefix_route v Q caps [] (fun _ => (0, 0)) 0
  simpa only [Set.Nonempty, Nat.not_lt_zero, false_imp_iff, implies_true, and_true] using h

/-- Validity of a datum is a Borel event. -/
private theorem fusApprox_measurableSet_valid {Ga Gb : Config → Vertex → Ray}
    (hGa : ∀ x k, Measurable fun ω => Ga ω x k) (hGb : ∀ x k, Measurable fun ω => Gb ω x k)
    {Hsel : Vertex → List Vertex → List (Vertex × ℚ) → Config → Vertex → Ray}
    (hHm : ∀ v Q caps x k, Measurable fun ω => Hsel v Q caps ω x k)
    (i : Vertex × List Vertex × List (Vertex × ℚ)) :
    MeasurableSet {ω | fusApprox_Valid Ga Gb Hsel ω i} := by
  have hA : Measurable fun ω => Ga ω i.1 := measurable_pi_iff.2 (hGa i.1)
  have hB : Measurable fun ω => Gb ω i.1 := measurable_pi_iff.2 (hGb i.1)
  have hS : Measurable fun ω => Hsel i.1 i.2.1 i.2.2 ω i.1 := measurable_pi_iff.2 (hHm _ _ _ _)
  have hpre : ∀ {G : Config → Vertex → Ray}, (∀ x k, Measurable fun ω => G ω x k) →
      MeasurableSet {ω | i.2.1 ≠ pathPrefix (G ω i.1) i.2.1.length} := fun {G} hG => by
    have := codedRays_measurableSet_pathPrefix_eq (f := fun ω => G ω i.1) (hG i.1) i.2.1
    have hc := this.compl
    refine hc.congr ?_
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
  exact (fusApprox_measurableSet_nonempty _ _ _).inter ((hpre hGa).inter ((hpre hGb).inter
    (PartB.Transfer.measurableSet_endsCCW hA hS hB)))

/-- The enumerated capped fusion family, from the selector `exists_cappedFusion_selector_route` as the hypothesis `h15`. -/
theorem exists_cappedFusion_enumeration_route_of_selector (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ}
    {Ga Gb : Config → Vertex → Ray} (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (h15 : ∃ Hsel : Vertex → List Vertex → List (Vertex × ℚ) → Config → Vertex → Ray,
      (∀ v Q caps x k, Measurable fun ω => Hsel v Q caps ω x k) ∧
      ∀ᵐ ω ∂P, ∀ (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)),
        (cappedClass ω v Q caps []).Nonempty →
          IsAllRootFamily ω (Hsel v Q caps ω) ∧ Hsel v Q caps ω v ∈ cappedClass ω v Q caps []) :
    ∃ H : Config → ℕ → Vertex → Ray, (∀ k x j, Measurable fun ω => H ω k x j) ∧
      ∀ᵐ ω ∂P, (∃ x g, Interior Ga Gb ω x g) →
        (∀ k, IsAllRootFamily ω (H ω k) ∧ ∀ x, H ω k x ∈ gapRays Ga Gb ω x) ∧
        ∀ (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)),
          Q ≠ pathPrefix (Ga ω v) Q.length → Q ≠ pathPrefix (Gb ω v) Q.length →
          (∃ g ∈ cappedClass ω v Q caps [], EndsCCW (Ga ω v) g (Gb ω v)) →
          ∃ k, H ω k v ∈ cappedClass ω v Q caps [] := by
  classical
  obtain ⟨Hsel, hHm, hHs⟩ := h15
  have hGa0 : Measurable Ga := hGa.1.1
  have hGb0 : Measurable Gb := hGb.1.1
  have hGak : ∀ x k, Measurable fun ω => Ga ω x k := fun x k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply x).comp hGa0)
  have hGbk : ∀ x k, Measurable fun ω => Gb ω x k := fun x k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply x).comp hGb0)
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Vertex × List Vertex × List (Vertex × ℚ))
  let q : Config → ℕ → Prop := fun ω n => fusApprox_Valid Ga Gb Hsel ω (enum n)
  have hq : ∀ n, MeasurableSet {ω | q ω n} := fun n =>
    fusApprox_measurableSet_valid hGak hGbk hHm (enum n)
  have hNm : Measurable (PartC.RootedGapAux.firstNat q) := PartC.RootedGapAux.measurable_firstNat q hq
  let idx : Config → ℕ → ℕ := fun ω k => if q ω k then k else PartC.RootedGapAux.firstNat q ω
  have hidx : ∀ k, Measurable fun ω => idx ω k := fun k => Measurable.ite (hq k) measurable_const hNm
  refine ⟨fun ω k => Hsel (enum (idx ω k)).1 (enum (idx ω k)).2.1 (enum (idx ω k)).2.2 ω, fun k x j => ?_, ?_⟩
  · have hm : Measurable fun p : Config × ℕ =>
        Hsel (enum p.2).1 (enum p.2).2.1 (enum p.2).2.2 p.1 x j :=
      measurable_from_prod_countable_left fun n => hHm (enum n).1 (enum n).2.1 (enum n).2.2 x j
    exact hm.comp (measurable_id.prodMk (hidx k))
  · filter_upwards [hHs, ae_isMetricConfig P hP, hGa.1.2.1, hGb.1.2.1, hGa.1.2.2.2, hGb.1.2.2.2] with
      ω hsel hω hLar hUar hGac hGbc
    rintro ⟨x₀, g₀, hint⟩
    -- a valid datum has an all-root selected family inside the gap
    have hgood : ∀ i, fusApprox_Valid Ga Gb Hsel ω i →
        IsAllRootFamily ω (Hsel i.1 i.2.1 i.2.2 ω) ∧
          ∀ x, EndsCCW (Ga ω x) (Hsel i.1 i.2.1 i.2.2 ω x) (Gb ω x) := by
      intro i hi
      obtain ⟨hfam, -⟩ := hsel i.1 i.2.1 i.2.2 hi.1
      exact ⟨hfam, fun x => (PartB.GapSetAux.endsCCW_congr_coalesce_all (hGac x i.1) (hfam.2 x i.1)
        (hGbc x i.1)).2 hi.2.2.2⟩
    -- every datum whose class meets the gap and avoids the boundary prefixes is valid
    have hvalid : ∀ (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)),
        Q ≠ pathPrefix (Ga ω v) Q.length → Q ≠ pathPrefix (Gb ω v) Q.length →
        (∃ g ∈ cappedClass ω v Q caps [], EndsCCW (Ga ω v) g (Gb ω v)) →
        fusApprox_Valid Ga Gb Hsel ω (v, Q, caps) := by
      intro v Q caps hQL hQU ⟨g, hg, hgint⟩
      have hcl : (cappedClass ω v Q caps []).Nonempty := ⟨g, hg⟩
      obtain ⟨-, hmem⟩ := hsel v Q caps hcl
      have hQin := forall_endsCCW_of_mem_cyl hω (hLar v) (hUar v) hgint hg.1.1 hQL hQU
      exact ⟨hcl, hQL, hQU, hQin _ hmem.1.1⟩
    have hex : ∃ n, q ω n := by
      obtain ⟨Q, caps, hQL, hQU, hgmem, -⟩ := exists_cappedClass_approximating_route (hLar x₀) (hUar x₀)
        hint.1 hint.2 0 ∅ one_pos
      obtain ⟨n, hn⟩ := henum (x₀, Q, caps)
      exact ⟨n, by simpa only [q, hn] using hvalid x₀ Q caps hQL hQU ⟨g₀, hgmem, hint.2⟩⟩
    have hvalid_idx : ∀ k, fusApprox_Valid Ga Gb Hsel ω (enum (idx ω k)) := by
      intro k
      by_cases hk : q ω k
      · have hik : idx ω k = k := by simp only [idx, hk, ↓reduceIte]
        rw [hik]
        exact hk
      · have hik : idx ω k = PartC.RootedGapAux.firstNat q ω := by simp only [idx, hk, ↓reduceIte]
        rw [hik]
        exact PartC.RootedGapAux.firstNat_spec q ω hex
    refine ⟨fun k => ?_, fun v Q caps hQL hQU hcl => ?_⟩
    · obtain ⟨hfam, hin⟩ := hgood _ (hvalid_idx k)
      exact ⟨hfam, fun x => ⟨hfam.1 x, hin x⟩⟩
    · obtain ⟨k, hk⟩ := henum (v, Q, caps)
      have hvk : q ω k := by simpa only [q, hk] using hvalid v Q caps hQL hQU hcl
      obtain ⟨-, hmem⟩ := hsel v Q caps (hvalid v Q caps hQL hQU hcl).1
      refine ⟨k, ?_⟩
      have hik : idx ω k = k := by simp only [idx, hvk, ↓reduceIte]
      simp only [hik, hk]
      exact hmem

/-- The countable family of approximants of the fusion proposition, from the selector `exists_cappedFusion_selector_route` as the hypothesis `h15`. -/
theorem exists_fusion_approximants_route_of_selector (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ}
    {Ga Gb : Config → Vertex → Ray} (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (h15 : ∃ Hsel : Vertex → List Vertex → List (Vertex × ℚ) → Config → Vertex → Ray,
      (∀ v Q caps x k, Measurable fun ω => Hsel v Q caps ω x k) ∧
      ∀ᵐ ω ∂P, ∀ (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)),
        (cappedClass ω v Q caps []).Nonempty →
          IsAllRootFamily ω (Hsel v Q caps ω) ∧ Hsel v Q caps ω v ∈ cappedClass ω v Q caps []) :
    ∃ H : Config → ℕ → Vertex → Ray, (∀ k x j, Measurable fun ω => H ω k x j) ∧
      ∀ᵐ ω ∂P, (∃ x g, Interior Ga Gb ω x g) →
        (∀ k, IsAllRootFamily ω (H ω k) ∧ ∀ x, H ω k x ∈ gapRays Ga Gb ω x) ∧
        ∀ v : Vertex, ∀ h ∈ gapRays Ga Gb ω v, ∀ (n : ℕ) (Fs : Finset Vertex) (ε : ℝ), 0 < ε →
          ∃ k, (∀ j ≤ n, H ω k v j = h j) ∧ ∀ z ∈ Fs, ∀ (hH : H ω k v ∈ rays ω v) (hh : h ∈ rays ω v),
            |rayBusemann ω (H ω k v) v z hH - rayBusemann ω h v z hh| < ε := by
  obtain ⟨H, hHm, hH⟩ := exists_cappedFusion_enumeration_route_of_selector P hP hGa hGb h15
  refine ⟨H, hHm, ?_⟩
  filter_upwards [hH, hGa.1.2.1, hGb.1.2.1] with ω hω hLar hUar hint
  obtain ⟨hall, hcov⟩ := hω hint
  refine ⟨hall, fun v h hh n Fs ε hε => ?_⟩
  obtain ⟨Q, caps, hQL, hQU, hmem, hmain⟩ :=
    exists_cappedClass_approximating_route (hLar v) (hUar v) hh.1 hh.2 n Fs hε
  obtain ⟨k, hk⟩ := hcov v Q caps hQL hQU ⟨h, hmem, hh.2⟩
  obtain ⟨hj, hbus⟩ := hmain _ hk
  exact ⟨k, hj, fun z hz hH' hh' => hbus z hz hH'⟩

/-! ### The enumeration and the approximants -/

/-- The enumerated capped fusion family. -/
theorem exists_cappedFusion_enumeration_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ}
    {Ga Gb : Config → Vertex → Ray} (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∃ H : Config → ℕ → Vertex → Ray, (∀ k x j, Measurable fun ω => H ω k x j) ∧
      ∀ᵐ ω ∂P, (∃ x g, Interior Ga Gb ω x g) →
        (∀ k, IsAllRootFamily ω (H ω k) ∧ ∀ x, H ω k x ∈ gapRays Ga Gb ω x) ∧
        ∀ (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)),
          Q ≠ pathPrefix (Ga ω v) Q.length → Q ≠ pathPrefix (Gb ω v) Q.length →
          (∃ g ∈ cappedClass ω v Q caps [], EndsCCW (Ga ω v) g (Gb ω v)) →
          ∃ k, H ω k v ∈ cappedClass ω v Q caps [] :=
  exists_cappedFusion_enumeration_route_of_selector P hP hGa hGb (exists_cappedFusion_selector_route P hP)

/-- The countable family of approximants of the fusion proposition. -/
theorem exists_fusion_approximants_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∃ H : Config → ℕ → Vertex → Ray, (∀ k x j, Measurable fun ω => H ω k x j) ∧
      ∀ᵐ ω ∂P, (∃ x g, Interior Ga Gb ω x g) →
        (∀ k, IsAllRootFamily ω (H ω k) ∧ ∀ x, H ω k x ∈ gapRays Ga Gb ω x) ∧
        ∀ v : Vertex, ∀ h ∈ gapRays Ga Gb ω v, ∀ (n : ℕ) (Fs : Finset Vertex) (ε : ℝ), 0 < ε →
          ∃ k, (∀ j ≤ n, H ω k v j = h j) ∧ ∀ z ∈ Fs, ∀ (hH : H ω k v ∈ rays ω v) (hh : h ∈ rays ω v),
            |rayBusemann ω (H ω k v) v z hH - rayBusemann ω h v z hh| < ε :=
  exists_fusion_approximants_route_of_selector P hP hGa hGb (exists_cappedFusion_selector_route P hP)

end AhlbergHoffman.A2.PartE
