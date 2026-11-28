/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartC.Defs
public import AhlbergHoffman.A2.PartC.BranchAuxPacking
public import AhlbergHoffman.A2.PartC.BranchStatAux
public import AhlbergHoffman.A2.PartC.MarkAux
public import AhlbergHoffman.A2.PartC.LinesAux.AssemblyMark
public import AhlbergHoffman.A2.PartC.LinesAux.AssemblySupport
public import AhlbergHoffman.A2.PartC.LinesAux.AssemblyConditioning
public import AhlbergHoffman.A2.PartC.LinesAux.Calibration
public import AhlbergHoffman.A2.PartC.RowLineAux.Calibration
public import AhlbergHoffman.A2.PartC.PackingAux.Measurable
public import AhlbergHoffman.A2.PartC.PackingAux.Sublinear
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartA.Obligations.Stationarity
public import AhlbergHoffman.A2.PartA.Obligations.Ancestry
public import AhlbergHoffman.A2.PartA.Obligations.References
public import AhlbergHoffman.Statements.IsBigeodesic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Invariant marks, stationary bigeodesics, packing, branches, single lines

Setup. A collection of pairwise vertex-disjoint oriented bigeodesics on a stationary extension is given
by its occupied vertices `occ w` and successor displacements `s w`: every occupied vertex has an occupied
successor, a unique occupied predecessor, and lies on a bigeodesic of `π w` that follows the successors. A
`θ_η`-stationary law is a probability space with a measure-preserving `σ` and a factor `π` with
`π ∘ σ = θ_η ∘ π`; marks shift by `−η`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

/-- **Invariant marks**: on a stationary extension (standard Borel) of an
ergodic `P`, an invariant mark `U` is independent of the weights, and almost every conditional law given
`U = u` is again a stationary extension of `P`. -/
theorem stationaryExtension_invariant_mark {Ω β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace β] {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {Q : Measure Ω} [IsProbabilityMeasure Q] {τ : ℤ × ℤ → Ω → Ω}
    {π : Ω → Config} (hE : R418.IsStationaryExtension P Q τ π) {U : Ω → β} (hU : Measurable U)
    (hinv : ∀ z, U ∘ τ z =ᵐ[Q] U) :
    Q.map (fun w => (π w, U w)) = P.prod (Q.map U) ∧
      ∀ᵐ u ∂(Q.map U), R418.IsStationaryExtension P (condDistrib id U Q u) τ π := by
  have hind := Mark.map_pair_eq_prod hP hE hU hinv
  refine ⟨hind, ?_⟩
  have hact : ∀ᵐ u ∂(Q.map U), ∀ z, MeasurePreserving (τ z)
      (condDistrib id U Q u) (condDistrib id U Q u) :=
    ae_all_iff.2 fun z => Mark.ae_measurePreserving_condDistrib
      (hE.measurePreserving_act z) hU (hinv z)
  filter_upwards [hact,
    Mark.ae_measurePreserving_factor_condDistrib hE.measurable_factor hU hind] with u hu hπu
  exact ⟨hu, hE.act_zero, hE.act_add, hπu, hE.factor_act⟩

/-- **No stationary bigeodesics**: under A2, a `ℤ²`-stationary extension cannot carry a
nonempty collection of pairwise vertex-disjoint oriented bigeodesics with positive probability. -/
theorem ae_no_stationary_lines {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {Q : Measure Ω}
    [IsProbabilityMeasure Q] {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π) {occ : Ω → Set (ℤ × ℤ)} {s : Ω → ℤ × ℤ → ℤ × ℤ}
    (hocc : ∀ x, MeasurableSet {w | x ∈ occ w}) (hs : ∀ x, Measurable fun w => s w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, (x ∈ occ (τ z w) ↔ x + z ∈ occ w) ∧ s (τ z w) x = s w (x + z))
    (hline : ∀ᵐ w ∂Q, ∀ x ∈ occ w, x + s w x ∈ occ w ∧ (∃! y, y ∈ occ w ∧ y + s w y = x) ∧
      ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic (π w) ℓ ∧ ℓ 0 = x ∧ ∀ i, ℓ i ∈ occ w ∧ ℓ (i + 1) = ℓ i + s w (ℓ i)) :
    ∀ᵐ w ∂Q, occ w = ∅ := by
  obtain ⟨U, hU, hinv, hempty, haxis⟩ :=
    Assembly.exists_invariant_axis P hP hE hocc hs hcov hline
  have hstationary := (stationaryExtension_invariant_mark hP.ergodic hE hU hinv).2
  have hcovc := Assembly.ae_condDistrib_of_ae hU hcov
  have hlinec := Assembly.ae_condDistrib_of_ae hU hline
  have haxisc := Assembly.ae_condDistrib_of_ae hU haxis
  have hfiber := Assembly.ae_condDistrib_fiber (Q := Q) hU
  apply Assembly.ae_of_ae_condDistrib hU (Assembly.measurableSet_occ_empty hocc)
  filter_upwards [hstationary, hcovc, hlinec, haxisc, hfiber] with u hEu hcu hlu hau hfu
  by_cases hu : u = 0
  · filter_upwards [hfu] with w hw
    exact (hempty w).1 (hw.trans hu)
  · obtain ⟨μ, hμ, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
    obtain ⟨hp, rp, hrp, hrpu⟩ := Assembly.exists_extreme_support μ hu
    obtain ⟨hm, rm, hrm, hrmu⟩ := Assembly.exists_extreme_support μ (neg_ne_zero.mpr hu)
    obtain ⟨Gp, hGp⟩ := PartA.extremePoints_supportSet_subset_slopeSet P hP μ hμ _ hp hrp
    obtain ⟨Gm, hGm⟩ := PartA.extremePoints_supportSet_subset_slopeSet P hP μ hμ _ hm hrm
    have haxisu : ∀ᵐ w ∂(condDistrib id U Q u), ∀ x ∈ occ w, ∃ c : ℝ, c ≠ 0 ∧
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (arrowPath (s w) x n)) atTop (𝓝 (c • u)) := by
      filter_upwards [hau, hfu] with w haw hfw x hx
      simpa only [hfw] using haw x hx
    apply ae_occ_eq_empty_of_axis P hP hEu hocc hs hcu hlu μ hμ hu haxisu hGp hGm hrpu hrmu
      (PartA.ae_finite_ancestors P hP hGp.1) (PartA.ae_finite_ancestors P hP hGm.1)
    · intro ω hω H B hH hcoal hB
      exact (PartA.coalescing_family_busemann hω hH hcoal hB).2.2
    · intro Q' _ S hS d hd hd0 havg
      exact PartA.ae_eq_zero_of_tendsto_average hS hd hd0 havg

/-- **The packing number**: under A2, the disjoint-ray packing number `K_n^ray` (of simple
geodesic rays, `PartC.rayPacking`) is measurable and `E K_n^ray = o(n)`. -/
theorem rayPacking_measurable_and_sublinear (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    (∀ n, Measurable fun ω => rayPacking ω n) ∧
      Tendsto (fun n : ℕ => (∫ ω, (rayPacking ω n : ℝ) ∂P) / n) atTop (𝓝 0) :=
  ⟨measurable_rayPacking, tendsto_integral_rayPacking_div P hP
    fun _ _ _ _ _ _ _ _ hE _ _ hocc hs hcov hline =>
      ae_no_stationary_lines P hP hE hocc hs hcov hline⟩

/-- **Branch points, deterministic bound**: in a forest `H` of lattice edges
in which every edge starts a geodesic ray of `ω` running in `H` (a simple ray: `ω` is arbitrary
here, and with zero weights the reused `rays` would also admit paths bouncing on an edge), any finite set
`S ⊆ K_n` of vertices of degree at least `3` has at most `2 K_n^ray` elements. -/
theorem card_le_two_mul_rayPacking {ω : Config} (H : SimpleGraph (ℤ × ℤ))
    (_hHg : ∀ x y, H.Adj x y → grid.Adj x y) (hforest : H.IsAcyclic)
    (hray : ∀ x y, H.Adj x y →
      ∃ g ∈ rays ω x, Function.Injective g ∧ g 1 = y ∧ ∀ k, H.Adj (g k) (g (k + 1))) (n : ℕ)
    (S : Finset (ℤ × ℤ)) (hS : ∀ x ∈ S, max |x.1| |x.2| ≤ (n : ℤ) ∧ 3 ≤ (H.neighborSet x).ncard) :
    S.card ≤ 2 * rayPacking ω n := by
  obtain ⟨k, g, hcard, hg, hd⟩ := Branch.exists_ray_family H hforest hray S
    (fun x hx => (hS x hx).2)
  have hk := le_rayPacking g (fun i =>
    ⟨(hg i).1, (hg i).2.1, (hS _ (hg i).2.2).1⟩) hd
  exact hcard.trans (Nat.mul_le_mul_left 2 hk)

/-- **No branch points in a stationary union of bigeodesics**: under A2, a `θ_η`-stationary forest of
lattice edges that is a union of bigeodesics has almost surely no vertex of degree at least `3`. -/
theorem ae_no_branch {Ω : Type*} [MeasurableSpace Ω] (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Q : Measure Ω} [IsProbabilityMeasure Q] {σ : Ω → Ω}
    (hσ : MeasurePreserving σ Q Q) {π : Ω → Config} (hπ : MeasurePreserving π Q P) {η : ℤ × ℤ}
    (hη : η ≠ 0) (_hπσ : ∀ w, π (σ w) = latticeShift η (π w)) {H : Ω → SimpleGraph (ℤ × ℤ)}
    (hHm : ∀ x y, MeasurableSet {w | (H w).Adj x y})
    (hHcov : ∀ w x y, (H (σ w)).Adj x y ↔ (H w).Adj (x + η) (y + η))
    (hforest : ∀ᵐ w ∂Q, (H w).IsAcyclic)
    (hlines : ∀ᵐ w ∂Q, ∀ x y, (H w).Adj x y → ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic (π w) ℓ ∧
      (∀ i, (H w).Adj (ℓ i) (ℓ (i + 1))) ∧ ℓ 0 = x ∧ ℓ 1 = y) :
    ∀ᵐ w ∂Q, ∀ x, ((H w).neighborSet x).ncard < 3 := by
  classical
  have hC18 := rayPacking_measurable_and_sublinear P hP
  have hmetric : ∀ᵐ w ∂Q, IsMetricConfig (π w) :=
    hπ.quasiMeasurePreserving.ae (ae_isMetricConfig P hP)
  have hgrid : ∀ᵐ w ∂Q, ∀ x y, (H w).Adj x y → grid.Adj x y := by
    filter_upwards [hlines] with w hw x y hxy
    obtain ⟨ℓ, hℓ, hsteps, h0, h1⟩ := hw x y hxy
    have hxy' : grid.Adj (ℓ 0) (ℓ 1) := by
      obtain ⟨hpath, -⟩ := hℓ 0
      simpa using hpath 0
    simpa [h0, h1] using hxy'
  have hsimpleRay : ∀ᵐ w ∂Q, ∀ x y, (H w).Adj x y →
      ∃ g ∈ rays (π w) x, Function.Injective g ∧ g 1 = y ∧
        ∀ k, (H w).Adj (g k) (g (k + 1)) := by
    filter_upwards [hmetric, hlines] with w hω hw x y hxy
    obtain ⟨ℓ, hℓ, hsteps, h0, h1⟩ := hw x y hxy
    let g : ℕ → ℤ × ℤ := fun k => ℓ (k : ℤ)
    have hgr : g ∈ rays (π w) x := by
      change g 0 = x ∧ IsRay (π w) g
      constructor
      · simpa [g] using h0
      · simpa [g] using hℓ 0
    have hinj : Function.Injective g := by
      have hline := Glue.isLine_planar hω.1 hℓ
      intro a b hab
      have hab' : ℓ (a : ℤ) = ℓ (b : ℤ) := by simpa [g] using hab
      exact_mod_cast hline.injective hab'
    have hfirst : g 1 = y := by simpa [g] using h1
    have hsteps' : ∀ k, (H w).Adj (g k) (g (k + 1)) := by
      intro k
      simpa [g] using hsteps (k : ℤ)
    exact ⟨g, hgr, hinj, hfirst, hsteps'⟩
  have hηcoord : η.1 ≠ 0 ∨ η.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hη (Prod.ext h.1 h.2)
  let M : ℕ := max η.1.natAbs η.2.natAbs
  have hM : 0 < M := by
    rcases hηcoord with h | h
    · dsimp [M]
      have hp : 0 < η.1.natAbs := Int.natAbs_pos.mpr h
      omega
    · dsimp [M]
      have hp : 0 < η.2.natAbs := Int.natAbs_pos.mpr h
      omega
  let E : (ℤ × ℤ) → Set Ω := branchEvent H
  have hEm : ∀ x, MeasurableSet (E x) := fun x => measurableSet_branchEvent H hHm x
  have hprobStep (x : ℤ × ℤ) : Q (E (x + η)) = Q (E x) := by
    have hpre : σ ⁻¹' E x = E (x + η) := by
      ext w
      exact branchEvent_covariant hHcov w x
    rw [← hpre]
    exact hσ.measure_preimage (hEm x).nullMeasurableSet
  have hprobIter (x : ℤ × ℤ) (j : ℕ) :
      Q (E (x + (j : ℤ) • η)) = Q (E x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := hprobStep (x + (j : ℤ) • η)
      have heq : x + ((j + 1 : ℕ) : ℤ) • η = (x + (j : ℤ) • η) + η := by
        simp [Nat.cast_succ, add_smul, add_assoc]
      rw [heq]
      exact hs.trans ih
  have hpackBound (ω : Config) (n : ℕ) : rayPacking ω n ≤ (2 * n + 1) ^ 2 := by
    obtain ⟨g, hg, hd⟩ := exists_rayPacking ω n
    exact le_sq_of_pairwise_disjoint g (fun i => (hg i).2.2) hd
  have hpointInjective (x : ℤ × ℤ) :
      Function.Injective (fun j : ℕ => x + (j : ℤ) • η) := by
    intro j k hjk
    have hsmul : (j : ℤ) • η = (k : ℤ) • η := add_left_cancel hjk
    rcases hηcoord with h | h
    · have heq : (j : ℤ) * η.1 = (k : ℤ) * η.1 := by
        have hc := congrArg Prod.fst hsmul
        change (j : ℤ) * η.1 = (k : ℤ) * η.1 at hc
        exact hc
      have hcast : (j : ℤ) = (k : ℤ) := mul_right_cancel₀ h heq
      exact_mod_cast hcast
    · have heq : (j : ℤ) * η.2 = (k : ℤ) * η.2 := by
        have hc := congrArg Prod.snd hsmul
        change (j : ℤ) * η.2 = (k : ℤ) * η.2 at hc
        exact hc
      have hcast : (j : ℤ) = (k : ℤ) := mul_right_cancel₀ h heq
      exact_mod_cast hcast
  have hKint (n : ℕ) : Integrable (fun ω : Config => (rayPacking ω n : ℝ)) P := by
    apply Integrable.of_mem_Icc 0 (((2 * n + 1) ^ 2 : ℕ) : ℝ)
      ((MeasurableEmbedding.natCast (α := ℝ)).measurable.comp (hC18.1 n)).aemeasurable
    filter_upwards [] with ω
    change 0 ≤ (rayPacking ω n : ℝ) ∧
      (rayPacking ω n : ℝ) ≤ (((2 * n + 1) ^ 2 : ℕ) : ℝ)
    exact ⟨by positivity, by exact_mod_cast hpackBound ω n⟩
  apply ae_all_iff.2
  intro x₀
  let R : ℕ := max x₀.1.natAbs x₀.2.natAbs
  have hprob : Q.real (E x₀) = 0 := by
    by_contra hne
    have hp : 0 < Q.real (E x₀) := by
      have hnonneg : 0 ≤ Q.real (E x₀) := measureReal_nonneg
      rcases lt_or_eq_of_le hnonneg with hp | heq
      · exact hp
      · exact (hne heq.symm).elim
    have hsmallprob (j : ℕ) : Q.real (E (x₀ + (j : ℤ) • η)) = Q.real (E x₀) := by
      simpa [Measure.real] using congrArg ENNReal.toReal (hprobIter x₀ j)
    have hboundFor (n : ℕ) (hn : 2 * R ≤ n) :
        ((n : ℝ) / (2 * (M : ℝ))) * Q.real (E x₀) ≤
          2 * (∫ ω, (rayPacking ω n : ℝ) ∂P) := by
      let J : ℕ := n / (2 * M)
      let T : Finset ℕ := Finset.range (J + 1)
      let pt (j : ℕ) : ℤ × ℤ := x₀ + (j : ℤ) • η
      let f (w : Ω) : ℝ := ∑ j ∈ T,
        (E (pt j)).indicator (1 : Ω → ℝ) w
      have hfint : Integrable f Q := by
        dsimp [f]
        apply integrable_finsetSum T
        intro j hj
        exact (integrable_const (1 : ℝ)).indicator (hEm (pt j))
      have hKintQ : Integrable (fun w : Ω => (rayPacking (π w) n : ℝ)) Q :=
        hπ.integrable_comp_of_integrable (hKint n)
      have hsumInt : ∫ w, f w ∂Q =
          ∑ j ∈ T, Q.real (E (pt j)) := by
        dsimp [f]
        rw [integral_finsetSum T (by
          intro j hj
          exact (integrable_const (1 : ℝ)).indicator (hEm (pt j)))]
        apply Finset.sum_congr rfl
        intro j hj
        rw [integral_indicator_one (hEm (pt j))]
      have hsumConst : (∑ j ∈ T, Q.real (E (pt j))) =
          (T.card : ℝ) * Q.real (E x₀) := by
        calc
          (∑ j ∈ T, Q.real (E (pt j))) = ∑ j ∈ T, Q.real (E x₀) := by
            apply Finset.sum_congr rfl
            intro j hj
            simpa [pt, Measure.real] using congrArg ENNReal.toReal (hprobIter x₀ j)
          _ = (T.card : ℝ) * Q.real (E x₀) := by simp [T]
      have hpath : f ≤ᵐ[Q] fun w => 2 * (rayPacking (π w) n : ℝ) := by
        filter_upwards [hforest, hgrid, hsimpleRay] with w hf hg hr
        let sel : Finset ℕ := T.filter (fun j => w ∈ E (pt j))
        let S : Finset (ℤ × ℤ) := sel.image pt
        have hS : ∀ z ∈ S, max |z.1| |z.2| ≤ (n : ℤ) ∧
            3 ≤ ((H w).neighborSet z).ncard := by
          intro z hz
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
          have hjT : j ∈ T := (Finset.mem_filter.mp hj).1
          have hjrange : j < J + 1 := by simpa [T] using hjT
          have hjle : j ≤ J := Nat.lt_succ_iff.mp hjrange
          have hdiv : J * (2 * M) ≤ n := by
            simpa [J] using Nat.div_mul_le_self n (2 * M)
          have h2jM : 2 * (j * M) ≤ n := by
            calc
              2 * (j * M) = j * (2 * M) := by ring
              _ ≤ J * (2 * M) := Nat.mul_le_mul_right (2 * M) hjle
              _ ≤ n := hdiv
          have hmul2 : j * M * 2 ≤ n := by nlinarith [h2jM]
          have hjM : j * M ≤ n / 2 := Nat.le_div_iff_mul_le (by norm_num) |>.2 hmul2
          have hcoord1 : (pt j).1.natAbs ≤ n := by
            change (x₀.1 + (j : ℤ) * η.1).natAbs ≤ n
            calc
              (x₀.1 + (j : ℤ) * η.1).natAbs ≤ x₀.1.natAbs + ((j : ℤ) * η.1).natAbs :=
                Int.natAbs_add_le _ _
              _ ≤ R + j * M := Nat.add_le_add
                (le_max_left _ _) (by
                  simp only [Int.natAbs_mul, Int.natAbs_natCast]
                  exact Nat.mul_le_mul_left j (le_max_left _ _))
              _ ≤ n := by
                have hR : R ≤ n / 2 :=
                  (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
                calc
                  R + j * M ≤ R + n / 2 := Nat.add_le_add_left hjM R
                  _ ≤ n := by omega
          have hcoord2 : (pt j).2.natAbs ≤ n := by
            change (x₀.2 + (j : ℤ) * η.2).natAbs ≤ n
            calc
              (x₀.2 + (j : ℤ) * η.2).natAbs ≤ x₀.2.natAbs + ((j : ℤ) * η.2).natAbs :=
                Int.natAbs_add_le _ _
              _ ≤ R + j * M := Nat.add_le_add
                (le_max_right _ _) (by
                  simp only [Int.natAbs_mul, Int.natAbs_natCast]
                  exact Nat.mul_le_mul_left j (le_max_right _ _))
              _ ≤ n := by
                have hR : R ≤ n / 2 :=
                  (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
                calc
                  R + j * M ≤ R + n / 2 := Nat.add_le_add_left hjM R
                  _ ≤ n := by omega
          have hbox : max |(pt j).1| |(pt j).2| ≤ (n : ℤ) := by
            apply max_le
            · rw [← Int.natCast_natAbs]
              exact_mod_cast hcoord1
            · rw [← Int.natCast_natAbs]
              exact_mod_cast hcoord2
          have hbranch : w ∈ E (pt j) := (Finset.mem_filter.mp hj).2
          have hdegree :=
            (mem_branchEvent_iff_degree (w := w) (x := pt j) hg).mp hbranch
          exact ⟨hbox, hdegree⟩
        have hC19 := card_le_two_mul_rayPacking (ω := π w) (H := H w) hg hf
          (fun x y hxy => hr x y hxy) n S hS
        have hcard : S.card = sel.card := Finset.card_image_of_injective sel
          (hpointInjective x₀)
        have hcount : f w = (sel.card : ℝ) := by
          simp [f, sel, T, Set.indicator_apply, Finset.sum_boole]
        have hreal : (sel.card : ℝ) ≤ 2 * (rayPacking (π w) n : ℝ) := by
          exact_mod_cast (hcard.symm ▸ hC19)
        calc
          f w = (sel.card : ℝ) := hcount
          _ ≤ 2 * (rayPacking (π w) n : ℝ) := hreal
      have hrightcomp :
          ∫ w, (rayPacking (π w) n : ℝ) ∂Q = ∫ ω, (rayPacking ω n : ℝ) ∂P := by
        have hmeas := (hKint n).aestronglyMeasurable
        rw [← hπ.map_eq] at hmeas
        rw [← hπ.map_eq]
        exact (integral_map hπ.measurable.aemeasurable hmeas).symm
      have hmono := integral_mono_ae hfint (hKintQ.const_mul 2) hpath
      have hleft : (T.card : ℝ) * Q.real (E x₀) ≤
          2 * (∫ ω, (rayPacking ω n : ℝ) ∂P) := by
        rw [hsumInt, hsumConst] at hmono
        calc
          (T.card : ℝ) * Q.real (E x₀)
              ≤ ∫ w, 2 * (rayPacking (π w) n : ℝ) ∂Q := hmono
          _ = 2 * (∫ ω, (rayPacking ω n : ℝ) ∂P) := by
            rw [integral_const_mul, hrightcomp]
      have hdivnat : n < (2 * M) * (J + 1) := by
        dsimp [J]
        exact Nat.lt_mul_div_succ n (by omega)
      have hdivreal : (n : ℝ) < 2 * (M : ℝ) * ((J + 1 : ℕ) : ℝ) := by
        exact_mod_cast hdivnat
      have hnonneg : 0 ≤ Q.real (E x₀) := measureReal_nonneg
      have hcoeff : (n : ℝ) / (2 * (M : ℝ)) ≤ (T.card : ℝ) := by
        rw [show T.card = J + 1 by simp [T]]
        exact (div_le_iff₀ (by positivity)).2 (by nlinarith [hdivreal])
      calc
        (n : ℝ) / (2 * (M : ℝ)) * Q.real (E x₀)
            ≤ (T.card : ℝ) * Q.real (E x₀) := mul_le_mul_of_nonneg_right hcoeff hnonneg
        _ ≤ 2 * (∫ ω, (rayPacking ω n : ℝ) ∂P) := hleft
    have hMreal : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hlim : Tendsto (fun n : ℕ =>
        (∫ ω, (rayPacking ω n : ℝ) ∂P) / n) atTop (𝓝 0) := hC18.2
    have hevent : ∀ᶠ n : ℕ in atTop,
        (∫ ω, (rayPacking ω n : ℝ) ∂P) / n < Q.real (E x₀) / (4 * (M : ℝ)) := by
      have hpos : 0 < Q.real (E x₀) / (4 * (M : ℝ)) := div_pos hp (by positivity)
      exact hlim.eventually (isOpen_Iio.mem_nhds hpos)
    have hlarge : ∀ᶠ n : ℕ in atTop, 2 * R ≤ n ∧ 0 < n := by
      apply eventually_atTop.2
      refine ⟨max (2 * R) 1, ?_⟩
      intro n hn
      exact ⟨le_trans (le_max_left _ _) hn,
        lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)⟩
    have hcontr : ∀ᶠ n : ℕ in atTop, False := by
      filter_upwards [hevent, hlarge] with n hsmall hn
      rcases hn with ⟨hn, hnposN⟩
      have hest := hboundFor n hn
      have hprod : (n : ℝ) * Q.real (E x₀) ≤
          4 * (M : ℝ) * (∫ ω, (rayPacking ω n : ℝ) ∂P) := by
        have hden : 0 < 2 * (M : ℝ) := by positivity
        have hmuldiv : ((n : ℝ) * Q.real (E x₀)) / (2 * (M : ℝ)) ≤
            2 * (∫ ω, (rayPacking ω n : ℝ) ∂P) := by
          convert hest using 1
          field_simp [ne_of_gt hden]
        calc
          (n : ℝ) * Q.real (E x₀) ≤
              (2 * (∫ ω, (rayPacking ω n : ℝ) ∂P)) * (2 * (M : ℝ)) :=
            (div_le_iff₀ hden).mp hmuldiv
          _ = 4 * (M : ℝ) * (∫ ω, (rayPacking ω n : ℝ) ∂P) := by ring
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hnposN
      have hlow : Q.real (E x₀) / (4 * (M : ℝ)) ≤
          (∫ ω, (rayPacking ω n : ℝ) ∂P) / n := by
        apply (div_le_div_iff₀ (by positivity) hnpos).2
        nlinarith [hprod]
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 hcontr
    exact hN N le_rfl
  have hzero : Q (E x₀) = 0 := by
    have htoReal : (Q (E x₀)).toReal = 0 := by
      simpa [Measure.real] using hprob
    rw [ENNReal.toReal_eq_zero_iff] at htoReal
    rcases htoReal with hzero | htop
    · exact hzero
    · exact False.elim ((measure_ne_top Q (E x₀)) htop)
  have hnot : ∀ᵐ w ∂Q, w ∉ E x₀ := by
    rw [ae_iff]
    simp [hzero]
  filter_upwards [hgrid, hnot] with w hw hnot
  by_contra hdeg
  have hdeg' : 3 ≤ ((H w).neighborSet x₀).ncard := by omega
  exact hnot ((mem_branchEvent_iff_degree (w := w) (x := x₀) hw).mpr hdeg')

/-- **No single stationary bigeodesic**: under A2, for a primitive `ξ` and `η = Rot ξ`, a
`θ_η`-invariant law whose weight marginal is absolutely continuous with respect to `P`, carrying almost surely
either nothing or a single bigeodesic, carries almost surely nothing. -/
theorem ae_no_single_line {Ω : Type*} [MeasurableSpace Ω] (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {ξ : ℤ × ℤ} (hξ : IsPrimitiveVec ξ) {Q : Measure Ω} [IsProbabilityMeasure Q]
    {σ : Ω → Ω} (hσ : MeasurePreserving σ Q Q) {π : Ω → Config} (hπ : Measurable π)
    (hac : Q.map π ≪ P) (hπσ : ∀ w, π (σ w) = latticeShift (rotZ ξ) (π w))
    {L : Ω → Set (ℤ × ℤ)} (hLm : ∀ x, MeasurableSet {w | x ∈ L w})
    (hLcov : ∀ w x, x ∈ L (σ w) ↔ x + rotZ ξ ∈ L w)
    (hsingle : ∀ᵐ w ∂Q, L w = ∅ ∨ ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic (π w) ℓ ∧ L w = range ℓ) :
    ∀ᵐ w ∂Q, L w = ∅ := by
  have hvel := ae_velocity_of_single_line P hP hξ hσ hπ hac hπσ hLm hLcov hsingle
  obtain ⟨μ, hμ, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hη : toPlane (rotZ ξ) ≠ 0 := Shape.toPlane_ne_zero (RowVelocity.rotZ_ne_zero hξ)
  obtain ⟨hp, rp, hrp, hrpu⟩ := Assembly.exists_extreme_support μ hη
  obtain ⟨hm, rm, hrm, hrmu⟩ := Assembly.exists_extreme_support μ (neg_ne_zero.mpr hη)
  obtain ⟨Gp, hGp⟩ := PartA.extremePoints_supportSet_subset_slopeSet P hP μ hμ _ hp hrp
  obtain ⟨Gm, hGm⟩ := PartA.extremePoints_supportSet_subset_slopeSet P hP μ hμ _ hm hrm
  apply ae_single_line_empty_of_velocity P hP hξ hσ hπ hac hπσ hLm hLcov hvel μ hμ
    hGp hGm hrpu hrmu (PartA.ae_finite_ancestors P hP hGp.1)
    (PartA.ae_finite_ancestors P hP hGm.1)
  · intro ω hω H B hH hcoal hB
    exact (PartA.coalescing_family_busemann hω hH hcoal hB).2.2
  · intro α _ Q' _ S hS d hd hd0 havg
    exact PartA.ae_eq_zero_of_tendsto_average hS hd hd0 havg

end AhlbergHoffman.A2.PartC
