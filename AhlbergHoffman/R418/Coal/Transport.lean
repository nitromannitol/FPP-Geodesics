/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Shield.Main
public import AhlbergHoffman.Infra.MassTransportAE
public import AhlbergHoffman.R418.Back

/-!
# Coalescence of the extremes: the mass-transport contradiction

`measure_protected_eq_zero`: a selected ray `G(x_*)` from `{s = N}` whose ancestors in `{s ≤ N}`
all lie in a box `D` is a null event.

Each vertex `w` sends one unit of mass to its least ancestor `z` (`w ∈ G(z)`) in the
lexicographic order of the frame coordinates `(s, t)`, if there is one (`IsLeastAnc`). The rule is
measurable and covariant and sends at most one unit, so by the mass-transport principle
every vertex receives finite mass almost surely. On the protected event, the ancestors of the
vertices of `G(x_*)` in `{s ≤ N}` lie in the finite box `D`, form an increasing family, and their
least element over all vertices of `G(x_*)` is eventually the least ancestor of every vertex of
`G(x_*)`; it receives infinite mass.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.R418.Coal

open Trap Three Shield

variable {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {F : Frame} {ω : Config} {P : Measure Config}

/-- `z` is the lexicographically least ancestor of `w`: `w ∈ G(z)`, and `(s, t)(z) ≤ (s, t)(z')`
for every ancestor `z'` of `w`. -/
def IsLeastAnc (F : Frame) (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ) (ω : Config) (w z : ℤ × ℤ) : Prop :=
  (∃ n, upper F μ ρ ω z n = w) ∧
    ∀ z', (∃ n, upper F μ ρ ω z' n = w) → toLex (F.R z) ≤ toLex (F.R z')

theorem IsLeastAnc.unique {w z z' : ℤ × ℤ} (h : IsLeastAnc F μ ρ ω w z)
    (h' : IsLeastAnc F μ ρ ω w z') : z = z' := by
  have h1 := h.2 z' h'.1
  have h2 := h'.2 z h.1
  exact F.injective (toLex.injective (le_antisymm h1 h2))

theorem isLeastAnc_envAct {B : Barriers μ ρ F} (hreg : Regular B ω) (v w z : ℤ × ℤ) :
    IsLeastAnc F μ ρ (envAct v ω) w z ↔ IsLeastAnc F μ ρ ω (w + v) (z + v) := by
  have hcov : ∀ x n, upper F μ ρ (envAct v ω) x n = upper F μ ρ ω (x + v) n - v :=
    fun x n => upper_envAct_apply hreg v x n
  have hanc : ∀ x, (∃ n, upper F μ ρ (envAct v ω) x n = w) ↔
      ∃ n, upper F μ ρ ω (x + v) n = w + v := fun x => by
    simp only [hcov, sub_eq_iff_eq_add]
  have hkey : ∀ x y : ℤ × ℤ, toLex (F.R x) ≤ toLex (F.R y) ↔
      toLex (F.R (x + v)) ≤ toLex (F.R (y + v)) := by
    intro x y
    simp only [map_add, Prod.Lex.toLex_le_toLex, Prod.fst_add, Prod.snd_add, add_lt_add_iff_right,
      add_left_inj, add_le_add_iff_right]
  unfold IsLeastAnc
  rw [hanc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun z' hz' => ?_⟩
    have := h2 (z' - v) (by rw [hanc]; simpa using hz')
    rw [hkey] at this
    simpa using this
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun z' hz' => (hkey z z').2 (h2 _ ((hanc z').1 hz'))⟩

theorem nullMeasurableSet_isLeastAnc [IsProbabilityMeasure P] {B : Barriers μ ρ F}
    (hreg : ∀ᵐ ω ∂P, Regular B ω) (w z : ℤ × ℤ) :
    NullMeasurableSet {ω | IsLeastAnc F μ ρ ω w z} P := by
  have hanc : ∀ x, NullMeasurableSet {ω | ∃ n, upper F μ ρ ω x n = w} P := fun x => by
    have : {ω | ∃ n, upper F μ ρ ω x n = w} = ⋃ n, {ω | upper F μ ρ ω x n = w} := by
      ext; simp
    rw [this]; exact NullMeasurableSet.iUnion fun n => nullMeasurableSet_upper_eq hreg x n w
  have : {ω | IsLeastAnc F μ ρ ω w z} = {ω | ∃ n, upper F μ ρ ω z n = w} ∩
      ⋂ z', ({ω | ∃ n, upper F μ ρ ω z' n = w}ᶜ ∪ {_ω | toLex (F.R z) ≤ toLex (F.R z')}) := by
    ext ω
    simp only [IsLeastAnc, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    exact and_congr_right fun _ => forall_congr' fun z' => imp_iff_not_or
  rw [this]
  exact (hanc z).inter (NullMeasurableSet.iInter fun z' =>
    (hanc z').compl.union (MeasurableSet.const _).nullMeasurableSet)

/-- **The mass-transport bound**: almost surely every vertex is the least ancestor of finitely
many vertices. -/
theorem ae_finite_isLeastAnc [IsProbabilityMeasure P] (hP : AssumptionA1 P) {B : Barriers μ ρ F}
    (hreg : ∀ᵐ ω ∂P, Regular B ω) :
    ∀ᵐ ω ∂P, ∀ z, {w | IsLeastAnc F μ ρ ω w z}.Finite := by
  classical
  obtain ⟨F₀, hF₀, hiid, -, -⟩ := hP
  have hE := isStationaryExtension_self hiid
  set m : Config → ℤ × ℤ → ℤ × ℤ → ℝ≥0∞ := fun ω w z => if IsLeastAnc F μ ρ ω w z then 1 else 0
  have hm : ∀ w z, AEMeasurable (fun ω => m ω w z) P := fun w z =>
    (aemeasurable_indicator_const_iff (s := {ω | IsLeastAnc F μ ρ ω w z}) (1 : ℝ≥0∞)).2
      (nullMeasurableSet_isLeastAnc hreg w z) |>.congr (Eventually.of_forall fun ω => by
        simp [m, Set.indicator])
  have hcov : ∀ v w z, ∀ᵐ ω ∂P, m (envAct v ω) w z = m ω (w + v) (z + v) := by
    intro v w z
    filter_upwards [hreg] with ω hω
    simp only [m, isLeastAnc_envAct hω]
  have hout : ∀ᵐ ω ∂P, ∑' z, m ω 0 z ≤ 1 := by
    refine Eventually.of_forall fun ω => ?_
    rw [show (∑' z, m ω 0 z) = ({z | IsLeastAnc F μ ρ ω 0 z}.encard : ℝ≥0∞) from
      Back.tsum_ite_one_eq_encard _]
    have hsub : {z | IsLeastAnc F μ ρ ω 0 z}.Subsingleton := fun z hz z' hz' => hz.unique hz'
    exact_mod_cast Set.encard_le_one_iff_subsingleton.2 hsub
  obtain ⟨-, hin⟩ := MassTransport.ae_forall_tsum_in_lt_top_ae (τ := envAct) (m := m)
    (fun v => hE.measurePreserving_act v) hm hcov hout
  filter_upwards [hin] with ω hω z
  have := hω z
  rw [show (∑' w, m ω w z) = ({w | IsLeastAnc F μ ρ ω w z}.encard : ℝ≥0∞) from
    Back.tsum_ite_one_eq_encard _] at this
  exact Set.encard_ne_top_iff.1 (by simpa using this.ne)

/-- **No protected ray.** -/
theorem measure_protected_eq_zero [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    {B : Barriers μ ρ F} (hreg : ∀ᵐ ω ∂P, Regular B ω) (N R : ℤ) (xs : ℤ × ℤ)
    (hxs : (F.R xs).1 = N) :
    P {ω | Regular B ω ∧ ∀ z, ¬ (0 ≤ (F.R z).1 ∧ |(F.R z).2| ≤ R) → (F.R z).1 ≤ N →
      Disj (upper F μ ρ ω z) (upper F μ ρ ω xs)} = 0 := by
  classical
  refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (ae_finite_isLeastAnc hP hreg))
  obtain ⟨hr, hprot⟩ := hω
  simp only [mem_ofPred_eq, not_forall]
  set X := upper F μ ρ ω xs
  have hX := isTop_upper hr xs
  -- ancestors in `{s ≤ N}` of the vertices of `X` lie in the box
  set U := {z : ℤ × ℤ | (∃ k n, upper F μ ρ ω z n = X k) ∧ (F.R z).1 ≤ N}
  have hUD : U ⊆ F.R.symm '' (Icc 0 N ×ˢ Icc (-R) R) := by
    rintro z ⟨⟨k, n, hkn⟩, hzN⟩
    by_contra hz
    have hzD : ¬ (0 ≤ (F.R z).1 ∧ |(F.R z).2| ≤ R) := by
      rintro ⟨h1, h2⟩
      exact hz ⟨F.R z, ⟨⟨h1, hzN⟩, abs_le.1 h2⟩, by simp⟩
    exact hprot z hzD hzN n k hkn
  have hUfin : U.Finite := ((finite_Icc _ _).prod (finite_Icc _ _)).image _ |>.subset hUD
  have hxsU : xs ∈ U := ⟨⟨0, 0, rfl⟩, hxs.le⟩
  -- the least element of all these ancestors
  obtain ⟨zs, hzsU, hzsmin⟩ := Set.Finite.exists_minimalFor (fun z => toLex (F.R z)) U hUfin
    ⟨xs, hxsU⟩
  obtain ⟨⟨k₁, n₁, hk₁⟩, hzsN⟩ := hzsU
  -- from `k₁` on, `zs` is the least ancestor of `X k`
  have hleast : ∀ k, k₁ ≤ k → IsLeastAnc F μ ρ ω (X k) zs := by
    intro k hk
    refine ⟨⟨n₁ + (k - k₁), ?_⟩, fun z' ⟨n', hn'⟩ => ?_⟩
    · rw [upper_coal hr hk₁ (k - k₁)]; congr 1; omega
    · by_cases hz'N : (F.R z').1 ≤ N
      · have hz'U : z' ∈ U := ⟨⟨k, n', hn'⟩, hz'N⟩
        rcases le_total (toLex (F.R zs)) (toLex (F.R z')) with h | h
        · exact h
        · exact hzsmin hz'U h
      · rw [Prod.Lex.toLex_le_toLex]
        left; omega
  have hinj : Function.Injective X := isRay_injective_of_pos hr.pos hX.1.1.2
  refine ⟨zs, fun hfin => ?_⟩
  have : (Ici k₁).Infinite := Set.Ici_infinite k₁
  exact (this.image hinj.injOn).mono (by
    rintro w ⟨k, hk, rfl⟩
    exact hleast k hk) |> fun h => h hfin

end AhlbergHoffman.R418.Coal
