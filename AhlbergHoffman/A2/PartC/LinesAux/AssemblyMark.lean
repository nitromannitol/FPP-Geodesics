/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.LinesAux.AssemblyGeometry
public import AhlbergHoffman.A2.PartC.LinesAux.Velocity
public import Mathlib.Logic.Encodable.Basic

/-! # A measurable translation-invariant common axis for stationary successor lines -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Assembly

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_arrowPath {s : Ω → ℤ × ℤ → ℤ × ℤ}
    (hs : ∀ x, Measurable fun w => s w x) (x : ℤ × ℤ) (n : ℕ) :
    Measurable fun w => arrowPath (s w) x n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hm : Measurable (fun p : Ω × (ℤ × ℤ) => s p.1 p.2) :=
      measurable_from_prod_countable_left hs
    simp only [arrowPath_succ]
    exact (measurable_of_countable (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1 + p.2)).comp
      (ih.prodMk (hm.comp (measurable_id.prodMk ih)))

/-- The velocity limit at a root, with `limUnder`'s fixed default if the limit does not exist. -/
noncomputable def velocity (s : Ω → ℤ × ℤ → ℤ × ℤ) (w : Ω) (x : ℤ × ℤ) : Plane :=
  limUnder atTop (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (arrowPath (s w) x n))

theorem measurable_velocity {s : Ω → ℤ × ℤ → ℤ × ℤ}
    (hs : ∀ x, Measurable fun w => s w x) (x : ℤ × ℤ) :
    Measurable fun w => velocity s w x := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  have hp : Measurable (toPlane : ℤ × ℤ → Plane) := measurable_of_countable toPlane
  exact ((measurable_const (a := (n : ℝ)⁻¹)).fun_smul
    (hp.comp (measurable_arrowPath hs x n))).stronglyMeasurable

theorem measurableSet_occ_empty {occ : Ω → Set (ℤ × ℤ)}
    (hocc : ∀ x, MeasurableSet {w | x ∈ occ w}) : MeasurableSet {w | occ w = ∅} := by
  have he : {w | occ w = ∅} = ⋂ x, {w | x ∉ occ w} := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter, Set.eq_empty_iff_forall_notMem]
  rw [he]
  exact MeasurableSet.iInter fun x => (hocc x).compl

/-- A fixed enumeration, including every lattice vertex. -/
def vertex (n : ℕ) : ℤ × ℤ := (Encodable.decode n).getD 0

theorem vertex_surjective : Function.Surjective vertex :=
  Encodable.surjective_decode_getD (ℤ × ℤ) 0

omit [MeasurableSpace Ω] in
theorem exists_root_index (occ : Ω → Set (ℤ × ℤ)) (w : Ω) :
    ∃ n, vertex n ∈ occ w ∨ occ w = ∅ := by
  by_cases he : occ w = ∅
  · exact ⟨0, Or.inr he⟩
  · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 he
    obtain ⟨n, rfl⟩ := vertex_surjective x
    exact ⟨n, Or.inl hx⟩

/-- The first occupied vertex in the fixed enumeration, or its zeroth vertex when empty. -/
noncomputable def root (occ : Ω → Set (ℤ × ℤ)) (w : Ω) : ℤ × ℤ := by
  classical
  exact vertex (Nat.find (exists_root_index occ w))

theorem measurable_root {occ : Ω → Set (ℤ × ℤ)}
    (hocc : ∀ x, MeasurableSet {w | x ∈ occ w}) : Measurable (root occ) := by
  classical
  exact measurable_from_nat.comp (measurable_find (exists_root_index occ)
    (fun n => (hocc (vertex n)).union (measurableSet_occ_empty hocc)))

omit [MeasurableSpace Ω] in
theorem root_mem {occ : Ω → Set (ℤ × ℤ)} {w : Ω} (hw : occ w ≠ ∅) : root occ w ∈ occ w := by
  classical
  exact (Nat.find_spec (exists_root_index occ w)).resolve_right hw

/-- Read the common axis at the first occupied vertex, and return zero on empty configurations. -/
noncomputable def axisMark (occ : Ω → Set (ℤ × ℤ)) (s : Ω → ℤ × ℤ → ℤ × ℤ) (w : Ω) : Plane := by
  classical
  exact if occ w = ∅ then 0 else axis (velocity s w (root occ w))

theorem measurable_axisMark {occ : Ω → Set (ℤ × ℤ)} {s : Ω → ℤ × ℤ → ℤ × ℤ}
    (hocc : ∀ x, MeasurableSet {w | x ∈ occ w}) (hs : ∀ x, Measurable fun w => s w x) :
    Measurable (axisMark occ s) := by
  classical
  have hv : Measurable (fun p : Ω × (ℤ × ℤ) => velocity s p.1 p.2) :=
    measurable_from_prod_countable_left (measurable_velocity hs)
  have hr0 : Measurable (fun w : Ω => (w, root occ w)) :=
    measurable_id.prodMk (measurable_root hocc)
  have hr := hv.comp hr0
  have ha := measurable_axis.comp hr
  change Measurable (fun w => if occ w = ∅ then (0 : Plane) else
    axis (velocity s w (root occ w)))
  apply Measurable.ite (measurableSet_occ_empty hocc)
  · exact measurable_const
  · simpa only [Function.comp_def] using ha

omit [MeasurableSpace Ω] in
theorem axisMark_eq_zero_iff (occ : Ω → Set (ℤ × ℤ)) (s : Ω → ℤ × ℤ → ℤ × ℤ) (w : Ω) :
    axisMark occ s w = 0 ↔ occ w = ∅ := by
  classical
  by_cases hw : occ w = ∅
  · simp [axisMark, hw]
  · simp [axisMark, hw, axis_ne_zero]

/-- The almost-sure velocity theorem and planar separation give a measurable invariant axis.
All occupied vertices have nonzero velocities along that axis, on one common full event. -/
theorem exists_invariant_axis [StandardBorelSpace Ω] [Nonempty Ω]
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {Q : Measure Ω}
    [IsProbabilityMeasure Q] {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π) {occ : Ω → Set (ℤ × ℤ)} {s : Ω → ℤ × ℤ → ℤ × ℤ}
    (hocc : ∀ x, MeasurableSet {w | x ∈ occ w}) (hs : ∀ x, Measurable fun w => s w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, (x ∈ occ (τ z w) ↔ x + z ∈ occ w) ∧ s (τ z w) x = s w (x + z))
    (hline : ∀ᵐ w ∂Q, ∀ x ∈ occ w, x + s w x ∈ occ w ∧ (∃! y, y ∈ occ w ∧ y + s w y = x) ∧
      ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic (π w) ℓ ∧ ℓ 0 = x ∧ ∀ i, ℓ i ∈ occ w ∧ ℓ (i + 1) = ℓ i + s w (ℓ i)) :
    ∃ U : Ω → Plane, Measurable U ∧ (∀ z, U ∘ τ z =ᵐ[Q] U) ∧
      (∀ w, U w = 0 ↔ occ w = ∅) ∧
      ∀ᵐ w ∂Q, ∀ x ∈ occ w, ∃ c : ℝ, c ≠ 0 ∧
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (arrowPath (s w) x n)) atTop (𝓝 (c • U w)) := by
  classical
  let U := axisMark occ s
  have hv := ae_velocity_of_stationary_lines P hP hE hocc hs hcov hline
  have hgood : ∀ᵐ w ∂Q, ∀ x ∈ occ w,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (arrowPath (s w) x n)) atTop
        (𝓝 (velocity s w x)) ∧ velocity s w x ≠ 0 ∧ axis (velocity s w x) = U w := by
    filter_upwards [hv, hE.ae_factor (ae_isMetricConfig P hP)] with w hw hω
    have hraw : ∀ x ∈ occ w, ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic (π w) ℓ ∧ ℓ 0 = x ∧
        (∀ i, ℓ i ∈ occ w ∧ ℓ (i + 1) = ℓ i + s w (ℓ i)) ∧ velocity s w x ≠ 0 ∧
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ n)) atTop (𝓝 (velocity s w x)) ∧
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ (-(n : ℤ)))) atTop (𝓝 (-velocity s w x)) := by
      intro x hx
      obtain ⟨V, hV, ℓ, hℓ, h0, hf, hp, hm⟩ := hw x hx
      have har : ∀ n : ℕ, arrowPath (s w) x n = ℓ n := by
        intro n
        simpa only [h0, zero_add] using arrowPath_eq_line (s w) (fun i => (hf i).2) 0 n
      have hlim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (arrowPath (s w) x n))
          atTop (𝓝 V) := hp.congr fun n => by rw [har]
      have he : velocity s w x = V := hlim.limUnder_eq
      exact ⟨ℓ, hℓ, h0, hf, he.symm ▸ hV, he.symm ▸ hp, he.symm ▸ hm⟩
    intro x hx
    have hne : occ w ≠ ∅ := Set.nonempty_iff_ne_empty.1 ⟨x, hx⟩
    obtain ⟨ℓ, hℓ, h0, hf, hV, hp, hm⟩ := hraw x hx
    obtain ⟨ℓr, hℓr, hr0, hfr, hVr, hpr, hmr⟩ := hraw (root occ w) (root_mem hne)
    obtain ⟨c, hc, he⟩ := exists_smul_eq_of_successor_lines hω hℓr hℓ
      (fun i => (hfr i).2) (fun i => (hf i).2) hVr hV hpr hmr hp hm
    refine ⟨?_, hV, ?_⟩
    · apply hp.congr
      intro n
      rw [← h0, arrowPath_eq_line (s w) (fun i => (hf i).2), zero_add]
    · change axis (velocity s w x) = axisMark occ s w
      rw [axisMark, ite_eq_right hne, he, axis_smul hc]
  refine ⟨U, measurable_axisMark hocc hs, ?_, axisMark_eq_zero_iff occ s, ?_⟩
  · intro z
    filter_upwards [hgood, hE.ae_forall_act hgood, hcov] with w hw htw hc
    have hempty : occ (τ z w) = ∅ ↔ occ w = ∅ := by
      simp only [Set.eq_empty_iff_forall_notMem]
      constructor
      · intro he x hx
        exact he (x - z) ((hc z (x - z)).1.2 (by simpa only [sub_add_cancel] using hx))
      · intro he x hx
        exact he (x + z) ((hc z x).1.1 hx)
    by_cases he : occ (τ z w) = ∅
    · change axisMark occ s (τ z w) = axisMark occ s w
      rw [(axisMark_eq_zero_iff occ s _).2 he, (axisMark_eq_zero_iff occ s _).2 (hempty.1 he)]
    · let x := root occ (τ z w)
      have hx : x ∈ occ (τ z w) := root_mem he
      have hxz : x + z ∈ occ w := (hc z x).1.1 hx
      have ht := (htw z x hx).1
      have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have htrans : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (arrowPath (s w) (x + z) n))
          atTop (𝓝 (velocity s (τ z w) x)) := by
        have hh := ht.add (hi.smul_const (toPlane z))
        simpa only [zero_smul, add_zero, ← smul_add, ← R418.toPlane_add,
          arrowPath_translate (fun y => (hc z y).2)] using hh
      have hvx : velocity s (τ z w) x = velocity s w (x + z) :=
        tendsto_nhds_unique htrans (hw (x + z) hxz).1
      exact ((htw z x hx).2.2.symm.trans (congrArg axis hvx)).trans (hw (x + z) hxz).2.2
  · filter_upwards [hgood] with w hw x hx
    obtain ⟨c, hc, he⟩ := exists_smul_axis (hw x hx).2.1
    refine ⟨c, hc, ?_⟩
    rw [← (hw x hx).2.2, ← he]
    exact (hw x hx).1

end AhlbergHoffman.A2.PartC.Assembly
