/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.CutAux
public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.A2.PartA.CompareAux
public import AhlbergHoffman.A2.PartA.CompareAuxCone
public import AhlbergHoffman.A2.PartA.NonAlternationAuxLines
public import AhlbergHoffman.Infra.Planar.TreeOrder
public import AhlbergHoffman.A2.Core.Stationary
public import AhlbergHoffman.R418.Deductions.Basic

/-!
# Endpoint slopes, reference construction: narrow first-hit gaps

The first-hit estimate for a stationary compatible arrow field, with axial and diagonal normal
coordinates.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

private theorem normalCoord_step_bound (n : ℤ × ℤ) (hn : n ∈ eightNormals)
    {x y : ℤ × ℤ} (hxy : Planar.squareLattice.Adj x y) :
    |normalCoord n y - normalCoord n x| ≤ 1 := by
  have hadj := Planar.adj_iff_exists_unitVec.mp hxy
  obtain ⟨i, rfl⟩ := hadj
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    fin_cases i <;> simp [normalCoord, Planar.unitVec]

private theorem transverseCoord_step_bound (n : ℤ × ℤ) (hn : n ∈ eightNormals)
    {x y : ℤ × ℤ} (hxy : Planar.squareLattice.Adj x y) :
    |transverseCoord n y - transverseCoord n x| ≤ 1 := by
  have hrot : (-n.2, n.1) ∈ eightNormals := by
    simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn ⊢
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  simpa only [transverseCoord, normalCoord] using
    (normalCoord_step_bound (-n.2, n.1) hrot hxy)

private theorem adj_sub {x y : ℤ × ℤ} (hxy : Planar.squareLattice.Adj x y) :
    Planar.squareLattice.Adj (0, 0) (y - x) := by
  rw [Planar.squareLattice_adj_iff] at hxy ⊢
  rcases hxy with h | h | h | h <;> simp only [Prod.fst_sub, Prod.snd_sub] at * <;> omega

private theorem normal_step_from_positive_transverse (n : ℤ × ℤ) (hn : n ∈ eightNormals)
    {z : ℤ × ℤ} (hz : Planar.squareLattice.Adj (0, 0) z)
    (ht : transverseCoord n z = 1) :
    normalCoord n z = cutThickness n ∨ normalCoord n z = -cutThickness n := by
  have hu := Planar.adj_iff_exists_unitVec.mp hz
  obtain ⟨i, rfl⟩ := hu
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases i <;>
    simp [normalCoord, transverseCoord, cutThickness, Planar.unitVec] at *

private theorem cut_transverse_step
    (n : ℤ × ℤ) (hn : n ∈ eightNormals)
    (c : ℤ → ℤ → ℤ × ℤ) (ell : ℤ)
    (hell : 1 ≤ ell ∧ ell ≤ 2)
    (hperiod : ∀ m j, c m (j + ell) = c m j + (-n.2, n.1))
    (hdistance : ∀ m i j, i ≤ j →
      |(c m j).1 - (c m i).1| + |(c m j).2 - (c m i).2| = j - i)
    (hline : ∀ m, Planar.IsLine Planar.squareLattice (c m)) :
    ∀ m j, transverseCoord n (c m (j + 1)) - transverseCoord n (c m j) = 1 := by
  have hellnorm : ell = |n.1| + |n.2| := by
    have h := hdistance 0 0 ell (by omega)
    have hp := hperiod 0 0
    have hp' : c 0 ell = c 0 0 + (-n.2, n.1) := by simpa using hp
    rw [hp'] at h
    simp only [Prod.fst_add, Prod.snd_add] at h
    have hx : (c 0 0).1 + -n.2 - (c 0 0).1 = -n.2 := by ring
    have hy : (c 0 0).2 + n.1 - (c 0 0).2 = n.1 := by ring
    rw [hx, hy, abs_neg] at h
    simpa only [add_comm, sub_zero] using h.symm
  have hquad : |n.1| + |n.2| = n.1 * n.1 + n.2 * n.2 := by
    simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hellq : ell = n.1 * n.1 + n.2 * n.2 := hellnorm.trans hquad
  intro m j
  have hperiodT : transverseCoord n (c m (j + ell)) - transverseCoord n (c m j) = ell := by
    rw [hperiod m j]
    simp only [Prod.fst_add, Prod.snd_add, transverseCoord]
    rw [hellq]
    ring
  have hstep (k : ℤ) :
      |transverseCoord n (c m (k + 1)) - transverseCoord n (c m k)| ≤ 1 :=
    transverseCoord_step_bound n hn ((hline m).adj k)
  rcases (show ell = 1 ∨ ell = 2 by omega) with he | he
  · subst ell
    have hnabs : |n.1| + |n.2| = 1 := by omega
    rw [hnabs] at hperiodT
    omega
  · subst ell
    have hnabs : |n.1| + |n.2| = 2 := by omega
    rw [hnabs] at hperiodT
    have h01 := hstep j
    have h12 := hstep (j + 1)
    have h12' : |transverseCoord n (c m (j + 2)) -
        transverseCoord n (c m (j + 1))| ≤ 1 := by
      simpa only [show j + 1 + 1 = j + 2 by omega] using h12
    have hsum :
        (transverseCoord n (c m (j + 1)) - transverseCoord n (c m j)) +
          (transverseCoord n (c m (j + 2)) - transverseCoord n (c m (j + 1))) = 2 := by
      calc
        _ = transverseCoord n (c m (j + 2)) - transverseCoord n (c m j) := by ring
        _ = 2 := by simpa only [show j + 1 + 1 = j + 2 by omega] using hperiodT
    rw [abs_le] at h01 h12'
    omega

private theorem cut_transverse_coord
    (n : ℤ × ℤ) (c : ℤ → ℤ → ℤ × ℤ) (hstep : ∀ m j,
      transverseCoord n (c m (j + 1)) - transverseCoord n (c m j) = 1)
    (m j : ℤ) :
    transverseCoord n (c m j) = transverseCoord n (c m 0) + j := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    have hs := hstep m (j : ℤ)
    calc
      transverseCoord n (c m ((j + 1 : ℕ) : ℤ)) =
          transverseCoord n (c m (j : ℤ)) + 1 := by
            have hi : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by simp
            rw [hi]
            omega
      _ = transverseCoord n (c m 0) + (j : ℤ) + 1 := by rw [ih]
      _ = transverseCoord n (c m 0) + ((j + 1 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
  | pred j ih =>
    have hs := hstep m (-(j : ℤ) - 1)
    rw [show -(j : ℤ) - 1 + 1 = -(j : ℤ) by omega] at hs
    calc
      transverseCoord n (c m (-(j : ℤ) - 1)) =
          transverseCoord n (c m (-(j : ℤ))) - 1 := by linarith
      _ = transverseCoord n (c m 0) + (-(j : ℤ)) - 1 := by rw [ih]
      _ = transverseCoord n (c m 0) + (-(j : ℤ) - 1) := by ring

private theorem abs_two_mul (z : ℤ) : |z| + |z| = |2 * z| := by
  rw [abs_mul]
  norm_num
  ring

private theorem abs_neg_pair (z : ℤ) : |z| + |-z| = |2 * z| := by
  rw [abs_neg]
  exact abs_two_mul z

private theorem l1_eq_abs_transverse_of_normal_eq (n x y : ℤ × ℤ)
    (hn : n ∈ eightNormals) (hxy : normalCoord n x = normalCoord n y) :
    |y.1 - x.1| + |y.2 - x.2| = |transverseCoord n y - transverseCoord n x| := by
  let a : ℤ := y.1 - x.1
  let b : ℤ := y.2 - x.2
  have hnorm : n.1 * a + n.2 * b = 0 := by
    change n.1 * x.1 + n.2 * x.2 = n.1 * y.1 + n.2 * y.2 at hxy
    dsimp [a, b]
    calc
      n.1 * (y.1 - x.1) + n.2 * (y.2 - x.2) =
          (n.1 * y.1 + n.2 * y.2) - (n.1 * x.1 + n.2 * x.2) := by ring
      _ = 0 := by rw [← hxy]; ring
  have htrans : transverseCoord n y - transverseCoord n x = -n.2 * a + n.1 * b := by
    dsimp [a, b, transverseCoord]
    ring
  rw [show |y.1 - x.1| + |y.2 - x.2| = |a| + |b| by rfl, htrans]
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num at hnorm ⊢
    have ha : a = 0 := by omega
    rw [ha]
  · norm_num at hnorm ⊢
    have hb : b = 0 := by omega
    rw [hb]
  · norm_num at hnorm ⊢
    have ha : a = 0 := by omega
    rw [ha]
  · norm_num at hnorm ⊢
    have hb : b = 0 := by omega
    rw [hb]
  · norm_num at hnorm ⊢
    have hb : b = -a := by omega
    rw [hb]
    calc
      |a| + |-a| = |2 * a| := abs_neg_pair a
      _ = |-a + -a| := by rw [show -a + -a = -(2 * a) by ring, abs_neg]
  · norm_num at hnorm ⊢
    have hb : b = a := by omega
    rw [hb]
    calc
      |a| + |a| = |2 * a| := abs_two_mul a
      _ = |a + a| := by congr 1; ring
  · norm_num at hnorm ⊢
    have hb : b = a := by omega
    rw [hb]
    calc
      |a| + |a| = |2 * a| := abs_two_mul a
      _ = |-a - a| := by rw [show -a - a = -(2 * a) by ring, abs_neg]
  · norm_num at hnorm ⊢
    have hb : b = -a := by omega
    rw [hb]
    calc
      |a| + |-a| = |2 * a| := abs_neg_pair a
      _ = |a - -a| := by congr 1; ring

private theorem local_left_turn
    (n : ℤ × ℤ) (hn : n ∈ eightNormals) (u v p : ℤ × ℤ)
    (hu : Planar.squareLattice.Adj (0, 0) u)
    (hv : Planar.squareLattice.Adj (0, 0) v)
    (hp : Planar.squareLattice.Adj (0, 0) p)
    (htu : transverseCoord n u = 1) (htv : transverseCoord n v = 1)
    (hnu : normalCoord n u = cutThickness n)
    (hnv : normalCoord n v = -cutThickness n)
    (hnp : normalCoord n p = 1) :
    Planar.CcwSBtw p v (-u) := by
  have unit (z : ℤ × ℤ) (hz : Planar.squareLattice.Adj (0, 0) z) :
      ∃ i : Fin 4, z = Planar.unitVec i := by
    rcases Planar.adj_iff_exists_unitVec.mp hz with ⟨i, hi⟩
    exact ⟨i, by simpa [Prod.add_def] using hi⟩
  obtain ⟨i, rfl⟩ := unit u hu
  obtain ⟨j, rfl⟩ := unit v hv
  obtain ⟨k, rfl⟩ := unit p hp
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    clear hu hv hp
    revert htu htv hnu hnv hnp
    revert i j k
    decide

private theorem local_right_turn
    (n : ℤ × ℤ) (hn : n ∈ eightNormals) (u v p : ℤ × ℤ)
    (hu : Planar.squareLattice.Adj (0, 0) u)
    (hv : Planar.squareLattice.Adj (0, 0) v)
    (hp : Planar.squareLattice.Adj (0, 0) p)
    (htu : transverseCoord n u = 1) (htv : transverseCoord n v = 1)
    (hnu : normalCoord n u = -cutThickness n)
    (hnv : normalCoord n v = cutThickness n)
    (hnp : normalCoord n p = 1) :
    Planar.CcwSBtw (-p) (-u) v := by
  have unit (z : ℤ × ℤ) (hz : Planar.squareLattice.Adj (0, 0) z) :
      ∃ i : Fin 4, z = Planar.unitVec i := by
    rcases Planar.adj_iff_exists_unitVec.mp hz with ⟨i, hi⟩
    exact ⟨i, by simpa [Prod.add_def] using hi⟩
  obtain ⟨i, rfl⟩ := unit u hu
  obtain ⟨j, rfl⟩ := unit v hv
  obtain ⟨k, rfl⟩ := unit p hp
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    clear hu hv hp
    revert htu htv hnu hnv hnp
    revert i j k
    decide

private theorem seq_ivt_normal {n : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hstep : ∀ k, |normalCoord n (g (k + 1)) - normalCoord n (g k)| ≤ 1)
    {i j : ℕ} (hij : i ≤ j) {m : ℤ}
    (hi : normalCoord n (g i) ≤ m) (hj : m ≤ normalCoord n (g j)) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ normalCoord n (g k) = m := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨i, le_rfl, le_rfl, le_antisymm hi hj⟩
  | succ j hij ih =>
    by_cases h : m ≤ normalCoord n (g j)
    · obtain ⟨k, hik, hkj, hk⟩ := ih h
      exact ⟨k, hik, by omega, hk⟩
    · have hs := hstep j
      have hn : normalCoord n (g (j + 1)) = normalCoord n (g j) + 1 := by
        rw [abs_le] at hs
        omega
      exact ⟨j + 1, by omega, le_rfl, by omega⟩

private theorem exists_hit_normal {n : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hstep : ∀ k, |normalCoord n (g (k + 1)) - normalCoord n (g k)| ≤ 1)
    (htend : Tendsto (fun k => normalCoord n (g k)) atTop atTop)
    {m : ℤ} (hroot : normalCoord n (g 0) ≤ m) :
    ∃ k, normalCoord n (g k) = m := by
  obtain ⟨j, hj⟩ := (tendsto_atTop.1 htend m).exists_forall_of_atTop
  obtain ⟨k, -, -, hk⟩ := seq_ivt_normal hstep (Nat.zero_le j) hroot (hj j le_rfl)
  exact ⟨k, hk⟩

private theorem hit_normal_spec {n : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hstep : ∀ k, |normalCoord n (g (k + 1)) - normalCoord n (g k)| ≤ 1)
    (htend : Tendsto (fun k => normalCoord n (g k)) atTop atTop)
    {m : ℤ} (hroot : normalCoord n (g 0) ≤ m) :
    ∃ k, g (sInf {j : ℕ | normalCoord n (g j) = m}) = g k ∧
      normalCoord n (g k) = m ∧
      ∀ j < k, normalCoord n (g j) < m := by
  have hne : {j : ℕ | normalCoord n (g j) = m}.Nonempty := exists_hit_normal hstep htend hroot
  let k := sInf {j : ℕ | normalCoord n (g j) = m}
  have hmem : normalCoord n (g k) = m := Nat.sInf_mem hne
  refine ⟨k, rfl, hmem, ?_⟩
  intro j hj
  by_contra hlt
  have hmj : m ≤ normalCoord n (g j) := by omega
  obtain ⟨i, -, hi, hmi⟩ := seq_ivt_normal hstep (Nat.zero_le j) hroot hmj
  exact Nat.notMem_of_lt_sInf (lt_of_le_of_lt hi hj) hmi

private theorem normal_tendsto_of_good_ray
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm)
    {Q : Measure Ω} {τ : Z2 → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π)
    (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r)
    {d : Ω → Z2 → Z2} (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x)
    (hdir : ∀ᵐ w ∂Q, ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ r)
    (n : Z2)
    (hcone : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) :
    ∀ᵐ w ∂Q, ∀ x, Tendsto
      (fun k => normalCoord n (arrowPath (d w) x k)) atTop atTop := by
  have hmetric : ∀ᵐ w ∂Q, IsMetricConfig (π w) :=
    hE.ae_factor (AhlbergHoffman.A2.ae_isMetricConfig P hP)
  filter_upwards [hmetric, hgeo, hdir] with w hw hgw hdw x
  have hDirected := R418.Deductions.isDirectedIn_of_dir_subset
    (R418.Deductions.tendsto_cofinite_of_isRay hw.1 (hgw x).2) (hdw x)
  have ht := tendsto_linear_atTop_of_directed (Convex.isCompact_contactArc r)
    (Convex.IsSupporting.contactArc_nonempty hr) hDirected
    (R418.linearOfPair (n.1 : ℝ) (n.2 : ℝ)) (fun u hu => by
      simpa only [R418.linearOfPair_apply] using hcone u hu)
  apply (tendsto_intCast_atTop_iff (R := ℝ)).mp
  simpa only [R418.linearOfPair_toPlane, Int.cast_add, Int.cast_mul, normalCoord] using ht

private theorem abs_coord_le_plane_norm (z : Plane) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  have hsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    simpa using EuclideanSpace.real_norm_sq_eq z
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  have hi : (z i) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [hsq]
    fin_cases i <;> simp <;> positivity
  exact abs_le_of_sq_le_sq hi hn

private theorem normalCoord_add (n x y : Z2) :
    normalCoord n (x + y) = normalCoord n x + normalCoord n y := by
  simp only [normalCoord, Prod.fst_add, Prod.snd_add]
  ring

private theorem transverseCoord_add (n x y : Z2) :
    transverseCoord n (x + y) = transverseCoord n x + transverseCoord n y := by
  simp only [transverseCoord, Prod.fst_add, Prod.snd_add]
  ring

private theorem normalCoord_sub (n x y : Z2) :
    normalCoord n (x - y) = normalCoord n x - normalCoord n y := by
  simp only [normalCoord, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem transverseCoord_sub (n x y : Z2) :
    transverseCoord n (x - y) = transverseCoord n x - transverseCoord n y := by
  simp only [transverseCoord, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem transverse_bound_of_directed
    {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r)
    (n : Z2) (hn : n ∈ eightNormals)
    (hcone : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ → Z2,
      R418.IsDirectedIn (contactArc μ r) g → ∀ᶠ k : ℕ in atTop,
      |((transverseCoord n (g k) : ℤ) : ℝ)| ≤ C * (normalCoord n (g k) : ℝ) := by
  let N : Plane →L[ℝ] ℝ := R418.linearOfPair (n.1 : ℝ) (n.2 : ℝ)
  obtain ⟨u₀, hu₀, hmin⟩ := (Convex.isCompact_contactArc r).exists_isMinOn
    (Convex.IsSupporting.contactArc_nonempty hr) N.continuous.continuousOn
  have hδ : 0 < N u₀ := hcone u₀ hu₀
  let C : ℝ := 4 / N u₀
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hnear : {u : Plane | N u₀ / 2 < N u} ∈ 𝓝ˢ (contactArc μ r) := by
    refine (isOpen_lt continuous_const N.continuous).mem_nhdsSet.mpr ?_
    intro u hu
    exact lt_of_lt_of_le (half_lt_self (hcone u₀ hu₀)) (hmin hu)
  intro g hg
  filter_upwards [hg.2 hnear, hg.1.eventually (Filter.eventually_cofinite_ne 0)] with k hk hne
  have hnorm : ‖AhlbergHoffman.toPlane (g k)‖ ≠ 0 := by
    intro hzero
    apply hne
    apply Prod.ext
    · have h := congrArg (fun z : Plane => z 0) (norm_eq_zero.mp hzero)
      simpa [AhlbergHoffman.toPlane] using h
    · have h := congrArg (fun z : Plane => z 1) (norm_eq_zero.mp hzero)
      simpa [AhlbergHoffman.toPlane] using h
  have hunit : ‖AhlbergHoffman.unitDir (g k)‖ = 1 :=
    AhlbergHoffman.R418.Sector.norm_unitDir hne
  have hNunit : N (AhlbergHoffman.unitDir (g k)) > N u₀ / 2 := by
    change AhlbergHoffman.unitDir (g k) ∈ {u : Plane | N u₀ / 2 < N u} at hk
    exact hk
  have habscoord (i : Fin 2) : |(AhlbergHoffman.unitDir (g k)) i| ≤ 1 := by
    have hi := abs_coord_le_plane_norm (AhlbergHoffman.unitDir (g k)) i
    simpa [hunit] using hi
  have htnorm : |((transverseCoord n (g k) : ℤ) : ℝ)| ≤ 2 * ‖AhlbergHoffman.toPlane (g k)‖ := by
    have h1 := habscoord 0
    have h2 := habscoord 1
    have hnt : (transverseCoord n (g k) : ℝ) =
        (-(n.2 : ℝ)) * (AhlbergHoffman.toPlane (g k)) 0 + (n.1 : ℝ) * (AhlbergHoffman.toPlane (g k)) 1 := by
      simp [transverseCoord, AhlbergHoffman.toPlane]
    rw [hnt]
    have hn1 : |(n.1 : ℝ)| ≤ 1 := by
      simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hn2 : |(n.2 : ℝ)| ≤ 1 := by
      simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hc1 : |(AhlbergHoffman.toPlane (g k)) 0| ≤ ‖AhlbergHoffman.toPlane (g k)‖ := by
      exact abs_coord_le_plane_norm (AhlbergHoffman.toPlane (g k)) 0
    have hc2 : |(AhlbergHoffman.toPlane (g k)) 1| ≤ ‖AhlbergHoffman.toPlane (g k)‖ := by
      exact abs_coord_le_plane_norm (AhlbergHoffman.toPlane (g k)) 1
    have hterm₁ : |-(n.2 : ℝ) * (AhlbergHoffman.toPlane (g k)) 0| ≤ ‖AhlbergHoffman.toPlane (g k)‖ := by
      rw [abs_mul, abs_neg]
      nlinarith [mul_le_mul hn2 hc1 (abs_nonneg _) (by norm_num)]
    have hterm₂ : |(n.1 : ℝ) * (AhlbergHoffman.toPlane (g k)) 1| ≤ ‖AhlbergHoffman.toPlane (g k)‖ := by
      rw [abs_mul]
      nlinarith [mul_le_mul hn1 hc2 (abs_nonneg _) (by norm_num)]
    calc
      |-(n.2 : ℝ) * (AhlbergHoffman.toPlane (g k)) 0 + (n.1 : ℝ) * (AhlbergHoffman.toPlane (g k)) 1|
          ≤ |-(n.2 : ℝ) * (AhlbergHoffman.toPlane (g k)) 0| +
              |(n.1 : ℝ) * (AhlbergHoffman.toPlane (g k)) 1| := abs_add_le _ _
      _ ≤ 2 * ‖AhlbergHoffman.toPlane (g k)‖ := by linarith
  have hNcoord : (N (AhlbergHoffman.unitDir (g k))) * ‖AhlbergHoffman.toPlane (g k)‖ =
      (normalCoord n (g k) : ℝ) := by
    rw [AhlbergHoffman.unitDir, map_smul, smul_eq_mul]
    simp [N, R418.linearOfPair_toPlane, normalCoord]
    field_simp
  have hbound : 2 * ‖AhlbergHoffman.toPlane (g k)‖ ≤ C * (normalCoord n (g k) : ℝ) := by
    have hfac : 2 ≤ C * N (AhlbergHoffman.unitDir (g k)) := by
      calc
        2 = (2 * N u₀) / N u₀ := by field_simp [ne_of_gt hδ]
        _ ≤ (4 * N (AhlbergHoffman.unitDir (g k))) / N u₀ := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hδ)
          nlinarith [hNunit]
        _ = C * N (AhlbergHoffman.unitDir (g k)) := by dsimp [C]; ring
    calc
      2 * ‖AhlbergHoffman.toPlane (g k)‖ ≤
          (C * N (AhlbergHoffman.unitDir (g k))) * ‖AhlbergHoffman.toPlane (g k)‖ :=
        mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
      _ = C * (N (AhlbergHoffman.unitDir (g k)) * ‖AhlbergHoffman.toPlane (g k)‖) := by ring
      _ = C * (normalCoord n (g k) : ℝ) := by rw [hNcoord]
  exact htnorm.trans hbound

private theorem cut_mem_band
    (n : Z2) (c : ℤ → ℤ → Z2)
    (hrange : ∀ m, Set.range (c m) =
      {z | m ≤ normalCoord n z ∧ normalCoord n z ≤ m + cutThickness n})
    (m j : ℤ) :
    m ≤ normalCoord n (c m j) ∧ normalCoord n (c m j) ≤ m + cutThickness n := by
  have hmem : c m j ∈ Set.range (c m) := ⟨j, rfl⟩
  rw [hrange m] at hmem
  exact hmem

private theorem cut_normal_step_cases
    (n : Z2) (hn : n ∈ eightNormals) (c : ℤ → ℤ → Z2)
    (hline : ∀ m, Planar.IsLine Planar.squareLattice (c m))
    (hstep : ∀ m j, transverseCoord n (c m (j + 1)) - transverseCoord n (c m j) = 1)
    (m j : ℤ) :
    normalCoord n (c m (j + 1)) - normalCoord n (c m j) = cutThickness n ∨
      normalCoord n (c m (j + 1)) - normalCoord n (c m j) = -cutThickness n := by
  have hz : Planar.squareLattice.Adj (0, 0) (c m (j + 1) - c m j) :=
    adj_sub ((hline m).adj j)
  have ht : transverseCoord n (c m (j + 1) - c m j) = 1 := by
    calc
      transverseCoord n (c m (j + 1) - c m j) =
          transverseCoord n (c m (j + 1)) - transverseCoord n (c m j) := by
            dsimp [transverseCoord]
            ring
      _ = 1 := hstep m j
  have hnorm := normal_step_from_positive_transverse n hn hz ht
  have hlin : normalCoord n (c m (j + 1) - c m j) =
      normalCoord n (c m (j + 1)) - normalCoord n (c m j) := by
    dsimp [normalCoord]
    ring
  rw [hlin] at hnorm
  exact hnorm

private theorem cut_normal_step_of_start_lower
    (n : Z2) (hn : n ∈ eightNormals) (c : ℤ → ℤ → Z2)
    (hline : ∀ m, Planar.IsLine Planar.squareLattice (c m))
    (hrange : ∀ m, Set.range (c m) =
      {z | m ≤ normalCoord n z ∧ normalCoord n z ≤ m + cutThickness n})
    (hstep : ∀ m j, transverseCoord n (c m (j + 1)) - transverseCoord n (c m j) = 1)
    (m j : ℤ) (hj : normalCoord n (c m j) = m) :
    normalCoord n (c m (j + 1)) - normalCoord n (c m j) = cutThickness n := by
  have hband := cut_mem_band n c hrange m (j + 1)
  have hth : 0 ≤ cutThickness n := by
    simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cutThickness]
  rcases cut_normal_step_cases n hn c hline hstep m j with h | h <;> omega

private theorem cut_normal_step_of_end_lower
    (n : Z2) (hn : n ∈ eightNormals) (c : ℤ → ℤ → Z2)
    (hline : ∀ m, Planar.IsLine Planar.squareLattice (c m))
    (hrange : ∀ m, Set.range (c m) =
      {z | m ≤ normalCoord n z ∧ normalCoord n z ≤ m + cutThickness n})
    (hstep : ∀ m j, transverseCoord n (c m (j + 1)) - transverseCoord n (c m j) = 1)
    (m j : ℤ) (hj : normalCoord n (c m (j + 1)) = m) :
    normalCoord n (c m (j + 1)) - normalCoord n (c m j) = -cutThickness n := by
  have hband := cut_mem_band n c hrange m j
  have hth : 0 ≤ cutThickness n := by
    simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cutThickness]
  rcases cut_normal_step_cases n hn c hline hstep m j with h | h <;> omega

private theorem cut_normal_step_of_end_upper
    (n : Z2) (hn : n ∈ eightNormals) (c : ℤ → ℤ → Z2)
    (hline : ∀ m, Planar.IsLine Planar.squareLattice (c m))
    (hrange : ∀ m, Set.range (c m) =
      {z | m ≤ normalCoord n z ∧ normalCoord n z ≤ m + cutThickness n})
    (hstep : ∀ m j, transverseCoord n (c m (j + 1)) - transverseCoord n (c m j) = 1)
    (m j : ℤ) (hj : normalCoord n (c m (j + 1)) = m + cutThickness n) :
    normalCoord n (c m (j + 1)) - normalCoord n (c m j) = cutThickness n := by
  have hband := cut_mem_band n c hrange m j
  have hth : 0 ≤ cutThickness n := by
    simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cutThickness]
  rcases cut_normal_step_cases n hn c hline hstep m j with h | h <;> omega

private theorem cut_normal_step_of_start_upper
    (n : Z2) (hn : n ∈ eightNormals) (c : ℤ → ℤ → Z2)
    (hline : ∀ m, Planar.IsLine Planar.squareLattice (c m))
    (hrange : ∀ m, Set.range (c m) =
      {z | m ≤ normalCoord n z ∧ normalCoord n z ≤ m + cutThickness n})
    (hstep : ∀ m j, transverseCoord n (c m (j + 1)) - transverseCoord n (c m j) = 1)
    (m j : ℤ) (hj : normalCoord n (c m j) = m + cutThickness n) :
    normalCoord n (c m (j + 1)) - normalCoord n (c m j) = -cutThickness n := by
  have hband := cut_mem_band n c hrange m (j + 1)
  have hth : 0 ≤ cutThickness n := by
    simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cutThickness]
  rcases cut_normal_step_cases n hn c hline hstep m j with h | h <;> omega

private theorem cut_column_finite
    (n : Z2) (hn : n ∈ eightNormals) (c : ℤ → ℤ → Z2)
    (hline : ∀ m, Planar.IsLine Planar.squareLattice (c m))
    (hrange : ∀ m, Set.range (c m) =
      {z | m ≤ normalCoord n z ∧ normalCoord n z ≤ m + cutThickness n})
    (hn2 : n.2 = 1 ∨ n.2 = -1) (m x : ℤ) :
    {j : ℤ | (c m j).1 = x}.Finite := by
  have hth : cutThickness n ≤ 1 := by
    simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [cutThickness]
  have hpts : {z : Z2 | z.1 = x ∧
      m ≤ normalCoord n z ∧ normalCoord n z ≤ m + cutThickness n}.Finite := by
    rcases hn2 with hn2 | hn2
    · let lo : ℤ := m - n.1 * x - 2
      let hi : ℤ := m + cutThickness n - n.1 * x + 2
      have hprod : ({x} : Set ℤ) ×ˢ Set.Icc lo hi |>.Finite :=
        Set.finite_prod.mpr ⟨Or.inl (Set.finite_singleton x),
          Or.inl (Set.finite_Icc lo hi)⟩
      apply hprod.subset
      intro z hz
      change z.1 = x ∧ m ≤ normalCoord n z ∧ normalCoord n z ≤ m + cutThickness n at hz
      have hcoord := hz.2
      simp only [normalCoord, hn2] at hcoord
      rw [hz.1] at hcoord
      change z.1 = x ∧ lo ≤ z.2 ∧ z.2 ≤ hi
      dsimp [lo, hi]
      constructor
      · exact hz.1
      · omega
    · let lo : ℤ := n.1 * x - (m + cutThickness n) - 2
      let hi : ℤ := n.1 * x - m + 2
      have hprod : ({x} : Set ℤ) ×ˢ Set.Icc lo hi |>.Finite :=
        Set.finite_prod.mpr ⟨Or.inl (Set.finite_singleton x),
          Or.inl (Set.finite_Icc lo hi)⟩
      apply hprod.subset
      intro z hz
      change z.1 = x ∧ m ≤ normalCoord n z ∧ normalCoord n z ≤ m + cutThickness n at hz
      have hcoord := hz.2
      simp only [normalCoord, hn2] at hcoord
      rw [hz.1] at hcoord
      change z.1 = x ∧ lo ≤ z.2 ∧ z.2 ≤ hi
      dsimp [lo, hi]
      constructor
      · exact hz.1
      · omega
  apply Set.Finite.of_injOn (f := c m)
    (s := {j : ℤ | (c m j).1 = x})
    (t := {z : Z2 | z.1 = x ∧ m ≤ normalCoord n z ∧
      normalCoord n z ≤ m + cutThickness n})
  · intro j hj
    change (c m j).1 = x at hj
    change (c m j).1 = x ∧ m ≤ normalCoord n (c m j) ∧
      normalCoord n (c m j) ≤ m + cutThickness n
    exact ⟨hj, (cut_mem_band n c hrange m j).1, (cut_mem_band n c hrange m j).2⟩
  · intro i hi j hj hij
    exact (hline m).injective hij
  · exact hpts

private def finiteColumnsRay (a : ℕ → Z2) : Prop :=
  ∀ x : ℤ, {k : ℕ | (a k).1 = x}.Finite

private theorem columnFinite_cut_ray
    (n : Z2) (hn : n ∈ eightNormals) (c : ℤ → ℤ → Z2)
    (hline : ∀ m, Planar.IsLine Planar.squareLattice (c m))
    (hrange : ∀ m, Set.range (c m) =
      {z | m ≤ normalCoord n z ∧ normalCoord n z ≤ m + cutThickness n})
    (hn2 : n.2 = 1 ∨ n.2 = -1) (m a : ℤ) :
    finiteColumnsRay (fun k : ℕ => c m (a - k)) := by
  intro x
  have hfin := cut_column_finite n hn c hline hrange hn2 m x
  apply Set.Finite.preimage (f := fun k : ℕ => a - (k : ℤ))
    (s := {j : ℤ | (c m j).1 = x})
  · intro i hi j hj he
    change a - (i : ℤ) = a - (j : ℤ) at he
    have hh : (i : ℤ) = (j : ℤ) := by linarith
    exact Nat.cast_injective hh
  · exact hfin

private theorem columnFinite_cut_ray_forward
    (n : Z2) (hn : n ∈ eightNormals) (c : ℤ → ℤ → Z2)
    (hline : ∀ m, Planar.IsLine Planar.squareLattice (c m))
    (hrange : ∀ m, Set.range (c m) =
      {z | m ≤ normalCoord n z ∧ normalCoord n z ≤ m + cutThickness n})
    (hn2 : n.2 = 1 ∨ n.2 = -1) (m a : ℤ) :
    finiteColumnsRay (fun k : ℕ => c m (a + k)) := by
  intro x
  have hfin := cut_column_finite n hn c hline hrange hn2 m x
  apply Set.Finite.preimage (f := fun k : ℕ => a + (k : ℤ))
    (s := {j : ℤ | (c m j).1 = x})
  · intro i hi j hj he
    change a + (i : ℤ) = a + (j : ℤ) at he
    have hh : (i : ℤ) = (j : ℤ) := by linarith
    exact Nat.cast_injective hh
  · exact hfin

private theorem columnFinite_lineThroughPath
    {a b : ℕ → Z2} {i j : ℕ} {p : Planar.squareLattice.Walk (a i) (b j)}
    (hca : finiteColumnsRay a) (hcb : finiteColumnsRay b) :
    Planar.ColumnFinite (lineThroughPath (i := i) (j := j) p) := by
  intro x
  let Nneg : Set ℤ := {n | n < 0 ∧ (a (i + n.natAbs)).1 = x}
  let Nmid : Set ℤ := {n | 0 ≤ n ∧ n ≤ p.length}
  let Npos : Set ℤ := {n | (p.length : ℤ) < n ∧
    (b (j + (n - p.length).toNat)).1 = x}
  have hneg : Nneg.Finite := by
    apply Set.Finite.of_injOn (f := fun n : ℤ => i + n.natAbs)
      (s := Nneg) (t := {k : ℕ | (a k).1 = x})
    · intro n hn
      exact hn.2
    · intro n hn m hm he
      change n < 0 ∧ (a (i + n.natAbs)).1 = x at hn
      change m < 0 ∧ (a (i + m.natAbs)).1 = x at hm
      cases n with
      | ofNat n =>
        have hnon : (0 : ℤ) ≤ n := Int.natCast_nonneg n
        exact False.elim (not_lt_of_ge hnon hn.1)
      | negSucc n =>
        cases m with
        | ofNat m =>
          have hnon : (0 : ℤ) ≤ m := Int.natCast_nonneg m
          exact False.elim (not_lt_of_ge hnon hm.1)
        | negSucc m =>
          have he' : i + n.succ = i + m.succ := by simpa [Int.natAbs_negSucc] using he
          have : n = m := by omega
          subst m
          rfl
    · exact hca x
  have hpos : Npos.Finite := by
    apply Set.Finite.of_injOn (f := fun n : ℤ => j + (n - p.length).toNat)
      (s := Npos) (t := {k : ℕ | (b k).1 = x})
    · intro n hn
      exact hn.2
    · intro n hn m hm he
      change (p.length : ℤ) < n ∧ (b (j + (n - p.length).toNat)).1 = x at hn
      change (p.length : ℤ) < m ∧ (b (j + (m - p.length).toNat)).1 = x at hm
      change j + (n - p.length).toNat = j + (m - p.length).toNat at he
      have hsub : (n - p.length).toNat = (m - p.length).toNat := by omega
      have hsub' : n - p.length = m - p.length := by
        have hsubCast : ((n - p.length).toNat : ℤ) = ((m - p.length).toNat : ℤ) := by
          exact_mod_cast hsub
        have hnNon : 0 ≤ n - p.length := by omega
        have hmNon : 0 ≤ m - p.length := by omega
        rw [Int.toNat_of_nonneg hnNon, Int.toNat_of_nonneg hmNon] at hsubCast
        exact hsubCast
      omega
    · exact hcb x
  have hmid : Nmid.Finite := by
    apply (Set.finite_Icc (0 : ℤ) p.length).subset
    intro n hn
    exact ⟨hn.1, hn.2⟩
  have hsubset : {n : ℤ | (lineThroughPath (i := i) (j := j) p n).1 = x} ⊆
      Nneg ∪ (Nmid ∪ Npos) := by
    intro n hn
    change (lineThroughPath (i := i) (j := j) p n).1 = x at hn
    by_cases h0 : n < 0
    · have heq : lineThroughPath (i := i) (j := j) p n = a (i + n.natAbs) := by
        have h := lineThroughPath_neg p n.natAbs
        rwa [show -(n.natAbs : ℤ) = n by omega] at h
      simp only [Set.mem_union]
      left
      exact ⟨h0, by rw [heq] at hn; exact hn⟩
    · by_cases hlen : n ≤ p.length
      · have heq : lineThroughPath (i := i) (j := j) p n = p.getVert n.toNat := by
          rw [lineThroughPath, ite_eq_right (by omega), ite_eq_left hlen]
        simp only [Set.mem_union]
        right
        left
        exact ⟨by omega, hlen⟩
      · have heq : lineThroughPath (i := i) (j := j) p n = b (j + (n - p.length).toNat) := by
          rw [lineThroughPath, ite_eq_right (by omega), ite_eq_right hlen]
        simp only [Set.mem_union]
        right
        right
        exact ⟨by omega, by rw [heq] at hn; exact hn⟩
  exact (hneg.union (hmid.union hpos)).subset hsubset

private theorem isLeftOf_cut_forward
    {c : ℤ → Z2} {ℓ : ℤ → Z2} {i : ℤ}
    (hstep : ∀ j, Planar.squareLattice.Adj (c j) (c (j + 1)))
    (havoid : ∀ j, i < j → c j ∉ Set.range ℓ)
    (hstart : Planar.IsLeftOf ℓ (c (i + 1))) (N : ℕ) :
    Planar.IsLeftOf ℓ (c (i + 1 + N)) := by
  induction N with
  | zero => simpa using hstart
  | succ N ih =>
    have hadj := hstep (i + 1 + N)
    let p : Planar.squareLattice.Walk (c (i + 1 + N)) (c (i + 1 + N + 1)) :=
      SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
    have hp : ∀ z ∈ p.support, z ∉ Set.range ℓ := by
      intro z hz
      simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons] at hz
      rcases hz with hEq | hnil
      · subst z
        exact havoid _ (by omega)
      · rcases hnil with heq | hmem
        · subst z
          exact havoid _ (by omega)
        · simp at hmem
    have hnext := ih.of_walk p hp
    simpa only [show i + 1 + (↑N : ℤ) + 1 = i + 1 + ((N + 1 : ℕ) : ℤ) by simp; ring]
      using hnext

private theorem isRightOf_cut_backward
    {c : ℤ → Z2} {ℓ : ℤ → Z2} {i : ℤ}
    (hstep : ∀ j, Planar.squareLattice.Adj (c j) (c (j + 1)))
    (havoid : ∀ j, j < i → c j ∉ Set.range ℓ)
    (hstart : Planar.IsRightOf ℓ (c (i - 1))) (N : ℕ) :
    Planar.IsRightOf ℓ (c (i - 1 - N)) := by
  induction N with
  | zero => simpa using hstart
  | succ N ih =>
    have hadj : Planar.squareLattice.Adj (c (i - 1 - N)) (c (i - 2 - N)) := by
      have h := (hstep (i - 2 - N)).symm
      convert h using 1
      congr 1
      omega
    let p : Planar.squareLattice.Walk (c (i - 1 - N)) (c (i - 2 - N)) :=
      SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
    have hp : ∀ z ∈ p.support, z ∉ Set.range ℓ := by
      intro z hz
      simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons] at hz
      rcases hz with hEq | hnil
      · subst z
        exact havoid _ (by omega)
      · rcases hnil with heq | hmem
        · subst z
          exact havoid _ (by omega)
        · simp at hmem
    have hnext := ih.of_walk p hp
    have hi : i - 2 - (N : ℤ) = i - 1 - ((N + 1 : ℕ) : ℤ) := by simp; omega
    rw [← hi]
    exact hnext

private theorem firstHit_normal_eq_iff (n : Z2) (g : ℕ → Z2) (m : ℤ) (z : Z2) :
    g (sInf {k : ℕ | normalCoord n (g k) = m}) = z ↔
      (∃ k, normalCoord n (g k) = m ∧ (∀ j < k, normalCoord n (g j) ≠ m) ∧ g k = z) ∨
      ((∀ k, normalCoord n (g k) ≠ m) ∧ g 0 = z) := by
  classical
  let S : Set ℕ := {k | normalCoord n (g k) = m}
  by_cases hS : S.Nonempty
  · have hs := Nat.sInf_mem hS
    constructor
    · intro hz
      left
      refine ⟨sInf S, hs, ?_, hz⟩
      intro j hj hjmem
      exact Nat.notMem_of_lt_sInf hj hjmem
    · rintro (⟨k, hk, hmin, hz⟩ | ⟨hnone, hz⟩)
      · have hsk : sInf S = k := by
          apply Nat.le_antisymm (Nat.sInf_le hk)
          by_contra h
          have hlt : sInf S < k := by omega
          exact (hmin _ hlt) hs
        simpa [S, hsk] using hz
      · obtain ⟨k, hk⟩ := hS
        exact False.elim (hnone k hk)
  · have hSempty : S = ∅ := by
      ext k
      simp only [mem_empty_iff_false, iff_false]
      exact fun hk => hS ⟨k, hk⟩
    have hSempty' : {k : ℕ | normalCoord n (g k) = m} = ∅ := by
      simpa [S] using hSempty
    rw [hSempty', Nat.sInf_empty]
    constructor
    · intro hz
      exact Or.inr ⟨fun k hk => hS ⟨k, hk⟩, hz⟩
    · rintro (⟨k, hk, -, -⟩ | ⟨-, hz⟩)
      · exact False.elim (hS ⟨k, hk⟩)
      · exact hz

private theorem measurable_firstHit_normal
    {Ω : Type*} [MeasurableSpace Ω] (n : Z2) (m : ℤ)
    {g : Ω → ℕ → Z2} (hg : ∀ k, Measurable fun w => g w k) :
    Measurable fun w => g w (sInf {k : ℕ | normalCoord n (g w k) = m}) := by
  classical
  apply measurable_to_countable'
  intro z
  have hset : {w | g w (sInf {k : ℕ | normalCoord n (g w k) = m}) = z} =
      (⋃ k : ℕ, {w | normalCoord n (g w k) = m} ∩
        ((⋂ j ∈ Finset.range k, {w | normalCoord n (g w j) ≠ m}) ∩ {w | g w k = z})) ∪
      ((⋂ k : ℕ, {w | normalCoord n (g w k) ≠ m}) ∩ {w | g w 0 = z}) := by
    ext w
    simpa only [Set.mem_ofPred_eq, mem_union, mem_iUnion, mem_iInter, mem_inter_iff,
      Finset.mem_range, and_assoc] using firstHit_normal_eq_iff n (g w) m z
  change MeasurableSet {w | g w (sInf {k : ℕ | normalCoord n (g w k) = m}) = z}
  rw [hset]
  refine MeasurableSet.union (MeasurableSet.iUnion fun k => ?_) ?_
  · have hcoord : Measurable fun w => normalCoord n (g w k) := by
      have hlinear : Measurable fun x : Z2 => normalCoord n x := by fun_prop
      exact hlinear.comp (hg k)
    refine (measurableSet_eq_fun hcoord measurable_const).inter ?_
    · refine (MeasurableSet.iInter fun j : ℕ =>
        MeasurableSet.iInter fun hj : j ∈ Finset.range k => ?_).inter ?_
      · have hcoord' : Measurable fun w => normalCoord n (g w j) := by
          have hlinear : Measurable fun x : Z2 => normalCoord n x := by fun_prop
          exact hlinear.comp (hg j)
        exact (measurableSet_eq_fun hcoord' measurable_const).compl
      · exact measurableSet_eq_fun (hg k) measurable_const
  · refine (MeasurableSet.iInter fun k => ?_).inter (measurableSet_eq_fun (hg 0) measurable_const)
    have hcoord' : Measurable fun w => normalCoord n (g w k) := by
      have hlinear : Measurable fun x : Z2 => normalCoord n x := by fun_prop
      exact hlinear.comp (hg k)
    exact (measurableSet_eq_fun hcoord' measurable_const).compl

private theorem arrowPath_coalesces_of_meeting (d : Z2 → Z2) (x y : Z2)
    {i j : ℕ} (hij : arrowPath d x i = arrowPath d y j) (r : ℕ) :
    arrowPath d x (i + r) = arrowPath d y (j + r) := by
  induction r with
  | zero => simpa using hij
  | succ r ih =>
    rw [show i + (r + 1) = (i + r) + 1 by omega,
      show j + (r + 1) = (j + r) + 1 by omega,
      arrowPath_succ, arrowPath_succ, ih]

private theorem getVert_seqWalk (f : ℕ → Z2) (hf : ∀ k, Planar.squareLattice.Adj (f k) (f (k + 1)))
    (i k j : ℕ) (hjk : j ≤ k) :
    (Planar.seqWalk f hf i k).getVert j = f (i + j) := by
  induction k generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ k ih =>
    rw [Planar.seqWalk, SimpleGraph.Walk.concat_eq_append,
      SimpleGraph.Walk.getVert_append']
    simp only [Planar.length_seqWalk]
    by_cases hsmall : j ≤ k
    · simp only [ite_eq_left hsmall]
      exact ih j hsmall
    · have hj : j = k + 1 := by omega
      subst j
      simp only [ite_eq_right hsmall]
      simp

private theorem equal_first_hits_of_prefix_meeting
    {n : Z2} {f g : ℕ → Z2} {m : ℤ} {k l i j : ℕ}
    (hfk : normalCoord n (f k) = m) (hgl : normalCoord n (g l) = m)
    (hfb : ∀ r < k, normalCoord n (f r) < m)
    (hgb : ∀ r < l, normalCoord n (g r) < m)
    (hik : i ≤ k) (hjl : j ≤ l)
    (hcoal : ∀ r, f (i + r) = g (j + r)) : f k = g l := by
  have h₁ : k - i ≤ l - j := by
    by_contra h
    have hlt : l - j < k - i := by omega
    have hlevel : normalCoord n (g (j + (l - j))) = m := by
      rw [Nat.add_sub_of_le hjl]
      exact hgl
    have heq := hcoal (l - j)
    have hflevel : normalCoord n (f (i + (l - j))) = m := by rw [heq]; exact hlevel
    exact (ne_of_lt (hfb _ (by omega))) hflevel
  have h₂ : l - j ≤ k - i := by
    by_contra h
    have hlt : k - i < l - j := by omega
    have hlevel : normalCoord n (f (i + (k - i))) = m := by
      rw [Nat.add_sub_of_le hik]
      exact hfk
    have heq := hcoal (k - i)
    have hglevel : normalCoord n (g (j + (k - i))) = m := by rw [← heq]; exact hlevel
    exact (ne_of_lt (hgb _ (by omega))) hglevel
  have hoff : k - i = l - j := by omega
  calc
    f k = f (i + (k - i)) := by rw [Nat.add_sub_of_le hik]
    _ = g (j + (k - i)) := hcoal _
    _ = g l := by rw [hoff, Nat.add_sub_of_le hjl]

end AhlbergHoffman.A2.PartA
