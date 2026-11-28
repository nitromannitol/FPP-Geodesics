/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.DirConfinedOrder
public import AhlbergHoffman.A2.PartB.IdealAux.DirConfinedBasis

/-! # Angular hitting from two confined selected witnesses -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartB.Ideal

open Late B07

/-- W′ and angular interpolation force the selected root ray to hit every admissible ball
hit by two sufficiently remote confined witnesses. -/
theorem hit_of_confined_bracket {ω : Config} {𝒰 : Set (ℕ → ℤ × ℤ)}
    {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ} {A : Plane ≃ₗᵢ[ℝ] Plane}
    (hS : Setup ω FL FU A) (env : CompatEnv ω 𝒰 FL FU FE G)
    (hcompat : ∀ x i k, G (G x i) k = G x (i + k)) (x : ℤ × ℤ)
    {i : ℕ × ℚ} (hi : confinedBallIdx A i) :
    ∃ R : ℕ, ∀ k l : ℕ,
      G (FL x k) ∈ hitSet (ballFam i) → G (FU x l) ∈ hitSet (ballFam i) →
      EndsIcc (FL x) (FU x) (G (FL x k)) → EndsIcc (FL x) (FU x) (G (FU x l)) →
      (∀ j, InSector (FL x) (FU x) (G (FL x k) j)) →
      (∀ j, InSector (FL x) (FU x) (G (FU x l) j)) →
      (∀ j, (R : ℤ) < max |(G (FL x k) j).1| |(G (FL x k) j).2|) →
      (∀ j, (R : ℤ) < max |(G (FU x l) j).1| |(G (FU x l) j).2|) →
      G x ∈ hitSet (ballFam i) := by
  obtain ⟨RL, hRL⟩ := late_lower_order_confined env hcompat x
  obtain ⟨RU, hRU⟩ := late_upper_order_confined env hcompat x
  refine ⟨max RL RU, fun k l hLa hUb hsa hsb hca hcb hva hvb => ?_⟩
  have hva' : ∀ j, (RL : ℤ) < max |(G (FL x k) j).1| |(G (FL x k) j).2| :=
    fun j => lt_of_le_of_lt (by exact_mod_cast le_max_left RL RU) (hva j)
  have hvb' : ∀ j, (RU : ℤ) < max |(G (FU x l) j).1| |(G (FU x l) j).2| :=
    fun j => lt_of_le_of_lt (by exact_mod_cast le_max_right RL RU) (hvb j)
  rcases hRL k hca hva' with hc | hoL
  · exact (hitSet_congr hc).mp hLa
  rcases hRU l hcb hvb' with hc | hoU
  · exact (hitSet_congr hc).mpr hUb
  obtain ⟨E, hE, -, hdE, -⟩ := exists_digital_west_ray A x
  have hext := west_exterior_of_setup hS x hE hdE
  have hL : EndsCCW E (G (FL x k)) (G x) :=
    cut_order_of_interval (env.ext x) hext hsa (env.hG x).2.1 hoL
  have hU : EndsCCW E (G x) (G (FU x l)) :=
    cut_order_of_interval (env.ext x) hext (env.hG x).2.1 hsb hoU
  have hr : ∀ y, Planar.IsRay Planar.squareLattice (G y) :=
    fun y => Glue.isRay_planar env.metric.1 (env.hG y).1.2
  have hncL : ¬ Coalesce (G (FL x k)) (G x) :=
    fun hc => PartA.not_endsCCW_same (((endsCCW_congr_mid hc).mp hoL).rotate.rotate)
  have hncU : ¬ Coalesce (G x) (G (FU x l)) :=
    fun hc => PartA.not_endsCCW_same (((endsCCW_congr_mid hc).mp hoU).rotate.rotate)
  have hg : ∀ y, G y ∈ rays ω (G y 0) := fun y => by
    rw [(env.hG y).1.1]; exact (env.hG y).1
  have hcone := fun y => eventually_not_west_of_sector hS (env.hG y).1 (env.hG y).2.1
  obtain ⟨hne, hcpt, hcon⟩ := PartA.dir_nonempty_isCompact_isConnected_aux env.metric (env.hG x).1
  exact dir_meets_of_bracket hS.det (τ := 1 / 2) (τ' := 1) (by norm_num) (by norm_num)
    (hr (FL x k)) (hr x) (hr (FU x l)) hE
    (eventually_disjoint_of_not_coalesce env.metric (hg _) (hg _) hncL)
    (eventually_disjoint_of_not_coalesce env.metric (hg _) (hg _) hncU)
    (eventually_west_of_dir hE hdE (by norm_num)) (hcone _) (hcone _) (hcone _) hL hU
    hne hcpt hcon (fun u hu hun w hw hwn v hvn _ huv hvw =>
      confined_ball_angW_convex A hi u hu hun w hw hwn v hvn huv hvw) hLa hUb

end AhlbergHoffman.A2.PartB.Ideal
