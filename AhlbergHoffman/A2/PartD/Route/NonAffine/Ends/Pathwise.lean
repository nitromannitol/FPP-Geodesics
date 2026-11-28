/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.CodedRays
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Closed
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Ends.Order
public import AhlbergHoffman.A2.PartB.IdealAux.Covariance
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Order
public import AhlbergHoffman.A2.PartB.GapSetAux.B08Ideal

/-!
# Pathwise steps of the order constraint

For a point `empPoint ω u` of the empirical mixture, the arrow path at the origin is the ray
`H ω u - u`, which lies in the interval `[G_a(0; θ_u ω), G_b(0; θ_u ω)]`. Conversely, a path all of whose
finite prefixes are prefixes of rays of the closed interval `[G_a(0), G_b(0)]` has its end in it,
because rooted intervals are closed.
-/

@[expose] public section

open Filter Topology

namespace AhlbergHoffman.A2.PartD

theorem endsIccMix_arrowPath_eq (H : ℤ × ℤ → ℕ → ℤ × ℤ) (u : ℤ × ℤ)
    (hD : ∀ x, arrowPath (fun y => H y 1 - y) x = H x) (j : ℕ) :
    arrowPath (fun x => H (u + x) 1 - (u + x)) 0 j = H u j - u := by
  induction j with
  | zero =>
    have h0 : H u 0 = u := (congrFun (hD u) 0).symm
    simp [arrowPath_zero, h0]
  | succ j ih =>
    have hs : H u (j + 1) = H u j + (H (H u j) 1 - H u j) := by
      have h1 := congrFun (hD u) (j + 1)
      rw [arrowPath_succ] at h1
      have h2 : arrowPath (fun y => H y 1 - y) u j = H u j := congrFun (hD u) j
      rw [h2] at h1
      exact h1.symm
    rw [arrowPath_succ, ih, hs]
    have h3 : u + (H u j - u) = H u j := by abel
    rw [h3]
    abel

theorem endsIccMix_prefix_witness {ω : Config} {u : ℤ × ℤ}
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hθ : IsMetricConfig (latticeShift u ω)) (hH : IsAllRootFamily ω H)
    (hD : ∀ x, arrowPath (fun y => H y 1 - y) x = H x)
    (hord : EndsCCW (Ga ω 0) (H 0) (Gb ω 0)) (hGaR : Ga ω u ∈ rays ω u)
    (hGbR : Gb ω u ∈ rays ω u) (hGaC : Coalesce (Ga ω 0) (Ga ω u))
    (hGbC : Coalesce (Gb ω 0) (Gb ω u))
    (hcovA : Ga (latticeShift u ω) 0 = fun k => Ga ω (0 + u) k - u)
    (hcovB : Gb (latticeShift u ω) 0 = fun k => Gb ω (0 + u) k - u) (k : ℕ) :
    ∃ g ∈ cyl (latticeShift u ω) 0
        (pathPrefix (arrowPath (fun x => H (u + x) 1 - (u + x)) 0) k),
      EndsIcc (Ga (latticeShift u ω) 0) (Gb (latticeShift u ω) 0) g := by
  have hγ : arrowPath (fun x => H (u + x) 1 - (u + x)) 0 = fun n => H u n - u :=
    funext (endsIccMix_arrowPath_eq H u hD)
  have hsh : ∀ r : ℕ → ℤ × ℤ, r ∈ rays ω u →
      (fun k => r k - u) ∈ rays (latticeShift u ω) ((fun k => r k - u) 0) := by
    intro r hr
    have h0 : (fun k => r k - u) 0 = 0 := by simp [hr.1]
    rw [h0, PartB.Ideal.mem_rays_latticeShift_iff]
    simpa [zero_add] using hr
  have hg : (fun n => H u n - u) ∈ rays (latticeShift u ω) ((fun k => H u k - u) 0) :=
    hsh _ (hH.1 u)
  have hg0 : (fun k => H u k - u) 0 = 0 := by simp [(hH.1 u).1]
  refine ⟨fun n => H u n - u, ⟨?_, ?_⟩, Or.inr (Or.inr ?_)⟩
  · rw [hg0] at hg
    exact hg
  · intro i hi
    simp [pathPrefix, hγ]
  · rw [hcovA, hcovB]
    simp only [zero_add]
    have hA := hsh _ hGaR
    have hB := hsh _ hGbR
    have hc := PartB.GapSetAux.endsCCW_congr_coalesce_all hGaC (hH.2 0 u) hGbC
    have key : EndsCCW (fun k => (Ga ω u k - u) + u) (fun k => (H u k - u) + u)
        (fun k => (Gb ω u k - u) + u) := by
      simp only [sub_add_cancel]
      exact hc.1 hord
    exact (PartB.B10.endsCCW_shift_iff (a := fun k => Ga ω u k - u) (b := fun n => H u n - u)
      (c := fun k => Gb ω u k - u) hθ hA hg hB).1 key

theorem endsIccMix_of_prefixes {ω : Config} (hω : IsMetricConfig ω) {Ga Gb Gm γ : ℕ → ℤ × ℤ}
    (hGa : Ga ∈ rays ω 0) (hGb : Gb ∈ rays ω 0) (hGm : Gm ∈ rays ω 0)
    (hord : EndsCCW Gm Ga Gb) (hγ0 : γ 0 = 0)
    (hk : ∀ k, ∃ g ∈ cyl ω 0 (pathPrefix γ k), EndsIcc Ga Gb g) :
    γ ∈ rays ω 0 ∧ EndsIcc Ga Gb γ := by
  have hne : Ga ≠ Gm := (PartA.endsCCW_pairwise_ne hord).1.symm
  have hI : IsClosed {g | g ∈ rays ω 0 ∧ EndsLE Gm Ga g ∧ EndsLE Gm g Gb} :=
    isClosed_rootedInterval_proof hω hGm hGa hGb (Or.inr (Or.inr hord)) hne
  choose g hg hIcc using hk
  have hlim : Tendsto g atTop (𝓝 γ) := by
    rw [tendsto_pi_nhds]
    intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j] with k hkj
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [hγ0, (hg k).1.1]
    · have h2 := (hg k).2 (j - 1) (by simp [pathPrefix]; omega)
      have : j - 1 + 1 = j := by omega
      rw [this] at h2
      rw [h2]
      simp [pathPrefix, this]
  have hmem : γ ∈ {g | g ∈ rays ω 0 ∧ EndsLE Gm Ga g ∧ EndsLE Gm g Gb} :=
    hI.mem_of_tendsto hlim (Eventually.of_forall fun k =>
      ⟨(hg k).1, endsLE_of_endsIcc hord (hIcc k)⟩)
  exact ⟨hmem.1, endsIcc_of_endsLE hord hmem.2.1 hmem.2.2⟩

end AhlbergHoffman.A2.PartD
