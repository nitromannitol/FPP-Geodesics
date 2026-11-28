/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NoExtremal.DistinctBigeodesicsPrefix
public import AhlbergHoffman.A2.PartF.Route.Chart.ArcCoverEvent
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem

/-!
# Two ordered sites with an isolating bin and a distinguishing prefix

Select two distinct ends, isolate their slope in a
finite set, and extend the prefix past the fork and the finite geodesic.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- The bin and prefix select exactly the required forward arm. -/
theorem Route.F526 (hF516 : Stmt.F516) (hF519 : Stmt.F519) (hF453 : Stmt.F453)
    (hF430 : Stmt.F430) (hF304 : Stmt.F304) (hF213 : Stmt.F213)
    (hF230 : Stmt.F230) (hF203 : Stmt.F203) (hF219 : Stmt.F219) : Stmt.F526 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ X hX R hR q₀ hq₀
  have hstar := NonCoalescenceAux.rStar_mem_net hQ hJ.1
  filter_upwards [ae_isMetricConfig P hP, hF516 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR,
    hF519 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀, hF453 P hP,
    hF430 P hP hμ hQ hC hJ hc, hF203 P hP hμ hQ, hF219 P hP hμ hQ hC hJ hO,
    NonCoalescenceAux.ae_canon_net hQ hC,
    (hC _ (hQ.1 hstar)).1.1.2.1]
    with ω hω h516 h519 hlast hfin hsm ho hcanon hcrays ρ hz
  have hext := hz.1
  have hspace := palmExt_subset_palmSpace hext
  obtain ⟨_, e, he, ht, q, hq, hl, hu⟩ := hspace.2.2
  have hρsm : ρ ∈ smoothSlopes μ (slopeSet P) Q :=
    hsm 0 ⟨q, Qbi.injective hq, Qbi.isBigeodesic hq, Qbi.zero hq, hl⟩
  have hρ : ρ ∈ slopeSet P ∩ J.int μ := ⟨hρsm.1, hspace.1⟩
  have hgp : ∀ x, O.Gp ρ ω x ∈ rays ω x :=
    (ho ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (by simp only [mem_insert_iff, true_or, mem_singleton_iff])).2.2.1
  have hgm : ∀ x, O.Gm ρ ω x ∈ rays ω x :=
    (ho ρ hρ (O.Gm ρ ω, O.Bm ρ ω) (by simp only [mem_insert_iff, mem_singleton_iff, true_or, or_true])).2.2.1
  obtain ⟨m₁, m₂, hs₁, hs₂, horder⟩ := NoExtremalAux.exists_ordered_sites hω
    hcrays (hcanon _ hstar).1 hgp hz.2
  have hq₂ := (h519 ρ hext m₂).1
  have hlin₂ := (h519 ρ hext m₂).2.1
  have hρbi : ρ ∈ bigeoSlopes ω (X ω ρ m₂) :=
    ⟨_, Qbi.injective hq₂, Qbi.isBigeodesic hq₂, Qbi.zero hq₂, hlin₂⟩
  have hacc := (hF213 P hP hμ hQ hJ.isChartArc).1 ⟨hρsm, hρ.2⟩
  obtain ⟨a, b, hab, hρab, hiso⟩ := NoExtremalAux.exists_bin_isolating_finite
    (J.int_subset_arc μ hρ.2) hacc.1.2.2 hacc.2.2.2
    ((hF304 P hP hμ hQ hJ.isChartArc hρ.2).1 hρ.1)
    (hfin.1 (X ω ρ m₂)) (fun t ht => (hsm _ ht.1).1)
  have hend := ChartAux.isRationalBin_endpoints hF230 hJ.isChartArc
  have hρend : ρ ∈ J.openBin μ J.ρl J.ρr :=
    ⟨J.int_subset_arc μ hρ.2,
      ChartAux.r_left_lt_of_mem_int hF230 hJ.2.2.2.1 hJ.2.2.2.2.2.1 hρ.2,
      ChartAux.r_lt_right_of_mem_int hF230 hJ.2.2.2.2.1 hJ.2.2.2.2.2.1 hρ.2⟩
  obtain ⟨α, β, hbin, hρbin, hsmall⟩ := NoExtremalAux.exists_bin_subset_inter hab hend hρab hρend
  have hbinint : J.openBin μ α β ⊆ J.int μ :=
    fun _ ht => ChartAux.mem_int_of_mem_openBin_endpoints (hsmall ht).2
  have hbis : bigeoSlopes ω (X ω ρ m₂) ∩ J.openBin μ α β = {ρ} := by
    apply subset_antisymm
    · intro t ht
      exact hiso ⟨⟨ht.1, hbinint ht.2⟩, (hsmall ht.2).1⟩
    · intro t ht
      have heq : t = ρ := ht
      subst t
      exact ⟨hρbi, hρbin⟩
  have hs₂eq : (fun n : ℕ => palmBigeo X R q₀ m₂ (ω, ρ) n) = O.Gp ρ ω (X ω ρ m₂) := hs₂
  obtain ⟨G, hG, huniq⟩ := hω.2.2 (X ω ρ m₂) (X ω ρ m₁)
  obtain ⟨i, hi, hilast⟩ := hlast _ _ _ (hgp (X ω ρ m₂)) G
  obtain ⟨d, hd⟩ := NoExtremalAux.exists_prefix_distinction_bound
    ((hgp (X ω ρ m₂)).1.trans (hgm (X ω ρ m₂)).1.symm)
  let k := max d (i + 2) + 1
  let p := PartD.pathPrefix (O.Gp ρ ω (X ω ρ m₂)) k
  have hlen : p.length = k := PartD.length_pathPrefix _ _
  have hdiff : O.Gp ρ ω (X ω ρ m₂) ≠ O.Gm ρ ω (X ω ρ m₂) →
      p ≠ PartD.pathPrefix (O.Gm ρ ω (X ω ρ m₂)) p.length := by
    rw [hlen]
    exact hd k (by dsimp only [k]; omega)
  have hqi : Function.Injective (O.Gp ρ ω (X ω ρ m₂)) := by
    rw [← hs₂eq]
    exact (Qbi.injective hq₂).comp Nat.cast_injective
  refine ⟨m₁, m₂, α, β, p, hs₁, hs₂, horder, hbin, hbis,
    NoExtremalAux.simple_pathPrefix (hgp _).1 hqi (hgp _).2.1 k,
    by rw [hlen]; dsimp only [k]; omega, ?_, hdiff, ?_, ?_, ?_⟩
  · rw [hlen]
  · intro G' _ hG'
    have heq : G' = G := huniq G' hG'
    subst G'
    exact ⟨i, hi, hilast, by rw [hlen]; dsimp only [k]; omega⟩
  · exact ⟨Qbi.zero hq₂, Qbi.injective hq₂, Qbi.isBigeodesic hq₂,
      ⟨ρ, hρbin, hlin₂⟩, by rw [hs₂eq, hlen]⟩
  · intro r hr
    obtain ⟨τ, hτ, hτlin⟩ := hr.2.2.2.1
    have hτbi : τ ∈ bigeoSlopes ω (X ω ρ m₂) :=
      ⟨r, Qbi.injective hr, Qbi.isBigeodesic hr, Qbi.zero hr, hτlin⟩
    have hτρ : τ = ρ := Set.mem_singleton_iff.mp (hbis ▸ (show τ ∈ bigeoSlopes ω (X ω ρ m₂) ∩ J.openBin μ α β from ⟨hτbi, hτ⟩))
    subst τ
    have hrint : r ∈ Qbi₀ ω (X ω ρ m₂) (J.int μ) :=
      mem_Qbi₀.mpr ⟨Qbi.zero hr, Qbi.injective hr, Qbi.isBigeodesic hr, ⟨ρ, hρ.2, hτlin⟩⟩
    rcases (h516 ρ hext m₂ r hrint hτlin).1 with hp | hm
    · exact hp
    · by_cases heq : O.Gp ρ ω (X ω ρ m₂) = O.Gm ρ ω (X ω ρ m₂)
      · exact hm.trans heq.symm
      · exact (hdiff heq (by rw [← hm]; exact hr.2.2.2.2.symm)).elim

end AhlbergHoffman.A2.PartF
