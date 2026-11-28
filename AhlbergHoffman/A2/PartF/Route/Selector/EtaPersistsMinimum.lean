/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Selector.EtaPersistsCost
public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcessRedraw
public import AhlbergHoffman.A2.PartF.Route.Detour.WindowAvoidance
public import AhlbergHoffman.A2.PartE.Infra.Excess.Divergence
public import AhlbergHoffman.A2.PartD.Route.DefectBasics

/-!
# Stability of the minimum ray after lowering

The old minimum stays a ray. If the new minimum
uses the edge, its tail after that edge is an old ray rooted on the old
minimum. Compatibility and minimality compare these tails. If it avoids
the edge, compare the entire rays instead. The canonical-tail statement under lowering identifies the cuts.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace SelectorAux

theorem ray_tail_mem {ω : Config} {g : Ray} (hg : IsRay ω g) (c : ℕ) :
    (fun n => g (c + n)) ∈ rays ω (g c) := by
  refine ⟨by simp only [Nat.add_zero], ?_⟩
  rw [R418.Exist.isRay_iff] at hg ⊢
  obtain ⟨hadj, h⟩ := hg
  refine ⟨fun k => by simpa only [Nat.add_assoc] using hadj (c + k), fun i n => ?_⟩
  simpa only [Nat.add_assoc] using h (c + i) n

theorem coalesce_ray_tail (g : Ray) (c : ℕ) : Coalesce g (fun n => g (c + n)) :=
  ⟨c, 0, fun _ => by simp only [Nat.zero_add]⟩

theorem tail_avoids_used_edge {ω : Config} (hω : IsMetricConfig ω) {g : Ray}
    (hg : IsRay ω g) {e : Edge} {i : ℕ} (hi : s(g i, g (i + 1)) = (e : Sym2 Vertex)) :
    ¬ PartD.RayUsesEdge (fun n => g (i + 1 + n)) e := by
  rintro ⟨k, hk⟩
  have hinj := R418.isRay_injective_of_pos hω.1 hg
  rcases Sym2.eq_iff.mp (hk.trans hi.symm) with ⟨h1, _⟩ | ⟨_, h2⟩
  · have := hinj h1
    omega
  · have := hinj h2
    omega

end SelectorAux

theorem Route.F616 (hF634 : Stmt.F634) (hF220 : Stmt.F220)
    (hF219 : Stmt.F219) : Stmt.F616 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ _ _ Ms _
  obtain ⟨E, hE, hEP, hedit⟩ := hF634 P hP hμ hQ hC hJ hO
  have hs := NonCoalescenceAux.rStar_mem_net hQ hJ.1
  have hgood := (ae_isMetricConfig P hP).and
    ((hF219 P hP hμ hQ hC hJ hO).and ((hF220 P hP hμ hQ hC hJ hO).and
      (NonCoalescenceAux.ae_canon_net hQ hC)))
  obtain ⟨F, hFae, hF, hgoodF⟩ := hgood.exists_measurable_mem
  have hΩ : MeasurableSet (E ∩ F) := hE.inter hF
  have hΩae : ∀ᵐ ω ∂P, ω ∈ E ∩ F := by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).2 hEP, hFae] with ω he hf
    exact ⟨he, hf⟩
  refine ⟨E ∩ F, hΩ, (mem_ae_iff_prob_eq_one hΩ).1 hΩae, ?_⟩
  intro ω hω ω' hω' x w p ρ n e s hρ _ _ _ _ _ _ hn heq he _ hle _
  have hm := (hgoodF ω hω.2).1
  have hm' := (hgoodF ω' hω'.2).1
  have hmin := (hgoodF ω hω.2).2.2.1 ρ hρ
  have hmin' := (hgoodF ω' hω'.2).2.2.1 ρ hρ
  have hcal := (hgoodF ω hω.2).2.1 ρ hρ (O.Gp ρ ω, O.Bp ρ ω)
    (by simp only [mem_insert_iff, mem_singleton_iff, true_or])
  have hg := (hmin x).1.1
  have hg' := (hmin' x).1.1
  have hcut : Coalesce (C.G J.rStar ω' x) (C.G J.rStar ω x) :=
    hedit ω hω.1 ω' hω'.1 e s heq hle _ hs x
  have hray : O.Gp ρ ω x ∈ rays ω' x := by
    obtain ⟨i, hi⟩ := he
    rw [heq, PartD.fusLow_lowerEdge_eq]
    exact PartB.Transfer.mem_rays_update_of_edge hm hle hg.1 hi
  have hlin : BusemannLinearTo ω' (O.Gp ρ ω x) ρ := by
    rw [heq]
    exact PartE.busemannLinearTo_update_of_isRay hle
      ((congrArg (fun ξ => IsRay ξ (O.Gp ρ ω x)) heq).mp hray.2) hg.2
  have hle' := (hmin' x).1.2 _ ⟨hray, hlin⟩
  have hback : cutLE C J ω x (O.Gp ρ ω x) (O.Gp ρ ω' x) := by
    by_cases huse : PartD.RayUsesEdge (O.Gp ρ ω' x) e
    · obtain ⟨i, hi⟩ := huse
      let t : Ray := fun k => O.Gp ρ ω' x (i + 1 + k)
      have htnew : t ∈ rays ω' (O.Gp ρ ω' x (i + 1)) := SelectorAux.ray_tail_mem hg'.1.2 _
      have htavoid : ¬ PartD.RayUsesEdge t e := SelectorAux.tail_avoids_used_edge hm' hg'.1.2 hi
      have htold : t ∈ rays ω (O.Gp ρ ω' x (i + 1)) := by
        exact PartD.fusLow_mem_rays_of_avoid hle
          ((congrArg (fun ξ => t ∈ rays ξ (O.Gp ρ ω' x (i + 1))) heq).mp htnew) htavoid
      have htlin : BusemannLinearTo ω t ρ := by
        have htl := PartE.busemannLinearTo_of_coalesce hg'.2
          (SelectorAux.coalesce_ray_tail _ (i + 1))
        exact DetourAux.busemannLinearTo_restore hle htold.2
          ((congrArg (fun ξ => BusemannLinearTo ξ t ρ) heq).mp htl)
      obtain ⟨j, hj⟩ := he
      have hu : ∃ k, O.Gp ρ ω' x (i + 1) = O.Gp ρ ω x k := by
        rcases Sym2.eq_iff.mp (hi.trans hj.symm) with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact ⟨j + 1, h2⟩
        · exact ⟨j, h2⟩
      obtain ⟨k, hk⟩ := hu
      have hcomp : Coalesce (O.Gp ρ ω (O.Gp ρ ω' x (i + 1))) (O.Gp ρ ω x) := by
        rw [hk]
        exact ⟨0, k, fun l => by simpa only [Nat.zero_add] using hcal.2.2.2.2 x k l⟩
      have hcbase := ((hgoodF ω hω.2).2.2.2 _ hs).1 (O.Gp ρ ω' x (i + 1)) x
      exact (PartD.endsLE_congr hcbase hcomp
        (PartA.coalesce_symmetric (SelectorAux.coalesce_ray_tail _ (i + 1)))).mp
          ((hmin _).1.2 t ⟨htold, htlin⟩)
    · have hold : O.Gp ρ ω' x ∈ rays ω x := by
        exact PartD.fusLow_mem_rays_of_avoid hle
          ((congrArg (fun ξ => O.Gp ρ ω' x ∈ rays ξ x) heq).mp hg'.1) huse
      have hlinold : BusemannLinearTo ω (O.Gp ρ ω' x) ρ := by
        exact DetourAux.busemannLinearTo_restore hle hold.2
          ((congrArg (fun ξ => BusemannLinearTo ξ (O.Gp ρ ω' x) ρ) heq).mp hg'.2)
      exact (hmin x).1.2 _ ⟨hold, hlinold⟩
  have hforward : cutLE C J ω' x (O.Gp ρ ω x) (O.Gp ρ ω' x) :=
    (PartD.endsLE_congr (PartA.coalesce_symmetric hcut)
      ⟨0, 0, fun _ => rfl⟩ ⟨0, 0, fun _ => rfl⟩).mp hback
  refine ⟨PartD.eq_of_coalesce_rays_proof hm' hg'.1 hray
    (PartD.coalesce_of_endsLE_of_endsLE hle' hforward), ?_⟩
  intro L hL j hj
  obtain ⟨q, hq, hlen, _⟩ := R418.Trap.exists_walk_of_ray hg.1 j
  have hxnonneg : (0 : ℤ) ≤ max |x.1| |x.2| := (abs_nonneg _).trans (le_max_left _ _)
  have hwnonneg : (0 : ℤ) ≤ max |w.1| |w.2| := (abs_nonneg _).trans (le_max_left _ _)
  have hxbox : max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) := by omega
  have hbound := hL x _ hxbox hj q (Glue.isPath_of_isGeodesic hm.1 hq) hq
  simpa only [hlen] using hbound

end AhlbergHoffman.A2.PartF
