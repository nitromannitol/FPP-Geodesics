/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal
public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import AhlbergHoffman.A2.PartF.Route.TwoSided.Ends

/-!
# Reflection of the Palm space and its interior events

Reflect the bigeodesic witnesses and exchange the two
one-sided limits. All assertions in this file are deterministic.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace NoExtremalAux

/-- Reflecting a ray exchanges exclusion from a pair with exclusion from its image. -/
theorem reflected_ray_not_mem_pair (g a b : Ray) :
    (fun n => TwoSidedAux.gridHRefl (g n)) ∉ ({a, b} : Set Ray) ↔
      g ∉ ({(fun n => TwoSidedAux.gridHRefl (a n)),
        (fun n => TwoSidedAux.gridHRefl (b n))} : Set Ray) := by
  have he (g a : Ray) : (fun n => TwoSidedAux.gridHRefl (g n)) = a ↔
      g = (fun n => TwoSidedAux.gridHRefl (a n)) := by
    constructor
    · intro h
      funext n
      have := congrArg TwoSidedAux.gridHRefl (congrFun h n)
      simpa only [TwoSidedAux.gridHRefl_gridHRefl] using this
    · rintro rfl
      simp only [TwoSidedAux.gridHRefl_gridHRefl]
  simp only [mem_insert_iff, mem_singleton_iff, he]

end NoExtremalAux

/-- Reflection preserves Palm membership and each interior event. -/
theorem Route.F566 (hF463 : Stmt.F463) (hF458 : Stmt.F458)
    (hF459 : Stmt.F459) : Stmt.F566 := by
  intro P _ hP μ hμ Q hQ C _ J _ O _ t₀ δ₀ γ hc H₀ _
    Hv hHv Hr hHr Hc hHc Hs hHs J' hJl hJr C' hG _ O' hGp hGm _ _ hGnp hGnm _ _ ω ρ
  obtain ⟨hv, hr, hc'⟩ := TwoSidedAux.reflData_eq hHv hHr hHc
  have hi := (hF459 P hP hμ hQ Hs hHs J' hJl hJr).2.2.2.2.2.2.2.2.1
  have hs := hF463 P hP hμ hc Hv hHv Hr hHr Hc hHc Hs hHs C' hG J' hJl hJr ω 0
  have h0 : Hv 0 = 0 := by rw [hv]; rfl
  have hspace : (ω, ρ) ∈ palmSpace μ C' J' t₀ (H₀ : ℝ) ↔
      (Hc ω, Hs ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) := by
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    rw [hi, hs.2.1, hs.2.2.1, h0]
  have hcinv : Hc (Hc ω) = ω := by
    rw [hc', TwoSidedAux.configMap_gridHRefl_gridHRefl]
  have hsinv := (hF459 P hP hμ hQ Hs hHs J' hJl hJr).1
  have hmap : ∀ q : ℤ → Vertex, ∀ r : Slope,
      q ∈ Qbi₀ ω 0 (J'.int μ) → BusemannLinearTo ω (fun n : ℕ => q n) r →
      r ∈ J'.int μ →
      (fun n => Hv (q n)) ∈ Qbi₀ (Hc ω) 0 (J.int μ) ∧
        BusemannLinearTo (Hc ω) (fun n : ℕ => Hv (q n)) (Hs r) := by
    intro q r hq hb hri
    have ht := (hF458 Hv hHv Hr hHr Hc hHc Hs hHs ω)
    have hbt : BusemannLinearTo (Hc ω) (fun n : ℕ => Hv (q n)) (Hs r) := by
      simpa only [hr, hv] using (ht.2.2.2.2 _ r).2 hb
    refine ⟨mem_Qbi₀.2 ⟨?_, ?_, (ht.2.2.1 q).2 (Qbi.isBigeodesic hq),
      Hs r, (hi r).1 hri, hbt⟩, hbt⟩
    · rw [Qbi.zero hq, h0]
    · exact (show Function.Injective Hv from hv ▸ TwoSidedAux.gridHRefl.injective).comp (Qbi.injective hq)
  have hback : ∀ q : ℤ → Vertex,
      q ∈ Qbi₀ (Hc ω) 0 (J.int μ) → BusemannLinearTo (Hc ω) (fun n : ℕ => q n) (Hs ρ) →
      ρ ∈ J'.int μ →
      (fun n => Hv (q n)) ∈ Qbi₀ ω 0 (J'.int μ) ∧
        BusemannLinearTo ω (fun n : ℕ => Hv (q n)) ρ := by
    intro q hq hb hri
    have ht := hF458 Hv hHv Hr hHr Hc hHc Hs hHs (Hc ω)
    have hbt : BusemannLinearTo ω (fun n : ℕ => Hv (q n)) ρ := by
      simpa only [hr, hv, hcinv, hsinv] using (ht.2.2.2.2 _ (Hs ρ)).2 hb
    refine ⟨mem_Qbi₀.2 ⟨?_, ?_, ?_, ρ, hri, hbt⟩, hbt⟩
    · rw [Qbi.zero hq, h0]
    · exact (show Function.Injective Hv from hv ▸ TwoSidedAux.gridHRefl.injective).comp (Qbi.injective hq)
    · simpa only [hcinv] using (ht.2.2.1 q).2 (Qbi.isBigeodesic hq)
  have hnot (g a b : Ray) : g ∉ ({Hr b, Hr a} : Set Ray) ↔
      (fun n => Hv (g n)) ∉ ({a, b} : Set Ray) := by
    rw [hv, NoExtremalAux.reflected_ray_not_mem_pair]
    simp only [hr, Set.pair_comm]
  refine ⟨hspace, ?_, ?_⟩
  · constructor
    · rintro ⟨hz, q, hq, hb, hn⟩
      obtain ⟨hqt, hbt⟩ := hmap q ρ hq hb hz.1
      refine ⟨hspace.1 hz, _, hqt, hbt, ?_⟩
      rw [hGp, hGm, h0] at hn
      exact (hnot _ _ _).1 hn
    · rintro ⟨hz, q, hq, hb, hn⟩
      have hz' := hspace.2 hz
      obtain ⟨hqt, hbt⟩ := hback q hq hb hz'.1
      refine ⟨hz', _, hqt, hbt, ?_⟩
      rw [hGp, hGm, h0]
      apply (hnot _ _ _).2
      simpa only [hv, TwoSidedAux.gridHRefl_gridHRefl] using hn
  · constructor
    · rintro ⟨hz, q, hq, hb, hn⟩
      obtain ⟨hqt, hbt⟩ := hmap q ρ hq hb hz.1
      refine ⟨hspace.1 hz, _, hqt, hbt, ?_⟩
      rw [hGnp, hGnm, h0] at hn
      exact (hnot _ _ _).1 hn
    · rintro ⟨hz, q, hq, hb, hn⟩
      have hz' := hspace.2 hz
      obtain ⟨hqt, hbt⟩ := hback q hq hb hz'.1
      refine ⟨hz', _, hqt, hbt, ?_⟩
      rw [hGnp, hGnm, h0]
      apply (hnot _ _ _).2
      simpa only [hv, TwoSidedAux.gridHRefl_gridHRefl] using hn

end AhlbergHoffman.A2.PartF
