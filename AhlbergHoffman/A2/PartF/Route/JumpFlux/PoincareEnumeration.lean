/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.PoincareIsolation
public import AhlbergHoffman.A2.PartF.Route.JumpFlux.PoincareDeduplicate

/-!
# Borel enumeration of jump slopes

Each jump is isolated among jumps above a suitable
threshold in a rational interval. Select the unique jump in each such interval
and keep its first occurrence in a countable enumeration.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpFluxAux

abbrev IntervalCode (J : Chart) := {c : Vertex × Vertex × ℕ × ℚ × ℚ //
  Chart.r J.ρl ≤ c.2.2.2.1 ∧ c.2.2.2.1 < c.2.2.2.2 ∧
    (c.2.2.2.2 : ℝ) ≤ Chart.r J.ρr}

def codedIntervalJumps (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided)
    (c : IntervalCode J) (ω : Config) : Set Slope :=
  intervalJumps P μ J O c.val.1 c.val.2.1 c.val.2.2.1 c.val.2.2.2.1 c.val.2.2.2.2 ω

end JumpFluxAux
open JumpFluxAux

theorem Route.F534 (hF530 : Stmt.F530) (hF533 : Stmt.F533) (hF222 : Stmt.F222)
    (hF231 : Stmt.F231) : Stmt.F534 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  classical
  have hsels : ∀ o : Option (IntervalCode J),
      ∃ (Ω dom : Set Config) (f : Config → Slope), MeasurableSet Ω ∧
        (∀ᵐ ω ∂P, ω ∈ Ω) ∧ MeasurableSet dom ∧ Measurable f ∧
          ∀ ω ∈ Ω, ∀ s, (ω ∈ dom ∧ f ω = s) ↔
            match o with
            | none => False
            | some c => s ∈ codedIntervalJumps P μ J O c ω ∧
                (codedIntervalJumps P μ J O c ω).Subsingleton := by
    intro o
    cases o with
    | none =>
      refine ⟨univ, ∅, fun _ => 0, MeasurableSet.univ, Filter.Eventually.of_forall (fun _ => mem_univ _),
        MeasurableSet.empty, measurable_const, ?_⟩
      intro ω _ s
      simp
    | some c =>
      exact exists_interval_selector hF533 hF222 P hP hμ hQ hC hJ hO
        c.val.1 c.val.2.1 c.val.2.2.1 c.val.2.2.2.1 c.val.2.2.2.2
        c.property.1 c.property.2.1 c.property.2.2
  choose Ω dom f hΩ hΩae hdom hf hsel using hsels
  let : Encodable (IntervalCode J) := Encodable.ofCountable _
  let d : ℕ → Set Config := fun n => dom (Encodable.decode (α := IntervalCode J) n)
  let g : ℕ → Config → Slope := fun n => f (Encodable.decode (α := IntervalCode J) n)
  obtain ⟨d', hd', hcover, huniq⟩ := exists_deduplicated_domains d g
    (fun n => hdom (Encodable.decode (α := IntervalCode J) n))
    (fun n => hf (Encodable.decode (α := IntervalCode J) n))
  let G : Set Config := {ω |
    (∀ t ∈ slopeSet P ∩ J.int μ, ∀ x y : Vertex,
      OneSideSpec C (t ∈ accRight μ (slopeSet P) Q J) (rightFilter μ Q J t)
        t ω x y (O.Gp t ω x) (O.Gnp t ω x) (O.Bp t ω x y) (O.Bnp t ω x y) ∧
      OneSideSpec C (t ∈ accLeft μ (slopeSet P) Q J) (leftFilter μ Q J t)
        t ω x y (O.Gm t ω x) (O.Gnm t ω x) (O.Bm t ω x y) (O.Bnm t ω x y)) ∧
    jumpSet P μ J O ω ⊆ smoothSlopes μ (slopeSet P) Q ∩ J.int μ ∩
      accLeft μ (slopeSet P) Q J ∩ accRight μ (slopeSet P) Q J}
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := hO.and (hF530 P hP hμ hQ hC hJ hO)
  let Ω₀ := (toMeasurable P Gᶜ)ᶜ
  have hΩ₀ : MeasurableSet Ω₀ := (measurableSet_toMeasurable _ _).compl
  have hΩ₀ae : ∀ᵐ ω ∂P, ω ∈ Ω₀ := by
    apply ae_iff.mpr
    change P ((toMeasurable P Gᶜ)ᶜ)ᶜ = 0
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.mp hGae
  have hΩ₀G : Ω₀ ⊆ G := compl_subset_comm.mpr (subset_toMeasurable _ _)
  let Ω₂ := Ω₀ ∩ ⋂ o : Option (IntervalCode J), Ω o
  have hΩ₂ : MeasurableSet Ω₂ := hΩ₀.inter (MeasurableSet.iInter hΩ)
  have hΩ₂ae : ∀ᵐ ω ∂P, ω ∈ Ω₂ := by
    filter_upwards [hΩ₀ae, ae_all_iff.mpr hΩae] with ω hω hωall
    exact ⟨hω, mem_iInter.mpr hωall⟩
  refine ⟨Ω₂, d', g, hΩ₂, hΩ₂ae, hd', (fun n => hf (Encodable.decode (α := IntervalCode J) n)), ?_⟩
  intro ω hω
  refine ⟨?_, huniq ω⟩
  ext s
  rw [mem_ofPred_eq, hcover]
  constructor
  · intro hs
    have hgood := hΩ₀G hω.1
    obtain ⟨x, y, n, a, b, ha, hab, hb, heq⟩ :=
      exists_isolating_interval hF231 hJ hgood.1 hgood.2 hs
    let c : IntervalCode J := ⟨(x, y, n, a, b), ha, hab, hb⟩
    have hcs : s ∈ codedIntervalJumps P μ J O c ω ∧
        (codedIntervalJumps P μ J O c ω).Subsingleton := by
      change s ∈ intervalJumps P μ J O x y n a b ω ∧
        (intervalJumps P μ J O x y n a b ω).Subsingleton
      rw [heq]
      exact ⟨mem_singleton s, subsingleton_singleton⟩
    have hs' := (hsel (some c) ω (mem_iInter.mp hω.2 (some c)) s).mpr hcs
    refine ⟨Encodable.encode c, ?_⟩
    simpa only [d, g, Encodable.encodek] using hs'
  · rintro ⟨m, hm, he⟩
    have hsel' := (hsel (Encodable.decode (α := IntervalCode J) m) ω
      (mem_iInter.mp hω.2 _) s).mp ⟨hm, he⟩
    cases ho : Encodable.decode (α := IntervalCode J) m with
    | none => simp only [ho] at hsel'
    | some c =>
      simp only [ho] at hsel'
      have hs := hsel'.1
      refine ⟨hs.1.1, hs.1.2, ?_⟩
      intro hB
      have hval := congrFun (congrFun hB c.val.1) c.val.2.1
      have hpos := hs.2.2.2
      rw [hval, sub_self, abs_zero] at hpos
      have : (0 : ℝ) < 1 / ((c.val.2.2.1 : ℝ) + 1) := by positivity
      linarith

end AhlbergHoffman.A2.PartF
