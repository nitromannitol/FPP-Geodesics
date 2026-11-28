/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits.VerticalPoints
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Covariance
import Mathlib.Tactic

/-! # Vertices of the aligned routes (helper for U9c)

Concatenations (`appendSI`, `chainSI`) keep a vertex property of their parts, and a forward
portion of a road visits the road's vertices between its two occurrences (`forwardSI_support`).
Fix a vertex property `V` and a property `Vl ⊆ V` of link vertices such that every wall vertex
between two `Vl` vertices of the same wall is in `V`. Then:
* the chain of 62 transition links is in `V`, and its first and last attachments are link vertices
  (`tChain_support`);
* the incoming and outgoing routes are in `V` once their two road meetings are common vertices and
  the road vertices are in `Vl` (`incomingRoute_support`, `outgoingRoute_support`);
* det8's total primary crossing is in `V` once the baseline vertices are in `Vl`
  (`totalPrimaryCrossing_support`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement AhlbergHoffman.Strict.R415.Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Supports of concatenations -/

theorem mem_support_of_copy {u v u' v' x : ℤ × ℤ} {p : grid.Walk u v} {hu : u = u'}
    {hv : v = v'} (h : x ∈ (p.copy hu hv).support) : x ∈ p.support := by
  subst hu hv
  exact h

theorem appendSI_support {V : ℤ × ℤ → Prop} {p q r : SIPath}
    (h : Recipes.Output.appendSI p q = some r) (hp : ∀ v ∈ p.walk.support, V v)
    (hq : ∀ v ∈ q.walk.support, V v) : ∀ v ∈ r.walk.support, V v := by
  unfold Recipes.Output.appendSI at h
  split_ifs at h with he
  obtain rfl := Option.some.inj h
  intro v hv
  dsimp only at hv
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hv with hv | hv
  · exact hp v hv
  · rw [SimpleGraph.Walk.support_copy] at hv
    exact hq v hv

theorem chainSI_support {V : ℤ × ℤ → Prop} :
    ∀ (l : List SIPath) (p r : SIPath), Recipes.Output.chainSI p l = some r →
      (∀ v ∈ p.walk.support, V v) → (∀ q ∈ l, ∀ v ∈ q.walk.support, V v) →
        ∀ v ∈ r.walk.support, V v
  | [], p, r, h, hp, _ => by
    simp only [Recipes.Output.chainSI, Option.some.injEq] at h
    subst h
    exact hp
  | q :: rest, p, r, h, hp, hl => by
    simp only [Recipes.Output.chainSI] at h
    obtain ⟨pq, hpq, h'⟩ := Option.bind_eq_some_iff.mp h
    exact chainSI_support rest pq r h' (appendSI_support hpq hp (hl q (by simp)))
      (fun q' hq' => hl q' (by simp [hq']))

theorem mem_forwardPortion_support {R : ParametrizedWalk} {a b : ℤ} {h : a ≤ b} {v : ℤ × ℤ}
    (hv : v ∈ (forwardPortion R a b h).support) : ∃ m : ℤ, a ≤ m ∧ m ≤ b ∧ v = R.1.1 m := by
  rw [forwardPortion_support] at hv
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hv
  rw [List.mem_range] at hm
  have he := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  exact ⟨a + m, by omega, by omega, rfl⟩

theorem forwardSI_support {V : ℤ × ℤ → Prop} {R : ParametrizedWalk} {a b : ℤ} {r : SIPath}
    (h : Recipes.Output.forwardSI R a b = some r)
    (hR : ∀ m : ℤ, a ≤ m → m ≤ b → V (R.1.1 m)) : ∀ v ∈ r.walk.support, V v := by
  unfold Recipes.Output.forwardSI at h
  split_ifs at h with hab
  obtain rfl := Option.some.inj h
  intro v hv
  dsimp only at hv
  obtain ⟨m, h1, h2, rfl⟩ := mem_forwardPortion_support hv
  exact hR m h1 h2

/-! ### Selected links -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The two ends of a selected link are its wall attachments. -/
theorem selectedLink_ends (I : Run P p S) (w : WorldKey) (J : ℤ) (row : ℝ) (ω : I.Ω)
    {a b : ℤ} {q : SIPath}
    (hq : Closure.Output.selectedLink hPF hp hMoment hμ I w J row ω = some ((a, b), q)) :
    (Links.wall I w J ω).1.1 a ∈ q.walk.support ∧
      (Links.wall I w (J + 1) ω).1.1 b ∈ q.walk.support := by
  unfold Closure.Output.selectedLink at hq
  obtain ⟨κ, -, hκ⟩ := Option.bind_eq_some_iff.mp hq
  split_ifs at hκ with hel
  obtain ⟨hab, rfl⟩ := Prod.mk.inj (Option.some.inj hκ)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
  exact ⟨SimpleGraph.Walk.start_mem_support _, SimpleGraph.Walk.end_mem_support _⟩

/-- **The chain of transition links.** -/
theorem tChain_support (I : Run P p S) (o side : Fin 2) (i k : ℤ) (row : ℤ → ℝ) (ω : I.Ω)
    (V Vl : ℤ × ℤ → Prop) (hVl : ∀ v, Vl v → V v)
    (hlink : ∀ J : ℤ, k + 1 ≤ J → J ≤ k + 62 → ∀ (ab : ℤ × ℤ) (q : SIPath),
      Closure.Output.tLink hPF hp hMoment hμ I o side i J (row J) ω = some (ab, q) →
        ∀ v ∈ q.walk.support, Vl v)
    (harm : ∀ J x y m : ℤ, x ≤ m → m ≤ y → Vl ((transitionWall I o side i J ω).1.1 x) →
      Vl ((transitionWall I o side i J ω).1.1 y) → V ((transitionWall I o side i J ω).1.1 m)) :
    ∀ m : ℕ, m ≤ 61 → ∀ (x y : ℤ × ℤ) (path : SIPath),
      Closure.Output.tChain hPF hp hMoment hμ I o side i k row ω m = some (x, y, path) →
        (∃ q, Closure.Output.tLink hPF hp hMoment hμ I o side i (k + 1) (row (k + 1)) ω =
            some (x, q)) ∧
          (∃ q, Closure.Output.tLink hPF hp hMoment hμ I o side i (k + 1 + m)
            (row (k + 1 + m)) ω = some (y, q)) ∧
          ∀ v ∈ path.walk.support, V v := by
  intro m
  induction m with
  | zero =>
    intro _ x y path h
    simp only [Closure.Output.tChain, Option.map_eq_some_iff] at h
    obtain ⟨⟨ab, q⟩, hl, hxyp⟩ := h
    simp only [Prod.mk.injEq] at hxyp
    obtain ⟨rfl, rfl, rfl⟩ := hxyp
    refine ⟨⟨q, hl⟩, ⟨q, by rw [Nat.cast_zero, add_zero]; exact hl⟩,
      fun v hv => hVl v (hlink (k + 1) le_rfl (by omega) _ _ hl v hv)⟩
  | succ m ih =>
    intro hm x y path h
    simp only [Closure.Output.tChain] at h
    obtain ⟨⟨x', ⟨ya, yb⟩, cp⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨⟨la, lb⟩, lq⟩, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨arm, hcarm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨path', hpath', hxyp⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hxyp
    obtain ⟨rfl, rfl, rfl⟩ := hxyp
    obtain ⟨⟨q₁, hq₁⟩, ⟨qm, hqm⟩, hcV⟩ := ih (by omega) _ _ _ hc
    refine ⟨⟨q₁, hq₁⟩, ⟨lq, hl⟩, ?_⟩
    have hJ : k + 1 + (m : ℤ) + 1 = k + 1 + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have hb : Vl ((transitionWall I o side i (k + 1 + ((m + 1 : ℕ) : ℤ)) ω).1.1 yb) := by
      have h1 := (selectedLink_ends hPF hp hMoment hμ I _ _ _ ω hqm).2
      rw [hJ] at h1
      exact hlink (k + 1 + (m : ℤ)) (by omega) (by omega) _ _ hqm _ h1
    have ha : Vl ((transitionWall I o side i (k + 1 + ((m + 1 : ℕ) : ℤ)) ω).1.1 la) :=
      hlink _ (by omega) (by omega) _ _ hl _ (selectedLink_ends hPF hp hMoment hμ I _ _ _ ω hl).1
    refine chainSI_support _ _ _ hpath' hcV ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact forwardSI_support hcarm (fun u h1 h2 => harm _ _ _ u h1 h2 hb ha)
    · exact fun v hv => hVl v (hlink _ (by omega) (by omega) _ _ hl v hv)

/-- **The incoming route** is in `V`. -/
theorem incomingRoute_support (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (V Vl : ℤ × ℤ → Prop) (hVl : ∀ v, Vl v → V v)
    (hlink : ∀ J : ℤ, i + 1 ≤ J → J ≤ i + 62 → ∀ (ab : ℤ × ℤ) (q : SIPath),
      Closure.Output.tLink hPF hp hMoment hμ I o 0 i J (transitionRow I 0 i J) ω = some (ab, q) →
        ∀ v ∈ q.walk.support, Vl v)
    (harm : ∀ J x y m : ℤ, x ≤ m → m ≤ y → Vl ((transitionWall I o 0 i J ω).1.1 x) →
      Vl ((transitionWall I o 0 i J ω).1.1 y) → V ((transitionWall I o 0 i J ω).1.1 m))
    (hbase : ∀ m, Vl ((baselineRoad I o ω).1.1 m)) (hspare : ∀ m, Vl ((spareRoad I o ω).1.1 m))
    (hF : (baselineRoad I o ω).1.1
        (transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).1 =
      (transitionWall I o 0 i (i + 1) ω).1.1
        (transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).2)
    (hE : (spareRoad I o ω).1.1
        (transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63) ω).1 =
      (transitionWall I o 0 i (i + 63) ω).1.1
        (transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63) ω).2)
    {m : ℤ} {r : SIPath}
    (h : Closure.Output.incomingRoute hPF hp hMoment hμ I o i ω = some (m, r)) :
    ∀ v ∈ r.walk.support, V v := by
  unfold Closure.Output.incomingRoute at h
  dsimp only at h
  obtain ⟨⟨⟨a₁, b₁⟩, ⟨a, b⟩, cp⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p₀, hp₀, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p₁, hp₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pₑ, hpₑ, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r', hr', hmr⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨-, rfl⟩ := Prod.mk.inj hmr
  obtain ⟨⟨q₁, hq₁⟩, ⟨qe, hqe⟩, hcV⟩ := tChain_support hPF hp hMoment hμ I o 0 i i
    (transitionRow I 0 i) ω V Vl hVl hlink harm 61 le_rfl _ _ _ hc
  have h1 : Vl ((transitionWall I o 0 i (i + 1) ω).1.1 a₁) :=
    hlink (i + 1) le_rfl (by omega) _ _ hq₁ _ (selectedLink_ends hPF hp hMoment hμ I _ _ _ ω hq₁).1
  have h2 : Vl ((transitionWall I o 0 i (i + 63) ω).1.1 b) := by
    have he := (selectedLink_ends hPF hp hMoment hμ I _ _ _ ω hqe).2
    rw [show i + 1 + ((61 : ℕ) : ℤ) + 1 = i + 63 by push_cast; ring] at he
    exact hlink _ (by omega) (by omega) _ _ hqe _ he
  refine chainSI_support _ _ _ hr' (forwardSI_support hp₀ (fun u _ _ => hVl _ (hbase u))) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact forwardSI_support hp₁ (fun u h1' h2' => harm _ _ _ u h1' h2'
      (by rw [← hF]; exact hbase _) h1)
  · exact hcV
  · exact forwardSI_support hpₑ (fun u h1' h2' => harm _ _ _ u h1' h2' h2
      (by rw [← hE]; exact hspare _))

/-- **The outgoing route** is in `V`. -/
theorem outgoingRoute_support (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω)
    (V Vl : ℤ × ℤ → Prop) (hVl : ∀ v, Vl v → V v)
    (hlink : ∀ J : ℤ, j - 63 + 1 ≤ J → J ≤ j - 63 + 62 → ∀ (ab : ℤ × ℤ) (q : SIPath),
      Closure.Output.tLink hPF hp hMoment hμ I o 1 j J (transitionRow I 1 j J) ω = some (ab, q) →
        ∀ v ∈ q.walk.support, Vl v)
    (harm : ∀ J x y m : ℤ, x ≤ m → m ≤ y → Vl ((transitionWall I o 1 j J ω).1.1 x) →
      Vl ((transitionWall I o 1 j J ω).1.1 y) → V ((transitionWall I o 1 j J ω).1.1 m))
    (hbase : ∀ m, Vl ((baselineRoad I o ω).1.1 m)) (hspare : ∀ m, Vl ((spareRoad I o ω).1.1 m))
    (hF : (spareRoad I o ω).1.1
        (transitionMeeting I o 1 j (spareRoad I o ω) (10 * Recipes.Primary.slope I)
          (j - 63 + 1) ω).1 =
      (transitionWall I o 1 j (j - 63 + 1) ω).1.1
        (transitionMeeting I o 1 j (spareRoad I o ω) (10 * Recipes.Primary.slope I)
          (j - 63 + 1) ω).2)
    (hE : (baselineRoad I o ω).1.1
        (transitionMeeting I o 1 j (baselineRoad I o ω) 0 (j - 63 + 63) ω).1 =
      (transitionWall I o 1 j (j - 63 + 63) ω).1.1
        (transitionMeeting I o 1 j (baselineRoad I o ω) 0 (j - 63 + 63) ω).2)
    {m : ℤ} {r : SIPath}
    (h : Closure.Output.outgoingRoute hPF hp hMoment hμ I o j ω = some (m, r)) :
    ∀ v ∈ r.walk.support, V v := by
  unfold Closure.Output.outgoingRoute at h
  dsimp only at h
  obtain ⟨⟨⟨a₁, b₁⟩, ⟨a, b⟩, cp⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p₁, hp₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pₑ, hpₑ, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p_b, hp_b, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r', hr', hmr⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨-, rfl⟩ := Prod.mk.inj hmr
  obtain ⟨⟨q₁, hq₁⟩, ⟨qe, hqe⟩, hcV⟩ := tChain_support hPF hp hMoment hμ I o 1 j (j - 63)
    (transitionRow I 1 j) ω V Vl hVl hlink harm 61 le_rfl _ _ _ hc
  have h1 : Vl ((transitionWall I o 1 j (j - 63 + 1) ω).1.1 a₁) :=
    hlink (j - 63 + 1) le_rfl (by omega) _ _ hq₁ _
      (selectedLink_ends hPF hp hMoment hμ I _ _ _ ω hq₁).1
  have h2 : Vl ((transitionWall I o 1 j (j - 63 + 63) ω).1.1 b) := by
    have he := (selectedLink_ends hPF hp hMoment hμ I _ _ _ ω hqe).2
    rw [show j - 63 + 1 + ((61 : ℕ) : ℤ) + 1 = j - 63 + 63 by push_cast; ring] at he
    exact hlink _ (by omega) (by omega) _ _ hqe _ he
  refine chainSI_support _ _ _ hr'
    (forwardSI_support hp₁ (fun u h1' h2' => harm _ _ _ u h1' h2'
      (by rw [← hF]; exact hspare _) h1)) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact hcV
  · exact forwardSI_support hpₑ (fun u h1' h2' => harm _ _ _ u h1' h2' h2
      (by rw [← hE]; exact hbase _))
  · exact forwardSI_support hp_b (fun u _ _ => hVl _ (hbase u))

end Gauged

/-! ### The total primary crossing -/

theorem totalPrimaryBaseline_support (R : ParametrizedWalk) (W : ℤ → ParametrizedWalk)
    (s ε δ : ℝ) (off : ℤ → ℝ) (hε : 2 * ε < 1) (i : ℤ) (V : ℤ × ℤ → Prop)
    (hR : ∀ m, V (R.1.1 m)) :
    ∀ v ∈ (totalPrimaryBaseline R W s ε δ off hε i).support, V v := by
  intro v hv
  obtain ⟨m, -, -, rfl⟩ := mem_forwardPortion_support hv
  exact hR _

/-- **det8's total primary crossing** is in `V`. -/
theorem totalPrimaryCrossing_support (R : ParametrizedWalk) (W : ℤ → ParametrizedWalk)
    (s ε δ : ℝ) (off : ℤ → ℝ) (hε : 2 * ε < 1) (i : ℤ) (route : Option ((ℤ × ℤ) × SIPath))
    (V Vl : ℤ × ℤ → Prop) (hVl : ∀ v, Vl v → V v) (hR : ∀ m, Vl (R.1.1 m))
    (hlink : ∀ a b q, route = some ((a, b), q) → ∀ v ∈ q.walk.support, Vl v)
    (harm : ∀ J x y m : ℤ, x ≤ m → m ≤ y → Vl ((W J).1.1 x) → Vl ((W J).1.1 y) →
      V ((W J).1.1 m)) :
    ∀ v ∈ (totalPrimaryCrossing R W s ε δ off hε i route).support, V v := by
  rcases route with _ | ⟨⟨a, b⟩, q⟩
  · exact totalPrimaryBaseline_support R W s ε δ off hε i V (fun m => hVl _ (hR m))
  have hq := hlink a b q rfl
  intro v hv
  dsimp only [totalPrimaryCrossing] at hv
  split_ifs at hv with h₀ h₁ ht
  · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp (mem_support_of_copy hv) with hv | hv
    · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hv with hv | hv
      · obtain ⟨m, hm1, hm2, rfl⟩ := mem_forwardPortion_support hv
        refine harm i _ a _ hm1 hm2 ?_ ?_
        · rw [← primaryCut_vertex_eq_wall R (W i) i s (off i) ε δ h₀]
          exact hR _
        · rw [← ht.1]
          exact hq _ (SimpleGraph.Walk.start_mem_support _)
      · exact hVl _ (hq v (mem_support_of_copy hv))
    · obtain ⟨m, hm1, hm2, rfl⟩ := mem_forwardPortion_support hv
      refine harm (i + 1) b _ _ hm1 hm2 ?_ ?_
      · rw [← ht.2.1]
        exact hq _ (SimpleGraph.Walk.end_mem_support _)
      · rw [← primaryCut_vertex_eq_wall R (W (i + 1)) (i + 1 : ℤ) s (off (i + 1)) ε δ h₁]
        exact hR _
  · exact totalPrimaryBaseline_support R W s ε δ off hε i V (fun m => hVl _ (hR m)) v hv
  · exact totalPrimaryBaseline_support R W s ε δ off hε i V (fun m => hVl _ (hR m)) v hv
  · exact totalPrimaryBaseline_support R W s ε δ off hε i V (fun m => hVl _ (hR m)) v hv

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits
