/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BarrierAuxRecords
public import AhlbergHoffman.A2.PartA.References.BarrierAuxLaw

/-! # Measurable finite records for the polygon barrier -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem barrier_measurableSet_disjoint {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x) (x y : Z2) :
    MeasurableSet {w | Disjoint (Set.range (arrowPath (d w) x))
      (Set.range (arrowPath (d w) y))} := by
  have hm : ∀ a k, Measurable fun w => arrowPath (d w) a k := fun a k =>
    measurable_arrowPath hd a k
  have heq : {w | Disjoint (Set.range (arrowPath (d w) x))
      (Set.range (arrowPath (d w) y))} =
      ⋂ i, ⋂ j, {w | arrowPath (d w) x i ≠ arrowPath (d w) y j} := by
    ext w
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    change Disjoint (Set.range (arrowPath (d w) x)) (Set.range (arrowPath (d w) y)) ↔
      ∀ i j, arrowPath (d w) x i ≠ arrowPath (d w) y j
    rw [Set.disjoint_left]
    constructor
    · intro h i j hij
      have hnot : arrowPath (d w) x i ∉ Set.range (arrowPath (d w) y) := h ⟨i, rfl⟩
      exact hnot ⟨j, hij.symm⟩
    · intro h a ha hb
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, hj⟩ := hb
      exact h i j hj.symm
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    (measurableSet_eq_fun (hm x i) (hm y j)).compl


theorem barrier_measurable_normal {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x) (n x : Z2) (k : ℕ) :
    Measurable fun w => normalCoord n (arrowPath (d w) x k) := by
  have hm := measurable_arrowPath hd x k
  have hm1 := measurable_fst.comp hm
  have hm2 := measurable_snd.comp hm
  change Measurable (fun w => n.1 * (arrowPath (d w) x k).1 +
    n.2 * (arrowPath (d w) x k).2)
  exact (measurable_const.mul hm1).add (measurable_const.mul hm2)

theorem barrier_measurableSet_forward {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x) (n x : Z2) (t : ℤ) :
    MeasurableSet {w | ∀ m : ℕ, 0 < m → t < normalCoord n (arrowPath (d w) x m)} := by
  have heq : {w | ∀ m : ℕ, 0 < m → t < normalCoord n (arrowPath (d w) x m)} =
      ⋂ m : ℕ, if 0 < m then
        {w | t < normalCoord n (arrowPath (d w) x m)} else Set.univ := by
    ext w
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h m
      by_cases hm : 0 < m
      · simpa [hm] using h m hm
      · simp [hm]
    · intro h m hm
      have hm' := h m
      simpa [hm] using hm'
  rw [heq]
  exact MeasurableSet.iInter fun m => by
    split_ifs with hm
    · exact measurableSet_Ioi.preimage (barrier_measurable_normal hd n x m)
    · exact MeasurableSet.univ

theorem barrier_measurable_transverse {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x) (n x : Z2) (k : ℕ) :
    Measurable fun w => transverseCoord n (arrowPath (d w) x k) := by
  exact barrier_measurable_normal hd (-n.2, n.1) x k

theorem barrier_measurableSet_range {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x) (x z : Z2) :
    MeasurableSet {w | z ∈ range (arrowPath (d w) x)} := by
  have heq : {w | z ∈ range (arrowPath (d w) x)} =
      ⋃ k : ℕ, {w | arrowPath (d w) x k = z} := by ext w; simp
  rw [heq]
  exact MeasurableSet.iUnion fun k => measurableSet_eq_fun (measurable_arrowPath hd x k) measurable_const

theorem barrier_measurableSet_interior {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x)
    (n o v : Z2) (m R : ℤ) (u z : Z2) :
    MeasurableSet {w | barrierInteriorEdge n m R (arrowPath (d w) o) (arrowPath (d w) v) u z} := by
  have hu := (barrier_measurableSet_range hd o u).compl.inter
    (barrier_measurableSet_range hd v u).compl
  have hz := (barrier_measurableSet_range hd o z).compl.inter
    (barrier_measurableSet_range hd v z).compl
  exact (MeasurableSet.const _ |>.inter (MeasurableSet.const _ |>.inter
    (MeasurableSet.const _ |>.inter hu))).inter
    ((MeasurableSet.const _ |>.inter (MeasurableSet.const _ |>.inter
      (MeasurableSet.const _ |>.inter hz))).inter
      (MeasurableSet.const _ |>.inter (MeasurableSet.const _)))

theorem barrier_measurableSet_edge {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x)
    (n o v : Z2) (m R : ℤ) (e : Edge) :
    MeasurableSet {w | e ∈ barrierEdgeSet n m R (arrowPath (d w) o) (arrowPath (d w) v)} := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    have heq : {w | (⟨s(a, b), he⟩ : Edge) ∈
        barrierEdgeSet n m R (arrowPath (d w) o) (arrowPath (d w) v)} =
        {w | barrierInteriorEdge n m R (arrowPath (d w) o) (arrowPath (d w) v) a b} := by
      ext w
      exact barrier_mem_edges_iff he
    rw [heq]
    exact barrier_measurableSet_interior hd n o v m R a b

theorem barrier_measurable_boundaryCost (c : ℤ → ℤ → Z2) (m a b j k : ℤ) :
    Measurable fun ω => barrierBoundaryCost c ω m a b j k := by
  unfold barrierBoundaryCost barrierCutCost
  exact ((Finset.measurable_sum _ fun _ _ => R418.Shield.measurable_wt _ _).add
    (Shape.measurable_passageTime_real _ _)).add
      (Finset.measurable_sum _ fun _ _ => R418.Shield.measurable_wt _ _)

theorem barrier_measurableSet_cheap (c : ℤ → ℤ → Z2) (m a b j k : ℤ) (lam : ℝ) :
    MeasurableSet {ω | barrierCheap c ω m a b j k lam} := by
  have heq : {ω | barrierCheap c ω m a b j k lam} = ⋂ ip : ℤ, ⋂ iq : ℤ,
      {ω | a ≤ ip → ip ≤ b → j ≤ iq → iq ≤ k →
        barrierBoundaryCost c ω m a b j k < lam * (barrierL1 (c 0 ip) (c m iq) : ℝ)} := by
    ext ω
    simp only [barrierCheap, mem_iInter, mem_ofPred_eq]
  rw [heq]
  refine MeasurableSet.iInter fun ip => MeasurableSet.iInter fun iq => ?_
  exact (MeasurableSet.const _).imp ((MeasurableSet.const _).imp
    ((MeasurableSet.const _).imp ((MeasurableSet.const _).imp
      (measurableSet_lt (barrier_measurable_boundaryCost c m a b j k) measurable_const))))

/-- The three disjoint forward paths used by the barrier construction. -/
def barrierTripleEvent {Ω : Type*} (d : Ω → Z2 → Z2) (n o u v : Z2) : Set Ω :=
  {w | Disjoint (range (arrowPath (d w) o)) (range (arrowPath (d w) u)) ∧
    Disjoint (range (arrowPath (d w) u)) (range (arrowPath (d w) v)) ∧
    Disjoint (range (arrowPath (d w) o)) (range (arrowPath (d w) v)) ∧
    ∀ x ∈ ({o, u, v} : Set Z2), ∀ k : ℕ, 0 < k →
      cutThickness n < normalCoord n (arrowPath (d w) x k)}

theorem barrier_measurableSet_triple {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x) (n o u v : Z2) :
    MeasurableSet (barrierTripleEvent d n o u v) := by
  have heq : barrierTripleEvent d n o u v =
      {w | Disjoint (range (arrowPath (d w) o)) (range (arrowPath (d w) u))} ∩
      ({w | Disjoint (range (arrowPath (d w) u)) (range (arrowPath (d w) v))} ∩
      ({w | Disjoint (range (arrowPath (d w) o)) (range (arrowPath (d w) v))} ∩
      ({w | ∀ k : ℕ, 0 < k → cutThickness n < normalCoord n (arrowPath (d w) o k)} ∩
      ({w | ∀ k : ℕ, 0 < k → cutThickness n < normalCoord n (arrowPath (d w) u k)} ∩
      {w | ∀ k : ℕ, 0 < k → cutThickness n < normalCoord n (arrowPath (d w) v k)})))) := by
    ext w
    simp only [barrierTripleEvent, mem_ofPred_eq, mem_inter_iff, mem_insert_iff,
      mem_singleton_iff, forall_eq_or_imp, forall_eq]
  rw [heq]
  exact (barrier_measurableSet_disjoint hd o u).inter
    ((barrier_measurableSet_disjoint hd u v).inter
      ((barrier_measurableSet_disjoint hd o v).inter
        ((barrier_measurableSet_forward hd n o _).inter
          ((barrier_measurableSet_forward hd n u _).inter (barrier_measurableSet_forward hd n v _)))))

/-- A finite record of the two first exits, the last middle exit, the bounded outer traces,
the raising set, and the strict cost comparison. -/
def barrierFiniteEvent {Ω : Type*} (d : Ω → Z2 → Z2) (π : Ω → Config)
    (n : Z2) (c : ℤ → ℤ → Z2) (a b : ℤ) (u : Z2)
    (m : ℤ) (ia ic : ℕ) (j k : ℤ) (lv : ℕ) (x : Z2) (R : ℤ) (F : Finset Edge) (lam : ℝ) : Set Ω :=
  {w | normalCoord n x = m + 1 ∧ arrowPath (d w) u lv = x ∧
    (∀ l : ℕ, lv < l → m + 1 < normalCoord n (arrowPath (d w) u l)) ∧
    arrowPath (d w) (c 0 a) ia = c m j ∧ arrowPath (d w) (c 0 b) ic = c m k ∧
    normalCoord n (arrowPath (d w) (c 0 a) ia) = m ∧
    normalCoord n (arrowPath (d w) (c 0 b) ic) = m ∧
    (∀ l < ia, normalCoord n (arrowPath (d w) (c 0 a) l) < m) ∧
    (∀ l < ic, normalCoord n (arrowPath (d w) (c 0 b) l) < m) ∧
    (∀ l : ℕ, normalCoord n (arrowPath (d w) (c 0 a) l) ≤ m + 1 →
      |transverseCoord n (arrowPath (d w) (c 0 a) l)| ≤ R) ∧
    (∀ l : ℕ, normalCoord n (arrowPath (d w) (c 0 b) l) ≤ m + 1 →
      |transverseCoord n (arrowPath (d w) (c 0 b) l)| ≤ R) ∧
    (∀ e : Edge, e ∈ F ↔ e ∈ barrierEdgeSet n m (R + (m + 1 - cutThickness n))
      (arrowPath (d w) (c 0 a)) (arrowPath (d w) (c 0 b))) ∧
    barrierCheap c (π w) m a b j k lam}

theorem barrier_measurableSet_finiteEvent {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x)
    {π : Ω → Config} (hπ : Measurable π)
    (n : Z2) (c : ℤ → ℤ → Z2) (a b : ℤ) (u : Z2)
    (m : ℤ) (ia ic : ℕ) (j k : ℤ) (lv : ℕ) (x : Z2) (R : ℤ) (F : Finset Edge) (lam : ℝ) :
    MeasurableSet (barrierFiniteEvent d π n c a b u m ia ic j k lv x R F lam) := by
  have hlast : MeasurableSet {w | ∀ l : ℕ, lv < l →
      m + 1 < normalCoord n (arrowPath (d w) u l)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => (MeasurableSet.const _).imp
      (measurableSet_lt measurable_const (barrier_measurable_normal hd n u l))
  have hpre (z : Z2) (L : ℕ) : MeasurableSet {w | ∀ l < L,
      normalCoord n (arrowPath (d w) z l) < m} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => (MeasurableSet.const _).imp
      (measurableSet_lt (barrier_measurable_normal hd n z l) measurable_const)
  have hbound (z : Z2) : MeasurableSet {w | ∀ l : ℕ,
      normalCoord n (arrowPath (d w) z l) ≤ m + 1 →
        |transverseCoord n (arrowPath (d w) z l)| ≤ R} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l =>
      (measurableSet_le (barrier_measurable_normal hd n z l) measurable_const).imp
        (measurableSet_le ((measurable_of_countable (fun t : ℤ => |t|)).comp (barrier_measurable_transverse hd n z l)) measurable_const)
  have hF : MeasurableSet {w | ∀ e : Edge, e ∈ F ↔
      e ∈ barrierEdgeSet n m (R + (m + 1 - cutThickness n))
        (arrowPath (d w) (c 0 a)) (arrowPath (d w) (c 0 b))} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun e => (MeasurableSet.const _).iff
      (barrier_measurableSet_edge hd n (c 0 a) (c 0 b) m _ e)
  exact (MeasurableSet.const _).inter
    ((measurableSet_eq_fun (measurable_arrowPath hd u lv) measurable_const).inter
      (hlast.inter
        ((measurableSet_eq_fun (measurable_arrowPath hd (c 0 a) ia) measurable_const).inter
          ((measurableSet_eq_fun (measurable_arrowPath hd (c 0 b) ic) measurable_const).inter
            ((measurableSet_eq_fun (barrier_measurable_normal hd n (c 0 a) ia) measurable_const).inter
              ((measurableSet_eq_fun (barrier_measurable_normal hd n (c 0 b) ic) measurable_const).inter
                ((hpre (c 0 a) ia).inter ((hpre (c 0 b) ic).inter
                  ((hbound (c 0 a)).inter ((hbound (c 0 b)).inter
                    (hF.inter ((barrier_measurableSet_cheap c m a b j k lam).preimage hπ))))))))))))

end AhlbergHoffman.A2.PartA
