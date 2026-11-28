/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.Data
import Mathlib.Tactic

/-! # The input representation of the common world (H7, realization part)

Private inputs carry spatial locations; road positions,
auxiliary world starts and transition slots translate. The input representation consists of
the weights and an independent private product field on which lattice shifts act
measure-preservingly. The improved road is a road of the original class.

`World U d m` has the original weights and three further kinds of coordinates:
the private exterior weights of every completed world, road seeds and stored
phases. `outputField` packs exactly these further coordinates into ONE private
field, with their world laws, spatial locations and lattice shifts. The map
`realize` reads a world from an original configuration and a private array.
It is measure preserving onto the world law and keeps the original weights for
EVERY input (`weights_realize`), so in particular almost surely.

`IsWorldRoad.toRoad` then turns a world rule with the world-level road properties
into a `RoadWithInputRadius` whose rule is the world rule composed with `realize`.
No new probability space is introduced: the only other measure is the
input representation `P.prod (Measure.infinitePi (outputField ..).law)` of H7.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Output

local instance privateSampleMeasurable (U : PrivateField) : MeasurableSpace U.Sample :=
  U.sampleMeasurable

theorem toPlane_add (x y : ℤ × ℤ) : toPlane (x + y) = toPlane x + toPlane y := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- A lattice action on world keys. Global worlds may keep their key while auxiliary
world starts translate; the choice belongs to the output rule. -/
structure KeyShift where
  act : (ℤ × ℤ) → Equiv.Perm WorldKey
  act_zero : ∀ w, act 0 w = w
  act_add : ∀ z z' w, act (z + z') w = act z (act z' w)

/-- Every world key is fixed: the completed worlds are global. -/
def KeyShift.fixed : KeyShift where
  act _ := Equiv.refl _
  act_zero _ := rfl
  act_add _ _ _ := rfl

/-- Translate the starts of the worlds of the kinds in `T` and fix all other keys. With
`T = {incoming, outgoing}` this matches `Recipes/Primary/Worlds.lean`, whose transition
worlds have per-slot starts `k • period` while the primary world and the two baseline
completions are global. -/
def KeyShift.ofKinds (T : Set WorldKind) [DecidablePred (· ∈ T)] : KeyShift where
  act z :=
    { toFun := fun w => if w.1 ∈ T then (w.1, w.2 + z) else w
      invFun := fun w => if w.1 ∈ T then (w.1, w.2 - z) else w
      left_inv := by
        intro w
        by_cases h : w.1 ∈ T
        · simp [h]
        · simp [h]
      right_inv := by
        intro w
        by_cases h : w.1 ∈ T
        · simp [h]
        · simp [h] }
  act_zero w := by simp
  act_add z z' w := by
    by_cases h : w.1 ∈ T
    · simp only [Equiv.coe_fn_mk, h, ite_true]
      rw [add_comm z z', add_assoc]
    · simp [h]

variable (U : PrivateField) (d : Fin 2 → ℤ × ℤ) (m : ℕ+)

/-! ## The private field of non-original world coordinates -/

/-- All world primitives except the original weights: exterior weights of each world,
road seeds, and stored phases. -/
abbrev OutputIndex := (WorldKey × Edge) ⊕ ((RoadCopy d m × U.Index) ⊕ (WorldKey × (ℤ × ℤ)))

/-- One sample type for an exterior weight, a road seed, or a phase. -/
abbrev OutputSample := ℝ≥0 ⊕ (U.Sample ⊕ Fin (m : ℕ))

/-- The world coordinate of a non-original index. -/
def outputEmb : OutputIndex U d m → Primitive U d m
  | .inl (w, e) => .inl (some w, e)
  | .inr x => .inr x

/-- The world coordinate of an original weight. -/
def originalEmb (e : Edge) : Primitive U d m := .inl (none, e)

theorem outputEmb_injective : Function.Injective (outputEmb U d m) := by
  rintro (⟨w, e⟩ | x) (⟨w', e'⟩ | x') h <;> simp_all [outputEmb]

theorem originalEmb_injective : Function.Injective (originalEmb U d m) := by
  intro e e' h
  simpa [originalEmb] using h

/-- Original and non-original primitives partition the world coordinates. -/
def primitiveEquiv : Edge ⊕ OutputIndex U d m ≃ Primitive U d m where
  toFun := Sum.elim (originalEmb U d m) (outputEmb U d m)
  invFun
    | .inl (none, e) => .inl e
    | .inl (some w, e) => .inr (.inl (w, e))
    | .inr x => .inr (.inr x)
  left_inv := by rintro (e | (⟨w, e⟩ | x)) <;> rfl
  right_inv := by rintro (⟨_ | w, e⟩ | x) <;> rfl

theorem prod_primitive {M : Type*} [CommMonoid M] (s : Finset (Primitive U d m))
    (f : Primitive U d m → M) :
    ∏ p ∈ s, f p =
      (∏ e ∈ s.preimage (originalEmb U d m) (originalEmb_injective U d m).injOn,
        f (originalEmb U d m e)) *
      ∏ j ∈ s.preimage (outputEmb U d m) (outputEmb_injective U d m).injOn,
        f (outputEmb U d m j) := by
  classical
  let E := primitiveEquiv U d m
  have h1 : ∏ p ∈ s, f p = ∏ x ∈ s.map E.symm.toEmbedding, f (E x) := by
    rw [Finset.prod_map]
    simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
  rw [h1, ← Finset.toLeft_disjSum_toRight (u := s.map E.symm.toEmbedding), Finset.prod_disjSum]
  congr 1
  · refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext e
    simp only [Finset.mem_toLeft, Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_preimage]
    rfl
  · refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_toRight, Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_preimage]
    rfl

variable (F : Measure ℝ≥0)

/-- The world law of each non-original coordinate, carried on the common sample type. -/
def outputLaw : OutputIndex U d m → Measure (OutputSample U m)
  | .inl _ => F.map Sum.inl
  | .inr (.inl (_, i)) => (U.law i).map (Sum.inr ∘ Sum.inl)
  | .inr (.inr _) => (World.phaseLaw m).map (Sum.inr ∘ Sum.inr)

theorem outputLaw_isProbability [IsProbabilityMeasure F] (j : OutputIndex U d m) :
    IsProbabilityMeasure (outputLaw U d m F j) := by
  rcases j with _ | (⟨_, i⟩ | _)
  · change IsProbabilityMeasure (F.map Sum.inl)
    infer_instance
  · have := U.probability i
    change IsProbabilityMeasure ((U.law i).map (Sum.inr ∘ Sum.inl))
    infer_instance
  · change IsProbabilityMeasure ((World.phaseLaw m).map (Sum.inr ∘ Sum.inr))
    infer_instance

/-- The midpoint of an edge, its spatial location. -/
def edgeMidpoint (e : Edge) : Plane :=
  Sym2.lift ⟨fun x y => (1 / 2 : ℝ) • (toPlane x + toPlane y), fun x y => by
    simp only [add_comm]⟩ e.1

theorem edgeMidpoint_edgeShift (z : ℤ × ℤ) (e : Edge) :
    edgeMidpoint (Bridge.edgeShift z e) = edgeMidpoint e + toPlane z := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h x y =>
    simp only [edgeMidpoint, Bridge.coe_edgeShift, Sym2.map_mk, Sym2.lift_mk]
    rw [toPlane_add, toPlane_add]
    module

/-- Spatial locations: edge midpoints, the seeds' own locations
and phase sites. -/
def outputLocation : OutputIndex U d m → Plane
  | .inl (_, e) => edgeMidpoint e
  | .inr (.inl (_, i)) => U.location i
  | .inr (.inr (_, x)) => toPlane x

variable {U d m}

/-- Translation of road positions modulo their periods. -/
def positionShift (z : ℤ × ℤ) : Equiv.Perm (RoadPosition (d 0) ⊕ RoadPosition (d 1)) :=
  Equiv.sumCongr (Equiv.addRight (QuotientAddGroup.mk z : RoadPosition (d 0)))
    (Equiv.addRight (QuotientAddGroup.mk z : RoadPosition (d 1)))

/-- Translation of road copies: world key by `κ`, nominal origin modulo the period. -/
def copyShift (κ : KeyShift) (z : ℤ × ℤ) : Equiv.Perm (RoadCopy d m) :=
  Equiv.prodCongr (Equiv.prodCongr (κ.act z) (Equiv.refl _)) (positionShift z)

variable (U)

/-- The lattice action on non-original coordinates. -/
def outputShift (κ : KeyShift) (z : ℤ × ℤ) : Equiv.Perm (OutputIndex U d m) :=
  Equiv.sumCongr (Equiv.prodCongr (κ.act z) (Bridge.edgeShift z))
    (Equiv.sumCongr (Equiv.prodCongr (copyShift κ z) (U.shift z))
      (Equiv.prodCongr (κ.act z) (Equiv.addRight z)))

theorem outputShift_zero (κ : KeyShift) : outputShift U (d := d) (m := m) κ 0 = Equiv.refl _ := by
  ext j
  rcases j with ⟨w, e⟩ | (⟨⟨⟨w, a⟩, x⟩, i⟩ | ⟨w, x⟩)
  · simp [outputShift, κ.act_zero, Bridge.edgeShift_zero]
  · simp [outputShift, copyShift, positionShift, κ.act_zero, U.shift_zero]
  · simp [outputShift, κ.act_zero]

theorem outputShift_add (κ : KeyShift) (z z' : ℤ × ℤ) (j : OutputIndex U d m) :
    outputShift U κ (z + z') j = outputShift U κ z (outputShift U κ z' j) := by
  rcases j with ⟨w, e⟩ | (⟨⟨⟨w, a⟩, x⟩, i⟩ | ⟨w, x⟩)
  · simp [outputShift, κ.act_add, Bridge.edgeShift_add]
  · simp only [outputShift, copyShift, positionShift, Equiv.sumCongr_apply, Sum.map_inr,
      Sum.map_inl, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq,
      Equiv.coe_addRight, κ.act_add, U.shift_add]
    congr 3
    rcases x with x | x <;> simp [QuotientAddGroup.mk_add, add_comm, add_left_comm]
  · simp only [outputShift, Equiv.sumCongr_apply, Sum.map_inr, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.coe_addRight, κ.act_add]
    congr 3
    abel

theorem outputLocation_shift (κ : KeyShift) (z : ℤ × ℤ) (j : OutputIndex U d m) :
    outputLocation U d m (outputShift U κ z j) = outputLocation U d m j + toPlane z := by
  rcases j with ⟨w, e⟩ | (⟨r, i⟩ | ⟨w, x⟩)
  · exact edgeMidpoint_edgeShift z e
  · exact U.location_shift z i
  · exact toPlane_add x z

theorem outputLaw_shift (κ : KeyShift) (z : ℤ × ℤ) (j : OutputIndex U d m) :
    outputLaw U d m F (outputShift U κ z j) = outputLaw U d m F j := by
  rcases j with ⟨w, e⟩ | (⟨r, i⟩ | ⟨w, x⟩)
  · rfl
  · change (U.law (U.shift z i)).map _ = (U.law i).map _
    rw [U.law_shift]
  · rfl

variable (d m)

/-- ONE private field for both output directions: the world's non-original
coordinates with their laws, locations and lattice shifts. -/
abbrev outputField [IsProbabilityMeasure F] (κ : KeyShift) : PrivateField where
  Index := OutputIndex U d m
  Sample := OutputSample U m
  countable_index := by
    have := U.countable_index
    infer_instance
  sampleMeasurable := inferInstance
  law := outputLaw U d m F
  probability := outputLaw_isProbability U d m F
  location := outputLocation U d m
  shift := outputShift U κ
  shift_zero := outputShift_zero U κ
  shift_add := outputShift_add U κ
  location_shift := outputLocation_shift U κ
  law_shift := outputLaw_shift U F κ

/-! ## Reading a world from the input representation -/

/-- A sample point of `U.Sample`; it exists whenever `U` has an index. -/
def seedDefault (i : U.Index) : U.Sample :=
  Classical.choice (@nonempty_of_isProbabilityMeasure _ U.sampleMeasurable (U.law i) (U.probability i))

def decodeWeight : OutputSample U m → ℝ≥0 := Sum.elim id (fun _ => 0)

def decodeSeed (s₀ : U.Sample) : OutputSample U m → U.Sample :=
  Sum.elim (fun _ => s₀) (Sum.elim id (fun _ => s₀))

def decodePhase : OutputSample U m → Fin (m : ℕ) :=
  Sum.elim (fun _ => ⟨0, m.pos⟩) (Sum.elim (fun _ => ⟨0, m.pos⟩) id)

theorem measurable_decodeWeight : Measurable (decodeWeight U m) :=
  measurable_id.sumElim measurable_const

theorem measurable_decodeSeed (s₀ : U.Sample) : Measurable (decodeSeed U m s₀) :=
  measurable_const.sumElim (measurable_id.sumElim measurable_const)

theorem measurable_decodePhase :
    Measurable[inferInstance, (⊤ : MeasurableSpace (Fin (m : ℕ)))] (decodePhase U m) :=
  measurable_const.sumElim (measurable_const.sumElim measurable_from_top)

/-- The decoding of one non-original coordinate. -/
def decode : (j : OutputIndex U d m) → OutputSample U m → Sample U (outputEmb U d m j)
  | .inl _ => decodeWeight U m
  | .inr (.inl (_, i)) => decodeSeed U m (seedDefault U i)
  | .inr (.inr _) => decodePhase U m

theorem measurable_decode (j : OutputIndex U d m) : Measurable (decode U d m j) := by
  rcases j with _ | (⟨_, i⟩ | _)
  · exact measurable_decodeWeight U m
  · exact measurable_decodeSeed U m _
  · exact measurable_decodePhase U m

/-- The world read from an original configuration and a private array. -/
def realize (q : Config × (OutputIndex U d m → OutputSample U m)) : World U d m := fun p =>
  match p with
  | .inl (none, e) => q.1 e
  | .inl (some w, e) => decodeWeight U m (q.2 (.inl (w, e)))
  | .inr (.inl (r, i)) => decodeSeed U m (seedDefault U i) (q.2 (.inr (.inl (r, i))))
  | .inr (.inr (w, x)) => decodePhase U m (q.2 (.inr (.inr (w, x))))

theorem realize_outputEmb (q : Config × (OutputIndex U d m → OutputSample U m))
    (j : OutputIndex U d m) : realize U d m q (outputEmb U d m j) = decode U d m j (q.2 j) := by
  rcases j with _ | (_ | _) <;> rfl

/-- The original weights are kept for every input, not only almost surely. -/
theorem weights_realize (q : Config × (OutputIndex U d m → OutputSample U m)) :
    World.weights (realize U d m q) = q.1 := rfl

theorem measurable_realize :
    Measurable (realize U d m) := by
  refine measurable_pi_iff.mpr fun p => ?_
  rcases p with ⟨_ | w, e⟩ | (⟨r, i⟩ | ⟨w, x⟩)
  · exact (measurable_pi_apply e).comp measurable_fst
  · exact (measurable_decodeWeight U m).comp ((measurable_pi_apply _).comp measurable_snd)
  · exact (measurable_decodeSeed U m _).comp ((measurable_pi_apply _).comp measurable_snd)
  · exact (measurable_decodePhase U m).comp ((measurable_pi_apply _).comp measurable_snd)

theorem realize_preimage_pi (s : Finset (Primitive U d m)) (t : (p : Primitive U d m) → Set (Sample U p)) :
    realize U d m ⁻¹' (Set.pi (s : Set (Primitive U d m)) t) =
      (Set.pi (s.preimage (originalEmb U d m) (originalEmb_injective U d m).injOn : Set Edge)
        (fun e => (t (originalEmb U d m e) : Set ℝ≥0)) : Set Config) ×ˢ
      (Set.pi (s.preimage (outputEmb U d m) (outputEmb_injective U d m).injOn :
          Set (OutputIndex U d m))
        (fun j => decode U d m j ⁻¹' t (outputEmb U d m j))) := by
  ext q
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.coe_preimage, Finset.mem_coe]
  constructor
  · intro h
    refine ⟨fun e he => h _ he, fun j hj => ?_⟩
    have := h _ hj
    rwa [realize_outputEmb] at this
  · rintro ⟨h₀, h₁⟩ p hp
    rcases p with ⟨_ | w, e⟩ | (⟨r, i⟩ | ⟨w, x⟩)
    · exact h₀ e hp
    · exact h₁ (.inl (w, e)) hp
    · exact h₁ (.inr (.inl (r, i))) hp
    · exact h₁ (.inr (.inr (w, x))) hp

theorem outputLaw_decode (j : OutputIndex U d m) {T : Set (Sample U (outputEmb U d m j))}
    (hT : MeasurableSet T) :
    outputLaw U d m F j (decode U d m j ⁻¹' T) = World.coordinateLaw U d m F (outputEmb U d m j) T := by
  rcases j with ⟨w, e⟩ | (⟨r, i⟩ | ⟨w, x⟩)
  · change (F.map Sum.inl) (decodeWeight U m ⁻¹' T) = F T
    rw [Measure.map_apply measurable_inl ((measurable_decodeWeight U m) hT)]
    rfl
  · change ((U.law i).map (Sum.inr ∘ Sum.inl)) (decodeSeed U m (seedDefault U i) ⁻¹' T) = U.law i T
    rw [Measure.map_apply (measurable_inr.comp measurable_inl) ((measurable_decodeSeed U m _) hT)]
    rfl
  · change ((World.phaseLaw m).map (Sum.inr ∘ Sum.inr)) (decodePhase U m ⁻¹' T) = World.phaseLaw m T
    rw [Measure.map_apply (measurable_inr.comp measurable_inr) ((measurable_decodePhase U m) hT)]
    rfl

/-- The input representation is mapped exactly onto the world law. -/
theorem measurePreserving_realize {P : Measure Config} [IsProbabilityMeasure P]
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (κ : KeyShift) :
    letI := (outputField U d m F κ).sampleMeasurable
    MeasurePreserving (realize U d m) (P.prod (Measure.infinitePi (outputField U d m F κ).law))
      (World.law U d m F) := by
  let := (outputField U d m F κ).sampleMeasurable
  have := U.countable_index
  have hprob := outputLaw_isProbability U d m F
  refine ⟨measurable_realize U d m, ?_⟩
  rw [World.iid_eq_product hPF]
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_realize U d m)
      (MeasurableSet.pi s.countable_toSet fun i _ => ht i),
    realize_preimage_pi, Measure.prod_prod, prod_primitive U d m s]
  congr 1
  · exact Measure.infinitePi_pi _ (fun e _ => ht _)
  · rw [Measure.infinitePi_pi _ (fun j _ => (measurable_decode U d m j) (ht _))]
    exact Finset.prod_congr rfl fun j _ => outputLaw_decode U d m F j (ht _)

/-! ## The lattice action on the world -/

/-- The world shift matching `outputShift` and the configuration shift. -/
def worldShift (κ : KeyShift) (z : ℤ × ℤ) (ω : World U d m) : World U d m := fun p =>
  match p with
  | .inl (none, e) => ω (.inl (none, Bridge.edgeShift z e))
  | .inl (some w, e) => ω (.inl (some (κ.act z w), Bridge.edgeShift z e))
  | .inr (.inl (r, i)) => ω (.inr (.inl (copyShift κ z r, U.shift z i)))
  | .inr (.inr (w, x)) => ω (.inr (.inr (κ.act z w, x + z)))

theorem measurable_worldShift (κ : KeyShift) (z : ℤ × ℤ) :
    Measurable (worldShift U d m κ z) := by
  refine measurable_pi_iff.mpr fun p => ?_
  rcases p with ⟨_ | w, e⟩ | (⟨r, i⟩ | ⟨w, x⟩) <;> exact measurable_pi_apply _

theorem weights_worldShift (κ : KeyShift) (z : ℤ × ℤ) (ω : World U d m) :
    World.weights (worldShift U d m κ z ω) = World.weights ω ∘ Bridge.edgeShift z := rfl

/-- The covariance shift of the representation is the world shift. -/
theorem realize_shift [IsProbabilityMeasure F] (κ : KeyShift) (z : ℤ × ℤ)
    (q : Config × (OutputIndex U d m → OutputSample U m)) :
    realize U d m (q.1 ∘ Bridge.edgeShift z, q.2 ∘ (outputField U d m F κ).shift z) =
      worldShift U d m κ z (realize U d m q) := by
  funext p
  rcases p with ⟨_ | w, e⟩ | (⟨r, i⟩ | ⟨w, x⟩) <;> rfl

/-- The world law is invariant under every lattice shift. -/
theorem measurePreserving_worldShift {P : Measure Config} [IsProbabilityMeasure P]
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (κ : KeyShift) (z : ℤ × ℤ) :
    MeasurePreserving (worldShift U d m κ z) (World.law U d m F) (World.law U d m F) := by
  let := (outputField U d m F κ).sampleMeasurable
  have hρ := measurePreserving_realize U d m F hPF κ
  have hs := Roads.measurePreserving_inputShift hPF (outputField U d m F κ) z
  refine ⟨measurable_worldShift U d m κ z, ?_⟩
  have hc : worldShift U d m κ z ∘ realize U d m =
      realize U d m ∘ Roads.inputShift (outputField U d m F κ) z := by
    funext q
    simp only [Function.comp_apply, Roads.inputShift, Roads.privateShift, Shape.shift_apply]
    exact (realize_shift U d m F κ z q).symm
  rw [← hρ.map_eq, Measure.map_map (measurable_worldShift U d m κ z) hρ.measurable, hc,
    ← Measure.map_map hρ.measurable hs.measurable, hs.map_eq]

/-! ## World-level S2 roads -/

/-- Whether a world primitive lies in the radius-`L` input tube of a nominal window:
original edges as in the original tube, all other coordinates by their location. -/
def InTube (n : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (dir : Plane) (L a b : ℝ) :
    Primitive U d m → Prop
  | .inl (none, e) => e ∈ P10.tubeEdges n frame dir L a b
  | .inl (some _, e) => (1 / (n : ℝ)) • edgeMidpoint e ∈ P10.roadTube frame dir L a b
  | .inr (.inl (_, i)) => (1 / (n : ℝ)) • U.location i ∈ P10.roadTube frame dir L a b
  | .inr (.inr (_, x)) => (1 / (n : ℝ)) • toPlane x ∈ P10.roadTube frame dir L a b

/-- The world primitives in the input tube of a nominal window. -/
def worldTube (n : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (dir : Plane) (L a b : ℝ) :
    Set (Primitive U d m) :=
  {p | InTube U d m n frame dir L a b p}

theorem measurable_realize_tube [IsProbabilityMeasure F] (κ : KeyShift) (n : ℕ+)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (dir : Plane) (L a b : ℝ) :
    Measurable[P10.roadInputSigma (outputField U d m F κ) n frame dir L a b,
      World.observation (worldTube U d m n frame dir L a b)] (realize U d m) := by
  let := (outputField U d m F κ).sampleMeasurable
  let obs := fun q : Config × (OutputIndex U d m → OutputSample U m) =>
    ((fun e : P10.tubeEdges n frame dir L a b => q.1 e.1),
      fun i : P10.tubePrivate (outputField U d m F κ) n frame dir L a b => q.2 i.1)
  have hobs : Measurable[P10.roadInputSigma (outputField U d m F κ) n frame dir L a b] obs :=
    comap_measurable obs
  rw [measurable_iff_comap_le, World.observation, MeasurableSpace.comap_iSup]
  refine iSup_le fun p => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hp => ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  rcases p with ⟨_ | w, e⟩ | (⟨r, i⟩ | ⟨w, x⟩)
  · exact ((measurable_pi_apply (⟨e, hp⟩ : P10.tubeEdges n frame dir L a b)).comp
      measurable_fst).comp hobs
  · exact (measurable_decodeWeight U m).comp
      (((measurable_pi_apply (⟨.inl (w, e), hp⟩ :
        P10.tubePrivate (outputField U d m F κ) n frame dir L a b)).comp measurable_snd).comp hobs)
  · exact (measurable_decodeSeed U m _).comp
      (((measurable_pi_apply (⟨.inr (.inl (r, i)), hp⟩ :
        P10.tubePrivate (outputField U d m F κ) n frame dir L a b)).comp measurable_snd).comp hobs)
  · exact (measurable_decodePhase U m).comp
      (((measurable_pi_apply (⟨.inr (.inr (w, x)), hp⟩ :
        P10.tubePrivate (outputField U d m F κ) n frame dir L a b)).comp measurable_snd).comp hobs)

/-- The world-level S2 properties of a world rule: exactly the fields of
`RoadWithInputRadius`, with the input tube read on world primitives, the lattice
shift acting on the world, and all almost-sure statements under the world law. -/
structure IsWorldRoad (κ : KeyShift) (n : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (dir : Plane)
    (r L : ℝ) (R : World U d m → ParametrizedWalk) : Prop where
  period_lattice : ∃ z : ℤ × ℤ, toPlane z = (n : ℝ) • dir
  measurable_rule : Measurable (fun ω => (R ω).1)
  tracking : ∀ᵐ ω ∂World.law U d m F, ∀ u : ℝ,
    ‖frame ((1 / (n : ℝ)) • walkPoint (R ω) u - (R ω).1.2 u • dir)‖ ≤ r
  locality : ∀ a b : ℝ, ∀ hab : a ≤ b,
    Measurable[World.observation (worldTube U d m n frame dir L a b), borel _]
      (fun ω => roadRecord (R ω) a b hab)
  covariance : ∀ᵐ ω ∂World.law U d m F, ∀ (i : ℤ) (z : ℤ × ℤ),
    toPlane z = (n : ℝ) • ((i : ℝ) • dir) →
      ∃ k : ℤ, (∀ j : ℤ, (R ω).1.1 (j + k) = (R (worldShift U d m κ z ω)).1.1 j + z) ∧
        ∀ t : ℝ, (R ω).1.2 (t + k) = (R (worldShift U d m κ z ω)).1.2 t + i
  finite_period_mean : ∀ i : ℤ,
    Integrable (fun ω => roadPeriodCost (World.weights ω) (R ω) i) (World.law U d m F)

/-- A world-level road is a `RoadWithInputRadius` on the input representation,
with rule the world rule composed with `realize`. -/
def IsWorldRoad.toRoad {P : Measure Config} [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {κ : KeyShift} {n : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)}
    {dir : Plane} {r L : ℝ} {R : World U d m → ParametrizedWalk}
    (h : IsWorldRoad U d m F κ n frame dir r L R) :
    P10.RoadWithInputRadius P n frame dir r L (outputField U d m F κ) where
  period_lattice := h.period_lattice
  rule q := R (realize U d m q)
  measurable_rule := by
    let := (outputField U d m F κ).sampleMeasurable
    exact h.measurable_rule.comp (measurable_realize U d m)
  tracking := by
    let := (outputField U d m F κ).sampleMeasurable
    exact (measurePreserving_realize U d m F hPF κ).quasiMeasurePreserving.ae h.tracking
  locality a b hab :=
    (h.locality a b hab).comp (measurable_realize_tube U d m F κ n frame dir L a b)
  covariance := by
    let := (outputField U d m F κ).sampleMeasurable
    filter_upwards [(measurePreserving_realize U d m F hPF κ).quasiMeasurePreserving.ae
      h.covariance] with q hq
    intro i z hz
    simp only [realize_shift U d m F κ z q]
    exact hq i z hz
  finite_period_mean i := by
    let := (outputField U d m F κ).sampleMeasurable
    exact (measurePreserving_realize U d m F hPF κ).integrable_comp_of_integrable
      (h.finite_period_mean i)

end AhlbergHoffman.Strict.R415.Recipes.Output
