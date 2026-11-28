/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.PackingAux.Sublinear.Counting
public import AhlbergHoffman.Infra.Shape.Radial
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! # Measurable maximizing families of finite simple geodesics

Finite paths suffice for the packing limit. Their length is larger than the
number of vertices in the root box, so their number is bounded by its boundary.
Selection is over a countable type, using the least successful natural code.
-/

@[expose] public section

open Set SimpleGraph MeasureTheory

namespace AhlbergHoffman.A2.PartC.Packing

abbrev WalkData := Σ u : Vertex, Σ v : Vertex, grid.Walk u v

abbrev Family := Σ k : ℕ, Fin k → WalkData

instance : Countable WalkData := inferInstance

instance : Countable Family := inferInstance

instance : Nonempty Family := ⟨⟨0, Fin.elim0⟩⟩

instance : MeasurableSpace Family := ⊤

def IsPacking (ω : Config) (n L : ℕ) (f : Family) : Prop :=
  (∀ i, (f.2 i).2.2.IsPath ∧ (f.2 i).2.2.length = L ∧ (f.2 i).1 ∈ box n ∧
    IsGeodesic ω (f.2 i).2.2) ∧
  Pairwise fun i j => Disjoint {x | x ∈ (f.2 i).2.2.support} {x | x ∈ (f.2 j).2.2.support}

theorem isPacking_empty (ω : Config) (n L : ℕ) :
    IsPacking ω n L ⟨0, Fin.elim0⟩ :=
  ⟨fun i => i.elim0, fun i => i.elim0⟩

theorem measurableSet_isPacking (n L : ℕ) (f : Family) :
    MeasurableSet {ω | IsPacking ω n L f} := by
  have he : {ω | IsPacking ω n L f} =
      (⋂ i : Fin f.1, ({_ω : Config | (f.2 i).2.2.IsPath} ∩
        ({_ω : Config | (f.2 i).2.2.length = L} ∩
          ({_ω : Config | (f.2 i).1 ∈ box n} ∩
            {ω | IsGeodesic ω (f.2 i).2.2})))) ∩
      {_ω : Config | Pairwise fun i j =>
        Disjoint {x | x ∈ (f.2 i).2.2.support} {x | x ∈ (f.2 j).2.2.support}} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, IsPacking]
  rw [he]
  refine (MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.const _)
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (measurableSet_eq_fun
      (Shape.measurable_walkCost (f.2 i).2.2) (Shape.measurable_passageTime _ _))))

theorem size_le_boundary {ω : Config} {n L : ℕ} {f : Family}
    (hf : IsPacking ω n L f) (hL : (box n).card ≤ L) : f.1 ≤ 8 * (n + 1) :=
  card_le_boundary (fun i => (f.2 i).2.2) (fun i => (hf.1 i).1)
    (fun i => (hf.1 i).2.2.1) (fun i => by rw [(hf.1 i).2.1]; exact hL) hf.2

noncomputable def finitePacking (ω : Config) (n L : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ f : Family, f.1 = k ∧ IsPacking ω n L f) (8 * (n + 1))

theorem measurable_finitePacking (n L : ℕ) : Measurable fun ω => finitePacking ω n L := by
  classical
  apply measurable_findGreatest
  intro k _
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun f =>
    (MeasurableSet.const (f.1 = k)).inter (measurableSet_isPacking n L f)

theorem exists_finitePacking (ω : Config) (n L : ℕ) :
    ∃ f : Family, f.1 = finitePacking ω n L ∧ IsPacking ω n L f := by
  classical
  exact Nat.findGreatest_spec
    (P := fun k => ∃ f : Family, f.1 = k ∧ IsPacking ω n L f)
    (m := 0) (Nat.zero_le _) ⟨⟨0, Fin.elim0⟩, rfl, isPacking_empty ω n L⟩

theorem le_finitePacking {ω : Config} {n L : ℕ} {f : Family}
    (hf : IsPacking ω n L f) (hL : (box n).card ≤ L) : f.1 ≤ finitePacking ω n L := by
  classical
  exact Nat.le_findGreatest (size_le_boundary hf hL) ⟨f, rfl, hf⟩

theorem rayPacking_le_finitePacking (ω : Config) (n L : ℕ) (hL : (box n).card ≤ L) :
    rayPacking ω n ≤ finitePacking ω n L := by
  obtain ⟨g, hg, hd⟩ := exists_rayPacking ω n
  choose ha hgeo using fun i => (hg i).1.2
  let p i := Glue.rayPrefix (g i) (ha i) L
  let f : Family := ⟨rayPacking ω n, fun i => ⟨g i 0, g i L, p i⟩⟩
  apply le_finitePacking (f := f) (hL := hL)
  constructor
  · intro i
    refine ⟨?_, Glue.length_rayPrefix (g i) (ha i) L, mem_box.2 (hg i).2.2,
      Glue.isGeodesic_rayPrefix (ha i) (hgeo i) L⟩
    rw [Walk.isPath_def, Glue.support_rayPrefix]
    exact List.nodup_range.map (hg i).2.1
  · intro i j hij
    apply (hd hij).mono
    · intro x hx
      simp only [f, p, Glue.support_rayPrefix, List.mem_map, List.mem_range] at hx
      obtain ⟨a, -, rfl⟩ := hx
      exact ⟨a, rfl⟩
    · intro x hx
      simp only [f, p, Glue.support_rayPrefix, List.mem_map, List.mem_range] at hx
      obtain ⟨a, -, rfl⟩ := hx
      exact ⟨a, rfl⟩

theorem exists_measurable_choice {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Y] [Nonempty Y] (R : X → Y → Prop)
    (hm : ∀ y, MeasurableSet {x | R x y}) (he : ∀ x, ∃ y, R x y) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, R x (f x) := by
  classical
  obtain ⟨e, he'⟩ := exists_surjective_nat Y
  have hex : ∀ x, ∃ j, R x (e j) := fun x =>
    let ⟨y, hy⟩ := he x
    let ⟨j, hj⟩ := he' y
    ⟨j, hj ▸ hy⟩
  refine ⟨fun x => e (Nat.find (hex x)), ?_, fun x => Nat.find_spec (hex x)⟩
  exact measurable_from_nat.comp (measurable_find hex fun j => hm (e j))

theorem exists_measurable_maximizer (n L : ℕ) :
    ∃ f : Config → Family, Measurable f ∧
      ∀ ω, (f ω).1 = finitePacking ω n L ∧ IsPacking ω n L (f ω) := by
  apply exists_measurable_choice (fun ω f =>
    f.1 = finitePacking ω n L ∧ IsPacking ω n L f)
  · intro f
    exact (measurableSet_eq_fun measurable_const (measurable_finitePacking n L)).inter
      (measurableSet_isPacking n L f)
  · exact fun ω => exists_finitePacking ω n L

end AhlbergHoffman.A2.PartC.Packing
