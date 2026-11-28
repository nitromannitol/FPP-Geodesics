/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.InnerConeNeighborhoods
public import AhlbergHoffman.A2.PartC.WedgeAux.Additivity
public import AhlbergHoffman.R418.Sector.Bigeodesic

/-! # Inner directional cones of rooted geodesic wedges

The outer-cone estimate applied to the two exterior wedges excludes their far points from a
neighborhood of each strictly interior direction. The circular order of a finite geodesic then
places its endpoint in the intended wedge. Compactness makes the radius uniform.
-/

@[expose] public section

open Set Filter SimpleGraph AhlbergHoffman.Planar
open scoped Topology

namespace AhlbergHoffman.A2.PartC

namespace InnerCone

theorem isCompact_dir (g : ℕ → ℤ × ℤ) : IsCompact (dir g) := by
  have he : dir g = {u | ClusterPt u (Filter.map (fun k => unitDir (g k)) atTop)} ∩
      Metric.sphere (0 : Plane) 1 := by
    ext u
    simp only [dir, mem_ofPred_eq, mem_inter_iff, mem_sphere_zero_iff_norm]
    exact and_comm
  rw [he]
  exact (isCompact_sphere (0 : Plane) 1).of_isClosed_subset
    (isClosed_setOfPred_clusterPt.inter Metric.isClosed_sphere) inter_subset_right

theorem dir_subset_sphere (g : ℕ → ℤ × ℤ) : dir g ⊆ Metric.sphere (0 : Plane) 1 :=
  fun _ hu => mem_sphere_zero_iff_norm.mpr hu.1

theorem argCCW_between_complement {a k b e : Circle} (h : ArgCCW a k b)
    (hea : e ≠ a) (heb : e ≠ b) (he : ¬ ArgCCW a e b) :
    ArgCCW k e a ∧ ArgCCW b e k := by
  have hea' : (e : ℂ).arg ≠ (a : ℂ).arg := fun h => hea (Circle.injective_arg h)
  have heb' : (e : ℂ).arg ≠ (b : ℂ).arg := fun h => heb (Circle.injective_arg h)
  have ha0 := a.coe_ne_zero
  have hk0 := k.coe_ne_zero
  have hb0 := b.coe_ne_zero
  have he0 := e.coe_ne_zero
  unfold ArgCCW at *
  grind

theorem argCCW_between_complement_plane {a k b e : Plane}
    (ha : ‖a‖ = 1) (hk : ‖k‖ = 1) (hb : ‖b‖ = 1) (he : ‖e‖ = 1)
    (h : ArgCCW (complexOfPlane a) (complexOfPlane k) (complexOfPlane b))
    (hea : e ≠ a) (heb : e ≠ b)
    (hext : ¬ ArgCCW (complexOfPlane a) (complexOfPlane e) (complexOfPlane b)) :
    ArgCCW (complexOfPlane k) (complexOfPlane e) (complexOfPlane a) ∧
      ArgCCW (complexOfPlane b) (complexOfPlane e) (complexOfPlane k) := by
  have hinj {v w : Plane} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
      (hvw : directionCircle v = directionCircle w) : v = w := by
    have hh := congrArg planeOfCircle hvw
    simpa only [planeOfCircle_directionCircle hv, planeOfCircle_directionCircle hw] using hh
  rw [← coe_directionCircle ha, ← coe_directionCircle hk, ← coe_directionCircle hb] at h
  rw [← coe_directionCircle ha, ← coe_directionCircle he, ← coe_directionCircle hb] at hext
  have h' := argCCW_between_complement h (fun hh => hea (hinj he ha hh))
    (fun hh => heb (hinj he hb hh)) hext
  simpa only [coe_directionCircle ha, coe_directionCircle hk, coe_directionCircle hb,
    coe_directionCircle he] using h'

theorem rayCode_walkExtension_ne {ω : Config} {x z : ℤ × ℤ} {a : ℕ → ℤ × ℤ}
    (hω : IsMetricConfig ω) (ha : a ∈ rays ω x) (q : grid.Walk x z) (hz : z ∉ range a) :
    rayCode (walkExtension q) ≠ rayCode a := by
  intro heq
  have hext : walkExtension q = a := eq_of_rayCode_eq (walkExtension_adj q)
    (Glue.isRay_planar hω.1 ha.2).adj
    (by rw [walkExtension_eq q (Nat.zero_le _), Walk.getVert_zero, ha.1]) heq
  apply hz
  refine ⟨q.length, ?_⟩
  have hend := congrFun hext q.length
  rw [walkExtension_eq q le_rfl, Walk.getVert_length] at hend
  exact hend.symm

theorem cyc_of_not_two_intervals {α : Type*} [LinearOrder α] {a b e t : α}
    (h : Cyc a b e) (hta : t ≠ a) (htb : t ≠ b) (hte : t ≠ e)
    (hbe : ¬ Cyc b t e) (hea : ¬ Cyc e t a) : Cyc a t b := by
  unfold Cyc at *
  grind

/-- A strictly interior direction has a neighborhood whose sufficiently remote lattice points
belong to the wedge. This uses the outer estimate for the two exterior intervals. -/
theorem exists_mem_wedge_neighborhood {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp E : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW Rp E Rm)
    (hhull : Disjoint (dir E) (dir Rm ∪ dir Rp) ∧ ∀ e ∈ dir E, ∀ a ∈ dir Rm, ∀ b ∈ dir Rp,
      ¬ ArgCCW (complexOfPlane a) (complexOfPlane e) (complexOfPlane b))
    {k : Plane} (hk : ‖k‖ = 1)
    (hK : ∀ a ∈ dir Rm, ∀ b ∈ dir Rp,
      ArgCCW (complexOfPlane a) (complexOfPlane k) (complexOfPlane b)) :
    ∃ (U : Set Plane) (R : ℝ), IsOpen U ∧ k ∈ U ∧
      ∀ z : ℤ × ℤ, R < ‖toPlane (z - x)‖ → unitDir (z - x) ∈ U →
        z ∈ wedge Rm Rp E hω hRm hRp hE (Or.inr hext) := by
  obtain ⟨a, ha⟩ := R418.Sector.dir_nonempty (Glue.isRay_planar hω.1 hRm.2).tendsto_cofinite
  obtain ⟨b, hb⟩ := R418.Sector.dir_nonempty (Glue.isRay_planar hω.1 hRp.2).tendsto_cofinite
  have hEne (e : Plane) (he : e ∈ dir E) : e ≠ a ∧ e ≠ b := by
    constructor
    · intro heq
      subst e
      exact Set.disjoint_left.mp hhull.1 he (Or.inl ha)
    · intro heq
      subst e
      exact Set.disjoint_left.mp hhull.1 he (Or.inr hb)
  have hEorder (e : Plane) (he : e ∈ dir E) :
      ArgCCW (complexOfPlane k) (complexOfPlane e) (complexOfPlane a) ∧
        ArgCCW (complexOfPlane b) (complexOfPlane e) (complexOfPlane k) :=
    argCCW_between_complement_plane ha.1 hk hb.1 he.1 (hK a ha b hb)
      (hEne e he).1 (hEne e he).2 (hhull.2 e he a ha b hb)
  obtain ⟨N₁, hN₁o, hN₁c, hS₁, hkN₁, haN₁⟩ :=
    exists_open_angular_neighborhood_plane ((isCompact_dir Rp).union (isCompact_dir E))
      ⟨b, Or.inl hb⟩ (union_subset (dir_subset_sphere Rp) (dir_subset_sphere E)) hk ha.1 (by
        rintro s (hs | hs)
        · exact (hK a ha s hs).rotate
        · exact (hEorder s hs).1)
  obtain ⟨N₂, hN₂o, hN₂c, hS₂, hbN₂, hkN₂⟩ :=
    exists_open_angular_neighborhood_plane ((isCompact_dir E).union (isCompact_dir Rm))
      ⟨a, Or.inr ha⟩ (union_subset (dir_subset_sphere E) (dir_subset_sphere Rm)) hb.1 hk (by
        rintro s (hs | hs)
        · exact (hEorder s hs).2
        · exact (hK s hs b hb).rotate.rotate)
  obtain ⟨R₁, hR₁⟩ := exists_wedge_dir_mem_aux hω hRp hE hRm hext.rotate hN₁o hN₁c
    (fun _ hs => hS₁ (Or.inl hs)) (fun _ hs => hS₁ (Or.inr hs)) ⟨a, ha, haN₁⟩
  obtain ⟨R₂, hR₂⟩ := exists_wedge_dir_mem_aux hω hE hRm hRp hext.rotate.rotate hN₂o hN₂c
    (fun _ hs => hS₂ (Or.inl hs)) (fun _ hs => hS₂ (Or.inr hs)) ⟨b, hb, hbN₂⟩
  refine ⟨(closure N₁)ᶜ ∩ (closure N₂)ᶜ, max R₁ R₂,
    isClosed_closure.isOpen_compl.inter isClosed_closure.isOpen_compl, ⟨hkN₁, hkN₂⟩, ?_⟩
  intro z hzfar hzU
  have hnot₁ : z ∉ wedge Rp E Rm hω hRp hE hRm (Or.inr hext.rotate) := by
    intro hz
    exact hzU.1 (subset_closure (hR₁ z hz ((le_max_left R₁ R₂).trans_lt hzfar)))
  have hnot₂ : z ∉ wedge E Rm Rp hω hE hRm hRp (Or.inr hext.rotate.rotate) := by
    intro hz
    exact hzU.2 (subset_closure (hR₂ z hz ((le_max_right R₁ R₂).trans_lt hzfar)))
  have hza : z ∉ range Rm := fun hz => hnot₂
    (range_right_subset_wedge hω hE hRm hRp (Or.inr hext.rotate.rotate) hz)
  have hzb : z ∉ range Rp := fun hz => hnot₁
    (range_left_subset_wedge hω hRp hE hRm (Or.inr hext.rotate) hz)
  have hze : z ∉ range E := fun hz => hnot₁
    (range_right_subset_wedge hω hRp hE hRm (Or.inr hext.rotate) hz)
  obtain ⟨q, hq, -⟩ := hω.2.2 x z
  have hnot (u v : ℕ → ℤ × ℤ) (hu : z ∉ range u) (hv : z ∉ range v) :
      z ∉ range u ∪ range v := by simpa only [mem_union, not_or] using And.intro hu hv
  have hnotTree₁ : ¬ TreeSBtw Rp (walkExtension q) E := by
    intro ht
    apply hnot₁
    apply (mem_wedge_iff_of_endsCCW hω hRp hE hRm hext.rotate z).mpr
    exact Or.inr (Or.inr ((treeSBtw_iff_isRightOf_walkExtension hω hRp hE
      hext.rotate.left_ne_right.symm q hq (hnot Rp E hzb hze)).mp ht))
  have hnotTree₂ : ¬ TreeSBtw E (walkExtension q) Rm := by
    intro ht
    apply hnot₂
    apply (mem_wedge_iff_of_endsCCW hω hE hRm hRp hext.rotate.rotate z).mpr
    exact Or.inr (Or.inr ((treeSBtw_iff_isRightOf_walkExtension hω hE hRm
      hext.rotate.rotate.left_ne_right.symm q hq (hnot E Rm hze hza)).mp ht))
  have htree : TreeSBtw Rm (walkExtension q) Rp :=
    cyc_of_not_two_intervals (treeSBtw_of_endsCCW hω hRm hRp hE hext.rotate.rotate)
      (rayCode_walkExtension_ne hω hRm q hza) (rayCode_walkExtension_ne hω hRp q hzb)
      (rayCode_walkExtension_ne hω hE q hze) hnotTree₁ hnotTree₂
  apply (mem_wedge_iff_of_endsCCW hω hRm hRp hE hext z).mpr
  exact Or.inr (Or.inr ((treeSBtw_iff_isRightOf_walkExtension hω hRm hRp
    hext.left_ne_right.symm q hq (hnot Rm Rp hza hzb)).mp htree))

/-- Compactness gives one radius for all the strictly interior directions in `K`. -/
theorem exists_radius_mem_wedge {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp E : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW Rp E Rm)
    (hhull : Disjoint (dir E) (dir Rm ∪ dir Rp) ∧ ∀ e ∈ dir E, ∀ a ∈ dir Rm, ∀ b ∈ dir Rp,
      ¬ ArgCCW (complexOfPlane a) (complexOfPlane e) (complexOfPlane b))
    {K : Set Plane} (hKc : IsCompact K) (hKs : K ⊆ Metric.sphere (0 : Plane) 1)
    (hK : ∀ k ∈ K, ∀ a ∈ dir Rm, ∀ b ∈ dir Rp,
      ArgCCW (complexOfPlane a) (complexOfPlane k) (complexOfPlane b)) :
    ∃ R : ℝ, ∀ z : ℤ × ℤ, R < ‖toPlane (z - x)‖ → unitDir (z - x) ∈ K →
      z ∈ wedge Rm Rp E hω hRm hRp hE (Or.inr hext) := by
  classical
  have hlocal (k : K) : ∃ (U : Set Plane) (n : ℕ), IsOpen U ∧ (k : Plane) ∈ U ∧
      ∀ z : ℤ × ℤ, (n : ℝ) < ‖toPlane (z - x)‖ → unitDir (z - x) ∈ U →
        z ∈ wedge Rm Rp E hω hRm hRp hE (Or.inr hext) := by
    obtain ⟨U, R, hU, hkU, hR⟩ := exists_mem_wedge_neighborhood hω hRm hRp hE hext hhull
      (mem_sphere_zero_iff_norm.mp (hKs k.2)) (hK k k.2)
    obtain ⟨n, hn⟩ := exists_nat_gt R
    exact ⟨U, n, hU, hkU, fun z hz => hR z (hn.trans hz)⟩
  choose U n hU hkU hUn using hlocal
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover U hU (by
    intro k hk
    exact mem_iUnion.mpr ⟨⟨k, hk⟩, hkU ⟨k, hk⟩⟩)
  refine ⟨(t.sup n : ℕ), ?_⟩
  intro z hzfar hzK
  obtain ⟨k, hk⟩ := mem_iUnion.mp (ht hzK)
  obtain ⟨hkt, hzk⟩ := mem_iUnion.mp hk
  have hle : (n k : ℝ) ≤ (t.sup n : ℕ) := by exact_mod_cast (Finset.le_sup hkt : n k ≤ t.sup n)
  exact hUn k z (hle.trans_lt hzfar) hzk

end InnerCone

end AhlbergHoffman.A2.PartC
