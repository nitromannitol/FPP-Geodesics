/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Common
public import AhlbergHoffman.A2.PartB.TransferAux.Select
public import AhlbergHoffman.A2.PartB.IdealAux.SectorOrder

/-!
# Countably many measurable rooted cylinder extrema

The countable index includes both extrema of every finite-prefix cylinder.
Around every strict interior ray a sufficiently long cylinder remains inside
the interval, so the retained interior extrema approximate every finite prefix.
No covariance of a root-zero selection is inferred from this rooted result.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

private abbrev PrefixData := Σ m : ℕ, Fin (m + 1) → Vertex

private def prefixRay (p : PrefixData) : Ray := fun k =>
  if h : k < p.1 + 1 then p.2 ⟨k, h⟩ else (0, 0)

private theorem agreeUpTo_prefixRay (g : Ray) (m : ℕ) :
    AgreeUpTo g (prefixRay ⟨m, fun i => g i⟩) m := by
  intro i hi
  simp only [prefixRay, dite_eq_left (show i < m + 1 by omega)]

/-- Both cylinder extrema can be chosen measurably, with a countable universal index. -/
theorem exists_measurable_cylinderSelections (x : Vertex) :
    ∃ S : Config → ℕ → Ray, (∀ n, Measurable (fun ω => S ω n)) ∧
      ∀ {ω : Config}, IsMetricConfig ω → ∀ (g : Ray), g ∈ rays ω x → ∀ m,
        ∃ i j, S ω i ∈ rays ω x ∧ AgreeUpTo (S ω i) g m ∧
          S ω j ∈ rays ω x ∧ AgreeUpTo (S ω j) g m ∧
          ∀ h ∈ rays ω x, AgreeUpTo h g m →
            Planar.rayCode (S ω i) ≤ Planar.rayCode h ∧
              Planar.rayCode h ≤ Planar.rayCode (S ω j) := by
  classical
  have hchoice (p : Bool × PrefixData) :
      ∃ a : Config → Ray, Measurable a ∧ ∀ ω : Config, IsMetricConfig ω →
        (∃ h ∈ rays ω x, AgreeUpTo h (prefixRay p.2) p.2.1) →
        a ω ∈ rays ω x ∧ AgreeUpTo (a ω) (prefixRay p.2) p.2.1 ∧
          ∀ b ∈ rays ω x, AgreeUpTo b (prefixRay p.2) p.2.1 →
            if p.1 then Planar.rayCode b ≤ Planar.rayCode (a ω)
            else Planar.rayCode (a ω) ≤ Planar.rayCode b :=
    Transfer.exists_measurable_cylinder_extremum p.1 x (prefixRay p.2) p.2.1
  choose a ham ha using hchoice
  let : Nonempty (Bool × PrefixData) := ⟨(false, ⟨0, fun _ => x⟩)⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Bool × PrefixData)
  refine ⟨fun ω n => a (enum n) ω, fun n => ham (enum n), ?_⟩
  intro ω hω g hg m
  let p : PrefixData := ⟨m, fun i => g i⟩
  obtain ⟨i, hi⟩ := henum (false, p)
  obtain ⟨j, hj⟩ := henum (true, p)
  have hseed : ∃ h ∈ rays ω x, AgreeUpTo h (prefixRay p) m :=
    ⟨g, hg, agreeUpTo_prefixRay g m⟩
  obtain ⟨himem, hipref, himin⟩ := ha (false, p) ω hω hseed
  obtain ⟨hjmem, hjpref, hjmax⟩ := ha (true, p) ω hω hseed
  have hpref (q : Ray) (hq : AgreeUpTo q (prefixRay p) m) : AgreeUpTo q g m := by
    intro k hk
    exact (hq k hk).trans ((agreeUpTo_prefixRay g m k hk).symm)
  refine ⟨i, j, ?_⟩
  simp only [hi, hj]
  refine ⟨himem, hpref _ hipref, hjmem, hpref _ hjpref, ?_⟩
  intro h hh hp
  have hhpre : AgreeUpTo h (prefixRay p) m := by
    intro k hk
    exact (hp k hk).trans (agreeUpTo_prefixRay g m k hk)
  exact ⟨himin h hh hhpre, hjmax h hh hhpre⟩

/-- The same countable family supplies interior finite-prefix approximations. -/
theorem exists_measurable_interiorSelections (x : Vertex) :
    ∃ S : Config → ℕ → Ray, (∀ n, Measurable (fun ω => S ω n)) ∧
      ∀ {ω : Config}, IsMetricConfig ω → ∀ (Ga Gb : Config → Vertex → Ray),
        Ga ω x ∈ rays ω x → Gb ω x ∈ rays ω x →
        ∀ g, Interior Ga Gb ω x g → ∀ m,
          ∃ i, Interior Ga Gb ω x (S ω i) ∧ AgreeUpTo (S ω i) g m := by
  obtain ⟨S, hSm, hS⟩ := exists_measurable_cylinderSelections x
  refine ⟨S, hSm, ?_⟩
  intro ω hω Ga Gb hGa hGb g hg m
  let N := max m (max (Planar.splitIndex (Ga ω x) g) (Planar.splitIndex (Gb ω x) g) + 1)
  obtain ⟨i, _, hi, hipref, _⟩ := hS hω g hg.1 N
  have hcut : AgreeUpTo (S ω i) g
      (max (Planar.splitIndex (Ga ω x) g) (Planar.splitIndex (Gb ω x) g) + 1) := by
    intro k hk
    exact hipref k (hk.trans (le_max_right _ _))
  have hEnds : EndsCCW (Ga ω x) (S ω i) (Gb ω x) :=
    (Ideal.endsCCW_iff_of_agreeUpTo hω hGa hGb hg.1 hi
      hg.2.distinct.1 hg.2.distinct.2.1.symm hcut).mpr hg.2
  refine ⟨i, ⟨hi, hEnds⟩, ?_⟩
  intro k hk
  exact hipref k (hk.trans (le_max_left _ _))

/-- Retaining the interior candidates and repeating the first one gives a measurable
family consisting entirely of interior rays whenever the rooted interval is nonempty. -/
theorem exists_measurable_interior_prefixDense (x : Vertex)
    {Ga Gb : Config → Vertex → Ray} (hGa : Measurable Ga) (hGb : Measurable Gb) :
    ∃ σ : Config → ℕ → Ray, (∀ n, Measurable (fun ω => σ ω n)) ∧
      ∀ {ω : Config}, IsMetricConfig ω → Ga ω x ∈ rays ω x → Gb ω x ∈ rays ω x →
        (∃ g, Interior Ga Gb ω x g) →
        (∀ n, Interior Ga Gb ω x (σ ω n)) ∧
          ∀ g, Interior Ga Gb ω x g → ∀ m, ∃ n, AgreeUpTo (σ ω n) g m := by
  classical
  obtain ⟨S, hSm, hS⟩ := exists_measurable_interiorSelections x
  let C : Config → ℕ → Prop := fun ω n => Interior Ga Gb ω x (S ω n)
  have hCm (n : ℕ) : MeasurableSet {ω | C ω n} :=
    (Transfer.measurableSet_mem_rays measurable_id (hSm n) x).inter
      (Transfer.measurableSet_endsCCW ((measurable_pi_apply x).comp hGa)
        (hSm n) ((measurable_pi_apply x).comp hGb))
  have hHm : MeasurableSet {ω | ∃ n, C ω n} := by
    exact Transfer.measurableSet_some hCm
  let D : Config → ℕ → Prop := fun ω n => C ω n ∨ ¬ ∃ k, C ω k
  have hDm (n : ℕ) : MeasurableSet {ω | D ω n} := (hCm n).union hHm.compl
  have hD (ω : Config) : ∃ n, D ω n := by
    by_cases h : ∃ n, C ω n
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr h⟩
  let base : Config → Ray := fun ω => S ω (Nat.find (hD ω))
  have hbm : Measurable base := Measurable.find hSm hDm hD
  let σ : Config → ℕ → Ray := fun ω n => if C ω n then S ω n else base ω
  have hσm (n : ℕ) : Measurable (fun ω => σ ω n) :=
    (hSm n).ite (hCm n) hbm
  refine ⟨σ, hσm, ?_⟩
  intro ω hω hGaω hGbω hnonempty
  have hex : ∃ n, C ω n := by
    obtain ⟨g, hg⟩ := hnonempty
    obtain ⟨n, hn, _⟩ := hS hω Ga Gb hGaω hGbω g hg 0
    exact ⟨n, hn⟩
  have hb : Interior Ga Gb ω x (base ω) := by
    rcases Nat.find_spec (hD ω) with h | h
    · exact h
    · exact (h hex).elim
  constructor
  · intro n
    dsimp only [σ]
    split_ifs with hn
    · exact hn
    · exact hb
  · intro g hg m
    obtain ⟨n, hn, hpre⟩ := hS hω Ga Gb hGaω hGbω g hg m
    have hn' : C ω n := hn
    exact ⟨n, by simpa only [σ, ite_eq_left hn'] using hpre⟩

/-- Prefix approximations converge in the product topology. -/
theorem tendsto_of_agreeUpTo {g : Ray} {gs : ℕ → Ray}
    (h : ∀ n, AgreeUpTo (gs n) g n) : Tendsto gs atTop (𝓝 g) := by
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (h n k hn).symm

end AhlbergHoffman.A2.PartB.CornerFlux
