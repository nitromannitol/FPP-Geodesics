/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Codes
public import AhlbergHoffman.A2.PartA.CyclicOrderAux

/-!
# Strict end order persists under convergence of rooted rays

The order of three distinct rays is determined by their finite branching
prefixes. Pointwise convergence in the discrete lattice preserves these prefixes.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- At a common root, a strict order involving a limiting ray holds eventually
for any sequence of geodesic rays converging to that ray in finite prefixes. -/
theorem eventually_endsCCW_of_tendsto {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a g b : ℕ → ℤ × ℤ} {s : ℕ → ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω x) (hg : g ∈ rays ω x) (hb : b ∈ rays ω x)
    (hs : ∀ n, s n ∈ rays ω x) (hlim : Tendsto s atTop (𝓝 b))
    (ho : EndsCCW a g b) : ∀ᶠ n in atTop, EndsCCW a g (s n) := by
  classical
  have hpa := Glue.isRay_planar hω.1 ha.2
  have hpg := Glue.isRay_planar hω.1 hg.2
  have hpb := Glue.isRay_planar hω.1 hb.2
  have hne := endsCCW_pairwise_ne ho
  let M := Planar.splitIndex a g + Planar.splitIndex g b + Planar.splitIndex b a + 1
  have ht := treeSBtw_of_endsCCW hpa hpg hpb (hg.1.trans ha.1.symm)
    (hb.1.trans ha.1.symm) (Glue.treeLike_of_mem_rays hω.2.2 ha hg)
    (Glue.treeLike_of_mem_rays hω.2.2 hg hb) (Glue.treeLike_of_mem_rays hω.2.2 ha hb)
    hne.2.2 hne.1 hne.2.1 ho
  have hpref : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (M + 1), s n i = b i := by
    apply (Filter.eventually_all_finset _).mpr
    intro i hi
    exact (tendsto_pi_nhds.mp hlim i).eventually (isOpen_discrete _ |>.mem_nhds (mem_singleton _))
  have havoid₁ : ∀ᶠ n in atTop, s n ≠ a :=
    hlim.eventually (isClosed_singleton.isOpen_compl.mem_nhds hne.2.2.symm)
  have havoid₂ : ∀ᶠ n in atTop, s n ≠ g :=
    hlim.eventually (isClosed_singleton.isOpen_compl.mem_nhds hne.2.1.symm)
  filter_upwards [hpref, havoid₁, havoid₂] with n hn hna hng
  have ht' : Planar.TreeSBtw a g (s n) :=
    (treeSBtw_iff_of_prefix (M := M) hpa.adj hpg.adj hpb.adj (ha.1.trans hg.1.symm)
      (hg.1.trans hb.1.symm) hne.1 hne.2.1 hne.2.2.symm
      (by dsimp only [M]; omega) (by dsimp only [M]; omega) (by dsimp only [M]; omega)
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i hi => hn i (Finset.mem_range.mpr (by omega)))).mpr ht
  exact (endsCCW_iff_treeSBtw hpa hpg (Glue.isRay_planar hω.1 (hs n).2)
    (hg.1.trans ha.1.symm) ((hs n).1.trans ha.1.symm)
    (Glue.treeLike_of_mem_rays hω.2.2 ha hg) (Glue.treeLike_of_mem_rays hω.2.2 hg (hs n))
    (Glue.treeLike_of_mem_rays hω.2.2 ha (hs n)) hna.symm hne.1 hng.symm).mpr ht'

end AhlbergHoffman.A2.PartA
