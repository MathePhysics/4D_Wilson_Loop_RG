module

public import CoreLean.MW2e5
public import CoreLean.ParamZUniv
public import CoreLean.GridBox
public import CoreLean.GridQStar
public import CoreLean.WilsonLoop.Core.VariationalCovariance
public import CoreLean.WilsonLoop.Lattice.PlaqIn
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

/-! # The rows of a set deep inside `X̂` lie near cubes at which the configurations correspond

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "Lemma `lem:walk-locality` carries these terms".
The transport of the field with parameters (`paramField_transport`) asks, for every row `c` of the set `Z(σ)`, a cube
`□` of `𝒟` near `c` (`NearB`) at which the configurations correspond on the box of the radius `ρ_B` (`CubeOK`). The
first end `x` of the row lies in `□̃⁰` of a cube `□ ∈ 𝒟` (`exists_inD_enl0`), within `L^{m_w+j}` of its centre, so the
scale of the row is at most `j + 1` (`lbond_scale_near`) and `NearB` holds; `□̃⁹` lies within `11L^{m_w+n}` of `x`, so if
the sites within this distance of the rows lie in `X̂`, and the configurations correspond on the bonds of `X̂`, then
`CubeOK` holds (`cubeOK_of_region`) (`rows_cubeOK`).
* `abs_vma_sub_le`, `rows_cubeOK`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex LatticePaths
  RetainedSmallField BlockFormDirichlet.LayerBump

/-- `|vma(z − x)| ≤ |vma(z − y)| + |vma(x − y)|`. -/
lemma abs_vma_sub_le {M : ℕ} [NeZero M] (x y z : ZMod M) :
    |(z - x).valMinAbs| ≤ |(z - y).valMinAbs| + |(x - y).valMinAbs| := by
  have h := (ZMod.natAbs_valMinAbs_add_le (z - y) (-(x - y))).trans (Int.natAbs_add_le _ _)
  have e : z - y + -(x - y) = z - x := by ring
  rw [e, ZMod.natAbs_valMinAbs_neg] at h
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast h

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N]

/-- **The rows of a set of the cubes `□̃⁴` with `□̃⁹` deep inside `X̂` lie near cubes at which the configurations
correspond** (see the module documentation). -/
theorem rows_cubeOK {Z W : Set (Tor (ellT G.T.L G.T.mT))} {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')}
    (hZW : ∀ t ∈ Z, ∃ q : Cube G.T G.hM G.hR, (toDomainsDirichlet _ G.hM G.hR G.hD).InD q ∧
      (∀ z ∈ enl q 9, G.T.ef z ∈ W) ∧ ∃ x ∈ enl q 4, G.T.ef x = t)
    (hmarg : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ W → ∀ z : Site (SequenceAverages.N0 G.T),
      (∀ i, |(z i - x i).valMinAbs| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ)) → z ∈ G.X)
    (hU : ∀ z ∈ G.X, ∀ μ, z + CoreLean.unit _ μ ∈ G.X → U' (G.τ.σ μ) (G.τ.map z) = U μ z)
    (hg : G.τ.σ = 1 ∨ ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ W → ∀ z : Site (SequenceAverages.N0 G.T),
      (∀ i, |(z i - x i).valMinAbs| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ)) → SGoodC G.T U z (G.T.toDomSeq.sc z + 1)) :
    ∀ c : retainedTripleSetRows (S := G.T) Z, ∃ q, G.CubeOK U U' q ∧ G.NearB q c.val := by
  intro c
  set x := initialFine G.T c.val with hx
  obtain ⟨q, hq, hq9, x', hx', e⟩ := hZW c.val.1.2.1 c.2
  have hx0 : x ∈ enl q 4 := by
    have h : x' = x := GridMaps.ef_inj (by rw [e, hx, ef_initialFine])
    exact h ▸ hx'
  have hP : ((G.T.L ^ (G.T.mM + (q.1 : ℕ)) : ℕ) : ℤ) = ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := rfl
  -- the first end lies within `5L^{m_w+j}` of the centre
  have hxc : ∀ i, |(x i - ciSite q i).valMinAbs| ≤ 5 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun i => by
    rw [mem_enl_iff_vma] at hx0
    obtain ⟨h1, h2⟩ := hx0 i
    rw [hP] at h1 h2
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h1 h2
    rw [abs_le]; constructor <;> omega
  have h0 : ∀ (z : Site (SequenceAverages.N0 G.T)) (i : Fin 4),
      |(z i - z i).valMinAbs| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := fun z i => by
    rw [sub_self, ZMod.valMinAbs_zero, abs_zero]; positivity
  have hsub : enl q 9 ⊆ G.X := fun z hz => hmarg z (hq9 z hz) z (h0 z)
  have hok : G.CubeOK U U' q :=
    G.cubeOK_of_region U U' q hq hsub (fun z hz μ hzμ => hU z (hsub hz) μ (hsub hzμ))
      (hg.imp_right fun h z hz => (h z (hq9 z hz) z (h0 z)).on)
  have hRM2 : 2 * (G.T.L : ℝ) ≤ ((G.T.R * G.T.L ^ G.T.mM : ℕ) : ℝ) := by
    have h1 : 12 * G.T.L ≤ G.T.R := G.hR
    have h2 : G.T.R ≤ G.T.R * G.T.L ^ G.T.mM := Nat.le_mul_of_pos_right _ (pow_pos G.T.Lpos _)
    exact_mod_cast (by omega : 2 * G.T.L ≤ G.T.R * G.T.L ^ G.T.mM)
  have hM3 : 3 ≤ G.T.mM := le_trans (by norm_num) G.hmw4
  exact ⟨q, hok, layer_scale_cube G.hD hM3 hRM2 hq c.val (by norm_num : 4 ≤ 7) hx0, hxc⟩

end WGrid

end GridMaps
end CoreLean
