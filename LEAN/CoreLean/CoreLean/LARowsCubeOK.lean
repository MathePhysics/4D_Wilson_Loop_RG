module

public import CoreLean.ParamZUniv
public import CoreLean.LASrcTransport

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

/-- **The rows of a set deep inside `X̂` lie near cubes at which the configurations correspond** (see the module
documentation). -/
theorem rows_cubeOK {Z : Set (Tor (ellT G.T.L G.T.mT))} {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')}
    (hmarg : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ Z → ∀ z : Site (SequenceAverages.N0 G.T),
      (∀ i, |(z i - x i).valMinAbs| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ)) → z ∈ G.X)
    (hU : ∀ z ∈ G.X, ∀ μ, z + CoreLean.unit _ μ ∈ G.X → U' (G.τ.σ μ) (G.τ.map z) = U μ z)
    (hg : G.τ.σ = 1 ∨ ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ Z → ∀ z : Site (SequenceAverages.N0 G.T),
      (∀ i, |(z i - x i).valMinAbs| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ)) → SGoodC G.T U z (G.T.toDomSeq.sc z + 1)) :
    ∀ c : retainedTripleSetRows (S := G.T) Z, ∃ q, G.CubeOK U U' q ∧ G.NearB q c.val := by
  intro c
  set x := initialFine G.T c.val with hx
  have hxZ : G.T.ef x ∈ Z := by rw [hx, ef_initialFine]; exact c.2
  obtain ⟨q, hq, hx0⟩ := exists_inD_enl0 G.hD x
  have hlev : (q.1 : ℕ) ≤ G.n := index_le_of_InD G.S G.mw G.hmw G.hC G.hD q hq
  have hP : ((G.T.L ^ (G.T.mM + (q.1 : ℕ)) : ℕ) : ℤ) = ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := rfl
  have hPn : ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
  -- the first end lies within `L^{m_w+j}` of the centre
  have hxc : ∀ i, |(x i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun i => by
    rw [mem_enl_iff_vma] at hx0
    obtain ⟨h1, h2⟩ := hx0 i
    rw [hP] at h1 h2
    simp only [zero_add, Nat.cast_one, one_mul] at h1 h2
    rw [abs_le]; constructor <;> omega
  -- `□̃⁹` lies in `X̂`
  have hnear : ∀ z ∈ enl q 9, ∀ i, |(z i - x i).valMinAbs| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := fun z hz i => by
    rw [mem_enl_iff_vma] at hz
    obtain ⟨h1, h2⟩ := hz i
    rw [hP] at h1 h2
    have hzc : |(z i - ciSite q i).valMinAbs| ≤ 10 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h1 h2
      rw [abs_le]; constructor <;> omega
    have := abs_vma_sub_le (x i) (ciSite q i) (z i)
    linarith only [this, hzc, hxc i, hPn]
  have hsub : enl q 9 ⊆ G.X := fun z hz => hmarg x hxZ z (hnear z hz)
  have hok : G.CubeOK U U' q :=
    G.cubeOK_of_region U U' q hq hsub (fun z hz μ hzμ => hU z (hsub hz) μ (hsub hzμ))
      (hg.imp_right fun h z hz => (h x hxZ z (hnear z hz)).on)
  refine ⟨q, hok, G.lbond_scale_near hok c.val fun i => ?_, fun i => ?_⟩
  · linarith only [hxc i, hP0]
  · linarith only [hxc i, hP0]

end WGrid

end GridMaps
end CoreLean
