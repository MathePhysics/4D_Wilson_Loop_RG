module

public import CoreLean.NearLocal
public import CoreLean.P3B10
public import CoreLean.AA2b
public import CoreLean.SA1c
public import CoreLean.LP4b
public import CoreLean.SFShellDecay
public import CoreLean.LocalUnitsCubeGeom
public import CoreLean.BlockFormBumpAverage

@[expose] public section

/-! # `prop:near-pairs`, NP9: the bonds of `𝖲_j` whose region lies in `□^{∼4}`

Proof of `prop:near-pairs`, step "The field at the data `τB(0)`": "a bond `c` with `𝖡_c ⊄ □^{∼4}` has its first end at an
`ℓ¹`-distance of at least `Ma_n − 2a_j` from `□^{∼3}`." Here in the form used: the points of the region of a layer bond
of the scale `J` lie within `(3/2)a_J` of its first end (`bond_region_distance`), and a point within the cube side
`s = Ma_n` of `□^{∼3}` lies in `□^{∼4}` (`mem_tilde_of_near`); so if the first end is within `s − 2a_J` of a point of
`□^{∼3}`, both ends of every bond of the region lie in `□^{∼4}`: `region_in_cube4`.
The far bonds: a bond whose region is not in `□^{∼4}` has its first end at a distance of at least `s − 2a_j` from
`□^{∼3}`, and the weighted distance of `𝖲_j` is at least the distance over `a_j` (`lem:distance`): `near_far_dF`.
* `cube3`, `cube3_isCubeUnion`, `region_in_cube4`, `near_far_dF`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedInteriorStraddling
  RelativeAverage AxialReference LatticePaths RegularAverages BlockPaths LatticeKappa RetainedInteriorParentChain
  RetainedStraddlingRegularity RetainedRegionalRegularAverages RetainedAxialSmallness WalkLocal AxialStraightLattice
  BoxGeometry RetainedCloseTransports LevelsBridge AverageHolo PairConcrete BlockFormDirichlet SequenceOperators
  RetainedVariational StepCubes AxialRegular

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable (S : SeqDom)

/-- `□^{∼3}`. -/
def cube3 (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) : Set (Tor (ellT S.L S.mT)) :=
  tildeIter S (gridSide S (S.L ^ S.mM) n) 3 (stepCube S n k)

omit [NeZero N] in
/-- `□^{∼3}` is a union of cubes of `π_n`. -/
theorem cube3_isCubeUnion (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) :
    IsCubeUnion S (gridSide S (S.L ^ S.mM) n) (cube3 S n k) := by
  obtain ⟨y, hy, he⟩ := isScaleCube_stepCube S n k
  unfold cube3
  rw [he]
  exact isCubeUnion_tildeIter S (isCubeUnion_scaleCube S (gridSide_pos S S.mM n) y hy) 3

variable {S}

/-- **The region of a bond whose first end is near `□^{∼3}` lies in `□^{∼4}`.** -/
theorem region_in_cube4 {hG : G.LieInput} (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k) {J : ℕ} (hJ : J ≤ S.k) (p : Tor (ellT S.L S.mT))
    (hp : p ∈ (nearT S Q n k j hj).TL J) (μ : Fin 4) {z : Tor (ellT S.L S.mT)} (hz : z ∈ cube3 S n k)
    (hd : dist p z + 2 * sp S.L S.k J < gridSide S (S.L ^ S.mM) n) :
    ∀ b ∈ regionBonds (nearT S Q n k j hj) J p μ,
      S.ef b.2 ∈ cube4 S n k ∧ S.ef (b.2 + unit _ b.1) ∈ cube4 S n k := by
  intro b hb
  obtain ⟨x, r₀, r₁, hbx⟩ := hb
  let T := nearT S Q n k j hj
  have hs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have hpE := WalkFamilies.ellT_eq_grid S (by omega : n ≤ S.k)
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hY := cube3_isCubeUnion S n k
  have hlev : levelPoint T J (crd T J p) = p := RetainedGauge.levelPoint_crd T hJ hp
  have hspJ := Lattices.sp_pos (k := S.k) S.Lpos J
  -- a point of the region within `(3/2)a_J` of `p` lies in `□^{∼4}`
  have key : ∀ x', Rg (hS T) J μ 0 x' →
      S.ef (img (hS T) (baseOf (hS T) T.mT T.k (fun σ => (crd T J p σ).val) J 0) 0 x') ∈ cube4 S n k := by
    intro x' hx'
    have h1 := bond_region_distance T hJ μ (crd T J p) x' hx' false
    simp only [Bool.false_eq_true, if_false, hlev] at h1
    have h1' : dist (S.ef (img (hS T) (baseOf (hS T) T.mT T.k (fun σ => (crd T J p σ).val) J 0) 0 x')) p ≤
        3 / 2 * sp S.L S.k J := h1
    have h2 : dist (S.ef (img (hS T) (baseOf (hS T) T.mT T.k (fun σ => (crd T J p σ).val) J 0) 0 x')) z <
        gridSide S (S.L ^ S.mM) n := by
      calc _ ≤ dist (S.ef (img (hS T) (baseOf (hS T) T.mT T.k (fun σ => (crd T J p σ).val) J 0) 0 x')) p +
            dist p z := dist_triangle _ _ _
        _ < _ := by linarith only [h1', hd, hspJ]
    have h3 := mem_tilde_of_near S hs hM0 hpE hY hz h2
    have e4 : cube4 S n k = tilde S (gridSide S (S.L ^ S.mM) n) (cube3 S n k) :=
      Function.iterate_succ_apply' _ _ _
    rw [e4]
    exact h3
  refine ⟨by rw [hbx]; exact key x r₀, ?_⟩
  have e : (b.2 + unit (SequenceAverages.N0 T) b.1 : Site (SequenceAverages.N0 T)) =
      img (hS T) (baseOf (hS T) T.mT T.k (fun σ => (crd T J p σ).val) J 0) 0 (x + Pi.single b.1 1) := by
    rw [hbx]
    simpa only [pow_zero, one_smul] using img_unit _ (lat_zero' x) b.1
  show S.ef (b.2 + unit (SequenceAverages.N0 T) b.1 : Site (SequenceAverages.N0 T)) ∈ cube4 S n k
  rw [e]
  exact key _ r₁

/-- **The far bonds**: a layer bond `c` of `T_j` whose region is not in `□^{∼4}` has the weighted distance
`d_j(y', c) ⩾ (s − 2a_j)/a_j` from every fine point `y'` of `□^{∼3}`, `s = Ma_n` (`region_in_cube4`; `lem:distance`,
`dF_ge_dinf`, with `Ω_{j+1}(𝖲_j) = ∅`; `dist = dinf·a₀`, `dist_ef_le_dinf`). -/
theorem near_far_dF {hG : G.LieInput} (Q : PairSetting hG S) (hR₂2 : 2 ≤ Q.P.R₂)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k) (c : LBond (nearT S Q n k j hj))
    (hfar : ¬ ∀ b ∈ regionBonds (nearT S Q n k j hj) c.scale c.val.2.1 c.val.2.2,
      S.ef b.2 ∈ cube4 S n k ∧ S.ef (b.2 + unit _ b.1) ∈ cube4 S n k)
    (y' : Site (SequenceAverages.N0 S)) (hy' : S.ef y' ∈ cube3 S n k) :
    (gridSide S (S.L ^ S.mM) n - 2 * sp S.L S.k j) / sp S.L S.k j ≤
      (nearT S Q n k j hj).dF y' (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) c) := by
  obtain ⟨-, -, hempty⟩ := near_seq_facts S Q hR₂2 hM hϱ hn k hj
  obtain ⟨⟨J, p, μ⟩, hLB⟩ := c
  -- the scale of a layer bond is at most `j`
  have hJj : J ≤ j := by
    by_contra hlt
    rcases hLB.2.2.1 with h0 | h1
    · have := hempty J (by omega); exact (this ▸ h0 : p ∈ (∅ : Set _))
    · have := hempty J (by omega); exact (this ▸ h1 : _ ∈ (∅ : Set _))
  -- the first end is far from `y'`
  have hd : gridSide S (S.L ^ S.mM) n ≤ dist p (S.ef y') + 2 * sp S.L S.k J := by
    by_contra hlt
    exact hfar (region_in_cube4 Q hn k hj hLB.1 p hLB.2.1 μ hy' (not_le.1 hlt))
  have hJsp : sp S.L S.k J ≤ sp S.L S.k j := sp_mono (S := S) hJj
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  -- `d_j(y', c) ⩾ dinf/L^j = dist/a_j`
  have hD := Lattices.SeqDom.dF_ge_dinf (nearT S Q n k j hj) (hempty (j + 1) (by omega)) y'
    (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) ⟨(J, p, μ), hLB⟩)
  have hdist := WalkFamilies.dist_ef_le_dinf (S := nearT S Q n k j hj) y'
    (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) ⟨(J, p, μ), hLB⟩)
  have hpe : (nearT S Q n k j hj).ef (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj)
      ⟨(J, p, μ), hLB⟩) = p := BlockFormDirichlet.LayerBump.ef_initialFine _ _
  rw [hpe] at hdist
  have hsp : sp S.L S.k j = (S.L : ℝ) ^ j * eta S.L S.k := rfl
  have heta := eta_pos (k := S.k) S.Lpos
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  refine le_trans ?_ hD
  change (gridSide S (S.L ^ S.mM) n - 2 * sp S.L S.k j) / sp S.L S.k j ≤
    (Blocks.dinf y' (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) ⟨(J, p, μ), hLB⟩) : ℝ) / (S.L : ℝ) ^ j
  have hdist' : dist (S.ef y') p =
      (Blocks.dinf y' (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) ⟨(J, p, μ), hLB⟩) : ℝ) * eta S.L S.k := hdist
  rw [hsp, div_le_div_iff₀ (mul_pos hLj heta) hLj]
  have hdc : dist p (S.ef y') = dist (S.ef y') p := dist_comm _ _
  nlinarith only [hd, hdc, hdist', hJsp, hsp, hLj, heta]

end RetainedSmallField
end CoreLean

end
