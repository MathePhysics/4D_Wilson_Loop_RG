module

public import CoreLean.RelativeAverageG
public import CoreLean.UnitLocalFieldProof
public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.CubeSystemSeqDom
public import CoreLean.WilsonLoop.Core.JacobianBallSmall
public import CoreLean.WilsonLoop.Core.JacobianLevelLocality
public import CoreLean.WilsonLoop.Core.SmallCubeAverages
public import CoreLean.WilsonLoop.Lattice.ConfigCastMove

@[expose] public section

/-!
# The complex part of `lem:pair-terms`(i) from upstream's `unitLocalField`, for `28 ≤ L`

The complex part of the passage of the pairs of the space of `X_c` to the hypotheses of
`lem:jacobian-factor` (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:pair-terms`(i)) reads the
average `M^n(e^{i a₀ A'} U)` of a representative as `e^{i B(A')} M^n(U)` on the bonds of the two
blocks of `c`, with a small form `B(A')` with values in `𝔤^c`, holomorphic in `A'`.  For `28 ≤ L`,
the regime of the Core from `sec:small-field` on, upstream proves the decomposition as
`lem:unit-local-field` (`CoreLean.RetainedUnit.unitLocalField`), on its sequences of domains
(`SeqDom`), for the holomorphic iterated average `Vq` and the configurations small on the cubes
`□̃⁹` of the walks (`SmallWith`).  This file connects the systems of cubes to these objects and
derives the complex part from `unitLocalField`.

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.localFieldCube C hn c`: the cube `□̃⁹` of the walks about the
  first end `c_-` of a bond `c` of `T^{(n+1)}`, of side `20 M a_n / L`, on which
  `lem:unit-local-field` is applied; `CubeSystem.mem_localFieldCube` describes its sites, and
  `CubeSystem.levelPoint_seqDomOf_cast` reads upstream's points of `T^{(j)}` as the centres of
  the cells.

## Main statements

* `CoreLean.WilsonLoop.CubeSystem.exists_levelAverage_moveC_eq_of_repForms_of_twentyEight_le`:
  **the complex part of `lem:pair-terms`(i) for `28 ≤ L`**, from `unitLocalField`.

* `CoreLean.WilsonLoop.CubeSystem.blockN_subset_localFieldCube_of_blockPair`: the blocks of
  the bonds of the two blocks of `c` lie in `□̃⁹`.

* `CoreLean.WilsonLoop.CubeSystem.mem_localFieldCube_iff_dinf_le`,
  `CoreLean.WilsonLoop.CubeSystem.dinf_le_of_mem_localFieldCube`: `□̃⁹` is the ball of radius
  `10 M_w L^n` about `c_-`, inside the ball of radius `M L^n` for `L ≥ 10`.

* `CoreLean.WilsonLoop.CubeSystem.smallWith_localFieldCube_of_isPairSpaceConfigRep`: the
  configurations of the pairs are small on `□̃⁹` (from
  `IsPairSpaceConfigRep.isSmallOn_jacobianBall`).

* `CoreLean.WilsonLoop.CubeSystem.levelAverage_eq_Vq_of_smallWith`: the averages `M^n` of the
  configurations small on `□̃⁹` take the first branch on the bonds of the two blocks of `c`, where
  they are upstream's holomorphic `Vq` (from `RetainedUnit.Mpow_inBall_moveC_eq_of_plaqWith`).

## Implementation notes

* **The cube of the walks departs from the Core's, harmlessly.**  The Core applies
  `lem:unit-local-field` on the cube `□̃⁹` of side `20 M_w a_n` of the walks, centred at a corner of
  the grid `π^{M_w}_n` near `c_-`, with the block size `M_w` of the walks tied to `M` by
  `M ≥ (20 + 2R_W) L M_w` (`def:parameter-operators`(i)).  Here the block size of the sequence of
  domains is `M_w = M / L = L^{e_M - 1}`, which does not satisfy that inequality, and the cube is
  centred at `c_-` itself.  Neither matters: `unitLocalField` holds uniformly in the block size
  `S.mM` of the sequence and in the centre `c` of the cube, and the only use made of the size of
  the cube is `□̃⁹ ⊆ X_c`: `□̃⁹` is the ball of radius `10 M_w a_n` about `c_-`, inside the ball
  of radius `M a_n` since `10 M_w ≤ M` for `L ≥ 10`; the cube contains the blocks of the bonds of
  the two blocks of `c` since `M_w ≥ L` (`e_M ≥ 2`).
* **The form of the decomposition** is the restriction of `a₀ A'` to the bonds of `X_c`: the
  average reads the configuration on the bonds of `X_c` only (`levelAverage_apply_congr`), and
  `SmallWith` asks for a form with values in `𝔤^c` at every bond.  The values of `B(A')` are
  projected onto `𝔤^c` (`piL`), which does not change them where `unitLocalField` applies and
  makes `B` a holomorphic map with values in `𝔤^c`.

## References

* Core, `lem:pair-terms`(i), `lem:unit-local-field`, `lem:unit-objects`, `def:walk-cubes`,
  `def:pair-space`, `lem:space-admissible`, `eq:space-admissible`, `lem:jacobian-factor`.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open WilsonLoop GaugeGroup Lattices SequenceIndex MultiscaleAverages SequenceAverages
  RetainedUnit WalkLocal

namespace WilsonLoop

namespace CubeSystem

/-! ### The cube of the walks about a bond -/

variable {C : CubeSystem} {n : ℕ}

variable (C) in
/-- **The cube `□̃⁹` of the walks about a bond** `c` of `T^{(n+1)}` (Core, the proof of
`lem:pair-terms`(i), `def:walk-cubes`): the fine sites within the `ℓ^∞`-distance `10 M_w a_n` of
the first end `c_-`, `M_w = M / L` the block size of the walks, on the sequence of domains
`C.seqDomOf (e_M - 1)` (upstream's `tcube`).

Against the Core: `M_w = M / L` does not satisfy the Core's `M ≥ (20 + 2R_W) L M_w`
(`def:parameter-operators`(i)), and the cube is centred at `c_-` rather than at the nearest corner
of the grid `π^{M_w}_n`.  This is harmless: upstream's `unitLocalField` is uniform in the block
size `S.mM` and in the centre, and the only property of the size used is `□̃⁹ ⊆ X_c`
(`10 M_w ≤ M` for `L ≥ 10`, `dinf_le_of_mem_localFieldCube`). -/
def localFieldCube (hn : n + 1 ≤ C.k) (c : Fin 4 × Site (C.cellNum (n + 1))) :
    Set (Site (SequenceAverages.N0 (C.seqDomOf (C.eM - 1) C.eM_sub_one_le_mT))) :=
  tcube (C.seqDomOf (C.eM - 1) C.eM_sub_one_le_mT) n (C.emb ((C.cells (n + 1) hn).centre c.2)) 9

/-- **A fine site lies in `□̃⁹` iff it lies within the distance `10 M_w a_n` of `c_-`**
(Core, `def:walk-cubes`: `□̃ⁿ` is the cube of side `2(n + 1) M_w a_n`), `M_w = L^{e_M - 1}`. -/
theorem mem_localFieldCube {hn : n + 1 ≤ C.k} {c : Fin 4 × Site (C.cellNum (n + 1))}
    {x : Site (SequenceAverages.N0 (C.seqDomOf (C.eM - 1) C.eM_sub_one_le_mT))} :
    x ∈ C.localFieldCube hn c ↔
      dist ((C.seqDomOf (C.eM - 1) C.eM_sub_one_le_mT).ef x)
          (C.emb ((C.cells (n + 1) hn).centre c.2)) ≤
        10 * C.L ^ (C.eM - 1) * C.spacing n := by
  simp only [localFieldCube, tcube, Set.mem_ofPred_eq, sM, seqDomOf_L, seqDomOf_k, seqDomOf_mM,
    Scales.sp_eq_spacing]
  norm_num [mul_assoc]

/-- **A fine site lies in `□̃⁹` iff it lies within the `ℓ^∞`-distance `10 M_w L^n` of `c_-`** on the
fine lattice, `M_w = L^{e_M - 1}` (`mem_localFieldCube`, `|x - y| = |x - y|_∞ a₀`). -/
theorem mem_localFieldCube_iff_dinf_le {hn : n + 1 ≤ C.k} {c : Fin 4 × Site (C.cellNum (n + 1))}
    {x : Site (SequenceAverages.N0 (C.seqDomOf (C.eM - 1) C.eM_sub_one_le_mT))} :
    x ∈ C.localFieldCube hn c ↔
      Blocks.dinf (x.cast (C.size_eq_N0_seqDomOf _ _).symm) ((C.cells (n + 1) hn).centre c.2) ≤
        10 * C.L ^ (C.eM - 1) * C.L ^ n := by
  rw [mem_localFieldCube, ef_seqDomOf]
  have h := Scales.dist_emb (S := C.toScales) (x.cast (C.size_eq_N0_seqDomOf _ _).symm)
    ((C.cells (n + 1) hn).centre c.2)
  refine (iff_of_eq (congrArg (· ≤ 10 * (C.L : ℝ) ^ (C.eM - 1) * C.spacing n) h)).trans ?_
  rw [C.spacing_eq_pow_mul n]
  generalize Blocks.dinf _ _ = d
  rw [← mul_assoc, mul_le_mul_iff_left₀ (C.spacing_pos 0)]
  exact_mod_cast Iff.rfl

/-- **`□̃⁹` lies within the `ℓ^∞`-distance `M L^n` of `c_-`** on the fine lattice, for `L ≥ 10`
(Core, the proof of `lem:pair-terms`(i): the points of `□̃⁹` lie within `11 M_w a_n ≤ M a_n - a₀`
of `c_-`; here `10 M_w ≤ M`). -/
theorem dinf_le_of_mem_localFieldCube (hL : 10 ≤ C.L) {hn : n + 1 ≤ C.k}
    {c : Fin 4 × Site (C.cellNum (n + 1))}
    {x : Site (SequenceAverages.N0 (C.seqDomOf (C.eM - 1) C.eM_sub_one_le_mT))}
    (hx : x ∈ C.localFieldCube hn c) :
    Blocks.dinf (x.cast (C.size_eq_N0_seqDomOf _ _).symm) ((C.cells (n + 1) hn).centre c.2) ≤
      C.M * C.L ^ n := by
  refine (mem_localFieldCube_iff_dinf_le.1 hx).trans (Nat.mul_le_mul_right _ ?_)
  have := C.eM₂_add_two_le
  rw [M, show C.eM = C.eM - 1 + 1 by omega, pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ hL

variable (C) in
/-- **Upstream's point of the torus of a point `y` of `T^{(j)}`**, on the sequence of domains
`C.seqDomOf e he`, is the centre of the cell of `y` (`DomainSeq.levelPoint_cast`); the point is
given on any lattice `m` equal to `T^{(j)}`. -/
theorem levelPoint_seqDomOf_cast {e : ℕ} (he : e ≤ C.mT) {j : ℕ} (hj : j ≤ C.k) {m : ℕ}
    (h : m = nn C.blockRadius C.mT C.k j) (h' : m = C.cellNum j) (y : Site m) :
    RetainedGauge.levelPoint (C.seqDomOf e he) j (y.cast h) =
      C.emb ((C.cells j hj).centre (y.cast h')) := by
  subst h'
  exact (DomainSeq.torus C.toScales e he 1 0 (Nat.zero_le _)).levelPoint_cast hj y

/-! ### The bridges to `lem:unit-local-field` -/

variable [NeZero N] {G : GaugeGroup N}

/-- **The blocks of the bonds of the two blocks of `c` lie in `□̃⁹`** (Core, the proof of
`lem:pair-terms`(i): "the points of `Δ'_c` lie within `(3/2) L a_n` of `c_-`"): a site `w` of
`T^{(n)}` in the two blocks `B¹(c) = B(c_-) ∪ B(c_+) ⊂ Δ'_c` has its block `Bⁿ(w)` of order `n`
within the distance `(3 ⌊L/2⌋ + 1 + 1/2) a_n ≤ 10 M_w a_n` of `c_-`
(`Scales.dist_emb_centre_le_of_blockPair`; `3 ⌊L/2⌋ + 1 = (3L - 1)/2 ≤ (3/2) L` for odd `L`),
since `M_w ≥ L` (`e_M ≥ 2`). -/
theorem blockN_subset_localFieldCube_of_blockPair (hn : n + 1 ≤ C.k)
    {c : Fin 4 × Site (C.cellNum (n + 1))} {w : Site (C.L * C.cellNum (n + 1))}
    (hw : blockPair C.L c.1 c.2 w) :
    blockN (C.seqDomOf (C.eM - 1) C.eM_sub_one_le_mT) n (w.cast (C.nn_eq_L_mul_cellNum hn).symm) ⊆
      C.localFieldCube hn c := by
  intro x hx
  have hL := C.L_mul_cellNum_succ (j := n) (by omega)
  simp only [blockN, Set.mem_ofPred_eq] at hx
  rw [C.levelPoint_seqDomOf_cast _ (by omega) _ hL] at hx
  refine mem_localFieldCube.2 <| (dist_triangle _ _ _).trans <|
    (add_le_add hx (C.dist_emb_centre_le_of_blockPair hn hw)).trans ?_
  -- `a_n / 2 + (3 ⌊L/2⌋ + 1) a_n ≤ 10 M_w a_n`, since `M_w = L^{e_M - 1} ≥ L` (`e_M ≥ 2`)
  have hP : (C.L : ℝ) ≤ C.L ^ (C.eM - 1) := by
    have := C.eM₂_add_two_le
    exact_mod_cast Nat.le_self_pow (by omega) _
  have h2 : ((C.L / 2 : ℕ) : ℝ) * 2 ≤ C.L := by exact_mod_cast Nat.div_mul_le_self _ _
  have h1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  rw [seqDomOf_L, seqDomOf_k, Scales.sp_eq_spacing]
  push_cast
  nlinarith [C.spacing_pos n]

omit [NeZero N] in
/-- **The configurations of the pairs of the space of `X_c` are small on `□̃⁹`** (Core, the proof
of `lem:pair-terms`(i), from the conditions (i), (ii) of `def:pair-space` and
`def:walk-cubes`(iv)): for `28 ≤ L`, a representative `e^{i a₀ A'} U` of a pair of the space of a
set containing `X_c`, at the scale `n + 1`, is small on `□̃⁹` (`SmallWith`) with the numbers
`(4 M B_r α₀ / L, 2 α₁ / L)` at the scale `n`, the form being `a₀ A'` restricted to the bonds of
`X_c`.  The cube `□̃⁹` lies in the ball of radius `M a_n` about `c_-`, so its lift lies in the box
`□'` of the proof of `lem:space-admissible` ("The units"; `jacobianBox`), of at most two cubes of
`π_{n+1}` in each direction, with image in `X_c`, on which (i) gives the gauge with
`a_{n+1} ‖A‖, a_{n+1}² ‖∂A‖ ≤ 2 M B_r α₀` (`IsPairSpaceConfigRep.hasGaugeOn_jacobianBox`); and (ii)
gives `a_{n+1} ‖A'‖, a_{n+1}² ‖∇A'‖ ≤ α₁`; `a_n = a_{n+1} / L`. -/
theorem smallWith_localFieldCube_of_isPairSpaceConfigRep (hL : 28 ≤ C.L) {Br : ℝ} (hBr : 0 ≤ Br)
    (hn : n + 1 ≤ C.k) (c : Fin 4 × Site (C.cellNum (n + 1))) {X : Finset (Site C.size)}
    (hX : (C.pi (n + 1) hn).unionSites ((C.levelGrid n hn).jacobianCubes C.L C.M c) ⊆ X)
    {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁) {q : PairOn N X} {U : SupportField G X}
    {A' : Form1 N C.size} (hq : IsPairSpaceConfigRep C G Br (n + 1) α₀ α₁ q U A') :
    SmallWith G (C.seqDomOf (C.eM - 1) C.eM_sub_one_le_mT) n (C.localFieldCube hn c)
      ((U.extend 1).toConfig.cast (C.size_eq_N0_seqDomOf _ _))
      ((Form1.restrictOn (· ∈ (C.pi (n + 1) hn).unionSites
        ((C.levelGrid n hn).jacobianCubes C.L C.M c)) ((C.spacing 0 : ℂ) • A')).cast
        (C.size_eq_N0_seqDomOf _ _))
      (4 * C.M * Br * α₀ / C.L) (2 * α₁ / C.L) := by
  -- small on the ball of radius `M a_n` about `c_-`, which contains `□̃⁹` since `L ≥ 10`
  rw [smallWith_iff_isSmallOn, seqDomOf_L]
  exact ((hq.isSmallOn_jacobianBall hBr h₀ h₁ hX).cast _).mono
    (fun _ hx ↦ dinf_le_of_mem_localFieldCube (by omega) hx) le_rfl le_rfl

variable {r : ℝ} {L : ℕ}

variable (G L) in
/-- **The averages of the configurations small on `□̃⁹` take the first branch on the bonds of the
two blocks of `c`** (Core, `def:average`, the domain `𝒪` of the averages, `lem:unit-local-field`:
"the average `M^n(𝐔)(c)` is defined", and the proof of `lem:unit-objects`): for a radius `r > 0`
of the ball of the averages (the Core's `r_G`) there is `c₁ > 0`, depending on `G`, `r` and `L`,
such that if `e^{iA''} U₀` is small on `□̃⁹` with numbers `α + α₁ < c₁`, then at the bonds of
`T^{(n)}` of the two blocks of `c` the average `M^n` of `U₀` and of `e^{iA''} U₀` (with the
logarithm on the ball of radius `r`, `levelAverage`) is upstream's holomorphic average `Vq`: the
loops of the holomorphic averages of the orders `i < n` on the backward cones of these bonds lie
in the ball of radius `r` (`RetainedUnit.Mpow_inBall_moveC_eq_of_plaqWith`, on the sequence of
domains `C.seqDomOf (e_M - 1)`; the blocks of order `n` of these bonds lie in `□̃⁹`,
`blockN_subset_localFieldCube_of_blockPair`). -/
theorem levelAverage_eq_Vq_of_smallWith [CompactSpace G.carrier] (hr : 0 < r) :
    ∃ c₁ > (0 : ℝ), ∀ (C : CubeSystem), C.L = L → ∀ (n : ℕ) (hn : n + 1 ≤ C.k)
      (c : Fin 4 × Site (C.cellNum (n + 1))) (U₀ : GField G C.size) (A'' : Form1 N C.size)
      {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ < c₁ →
      SmallWith G (C.seqDomOf (C.eM - 1) C.eM_sub_one_le_mT) n (C.localFieldCube hn c)
        (U₀.toConfig.cast (C.size_eq_N0_seqDomOf _ _)) (A''.cast (C.size_eq_N0_seqDomOf _ _)) α α₁ →
      ∀ σ x, blockPair C.L c.1 c.2 x → blockPair C.L c.1 c.2 (x + unit _ σ) →
        C.levelAverage r n hn U₀.toConfig σ x =
            (Vq C.blockRadius C.mT C.k (U₀.toConfig.cast C.size_eq_nn) n).cast
              (C.nn_eq_L_mul_cellNum hn) σ x ∧
          C.levelAverage r n hn (AverageHolo.moveC U₀.toConfig A'') σ x =
            (Vq C.blockRadius C.mT C.k ((AverageHolo.moveC U₀.toConfig A'').cast C.size_eq_nn)
              n).cast (C.nn_eq_L_mul_cellNum hn) σ x := by
  rcases lt_or_ge L 3 with hL | hL
  · -- no system of cubes has the blocking factor `L < 3`
    exact ⟨1, one_pos, fun C hCL ↦ absurd C.three_le_L (by omega)⟩
  obtain ⟨c, hc, hM⟩ := RetainedUnit.Mpow_inBall_moveC_eq_of_plaqWith G
    ((L - 1) / 2) (by omega) hr
  refine ⟨min c (1 / 512), lt_min hc (by norm_num), ?_⟩
  intro C hCL n hn c' U₀ A'' α α₁ hα hα₁ hsmall hsw σ x hx hx'
  subst hCL
  have hSW := smallWith_plaqWith G NeZero.one_le hsw hα
    (by linarith [hsmall.le.trans (min_le_right _ _)])
  have hc : α + α₁ < c := hsmall.trans_le (min_le_left _ _)
  have hU₀ : LatticeKappa.IsGField G
      (U₀.toConfig.cast (C.size_eq_N0_seqDomOf (C.eM - 1) C.eM_sub_one_le_mT)) :=
    fun μ y ↦ by
      rw [Config.cast_apply_eq]
      exact GField.isGField_toConfig _ μ _
  have e' := C.nn_eq_L_mul_cellNum hn
  have hb := blockN_subset_localFieldCube_of_blockPair hn hx
  have hb' : blockN (C.seqDomOf (C.eM - 1) C.eM_sub_one_le_mT) n
      ((x.cast e'.symm : Site (nn C.blockRadius C.mT C.k n)) + unit _ σ) ⊆
        C.localFieldCube hn c' :=
    Site.cast_add_unit e'.symm x σ ▸ blockN_subset_localFieldCube_of_blockPair hn hx'
  have hmove := hM _ rfl n (by simp; omega) _ _ hU₀ _ α α₁ hα hα₁ hc hSW σ _ hb hb'
  have hzero := hM _ rfl n (by simp; omega) _ _ hU₀ _ α α₁ hα hα₁ hc (hSW.zero hα₁) σ _ hb hb'
  rw [AverageHolo.moveC_zero] at hzero
  refine ⟨?_, ?_⟩
  · rw [levelAverage, Config.cast_apply_eq, Config.cast_apply_eq]
    exact hzero
  · rw [levelAverage, Config.cast_apply_eq, Config.cast_apply_eq, AverageHolo.moveC_cast]
    exact hmove

/-! ### The complex part for `28 ≤ L` -/

variable [CompactSpace G.carrier]

variable (L) in
/-- **The complex part of `lem:pair-terms`(i)** (Core, `lem:pair-terms`(i), from `lem:unit-objects`
and `lem:unit-local-field`): for `L ≥ 28` (the Core states `lem:pair-terms` under its standing
`L ≥ 49` of `sec:cluster-expansion`; the proof uses only the `L ≥ 28` of `def:walk-cubes` and
`lem:unit-local-field`) and a radius `r` of the logarithm there is a constant `c₀ > 0`, depending on
`G`, `r` and `L`, such that for every system of cubes with the blocking factor `L`, every positive
bond `c` of `T^{(n+1)}`, every set `X` of fine sites which contains `X_c`, the constants
`α₀, α₁ ≥ 0` with `4 M B_r α₀ + 2 α₁ < L c₀` (the Core's `eq:space-admissible`, `c₀` in the place of
`c'_Γ`) and every real part `U` on `X`, there is a form `B(A')` of `T^{(n)}` with values in `𝔤^c`,
complex differentiable at each form `A'` of the representatives (`repForms`), with
`M^n(e^{i a₀ A'} U) = e^{i B(A')} M^n(U)` on the bonds of the two blocks of `c` and
`‖B(A')‖_c + r_0²/(32 L³) < c_um = jacobianHoloRadius r L`, the domain of the holomorphy of `𝗓_c`
(`differentiableOn_jacobianTerm_moveC`) about the radius of the real part
(`exists_isRealNearTrivial_levelAverage`). It is proved from upstream's `unitLocalField` on the cube
`□̃⁹` of the walks about `c_-`.

The representative `e^{i a₀ A'} U` is small on `□̃⁹` with the numbers
`(4 M B_r α₀ / L, 2 α₁ / L)` (`smallWith_localFieldCube_of_isPairSpaceConfigRep`), whose sum is
less than `c₀`; `unitLocalField` gives `Vq(e^{iA''} U)(c') = e^{iX(A'')(c')} Vq(U)(c')` at the bonds
`c'` of the two blocks of `c` (`blockN_subset_localFieldCube_of_blockPair`), with `X(A'')(c') ∈ 𝔤^c`
holomorphic in `A''` and `‖X(A'')(c')‖ ≤ C_av · 2 α₁ / L`; the averages `M^n` are `Vq` there
(`levelAverage_eq_Vq_of_smallWith`), and `B(A') = π X(a₀ A'|_{X_c})`. -/
theorem exists_levelAverage_moveC_eq_of_repForms_of_twentyEight_le (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hL : 28 ≤ L) :
    ∃ c₀ > 0, ∀ (C : CubeSystem), C.L = L → ∀ (Br : ℝ), 1 ≤ Br → ∀ (n : ℕ)
      (hn : n + 1 ≤ C.k) (c : Fin 4 × Site (C.cellNum (n + 1))) {X : Finset (Site C.size)},
      (C.pi (n + 1) hn).unionSites ((C.levelGrid n hn).jacobianCubes C.L C.M c) ⊆ X →
      ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → 4 * C.M * Br * α₀ + 2 * α₁ < C.L * c₀ →
      ∀ U : SupportField G X,
        ∃ B : Form1 N C.size → Fin 4 → Site (C.L * C.cellNum (n + 1)) → G.lieCSubmodule hG,
          (∀ A' ∈ repForms C G Br (n + 1) α₀ α₁ U, DifferentiableAt ℂ B A') ∧
          ∀ A' ∈ repForms C G Br (n + 1) α₀ α₁ U,
            (∀ σ x, blockPair C.L c.1 c.2 x → blockPair C.L c.1 c.2 (x + unit _ σ) →
              C.levelAverage r n hn
                  (AverageHolo.moveC (U.extend 1).toConfig ((C.spacing 0 : ℂ) • A')) σ x =
                AverageHolo.moveC (C.levelAverage r n hn (U.extend 1).toConfig)
                  (fun σ x ↦ (B A' σ x : Mat)) σ x) ∧
            blockNorm C.L c (fun σ x ↦ (B A' σ x : Mat)) + unitNearRadius r C.L <
              jacobianHoloRadius r C.L := by
  classical
  obtain ⟨cav, Cav, hcav, hCav, hulf⟩ := unitLocalField G G.isClosed_mats NeZero.one_le L hL
  obtain ⟨c₁, hc₁, hbr⟩ := levelAverage_eq_Vq_of_smallWith G L hr.pos
  have hδ : 0 < jacobianHoloRadius r L - unitNearRadius r L :=
    sub_pos.2 (unitNearRadius_lt_jacobianHoloRadius hr.pos (by omega))
  refine ⟨min (min cav c₁) ((jacobianHoloRadius r L - unitNearRadius r L) / (Cav + 1)),
    lt_min (lt_min hcav hc₁) (by positivity),
    fun C hCL Br hBr n hn c X hX α₀ α₁ h₀ h₁ hα U ↦ ?_⟩
  subst hCL
  set e := C.size_eq_N0_seqDomOf (C.eM - 1) C.eM_sub_one_le_mT
  set W := (C.pi (n + 1) hn).unionSites ((C.levelGrid n hn).jacobianCubes C.L C.M c)
  -- the form `a₀ A'` restricted to the bonds of `X_c`, a continuous linear map of `A'`
  set ι : Form1 N C.size →L[ℂ] Form1 N C.size :=
    (Form1.restrictOn (· ∈ W)).comp ((C.spacing 0 : ℂ) • ContinuousLinearMap.id ℂ _)
  have hι (A') : ι A' = Form1.restrictOn (· ∈ W) ((C.spacing 0 : ℂ) • A') := rfl
  set e' := C.nn_eq_L_mul_cellNum hn
  obtain ⟨Xf, hXf⟩ := hulf (C.seqDomOf (C.eM - 1) C.eM_sub_one_le_mT) n rfl (by simp; omega)
    (C.emb ((C.cells (n + 1) hn).centre c.2)) ((U.extend 1).toConfig.cast e)
    (fun μ x ↦ by
      rw [Config.cast_apply_eq]
      exact GField.isGField_toConfig _ μ _)
  let Pc : Mat →L[ℂ] G.lieCSubmodule hG :=
    (RelativeAverage.piL hG).codRestrict _ (proj_mem hG)
  -- the numbers of the cube
  have hL0 : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hα' : 4 * C.M * Br * α₀ / C.L + 2 * α₁ / C.L <
      min (min cav c₁) ((jacobianHoloRadius r C.L - unitNearRadius r C.L) / (Cav + 1)) := by
    rw [← add_div, div_lt_iff₀ hL0]
    linarith
  have hαa : 0 ≤ 4 * C.M * Br * α₀ / C.L := by positivity
  have hαb : 0 ≤ 2 * α₁ / C.L := by positivity
  -- the representatives are small on the cube, and `unitLocalField` applies at the bonds of the
  -- two blocks of `c`
  have hsw : ∀ A' ∈ repForms C G Br (n + 1) α₀ α₁ U,
      SmallWith G (C.seqDomOf (C.eM - 1) C.eM_sub_one_le_mT) n (C.localFieldCube hn c)
        ((U.extend 1).toConfig.cast e) ((ι A').cast e)
        (4 * C.M * Br * α₀ / C.L) (2 * α₁ / C.L) := fun A' ⟨_, hq⟩ ↦
    hι A' ▸ smallWith_localFieldCube_of_isPairSpaceConfigRep hL (zero_le_one.trans hBr) hn c hX
      h₀ h₁ hq
  have hdec := fun A' hA' ↦ (hXf ((ι A').cast e) _ _ hαa hαb
    (hα'.trans_le ((min_le_left _ _).trans (min_le_left _ _))) (hsw A' hA')).1
  have hblk (σ : Fin 4) (x : Site (C.L * C.cellNum (n + 1))) (hx : blockPair C.L c.1 c.2 x)
      (hx' : blockPair C.L c.1 c.2 (x + unit _ σ)) :
      blockN (C.seqDomOf (C.eM - 1) C.eM_sub_one_le_mT) n (x.cast e'.symm) ⊆
          C.localFieldCube hn c ∧
        blockN (C.seqDomOf (C.eM - 1) C.eM_sub_one_le_mT) n
            ((x.cast e'.symm : Site (nn C.blockRadius C.mT C.k n)) + unit _ σ) ⊆
          C.localFieldCube hn c := by
    refine ⟨blockN_subset_localFieldCube_of_blockPair hn hx, ?_⟩
    exact Site.cast_add_unit e'.symm x σ ▸ blockN_subset_localFieldCube_of_blockPair hn hx'
  have hPc {z : Mat} (hz : z ∈ G.lieC) : ((Pc z : G.lieCSubmodule hG) : Mat) = z :=
    RelativeAverage.piProj_self hG hz
  refine ⟨fun A' σ x ↦ if blockPair C.L c.1 c.2 x ∧ blockPair C.L c.1 c.2 (x + unit _ σ) then
    Pc (Xf ((ι A').cast e) σ (x.cast e'.symm)) else 0, fun A' hA' ↦ ?_, fun A' hA' ↦ ⟨?_, ?_⟩⟩
  · -- the holomorphy
    refine differentiableAt_pi.2 fun σ ↦ differentiableAt_pi.2 fun x ↦ ?_
    by_cases h : blockPair C.L c.1 c.2 x ∧ blockPair C.L c.1 c.2 (x + unit _ σ)
    · have han := (hdec A' hA' σ _ (hblk σ x h.1 h.2).1 (hblk σ x h.1 h.2).2).2.2.2
      have hι' : DifferentiableAt ℂ (fun A' ↦ (ι A').cast e) A' :=
        (Form1.differentiable_cast e _).comp A' ι.differentiableAt
      have h1 := han.differentiableAt
      have h2 := DifferentiableAt.comp (f := fun A' ↦ (ι A').cast e) A' h1 hι'
      exact (Pc.differentiableAt.comp A' h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ ite_eq_left h)
    · exact (differentiableAt_const 0).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ ite_eq_right h)
  · -- the decomposition
    intro σ x hx hx'
    obtain ⟨hb, hb'⟩ := hblk σ x hx hx'
    obtain ⟨hV, hmem, -, -⟩ := hdec A' hA' σ _ hb hb'
    obtain ⟨hr₀, hr₁⟩ := hbr C rfl n hn c (U.extend 1) (ι A') hαa hαb
      (hα'.trans_le ((min_le_left _ _).trans (min_le_right _ _))) (hsw A' hA') σ x hx hx'
    have hy : ∀ w, blockPair C.L c.1 c.2 w → (C.cells n (by omega)).centre
        (w.cast (C.L_mul_cellNum_succ (by omega)) : Site (C.cellNum n)) ∈ W := fun w hw ↦ by
      have := Scales.centre_natCast_val_mem_bondCells (S := C.toScales) hn hw
      rw [← Site.cast_eq_natCast_val (C.L_mul_cellNum_succ (by omega))] at this
      exact bondCells_subset_unionSites_jacobianCubes C hn c this
    have hcongr := levelAverage_apply_congr (r := r) (hn := hn) (isUnion_cells_unionSites_pi hn _)
      (U := AverageHolo.moveC (U.extend 1).toConfig ((C.spacing 0 : ℂ) • A'))
      (U' := AverageHolo.moveC (U.extend 1).toConfig (ι A')) (fun b hb ↦ ?_) σ x (hy x hx)
      (hy _ hx')
    · rw [hcongr, hr₁]
      simp only [AverageHolo.moveC, ite_eq_left (And.intro hx hx'), hPc hmem]
      rw [hr₀, Config.cast_apply_eq, Config.cast_apply_eq, AverageHolo.moveC_cast]
      exact hV
    · have hb' : (b.1, b.2) ∈ Form1.bondsIn (· ∈ W) := mem_bondsIn.1 hb
      simp only [AverageHolo.moveC, hι, Form1.restrictOn_apply_of_mem _ hb']
  · -- the bound
    have ht : 2 * α₁ / C.L < (jacobianHoloRadius r C.L - unitNearRadius r C.L) / (Cav + 1) :=
      (le_add_of_nonneg_left hαa).trans_lt (hα'.trans_le (min_le_right _ _))
    have : Cav * (2 * α₁ / C.L) < jacobianHoloRadius r C.L - unitNearRadius r C.L := by
      calc Cav * (2 * α₁ / C.L) ≤ (Cav + 1) * (2 * α₁ / C.L) := by nlinarith
        _ < (Cav + 1) * ((jacobianHoloRadius r C.L - unitNearRadius r C.L) / (Cav + 1)) :=
          mul_lt_mul_of_pos_left ht (by linarith)
        _ = _ := mul_div_cancel₀ _ (by linarith)
    refine lt_of_le_of_lt (b := Cav * (2 * α₁ / C.L) + unitNearRadius r C.L)
      ((add_le_add_iff_right _).2 ?_) (by linarith)
    refine (Form1.supNormOn_le_iff (by positivity)).2 fun b hb ↦ ?_
    have hb₂ : blockPair C.L c.1 c.2 b.2 ∧ blockPair C.L c.1 c.2 (b.2 + unit _ b.1) := hb
    obtain ⟨-, hmem, hnorm, -⟩ := hdec A' hA' b.1 _ (hblk b.1 b.2 hb₂.1 hb₂.2).1
      (hblk b.1 b.2 hb₂.1 hb₂.2).2
    simpa only [ite_eq_left hb₂, hPc hmem] using hnorm

end CubeSystem

end WilsonLoop

end CoreLean
