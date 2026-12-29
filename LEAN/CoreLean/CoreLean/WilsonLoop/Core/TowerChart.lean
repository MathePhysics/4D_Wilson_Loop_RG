module

public import CoreLean.WilsonLoop.Core.LevelBlochTranslations
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibre
public import CoreLean.WilsonLoop.Core.TorusStencil

/-!
# The cells of the levels as fundamental domains of the top lattice

Supplement `S-sec:symbols`, "Symbols": the Bloch fibres of the operators of the levels at
`U = 1` are read on the fields of one cell.  The translations of the top lattice `T^{(n+1)}` act
on the lattice `T^{(j)}` of the level `j ≤ n + 1` through `ψ_j a = L^{n+1-j} a`, the point at the
centre of the cell of `a` (`ZeroCouplingSetting.towerTranslationHom`).  A cell of `T^{(n+1)}`
holds `L^{n+1-j}` points of `T^{(j)}` in each direction, at the offsets
`t - (L^{n+1-j} - 1)/2`, `0 ≤ t < L^{n+1-j}`, from its centre, and `(a, t) ↦ ψ_j a + t - c` is a
fundamental chart of the action of `T^{(n+1)}` on `T^{(j)}` (`ZeroCouplingSetting.towerChart`)
with the cell `Fin 4 → Fin (L^{n+1-j})`.  The cell does not depend on the torus `𝕋_m` of the
chain, so that the fibres of the operators on the tori of the chain act on the same space.

The construction is that of a grid of cubes nested in a coarser one (`CubeGrid.centreChart`,
Core `def:grids`), on the indices of the cubes, from the arcs of `ℤ / s m ℤ`
(`blockCtr_add_blockOffset_injective`).

## Main definitions

* `blockOffset s t`: the offset `t - (s - 1)/2` of the point `t` of an arc of `s` points from its
  centre.
* `CubeGrid.centreChart s hs`: the chart of the action of the indices of a coarser grid on those
  of a finer one through the centres (`CubeGrid.centreIdx`), with the cell `Fin 4 → Fin s`.
* `Scales.cellChart S hji hi`: the chart of `T^{(i)}` acting on `T^{(j)}`, `j ≤ i`.
* `ZeroCouplingSetting.towerSiteAction`, `ZeroCouplingSetting.towerBondAction`: the actions of
  `T^{(n+1)}` on the sites and the bonds of the level `j`, instances in the scope `TowerAction`.
* `ZeroCouplingSetting.towerFieldRep`: the translations of `T^{(n+1)}` on the fields of the bonds
  of the level `j`.
* `ZeroCouplingSetting.towerChart P n m j hj`, `ZeroCouplingSetting.towerBondChart`: the charts of
  `T^{(n+1)}` acting on the sites and the bonds of the level `j` of the chain, through `ψ_j`.

## Main statements

* `blockCtr_add_blockOffset_injective`: the points `s u + t - (s - 1)/2` are distinct.
* `CubeGrid.centreIdx_apply_eq_blockCtr`: the cube of `g` at the centre of the cube `c` of `G` has
  the indices `s c`.
* `CubeGrid.centreChart_equiv_symm_apply_fst`: the first coordinate of a cube in the chart is its
  parent.
* `Scales.cellChart_equiv_apply_eq_intCast`, `ZeroCouplingSetting.towerChart_isAffineIntChart`:
  in integer coordinates the charts are `(a, t) ↦ L^{i-j} ã + t - (L^{i-j} - 1)/2`, `ã` the
  representative of `a`.

## References

* Core `def:grids`, `def:lattices`; Supplement `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open AddAction

namespace CoreLean.WilsonLoop

/-! ### The points of an arc -/

section Block

/-- **The offset of the point `t` of an arc of `s` points from its centre**, `t - (s - 1)/2`. -/
def blockOffset (s : ℕ) (t : Fin s) : ℤ :=
  t - ((s - 1) / 2 : ℕ)

/-- **The offsets of an arc of odd length lie within its radius**: `|t - (s - 1)/2| ≤ (s - 1)/2`. -/
theorem natAbs_blockOffset_le {s : ℕ} (hs : Odd s) (t : Fin s) :
    (blockOffset s t).natAbs ≤ (s - 1) / 2 := by
  obtain ⟨a, rfl⟩ := hs
  have := t.2
  unfold blockOffset
  omega

variable {n m : ℕ} [NeZero n] [NeZero m]

/-- **The points of the arcs are distinct**: on `ℤ / n ℤ`, `n = s m`, `s` odd, the points
`s u + t - (s - 1)/2`, `u ∈ ℤ / m ℤ`, `0 ≤ t < s`, are distinct (the arc of the point is `u`,
`blockIdx_blockCtr_add_intCast`). -/
theorem blockCtr_add_blockOffset_injective {s : ℕ} (h : s * m = n) (hs : Odd s) :
    Function.Injective fun p : ZMod m × Fin s ↦
      (blockCtr s p.1 : ZMod n) + (blockOffset s p.2 : ZMod n) := by
  rintro ⟨u, t⟩ ⟨u', t'⟩ e
  simp only at e
  obtain rfl : u = u' := by
    rw [← blockIdx_blockCtr_add_intCast h hs u (natAbs_blockOffset_le hs t), e,
      blockIdx_blockCtr_add_intCast h hs u' (natAbs_blockOffset_le hs t')]
  have e' : ((t : ℤ) : ZMod n) = ((t' : ℤ) : ZMod n) := by
    simpa [blockOffset] using add_left_cancel e
  have hsn : s ≤ n := h ▸ Nat.le_mul_of_pos_right s (Nat.pos_of_ne_zero (NeZero.ne m))
  rw [ZMod.intCast_eq_intCast_iff'] at e'
  have h1 := t.2
  have h2 := t'.2
  have : ((t : ℕ) : ℤ) % n = t := Int.emod_eq_of_lt (by omega) (by omega)
  have : ((t' : ℕ) : ℤ) % n = t' := Int.emod_eq_of_lt (by omega) (by omega)
  refine Prod.ext rfl (Fin.ext ?_)
  change (t : ℕ) = t'
  omega

end Block

/-! ### The cubes of a grid in the cubes of a coarser one -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

variable {s : ℕ}

omit [NeZero n] in
/-- **The number of cubes of `g` is `s` times that of `G`**, for `G.side = g.side * s`. -/
theorem mul_num_eq_num_of_side_mul (hs : g.side * s = G.side) : s * G.num = g.num :=
  Nat.eq_of_mul_eq_mul_left g.side_pos <| by rw [← mul_assoc, hs, G.side_mul_num, g.side_mul_num]

omit [NeZero n] in
theorem odd_of_side_mul (hs : g.side * s = G.side) : Odd s :=
  Nat.Odd.of_mul_right (hs ▸ G.odd_side)

/-- **The cube of `g` at the centre of the cube `c` of `G` has the indices `s c`**, for
`G.side = g.side * s`. -/
theorem centreIdx_apply_eq_blockCtr (h : g.side ∣ G.side) (hs : g.side * s = G.side)
    (c : G.Idx) (μ : Fin 4) : centreIdx h c μ = blockCtr s (c μ) := by
  rw [centreIdx_apply]
  change blockIdx g.side g.num (blockCtr G.side (c μ)) = _
  rw [← hs, ← blockCtr_blockCtr (mul_num_eq_num_of_side_mul hs),
    blockIdx_blockCtr g.side_mul_num g.odd_side]

/-- **The cubes of a grid in the cubes of a coarser one**: for `G.side = g.side * s`, the indices
of `G` act on those of `g` through the centres (`centreIdx`), and
`(c, t) ↦ centreIdx c + t - (s - 1)/2` is a fundamental chart of this action, with the cell
`Fin 4 → Fin s` of the offsets of the cubes of `g` in a cube of `G`.  The cube of `g` in the chart
lies in the cube `c` of `G` (`parent_centreChart_equiv`). -/
noncomputable def centreChart (s : ℕ) (hs : g.side * s = G.side) :
    @FundamentalChart G.Idx (Fin 4 → Fin s) g.Idx _
      (AddAction.compHom g.Idx (centreIdx (Dvd.intro s hs))) :=
  FundamentalChart.ofAddMonoidHom (centreIdx (Dvd.intro s hs))
    (fun t μ ↦ (blockOffset s (t μ) : ZMod g.num)) <| by
    have hodd := odd_of_side_mul hs
    have : NeZero s := ⟨hodd.pos.ne'⟩
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p q e ↦ ?_, ?_⟩
    · have he (μ : Fin 4) := blockCtr_add_blockOffset_injective (mul_num_eq_num_of_side_mul hs)
        hodd (a₁ := (p.1 μ, p.2 μ)) (a₂ := (q.1 μ, q.2 μ)) <| by
          simpa only [Pi.add_apply, centreIdx_apply_eq_blockCtr _ hs] using congr_fun e μ
      exact Prod.ext (funext fun μ ↦ congrArg Prod.fst (he μ))
        (funext fun μ ↦ congrArg Prod.snd (he μ))
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin,
        Finset.prod_const, Finset.card_univ, ← mul_pow, ← mul_num_eq_num_of_side_mul hs,
        mul_comm]

@[simp]
theorem centreChart_equiv_apply (s : ℕ) (hs : g.side * s = G.side) (c : G.Idx)
    (t : Fin 4 → Fin s) :
    letI := AddAction.compHom g.Idx (centreIdx (Dvd.intro s hs))
    (centreChart s hs).equiv (c, t) =
      centreIdx (Dvd.intro s hs) c + fun μ ↦ (blockOffset s (t μ) : ZMod g.num) :=
  rfl

/-- **The cube of `g` at the point `(c, t)` of the chart lies in the cube `c` of `G`.** -/
theorem parent_centreChart_equiv (s : ℕ) (hs : g.side * s = G.side)
    (p : G.Idx × (Fin 4 → Fin s)) :
    letI := AddAction.compHom g.Idx (centreIdx (Dvd.intro s hs))
    parent g G ((centreChart s hs).equiv p) = p.1 := by
  funext μ
  have hdiv : G.side / g.side = s := by rw [← hs, Nat.mul_div_cancel_left _ g.side_pos]
  simp only [parent, hdiv]
  change blockIdx s G.num (centreIdx (Dvd.intro s hs) p.1 μ + (blockOffset s (p.2 μ) : ZMod g.num))
    = p.1 μ
  rw [centreIdx_apply_eq_blockCtr _ hs]
  exact blockIdx_blockCtr_add_intCast (mul_num_eq_num_of_side_mul hs) (odd_of_side_mul hs) _
    (natAbs_blockOffset_le (odd_of_side_mul hs) _)

/-- **The first coordinate of a cube of `g` in the chart is its parent cube of `G`.** -/
theorem centreChart_equiv_symm_apply_fst (s : ℕ) (hs : g.side * s = G.side) (x : g.Idx) :
    letI := AddAction.compHom g.Idx (centreIdx (Dvd.intro s hs))
    ((centreChart s hs).equiv.symm x).1 = parent g G x := by
  let := AddAction.compHom g.Idx (centreIdx (Dvd.intro s hs))
  conv_rhs => rw [← (centreChart s hs).equiv.apply_symm_apply x]
  rw [parent_centreChart_equiv]

end CubeGrid

/-! ### The lattices of the scales -/

namespace Scales

variable (S : Scales) {i j : ℕ}

/-- **The chart of `T^{(i)}` acting on `T^{(j)}`**, `j ≤ i ≤ k`, through the centres of the cells
(`cellCentreHom`), with the cell `Fin 4 → Fin (L^{i-j})` of the points of `T^{(j)}` in a cell of
`T^{(i)}` (Core `def:lattices`). -/
noncomputable def cellChart (hji : j ≤ i) (hi : i ≤ S.k) :
    @FundamentalChart (Site (S.cellNum i)) (Fin 4 → Fin (S.L ^ (i - j))) (Site (S.cellNum j)) _
      (AddAction.compHom (Site (S.cellNum j)) (S.cellCentreHom hji hi)) :=
  CubeGrid.centreChart (g := S.cells j (hji.trans hi)) (G := S.cells i hi) (S.L ^ (i - j)) <| by
    rw [cells_side, cells_side, ← pow_add, Nat.add_sub_cancel' hji]

@[simp]
theorem cellChart_equiv_apply (hji : j ≤ i) (hi : i ≤ S.k) (a : Site (S.cellNum i))
    (t : Fin 4 → Fin (S.L ^ (i - j))) :
    letI := AddAction.compHom (Site (S.cellNum j)) (S.cellCentreHom hji hi)
    (S.cellChart hji hi).equiv (a, t) =
      S.cellCentreHom hji hi a + fun μ ↦ (blockOffset _ (t μ) : ZMod (S.cellNum j)) :=
  rfl

/-- **The chart of `T^{(i)}` acting on `T^{(j)}` in integer coordinates**:
`(a, t) ↦ L^{i-j} ã + t - (L^{i-j} - 1)/2`, with the representatives `ã ∈ (-N_i/2, N_i/2]^4` of the
coordinates of `a`. -/
theorem cellChart_equiv_apply_eq_intCast (hji : j ≤ i) (hi : i ≤ S.k) (a : Site (S.cellNum i))
    (t : Fin 4 → Fin (S.L ^ (i - j))) :
    letI := AddAction.compHom (Site (S.cellNum j)) (S.cellCentreHom hji hi)
    (S.cellChart hji hi).equiv (a, t) = fun μ ↦
      ((S.L ^ (i - j) * (a μ).valMinAbs + blockOffset _ (t μ) : ℤ) : ZMod (S.cellNum j)) := by
  rw [cellChart_equiv_apply]
  funext μ
  rw [Pi.add_apply, Int.cast_add]
  congr 1
  have hs : (S.cells j (hji.trans hi)).side * S.L ^ (i - j) = (S.cells i hi).side := by
    rw [cells_side, cells_side, ← pow_add, Nat.add_sub_cancel' hji]
  refine (CubeGrid.centreIdx_apply_eq_blockCtr (S.cells_side_dvd_cells _ _ hji) hs a μ).trans ?_
  exact_mod_cast blockCtr_eq_intCast (S.L_pow_sub_mul_cellNum hji (hi.trans (Nat.le_add_left _ _)))
    (ZMod.coe_valMinAbs _)

end Scales

/-! ### The levels of the chain -/

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The action of the top lattice `T^{(n+1)}` on the sites of the level `j`**:
`a +ᵥ x = ψ_j a + x`, through its translations `ψ_j` of the level (`towerTranslationHom`).  An
instance in the scope `TowerAction`. -/
abbrev towerSiteAction (n m j : ℕ) :
    AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Site (P.levelSize n m j)) :=
  siteAddAction (P.towerTranslationHom n m j)

/-- **The action of the top lattice `T^{(n+1)}` on the bonds of the level `j`**:
`a +ᵥ (μ, x) = (μ, ψ_j a + x)`.  An instance in the scope `TowerAction`. -/
abbrev towerBondAction (n m j : ℕ) :
    AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Fin 4 × Site (P.levelSize n m j)) :=
  bondAddAction (P.towerTranslationHom n m j)

/-- **The translations of the top lattice `T^{(n+1)}` on the fields of the bonds of the level
`j`** (Supplement `S-sec:symbols`, "Symbols"): `(τ_a z)(μ, x) = z(μ, ψ_j a + x)`, the translations
`Representation.translation` of the action `towerBondAction`. -/
noncomputable abbrev towerFieldRep (n m j : ℕ) : Representation ℝ
    (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1))))
    (Fin 4 × Site (P.levelSize n m j) → GaugeGroup.LieSpace G.lieInput_of_compactSpace) :=
  letI := P.towerBondAction n m j
  Representation.translation ℝ (GaugeGroup.LieSpace G.lieInput_of_compactSpace) _
    (Fin 4 × Site (P.levelSize n m j))

/-- **The cells of the top lattice as fundamental domains of the level `j`** (Supplement
`S-sec:symbols`, "Symbols"): on the torus `𝕋_m` of the chain for the step `n + 1`, the
translations `ψ_j` of `T^{(n+1)}` on the lattice `T^{(j)}`, `j ≤ n + 1`, of upstream's tower
(`towerTranslationHom`) have the fundamental chart `(a, t) ↦ ψ_j a + t - (L^{n+1-j} - 1)/2`
(`Scales.cellChart`), with the cell `Fin 4 → Fin (L^{n+1-j})`, independent of `m`. -/
noncomputable def towerChart (n m j : ℕ) (hj : j ≤ n + 1) :
    @FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) (Fin 4 → Fin (L ^ (n + 1 - j)))
      (Site (P.levelSize n m j)) _ (P.towerSiteAction n m j) :=
  FundamentalChart.ofAddMonoidHom (P.towerTranslationHom n m j)
    (fun t ↦ Site.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m hj))
      fun μ ↦ (blockOffset _ (t μ) : ZMod ((P.chainScales n m).cellNum j))) <| by
    -- the chart of `T^{(n+1)}` acting on `T^{(j)}` (`Scales.cellChart`); the scale of the chain
    -- is `L` by definition (`chainScales_L`)
    let := AddAction.compHom (Site ((P.chainScales n m).cellNum j))
      ((P.chainScales n m).cellCentreHom hj (P.succ_le_chainScales_k m (Fin.last n)))
    have hb : Function.Bijective fun p : Site _ × (Fin 4 → Fin (L ^ (n + 1 - j))) ↦
        (P.chainScales n m).cellCentreHom hj (P.succ_le_chainScales_k m (Fin.last n)) p.1 +
          fun μ ↦ (blockOffset _ (p.2 μ) : ZMod ((P.chainScales n m).cellNum j)) :=
      ((P.chainScales n m).cellChart hj (P.succ_le_chainScales_k m (Fin.last n))).equiv.bijective
    convert (Site.castAddEquiv (Scales.cellNum_eq_nn (P.le_chainScales_k m hj))).bijective.comp hb
      using 1
    funext p
    rw [Function.comp_apply, Site.castAddEquiv_apply, Site.cast_add, P.towerTranslationHom_apply hj]

@[simp]
theorem towerChart_equiv_apply (n m j : ℕ) (hj : j ≤ n + 1)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) (t : Fin 4 → Fin (L ^ (n + 1 - j))) :
    letI := P.towerSiteAction n m j
    (P.towerChart n m j hj).equiv (a, t) = P.towerTranslationHom n m j a +
      Site.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m hj))
        fun μ ↦ (blockOffset _ (t μ) : ZMod ((P.chainScales n m).cellNum j)) :=
  rfl

/-- **The sites of the level `j` are `L^{n+1-j}` times as many as those of the top lattice**, along
a side of the torus. -/
theorem pow_mul_cellNum_eq_levelSize (n m j : ℕ) (hj : j ≤ n + 1) :
    L ^ (n + 1 - j) * (P.chainScales n m).cellNum (n + 1) = P.levelSize n m j := by
  rw [show P.levelSize n m j = (P.chainScales n m).cellNum j from
    (Scales.cellNum_eq_nn (P.le_chainScales_k m hj)).symm]
  simpa only [chainScales_L] using
    (P.chainScales n m).L_pow_sub_mul_cellNum hj
      ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _))

/-- The lattice of a level has at least as many sites per side as the top lattice. -/
theorem cellNum_le_levelSize {n m j : ℕ} (hj : j ≤ n + 1) :
    (P.chainScales n m).cellNum (n + 1) ≤ P.levelSize n m j := by
  rw [← P.pow_mul_cellNum_eq_levelSize n m j hj]
  exact Nat.le_mul_of_pos_left _ (pow_pos P.odd_L.pos _)

/-- **The chart of the level `j` is affine in integer coordinates**: `(a, t) ↦ L^{n+1-j} ã + o(t)`,
with the representatives `ã` of the coordinates of `a` and the offsets
`o(t) = t - (L^{n+1-j} - 1)/2` of the points of a cell (`blockOffset`). -/
theorem towerChart_isAffineIntChart (n m j : ℕ) (hj : j ≤ n + 1) :
    letI := P.towerSiteAction n m j
    (P.towerChart n m j hj).IsAffineIntChart (L ^ (n + 1 - j)) fun t μ ↦ blockOffset _ (t μ) := by
  intro a t
  have hk := P.succ_le_chainScales_k m (Fin.last n)
  have hc : (P.chainScales n m).cellCentreHom hj hk a +
      (fun μ ↦ (blockOffset (L ^ (n + 1 - j)) (t μ) : ZMod ((P.chainScales n m).cellNum j))) =
      fun μ ↦ ((L ^ (n + 1 - j) * (a μ).valMinAbs + blockOffset _ (t μ) : ℤ) :
        ZMod ((P.chainScales n m).cellNum j)) :=
    (P.chainScales n m).cellChart_equiv_apply_eq_intCast hj hk a t
  rw [towerChart_equiv_apply, P.towerTranslationHom_apply hj, ← Site.cast_add, hc,
    CoreLean.Site.cast_intCast]
  push_cast
  rfl

/-- **The chart of the bonds of the level `j`** (`AddAction.FundamentalChart.prodSnd` of
`towerChart`), with the cell `Fin 4 × (Fin 4 → Fin (L^{n+1-j}))` of the bonds of a cell. -/
noncomputable def towerBondChart (n m j : ℕ) (hj : j ≤ n + 1) :
    @FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) (Fin 4 × Site (P.levelSize n m j)) _
      (P.towerBondAction n m j) :=
  letI := P.towerSiteAction n m j
  (P.towerChart n m j hj).prodSnd (Fin 4)

end ZeroCouplingSetting

/-! The actions of the top lattice on the sites and the bonds of the levels
(`ZeroCouplingSetting.towerSiteAction`, `ZeroCouplingSetting.towerBondAction`) are instances in
the scope `TowerAction`. -/

namespace TowerAction

attribute [scoped instance] ZeroCouplingSetting.towerSiteAction
  ZeroCouplingSetting.towerBondAction

end TowerAction

end CoreLean.WilsonLoop
