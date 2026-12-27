module

public import CoreLean.WilsonLoop.Core.FluctuationCoordinates

/-!
# The locality of the maps of the unit lattice in the configuration and in the form

The maps of the unit lattice of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:unit-average`, `lem:unit-average-bond`, `prop:unit-linearising`) are local.  At a bond `c` of
the block lattice, `F(B)(c)`, `(Q̃B)(c)`, `C̃(B)(c)`, `q_c` and the fixed point `D̃(B)(c)` read the
configuration `V` and the form `B` on the bonds of the two blocks `B^1(c_-) ∪ B^1(c_+)` only
(Core, `lem:average`(ii), `lem:unit-maps`(i), (iii)).  At a bond `b` of the unit lattice, `h μ`,
`C B`, `B - h D̃(B)` and the coordinates `B'_W(B̃) = C_W B̃ - h_W D̃_W(C_W B̃)` of
`eq:fluctuation-coordinates` read the data at `b`, and, if `b` is the central bond `b_0(c)` of a
bond `c` of the set, on the bonds of the two blocks of `c`.

The locality of `F`, `Q̃`, `C̃` in the form is in `Core/UnitAverage.lean` (`unitAvgLog_congr`,
`unitQ_apply_congr`, `unitC_apply_congr`), in the configuration in
`Core/UnitAverageCovariance.lean` (`unitAvgLog_congr_config`, `unitQ_congr_config`,
`unitQc_congr_config`, `unitC_congr_config`), and that of `D̃` in the form in
`Core/CoordinateSetting.lean` (`unitD_apply_congr`).  This file adds `D̃` in the configuration,
and the maps of the unit lattice at a bond, jointly in both: the coordinates of a step read their
reference field `V^{(n)}_W`, a function of the field `W` and of `V^{out}_n`.

## Main statements

* `lieForm_apply_congr`: the extension by zero of a function on a set of bonds reads it at the
  bond only.
* `unitFixedMap_congr_config`, `unitD_apply_congr_config`: the map `Φ_c` of
  `lem:unit-average-bond`(iii) and `D̃(B)(c)` read the configuration on the bonds of the two blocks
  of `c` only; `unitD_apply_eq_of_unitFixedMap_eq`: `D̃(B)(c)` is a function of `Φ_c` alone.
* `unitH_apply_congr`, `unitProj_apply_congr`, `unitLinearising_apply_congr`,
  `unitLinearising_unitProj_apply_congr`, `linearisedForm_apply_congr`: the value at a bond `b` of
  the unit lattice of `h μ`, `C B`, `B - h D̃(B)`, `CB - h D̃(CB)` and `B'_W(B̃)`, jointly in the
  configuration and the form.
* `eq_of_unitCentralBond_mem_blockPair`: the only central bond with both ends in the two blocks
  of `c` is `b_0(c)`; `unitProj_apply_congr_of_blockPair`,
  `unitLinearising_apply_congr_of_blockPair`: on the bonds of the two blocks of a bond `c`, `C B`
  and `B - h D̃(B)` read the configuration and `B` on these bonds only.

## Implementation notes

* **The form of the hypotheses.**  Agreement on the bonds of the two blocks of `c` is stated as
  `∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → V σ w = V' σ w`, as in
  `Config.blockAverage_congr` and `unitQ_congr_config`.  The statements at a bond `b` of the unit
  lattice ask for agreement at `b`, and on the blocks of every bond `c` of the set whose central
  bond is `b`: there is at most one (`unitCentralBond_injective`), and none off the central bonds,
  where the maps are the identity or zero.

## References

* Core, `lem:average`(ii), `def:unit-average`, `lem:unit-average-bond`(iii),
  `prop:unit-linearising`, `lem:unit-maps`(i), (iii), `eq:fluctuation-coordinates`.
* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `sec:localisation-expansion`, "The step from order
  zero": `B'(b)` reads the fluctuation at `b`, or on the two blocks of `c` at `b = b_0(c)`.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

open AverageHolo GaugeGroup

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {V V' : Config N (L * m)}

/-! ### The extension by zero -/

/-- **The extension by zero of a function on a set `T` of bonds reads it at the bond only**: two
functions on `T` with the same value at `b`, if `b ∈ T`, have extensions with the same value at
`b` (`lieForm_apply_of_mem`, `lieForm_apply_of_notMem`). -/
theorem lieForm_apply_congr {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ}
    {T : Finset (Fin 4 × Site n)} {B B' : T → LieSpace hG} {σ : Fin 4} {w : Site n}
    (h : ∀ hb : (σ, w) ∈ T, B ⟨(σ, w), hb⟩ = B' ⟨(σ, w), hb⟩) :
    lieForm hG T B σ w = lieForm hG T B' σ w := by
  by_cases hb : (σ, w) ∈ T
  · rw [lieForm_apply_of_mem _ hb, lieForm_apply_of_mem _ hb, h hb]
  · rw [lieForm_apply_of_notMem _ hb, lieForm_apply_of_notMem _ hb]

/-! ### The fixed point `D̃` at a bond of the block lattice -/

section Block

variable {B B' : Form1 N (L * m)} {c : Fin 4 × Site m}

/-- **Locality of the map `Φ_c` in the configuration** (Core, the proof of
`lem:unit-average-bond`(iii)): `Φ_c(z) = C̃(B - δ_c (L q_c)⁻¹ z)(c)` reads the configuration on the
bonds of the two blocks of `c` only (`unitQc_congr_config`, `unitC_congr_config`). -/
theorem unitFixedMap_congr_config (hL : Odd L) (hm : 2 ≤ m)
    (hV : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → V σ w = V' σ w)
    (B : Form1 N (L * m)) : unitFixedMap r L V c B = unitFixedMap r L V' c B :=
  funext fun z ↦ by
    rw [unitFixedMap, unitFixedMap, unitQc_congr_config hL hm hV, unitC_congr_config hL hm hV]

/-- **`D̃(B)(c)` is a function of the map `Φ_c` alone** (Core, `lem:unit-average-bond`(iii)): it is
the unique fixed point of `Φ_c` in the ball of radius `a_7` if there is exactly one, and `0`
otherwise. -/
theorem unitD_apply_eq_of_unitFixedMap_eq
    (h : unitFixedMap r L V c B = unitFixedMap r L V' c B') :
    unitD r L V B c.1 c.2 = unitD r L V' B' c.1 c.2 := by
  by_cases hu : ∃! z : Mat, ‖z‖ ≤ unitFixedRadius r L ∧ z = unitFixedMap r L V c B z
  · have hs := unitD_apply_spec hu
    exact (unitD_apply_eq (h ▸ hu) hs.1 (hs.2.trans (congrFun h _))).symm
  · have hu' : ¬ ∃! z : Mat, ‖z‖ ≤ unitFixedRadius r L ∧ z = unitFixedMap r L V' c B' z := h ▸ hu
    obtain ⟨μ, y⟩ := c
    simp only [unitD, hu, hu', ↓reduceDIte]

/-- **Locality of `D̃` in the configuration** (Core, `lem:unit-average-bond`(iii), as
`lem:unit-maps`(iii) applies it): `D̃(B)(c)` reads the
configuration on the bonds of the two blocks `B^1(c_-) ∪ B^1(c_+)` of `c` only. -/
theorem unitD_apply_congr_config (hL : Odd L) (hm : 2 ≤ m)
    (hV : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → V σ w = V' σ w)
    (B : Form1 N (L * m)) : unitD r L V B c.1 c.2 = unitD r L V' B c.1 c.2 :=
  unitD_apply_eq_of_unitFixedMap_eq (unitFixedMap_congr_config hL hm hV B)

end Block

/-! ### The maps at a bond of the unit lattice -/

section Unit

variable {cs : Finset (Fin 4 × Site m)} {σ : Fin 4} {w : Site (L * m)}

/-- **Locality of `h`** (Core, `def:unit-average`(ii)): `(h μ)(b)` vanishes unless `b` is the
central bond `b_0(c)` of a bond `c ∈ cs`, where it is `(L q_c)⁻¹ μ(c)`; so it reads `μ` at that
bond `c` and the configuration on the bonds of the two blocks of `c` only. -/
theorem unitH_apply_congr (hL : Odd L) (hm : 2 ≤ m) {μ μ' : Form1 N m}
    (hV : ∀ c ∈ cs, unitCentralBond L c = (σ, w) →
      ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') → V σ' w' = V' σ' w')
    (hμ : ∀ c ∈ cs, unitCentralBond L c = (σ, w) → μ c.1 c.2 = μ' c.1 c.2) :
    unitH r L V cs μ σ w = unitH r L V' cs μ' σ w := by
  rw [unitH_apply, unitH_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  by_cases hcb : unitCentralBond L c = (σ, w)
  · rw [unitQc_congr_config hL hm (hV c hc hcb), hμ c hc hcb]
  · rw [Form1.single_apply_of_ne _ (Ne.symm hcb), Form1.single_apply_of_ne _ (Ne.symm hcb)]

/-- **Locality of `C`** (Core, `def:unit-average`(iii)): `(C B)(b) = B(b) - (h L Q̃ B)(b)` reads `B`
at `b`, and, if `b` is the central bond of a bond `c ∈ cs`, the configuration and `B` on the bonds
of the two blocks of `c` (`unitH_apply_congr`, `unitQ_congr_config`, `unitQ_apply_congr`). -/
theorem unitProj_apply_congr (hL : Odd L) (hm : 2 ≤ m) {B B' : Form1 N (L * m)}
    (hV : ∀ c ∈ cs, unitCentralBond L c = (σ, w) →
      ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') → V σ' w' = V' σ' w')
    (hb : B σ w = B' σ w)
    (hB : ∀ c ∈ cs, unitCentralBond L c = (σ, w) →
      ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') → B σ' w' = B' σ' w') :
    unitProj r L V cs B σ w = unitProj r L V' cs B' σ w := by
  rw [unitProj_apply, unitProj_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hb,
    unitH_apply_congr hL hm hV fun c hc hcb ↦ ?_]
  simp only [Pi.smul_apply, unitQ_congr_config hL hm (hV c hc hcb),
    unitQ_apply_congr hL hm (hB c hc hcb)]

/-- **Locality of the linearising transformation** (Core, `prop:unit-linearising`(ii),
`lem:unit-maps`(iii)): `(B - h D̃(B))(b)` reads `B` at `b`, and, if `b` is the central bond of a
bond `c ∈ cs`, the configuration and `B` on the bonds of the two blocks of `c`
(`unitH_apply_congr`, `unitD_apply_congr_config`, `unitD_apply_congr`). -/
theorem unitLinearising_apply_congr (hL : Odd L) (hm : 2 ≤ m) {B B' : Form1 N (L * m)}
    (hV : ∀ c ∈ cs, unitCentralBond L c = (σ, w) →
      ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') → V σ' w' = V' σ' w')
    (hb : B σ w = B' σ w)
    (hB : ∀ c ∈ cs, unitCentralBond L c = (σ, w) →
      ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') → B σ' w' = B' σ' w') :
    unitLinearising r L V cs B σ w = unitLinearising r L V' cs B' σ w := by
  rw [unitLinearising_apply, unitLinearising_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
    Pi.sub_apply, hb, unitH_apply_congr hL hm hV fun c hc hcb ↦
      (unitD_apply_congr_config hL hm (hV c hc hcb) _).trans
        (unitD_apply_congr hL hm (hB c hc hcb))]

/-- **A central bond with both ends in the two blocks of `c` is that of `c`** (Core, the remark
after `def:unit-average`; `not_blockPair_unitCentralBond`), for a block lattice with at least three
points per side. -/
theorem eq_of_unitCentralBond_mem_blockPair [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    {c c' : Fin 4 × Site m} (h : unitCentralBond L c' = (σ, w)) (hw : blockPair L c.1 c.2 w)
    (hw' : blockPair L c.1 c.2 (w + unit _ σ)) : c' = c := by
  by_contra hne
  refine not_blockPair_unitCentralBond hL hm hne ?_
  rw [← fst_unitCentralBond (L := L) c', h]
  exact ⟨hw, hw'⟩

/-- **On the bonds of the two blocks of a bond `c`, `C` reads the configuration and the form on
these bonds only** (Core, `def:unit-average`(iii)): the only central bond among them is `b_0(c)`
(`eq_of_unitCentralBond_mem_blockPair`), so that `unitProj_apply_congr` asks for agreement there
only.  No hypothesis `c ∈ cs`. -/
theorem unitProj_apply_congr_of_blockPair [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    {c : Fin 4 × Site m} {B B' : Form1 N (L * m)}
    (hV : ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') →
      V σ' w' = V' σ' w')
    (hB : ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') →
      B σ' w' = B' σ' w')
    (hw : blockPair L c.1 c.2 w) (hw' : blockPair L c.1 c.2 (w + unit _ σ)) :
    unitProj r L V cs B σ w = unitProj r L V' cs B' σ w :=
  unitProj_apply_congr hL (by omega)
    (fun _ _ h ↦ eq_of_unitCentralBond_mem_blockPair hL hm h hw hw' ▸ hV) (hB σ w hw hw')
    (fun _ _ h ↦ eq_of_unitCentralBond_mem_blockPair hL hm h hw hw' ▸ hB)

/-- **On the bonds of the two blocks of a bond `c`, the linearising transformation reads the
configuration and the form on these bonds only** (Core, `prop:unit-linearising`(ii)): the only
central bond among them is `b_0(c)` (`eq_of_unitCentralBond_mem_blockPair`).  No hypothesis
`c ∈ cs`. -/
theorem unitLinearising_apply_congr_of_blockPair [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    {c : Fin 4 × Site m} {B B' : Form1 N (L * m)}
    (hV : ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') →
      V σ' w' = V' σ' w')
    (hB : ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') →
      B σ' w' = B' σ' w')
    (hw : blockPair L c.1 c.2 w) (hw' : blockPair L c.1 c.2 (w + unit _ σ)) :
    unitLinearising r L V cs B σ w = unitLinearising r L V' cs B' σ w :=
  unitLinearising_apply_congr hL (by omega)
    (fun _ _ h ↦ eq_of_unitCentralBond_mem_blockPair hL hm h hw hw' ▸ hV) (hB σ w hw hw')
    (fun _ _ h ↦ eq_of_unitCentralBond_mem_blockPair hL hm h hw hw' ▸ hB)

variable (r) in
/-- **Locality of `B - h D̃(CB)` at a form** (Core, `def:unit-average`(iii),
`prop:unit-linearising`(ii), `lem:unit-maps`(iii); the proof of `lem:remainder-local`, "The
fluctuation": "the value of `𝔟` at a bond depends on `A` within the distance `2La_n` of the bond
only, by the locality of `C` and `D̃`"): the value at a bond `b` of the unit lattice of the
linearising transformation of `C X` reads the form `X` at `b`, and, if `b` is the central bond
`b_0(c)` of a bond `c ∈ cs`, the configuration and `X` on the bonds of the two blocks of `c`
(`unitLinearising_apply_congr`, `unitProj_apply_congr`, `unitProj_apply_congr_of_blockPair`). -/
theorem unitLinearising_unitProj_apply_congr [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    {X X' : Form1 N (L * m)}
    (hV : ∀ c ∈ cs, unitCentralBond L c = (σ, w) →
      ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') → V σ' w' = V' σ' w')
    (hb : X σ w = X' σ w)
    (hX : ∀ c ∈ cs, unitCentralBond L c = (σ, w) →
      ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') →
        X σ' w' = X' σ' w') :
    unitLinearising r L V cs (unitProj r L V cs X) σ w =
      unitLinearising r L V' cs (unitProj r L V' cs X') σ w :=
  unitLinearising_apply_congr hL (by omega) hV (unitProj_apply_congr hL (by omega) hV hb hX)
    fun c hc hcb _ _ h₁ h₂ ↦
      unitProj_apply_congr_of_blockPair hL hm (hV c hc hcb) (hX c hc hcb) h₁ h₂

/-- **Locality of the coordinates** (Core, `eq:fluctuation-coordinates`, `def:unit-average`(iii),
`prop:unit-linearising`(ii); [WL] `sec:localisation-expansion`, "The step from order zero"): the
form `B'_W(B̃) = C B̃ - h D̃(C B̃)` at the reference configuration `V` reads, at a bond `b` of the
unit lattice, the function `B̃` (extended by zero, `lieForm`) at `b`, and, if `b` is the central
bond `b_0(c)` of a bond `c ∈ 𝖼'`, the configuration and `B̃` on the bonds of the two blocks of `c`.
Off the central bonds `B'_W(B̃)(b)` is `B̃(b)` (`linearisedForm_apply_of_mem_starBonds`) or `0`
(`linearisedForm_apply_of_notMem_fine`). -/
theorem linearisedForm_apply_congr [NeZero m] {G : GaugeGroup N} (hG : G.LieInput) (r : ℝ)
    (hL : Odd L) (hm : 3 ≤ m) {S : CoordinateSets L m} {B B' : S.starBonds → LieSpace hG}
    (hV : ∀ c ∈ S.coarse, unitCentralBond L c = (σ, w) →
      ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') → V σ' w' = V' σ' w')
    (hb : lieForm hG S.starBonds B σ w = lieForm hG S.starBonds B' σ w)
    (hB : ∀ c ∈ S.coarse, unitCentralBond L c = (σ, w) →
      ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') →
        lieForm hG S.starBonds B σ' w' = lieForm hG S.starBonds B' σ' w') :
    linearisedForm hG r L S V B σ w = linearisedForm hG r L S V' B' σ w :=
  unitLinearising_unitProj_apply_congr r hL hm hV hb hB

end Unit

end WilsonLoop

end CoreLean
