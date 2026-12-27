module

public import CoreLean.WilsonLoop.Core.AxialAveragesCompare
public import CoreLean.WilsonLoop.Core.AxialStraightData
public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.BoxPairReal
public import CoreLean.WilsonLoop.Core.TrivialFieldTests

/-!
# The averages of the background of the box

`prop:box-general`(iii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), first statement:
when `U^r_0` is taken in the axial gauge, its averages of the orders `i ≤ n` on the bonds in `Λ_X`
are near `1`.  By `cor:axial-straight` they are near those of the straight extension of `V^r_Λ`,
which are `1` or values of `V^r_Λ` on bonds in `Λ_X`.

## Main statements

* `CoreLean.WilsonLoop.norm_fieldAverage_straightExt_sub_one_le`: the averages of the straight
  extension of a field near `1` are near `1`.
* `CoreLean.WilsonLoop.exists_bondDeviation_fieldAverage_freeMinimiser_le`: the averages of the
  minimiser with free data are near those of the straight extension of its field.
* `CoreLean.WilsonLoop.exists_norm_fieldAverage_freeMinimiser_sub_one_le`: the averages of the
  minimiser with free data of a field near `1` on `Λ_X` are near `1` there.

## References

* Core, `prop:box-general`(iii), `cor:axial-straight`, `lem:chain-transport`(iii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The averages of the straight extension of a field near `1` are near `1`** (Core,
`lem:chain-transport`(iii)): on the bonds in a union `Λ` of cells of `T^{(n)}` they differ from `1`
at most as the field does on the bonds of `T^{(n)}` in `Λ`; this is the case `A' = 1` of
`bondDeviation_fieldAverage_straightExt_le`. -/
theorem norm_fieldAverage_straightExt_sub_one_le {S : Scales} (hr : G.IsLogRadius r) {n : ℕ}
    (hn : n ≤ S.k) {Λ : Finset (Site S.size)} (hΛ : (S.cells n hn).IsUnion Λ)
    {A : GField G (S.cellNum n)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∀ b ∈ S.bondsWithin n hn Λ, ‖((A b.1 b.2 : GLN) : Mat) - 1‖ ≤ δ) {i : ℕ} (hin : i ≤ n)
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ S.bondsWithin i (hin.trans hn) Λ) :
    ‖((fieldAverage S hr i (hin.trans hn) (straightExt S n hn A) b.1 b.2 : GLN) : Mat) - 1‖ ≤
      δ := by
  have key : ∀ {m : ℕ} (W : GField G m) (c : Fin 4 × Site m),
      bondDeviation W 1 c ≤ ENNReal.ofReal δ ↔ ‖((W c.1 c.2 : GLN) : Mat) - 1‖ ≤ δ :=
    fun W c ↦ bondDeviation_le_ofReal_iff_norm_sub_le hδ
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  have h := bondDeviation_fieldAverage_straightExt_le hr hin hn hΛ (A := A) (A' := 1)
    (fun c hc ↦ (key A c).2 <| hA c <| Scales.mem_bondsWithin.2 <|
      (mem_bondsIn.1 hc).imp CubeGrid.mem_pointsIn.1 CubeGrid.mem_pointsIn.1) h₁ h₂
  rw [straightExt_one, fieldAverage_one] at h
  exact (key _ b).1 h

variable [NeZero N]

/-- **The averages of a minimiser with free data are near those of the straight extension of its
field** (Core, the proofs of `prop:box-general`(iii) and `lem:box-plaquettes`, by
`cor:axial-straight`): there are numbers `C_s ≥ 1` and `c_s > 0`, depending on `G` and `r_G` only,
with the following property. Let `V` be a field of `T^{(n)}` at which `U_{n,Z}` is defined, for the
transports `ax` or `m`, with `U_{n,Z}(V) ∈ 𝔘_Z(α)`, `α ≤ c_s`. Then for `i ≤ n`, on the bonds of
`T^{(i)}` with both ends in `Z` and in the top domain `Ω_n` of its minimal sequence,
`M^i(U_{n,Z}(V))` deviates from the datum `M^i(Q^{s*}_n V)` by at most `C_s α`. -/
theorem exists_bondDeviation_fieldAverage_freeMinimiser_le (hr : G.IsLogRadius r)
    (hG : G.LieInput) : ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧
      ∀ (L : ℕ) (K : MinimiserConstants G r L) (C : CubeSystem) (eMc : ℕ) (heMc : eMc ≤ C.mT)
      (t : RetainedGauge.TransportRule) (n : ℕ) (hn : n ≤ C.k) (Z : Finset (Site C.size))
      (V : GField G (C.cellNum n)), (K.cubeTestParams hr hG C eMc heMc).IsFreeDefined
        (TransportRule.ofRetained C.toScales hr hG t) n hn Z V → ∀ (α : ℝ), 0 ≤ α → α ≤ cs →
      (K.cubeTestParams hr hG C eMc heMc).freeMinimiser
          (TransportRule.ofRetained C.toScales hr hG t) n hn Z V ∈
        regularFields ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z) Z hG α →
      ∀ (i : ℕ) (hi : i ≤ C.k), i ≤ n → ∀ b ∈ C.bondsWithin i hi
        (Z ∩ ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).Ω n),
        bondDeviation (fieldAverage C.toScales hr i hi
          (((K.cubeTestParams hr hG C eMc heMc).freeMinimiser
            (TransportRule.ofRetained C.toScales hr hG t) n hn Z V).extend
              (cubeData C hr n hn V).background)) (cubeData C hr n hn V i) b ≤
          ENNReal.ofReal (Cs * α) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ :=
    exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet hr hG
  refine ⟨Cs, hCs, cs, hcs, fun _ K C eMc heMc t n hn Z V hd α hα hαc hreg i hi hin b hb ↦ ?_⟩
  obtain ⟨hmin, hax⟩ := CubeTestParams.freeMinimiser_spec hd
  have hΩ : Z ∩ ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).Ω n ⊆
      Z ∩ (((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).Ω n \
        ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).Ω (n + 1)) := by
    rw [CubeTestParams.freeSeq_Ω_succ, sdiff_empty]
  have key := H (S := C.toScales) t ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z)
    minimalSeq_Ω_one_subset hα hαc _ ⟨hreg, hmin.1.2⟩ hax hn
    (A := V) (fun c _ _ _ ↦ by rw [cubeData_self]) hin b
    (hΩ (Scales.mem_bondsWithin.1 hb).1) (hΩ (Scales.mem_bondsWithin.1 hb).2)
  rwa [cubeData_eq_averages, Data.averages_apply_of_le _ _ hi]

/-- **The averages of the background of the box are near `1`** (Core, `prop:box-general`(iii), the
first statement; its proof, by `cor:axial-straight`): there are numbers `C_s ≥ 1` and `c_s > 0`,
depending on `G` and `r_G` only, with the following property.  Let `Λ ⊂ Z` be regions of
`prop:free-data`, `V` a field of `T^{(n)}` at which `U_{n,Z}` is defined, for the transports `ax` or
`m`, with `U_{n,Z}(V) ∈ 𝔘_Z(α)`, `α ≤ c_s`, and `‖V(b) - 1‖ ≤ δ` on the bonds in `Λ`.  Then the
averages `M^i(U)`, `i ≤ n`, of every continuation `U` of `U_{n,Z}(V)` differ from `1` by at most
`C_sα + δ` on the bonds in `Λ`. -/
theorem exists_norm_fieldAverage_freeMinimiser_sub_one_le (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ (L : ℕ) (K : MinimiserConstants G r L)
      (C : CubeSystem), 28 ≤ C.L → ∀ (eMc : ℕ) (heMc : eMc ≤ C.mT), eMc ≤ C.eM₂ →
      K.M₁ ≤ C.L ^ eMc → ∀ (t : RetainedGauge.TransportRule) (n : ℕ) (hn : n ≤ C.k)
      (Z Λ : Finset (Site C.size)), C.IsFreeDataRegion n hn Z Λ → ∀ (V : GField G (C.cellNum n)),
      (K.cubeTestParams hr hG C eMc heMc).IsFreeDefined
        (TransportRule.ofRetained C.toScales hr hG t) n hn Z V →
      ∀ (F : GField G C.size), SupportField.restrict Z F =
        (K.cubeTestParams hr hG C eMc heMc).freeMinimiser
          (TransportRule.ofRetained C.toScales hr hG t) n hn Z V →
      ∀ (α δ : ℝ), 0 ≤ α → α ≤ cs → 0 ≤ δ →
      SupportField.restrict Z F ∈
        regularFields ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z) Z hG α →
      (∀ b ∈ C.bondsWithin n hn Λ, ‖((V b.1 b.2 : GLN) : Mat) - 1‖ ≤ δ) →
      ∀ (i : ℕ) (hi : i ≤ C.k), i ≤ n → ∀ b ∈ C.bondsWithin i hi Λ,
        ‖((fieldAverage C.toScales hr i hi F b.1 b.2 : GLN) : Mat) - 1‖ ≤ Cs * α + δ := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_bondDeviation_fieldAverage_freeMinimiser_le hr hG
  refine ⟨Cs, hCs, cs, hcs, fun L K C h28 eMc heMc hM₂ hM₁ t n hn Z Λ hR V hd F hF α δ hα hαc hδ
    hreg hV i hi hin b hb ↦ ?_⟩
  set P := K.cubeTestParams hr hG C eMc heMc with hP
  have hΛc : (C.cells n hn).IsUnion Λ := hR.isUnion_box.of_dvd (C.cells_side_dvd_pi hn)
  have hΛΩ : Λ ⊆ Z ∩ (P.freeSeq n hn Z).Ω n := fun x hx ↦
    mem_inter.2 ⟨hR.subset hx, hR.siteNbhd_subset_freeSeq_Ω P h28 hM₂ hM₁
      (mem_siteNbhd.2 ⟨x, hx, (Blocks.dinf_self x).trans_le (Nat.zero_le _)⟩)⟩
  have key := H L K C eMc heMc t n hn Z V hd α hα hαc (hF ▸ hreg) i hi hin b
    (Scales.mem_bondsWithin.2 ((Scales.mem_bondsWithin.1 hb).imp (hΛΩ ·) (hΛΩ ·)))
  rw [← hF, cubeData_eq_averages, Data.averages_apply_of_le _ _ hi,
    bondDeviation_le_ofReal_iff_norm_sub_le (by positivity)] at key
  have hs := norm_fieldAverage_straightExt_sub_one_le hr hn hΛc hδ hV hin hb
  have hcell := C.bondCells_subset hi (hΛc.of_dvd (C.cells_side_dvd_cells hi hn hin))
    (Scales.mem_bondsWithin.1 hb).1 (Scales.mem_bondsWithin.1 hb).2
  have hFb : fieldAverage C.toScales hr i hi F b.1 b.2 = fieldAverage C.toScales hr i hi
      ((SupportField.restrict Z F).extend (cubeData C hr n hn V).background) b.1 b.2 :=
    fieldAverage_apply_congr_of_bondCells _ hr hi b fun μ x hx hx' ↦
      (SupportField.extend_of_mem _ (SupportField.restrict Z F) (mem_bondsIn.2
        ⟨hR.subset (hcell hx), hR.subset (hcell hx')⟩)).symm
  rw [hFb]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add key hs)

end CoreLean.WilsonLoop
