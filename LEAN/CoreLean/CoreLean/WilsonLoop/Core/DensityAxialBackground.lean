import CoreLean.WilsonLoop.Core.AxialMinimiser
import CoreLean.WilsonLoop.Core.Density

/-!
# The background of a term of a density is the axial minimiser of its data

`def:density`(i) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) takes for the background
`U_n` of a term the minimal configuration on `W⁺` for the data of the label at the field of the
term.  The predicate `CoreLean.WilsonLoop.IsDensityTerm` asks only that the background be minimal
(`IsDensityTerm.background_isMinimal`): the representative of the minimal orbit of `𝒢_𝐁` is part of
the data of a term.  The construction takes the representative in the axial gauge
(`lem:axial-representative`), `CoreLean.WilsonLoop.axialMinimiser`.  This file records that choice
as a property of a term and derives from it the clause (i) of the predicate and the measurability
of the background.

## Main definitions

* `CoreLean.WilsonLoop.CoreTerm.HasAxialBackground`: at the orders `n ≥ 1`, at every field, the
  background of the term is the axial minimiser of the data of its label at that field.

## Main statements

* `CoreLean.WilsonLoop.Label.containsΩOneBonds_supportPlus`: `W⁺` contains the bonds with an end in
  `Ω₁`.
* `CoreLean.WilsonLoop.CoreTerm.HasAxialBackground.background_isMinimal`: the clause (i)
  `IsDensityTerm.background_isMinimal`, for a term whose data are regular on `W⁺` with the constant
  `a^v_1` at the fields with a history where the test function does not vanish.
* `CoreLean.WilsonLoop.CoreTerm.HasAxialBackground.measurable_background`: the background is a
  measurable function of the field if the data are.

## Implementation notes

Of the hypotheses of `CoreLean.WilsonLoop.isMinimal_axialMinimiser` on `W⁺`, the bonds with an end
in `Ω₁` (`Label.containsΩOneBonds_supportPlus`), `2L ≤ RM` and the numbers are discharged here.
That `MinimalOrbit` holds on `W⁺` and that `W⁺` contains the blocks of its layer bonds follow from
`W⁺` being a support of the sequence of the label (`def:label`, `thm:support`), and the regularity
of the data at the fields of the term is `prop:history-regular`; these are left to the
construction.  `HasAxialBackground` asks nothing at the order `0`, where the background is the datum
`V₀` (the minimiser takes the junk value `1` on irregular data, which would contradict
`IsDensityTerm.background_eq_data`).
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} [CompactSpace G.carrier] [NeZero N]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `2L ≤ 27 M` for the block size `M = L^{eM}` of the sequences of domains of the labels: the
condition `2L ≤ RM` of the minimiser theorems for these sequences (`L² M₂ ≤ M`,
`def:parameters`). -/
theorem CubeSystem.two_mul_L_le_mul_pow_eM (C : CubeSystem) : 2 * C.L ≤ 27 * C.L ^ C.eM :=
  C.mul_L_le_mul_pow (by norm_num) (by have := C.eM₂_add_two_le; omega)

/-- **`W⁺` contains the bonds with an end in `Ω₁`**: at the order `n ≥ 1`, `W⁺ = Ω₁^{∼2}` contains
the cubes of `π₁` which touch a cube of `Ω₁`, hence both ends of a bond with an end in `Ω₁`; at the
order `0`, `W⁺ = 𝕋`. -/
theorem Label.containsΩOneBonds_supportPlus {ord : ℕ} (ℓ : Label C ord) :
    ℓ.toDomainSeq.ContainsΩOneBonds ℓ.supportPlus := by
  rcases Nat.eq_zero_or_pos ord with h0 | h1
  · rintro b -
    rw [ℓ.supportPlus_of_ord_eq_zero h0]
    exact mem_bondsIn.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  set g := C.pi 1 (Nat.succ_le_of_lt h1 |>.trans ℓ.ord_le)
  -- a site within the distance `1` of `Ω₁` lies in `W⁺`
  have key : ∀ y z : Site C.size, y ∈ ℓ.Ω 1 → Blocks.dinf z y ≤ 1 → z ∈ ℓ.supportPlus := by
    intro y z hy hzy
    have hc : g.cubeOf y ∈ g.inner (ℓ.Ω 1) := by
      rw [← (ℓ.isUnion_Ω 1 h1).unionSites_inner, CubeGrid.mem_unionSites] at hy
      exact hy
    rw [ℓ.supportPlus_of_one_le h1, CubeGrid.mem_unionSites, Cubes.mem_enlargeIter]
    exact ⟨_, hc, (g.near_cubeOf_of_dinf_le hzy).symm.mono (by norm_num)⟩
  rintro ⟨μ, x⟩ (h | h) <;> refine mem_bondsIn.2 ⟨?_, ?_⟩
  · exact key x x h (by simp)
  · exact key x _ h (dinf_add_unit x μ)
  · exact key _ x h (by rw [Blocks.dinf_comm]; exact dinf_add_unit x μ)
  · exact key _ _ h (by simp)

namespace CoreTerm

variable (t : CoreTerm C G n) (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)

/-- **The background of the term is the axial minimiser of its data** (Core, `def:density`(i) with
`lem:axial-representative`): at the orders `n ≥ 1`, at every field `x`, the background `U_n(x)` on
`W⁺` is the minimal field in the axial gauge for the rule `𝔱` for the data of the label at `x`,
with the numbers `a^v_0`, `a^v_1` of `thm:minimiser`.  At the order `0` the background is the
datum `V₀` (`IsDensityTerm.background_eq_data`), and nothing is asked here. -/
def HasAxialBackground : Prop :=
  1 ≤ n → ∀ x, t.background x = axialMinimiser c.hr t.label.toDomainSeq t.label.supportPlus c.hG
    𝔱 c.a₀v c.a₁v (t.data x)

variable {t c 𝔱}

/-- **The clause (i) of `IsDensityTerm` for an axial background**: if the background of the term is
the axial minimiser of its data, `W⁺` contains the blocks of the bonds of the layers it reads
(`def:support`), the minimal orbit theorem holds on `W⁺` (`thm:minimiser`, `thm:support`), and the
data are regular on `W⁺` with the constant `a^v_1` at the fields with a history where the test
function does not vanish (`prop:history-regular`), then the background is minimal there. -/
theorem HasAxialBackground.background_isMinimal (h : t.HasAxialBackground c 𝔱)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN))
    (hWL : t.label.toDomainSeq.ContainsLayerBlocks t.label.supportPlus) {B₃ : ℝ}
    (H : MinimalOrbit c.hr t.label.toDomainSeq t.label.supportPlus c.hG c.a₀v c.a₁v B₃)
    (hreg : ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
      IsRegularData c.hr t.label.toDomainSeq t.label.supportPlus (t.data x) c.a₁v) :
    1 ≤ n → ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
      IsMinimal c.hr t.label.toDomainSeq t.label.supportPlus c.hG c.a₀v (t.data x)
        (t.background x) := fun hn x hx hx0 ↦ by
  rw [h hn x]
  exact isMinimal_axialMinimiser hGc hconn C.two_mul_L_le_mul_pow_eM hWL
    t.label.containsΩOneBonds_supportPlus H c.minimiser.a₁v_pos.le (hreg x hx hx0)

/-- **The axial background is measurable** in the field at the orders `n ≥ 1` if the data are, if
`W⁺` contains the blocks of the bonds of the layers it reads and the minimal orbit theorem holds on
`W⁺`. -/
theorem HasAxialBackground.measurable_background (h : t.HasAxialBackground c 𝔱) (hn : 1 ≤ n)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN))
    (hWL : t.label.toDomainSeq.ContainsLayerBlocks t.label.supportPlus) {B₃ : ℝ}
    (H : MinimalOrbit c.hr t.label.toDomainSeq t.label.supportPlus c.hG c.a₀v c.a₁v B₃)
    (hdata : Measurable t.data) : Measurable t.background := by
  rw [show t.background = _ from funext (h hn)]
  exact (measurable_axialMinimiser_of_le hGc hconn C.two_mul_L_le_mul_pow_eM hWL
    t.label.containsΩOneBonds_supportPlus H c.minimiser.a₁v_pos.le c.minimiser.a₀v_pos.le
    c.minimiser.a₀v_le_regAvgSmallConst).comp hdata

end CoreTerm

end WilsonLoop

end CoreLean
