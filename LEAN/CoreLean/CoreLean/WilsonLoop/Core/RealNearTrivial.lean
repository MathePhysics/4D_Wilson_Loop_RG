module

public import CoreLean.WilsonLoop.Core.RealUnitAverage

/-!
# The hypothesis of `lem:unit-average-bond` with a real form

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) states `lem:unit-average-bond` at a bond `c`
of the block lattice under a hypothesis on the configuration `V` near the two blocks `B^1(c)`: a
gauge transformation `u` with values in `G`, `u(c_-) = 1`, and a small `1`-form `A` with
`V^u = e^{iA}` (`IsNearTrivialWith`).  At a real configuration (`lem:jacobian-factor`(iv), a real
setting of `def:coordinate-setting`) the form `A` has values in `𝔤`.  This file names that
hypothesis and gathers its first consequences.

## Main definitions

* `CoreLean.WilsonLoop.IsRealNearTrivial L G V c ρ`: the hypothesis of `lem:unit-average-bond` at
  `c` with the radius `ρ` and a form with values in `𝔤` on the bonds of `B^1(c)`.

## Main statements

* `CoreLean.WilsonLoop.IsRealUnitAverage.of_isRealNearTrivial`: the hypothesis at every bond of `s`
  gives a real invertible average on `s` (`lem:unit-average-bond`(i), (iv)).
* `CoreLean.WilsonLoop.IsRealCoordinateSetting.isRealNearTrivial`: a real setting of the
  coordinates satisfies it at every bond of `𝖼'` (`def:coordinate-setting`).
* `CoreLean.WilsonLoop.mapsTo_of_unitQc_eq`: in `q_c = L⁻⁴ (I + E_c) Ad_w`, the map `E_c` preserves
  every additive subgroup that `q_c` and `Ad_w⁻¹` preserve; the common form of the arguments for
  `𝔤` (`exists_unitQc_eq_of_lie`) and `𝔤^c` (`exists_unitQc_eq_of_lieC`).
* `CoreLean.WilsonLoop.exists_unitQc_eq_of_lie`: at a real configuration `E_c` preserves `𝔤`.
* `CoreLean.WilsonLoop.centralFactor_nonneg`: the factor `z` of the central bonds is nonnegative.

## References

* Core, `lem:unit-average-bond`(i), (iv), `lem:jacobian-factor`(iv), `def:coordinate-setting`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open GaugeGroup

/-- **The hypothesis of `lem:unit-average-bond` with a real form** at the bond `c` of the block
lattice (Core, `lem:unit-average-bond`, `lem:jacobian-factor`(iv)): there are a gauge
transformation `u` and a form `A` with values in `𝔤` on the bonds of `B^1(c)` such that `V`
satisfies the hypothesis of `lem:unit-average-bond` at `c` with `u`, `A` and the radius `ρ`
(`IsNearTrivialWith`). -/
def IsRealNearTrivial (L : ℕ) (G : GaugeGroup N) {m : ℕ} [NeZero (L * m)] (V : Config N (L * m))
    (c : Fin 4 × Site m) (ρ : ℝ) : Prop :=
  ∃ (u : Site (L * m) → GLN) (A : Form1 N (L * m)),
    IsNearTrivialWith L G V c ρ u A ∧ Form1.ValuedIn (blockPair L c.1 c.2) G.lie A

variable {G : GaugeGroup N} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {V : Config N (L * m)}
  {c : Fin 4 × Site m} {ρ : ℝ}

/-- The hypothesis holds at every larger radius. -/
theorem IsRealNearTrivial.mono_radius (h : IsRealNearTrivial L G V c ρ) {ρ' : ℝ} (hρ : ρ ≤ ρ') :
    IsRealNearTrivial L G V c ρ' :=
  let ⟨u, A, h, hA⟩ := h
  ⟨u, A, h.mono hρ, hA⟩

/-- **The hypothesis of `lem:unit-average-bond` with a real form at every bond of `s` gives a real
invertible average on `s`** (Core, `lem:unit-average-bond`(i), (iv);
`IsRealUnitAverage.of_isNearTrivialWith`), for a radius `ρ ≤ r_0²/(16 L³)`, twice the Core's
(ledger #294). -/
theorem IsRealUnitAverage.of_isRealNearTrivial (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 2 ≤ m) {cs : Finset (Fin 4 × Site m)} (hρ : ρ ≤ 2 * unitNearRadius r L)
    (h : ∀ c ∈ cs, IsRealNearTrivial L G V c ρ) : IsRealUnitAverage G r L V cs :=
  .of_isNearTrivialWith hG hr hL hm hρ h

/-- **A real setting of the coordinates satisfies the hypothesis of `lem:unit-average-bond` with a
real form at every bond of `𝖼'`** (Core, `def:coordinate-setting`: "the setting is real if `V^ref`
is a gauge field; then `A` has its values in `𝔤`"; `IsRealCoordinateSetting.valuedIn_lie`). -/
theorem IsRealCoordinateSetting.isRealNearTrivial {S : CoordinateSets L m} {F : Config N (L * m)}
    (hV : IsRealCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L)
    (hc : c ∈ S.coarse) : IsRealNearTrivial L G V c (unitNearRadius r L) :=
  let ⟨u, A, h⟩ := hV.near c hc
  ⟨u, A, h, hV.valuedIn_lie hr hL hc h⟩

/-- **`E_c` preserves what `q_c` and `Ad_w⁻¹` preserve** (Core, `lem:unit-average-bond`(i),
`lem:jacobian-factor`): if `q_c = L⁻⁴ (I + E) Ad_w` and an additive subgroup `S` of the matrices is
preserved by `q_c` and by `Ad_w⁻¹`, then `E` preserves `S`, being `E = L⁴ q_c Ad_w⁻¹ - I` there.
This is the common form of the arguments for `S = 𝔤` (`exists_unitQc_eq_of_lie`) and `S = 𝔤^c`
(`exists_unitQc_eq_of_lieC`, which repeats it). -/
theorem mapsTo_of_unitQc_eq {S : AddSubgroup Mat} (hL : L ≠ 0) {w : GLN} {E : Mat →L[ℂ] Mat}
    (hq : ∀ Z, unitQc r L V c Z = ((L : ℂ) ^ 4)⁻¹ • (Ad w Z + E (Ad w Z)))
    (hQ : Set.MapsTo (unitQc r L V c) S S) (hAd : Set.MapsTo (Ad w⁻¹) S S) :
    Set.MapsTo E S S := fun W hW ↦ by
  have hAdW : Ad w (Ad w⁻¹ W) = W := by rw [← Ad_mul, mul_inv_cancel, Ad_one]
  have hL4 : ((L : ℂ) ^ 4) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hL)
  have e : E W = (L ^ 4) • unitQc r L V c (Ad w⁻¹ W) - W := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, hq, hAdW, Nat.cast_pow, smul_smul, mul_inv_cancel₀ hL4,
      one_smul, add_sub_cancel_left]
  rw [e]
  exact S.sub_mem (S.nsmul_mem (hQ (hAd hW)) _) hW

/-- **`lem:unit-average-bond`(i) at a real configuration, `E_c` is a map of `𝔤`**: if `A` has
values in `𝔤` on the bonds of `B^1(c)`, the map `E_c` of `q_c = L⁻⁴ (I + E_c) Ad_{u(z_c)}`
(`exists_unitQc_eq`) maps `𝔤` to itself (`mapsTo_of_unitQc_eq`), `q_c` preserving `𝔤`
(`IsNearTrivialWith.unitQc_mapsTo_lie`) and `u(z_c)` lying in `G`
(`IsNearTrivialWith.apply_unitCentralBond_mem`); for a radius `ρ ≤ r_0²/(16 L³)`, twice the
Core's (ledger #294). -/
theorem exists_unitQc_eq_of_lie (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) {u : Site (L * m) → GLN} {A : Form1 N (L * m)}
    (h : IsNearTrivialWith L G V c ρ u A) (hρ : ρ ≤ 2 * unitNearRadius r L)
    (hA : Form1.ValuedIn (blockPair L c.1 c.2) G.lie A) :
    ∃ E : Mat →L[ℂ] Mat, ‖E‖ ≤ 1 / 4 ∧ Set.MapsTo E G.lie G.lie ∧ ∀ Z, unitQc r L V c Z =
      ((L : ℂ) ^ 4)⁻¹ •
        (Ad (u (unitCentralBond L c).2) Z + E (Ad (u (unitCentralBond L c).2) Z)) := by
  obtain ⟨E, hE, hq⟩ := exists_unitQc_eq hr hL hm h hρ
  have hρ' : ρ ≤ unitRadius r L / 4 := hρ.trans (by
    linarith [unitNearRadius_le_unitRadius_div_32 hr.pos hL.pos, unitRadius_pos hr.pos hL.pos])
  exact ⟨E, hE, mapsTo_of_unitQc_eq (S := (lieSubmodule hG).toAddSubgroup) hL.pos.ne' hq
    (h.unitQc_mapsTo_lie hG hr hL hm hρ' hA)
    (fun _ hZ ↦ Ad_mem_lie (G.carrier.inv_mem (h.apply_unitCentralBond_mem hL hm)) hZ), hq⟩

/-- The factor `z = ∏_{c ∈ s} |det(L q_c)|⁻¹` of the central bonds is nonnegative. -/
theorem centralFactor_nonneg (hG : G.LieInput) (s : Finset (Fin 4 × Site m)) :
    0 ≤ centralFactor hG r L V s :=
  Finset.prod_nonneg fun _ _ ↦ inv_nonneg.2 (abs_nonneg _)

end WilsonLoop

end CoreLean
