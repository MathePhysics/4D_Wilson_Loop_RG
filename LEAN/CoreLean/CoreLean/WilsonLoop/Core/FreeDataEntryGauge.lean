module

public import CoreLean.WilsonLoop.Core.BoxEntryGauge
public import CoreLean.WilsonLoop.Core.FreeDataRegion

/-!
# The entry gauge for the critical orbit with free data

## Main statements

* `CubeTestParams.FreeDataProperty.existsUnique_eq_on_entryBonds` gives the unique critical
  small extension agreeing with `V^e` on the entry bonds in Core `prop:free-data`(ii).
* `CubeTestParams.HasFreeCriticalOrbit.existsUnique_eq_on_entryBonds` proves this from
  the single orbit in (i) for any prescribed field `Ve`.
* `Scales.existsUnique_smul_eq_on_entryBonds` gives the unique box gauge
  matching two fields on the entry bonds without any smallness assumptions.
* `Scales.hsDist_smul_le_of_eq_on_entryBonds` gives the estimate of Core `lem:box-gauges`(ii) for
  two extensions of the same exterior field: every gauge matching them on `Scales.entryBonds`
  brings them within `4ℓ²ε` of each other on `Scales.bondsMeeting`.

## Implementation notes

`FreeDataProperty` records existence without the region data. Given the region `hR`,
`(H.existsUnique_eq_on_entryBonds hR).exists` recovers this conclusion from `H.orbit` alone.
The box description comes from `CubeSystem.IsFreeDataRegion.exists_pointsIn_eq_box_le`.
Only the estimate needs agreement outside the box and plaquette bounds.

## References

* Core, `lem:box-gauges`(ii), `prop:free-data` (the critical orbit).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

namespace Scales

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {n : ℕ} {hn : n ≤ S.k}

/-- Index the entry bonds by their endpoints in the region (Core, `prop:free-data`). -/
private theorem eq_on_entryBonds_iff {Λ : Finset (Site S.size)} {V V' : GField G (S.cellNum n)} :
    (∀ b ∈ S.entryBonds n hn Λ, V b.1 b.2 = V' b.1 b.2) ↔
      ∀ x : Site (S.cellNum n), x ∈ (S.cells n hn).pointsIn Λ →
        V 0 (x - unit _ 0) = V' 0 (x - unit _ 0) := by
  constructor
  · intro h x hx
    refine h (0, x - unit _ 0) (mem_entryBonds.2 ⟨rfl, ?_⟩)
    exact CubeGrid.mem_pointsIn.1 ((sub_add_cancel x (unit _ 0)).symm ▸ hx)
  · intro h b hb
    obtain ⟨h₀, hx⟩ := mem_entryBonds.1 hb
    rw [h₀]
    simpa only [add_sub_cancel_right] using h (b.2 + unit _ 0) (CubeGrid.mem_pointsIn.2 hx)

/-- **The unique entry gauge**, Core `lem:box-gauges`(ii). For arbitrary fields, matching
on the entry bonds determines a unique box gauge as soon as the box is shorter than the
torus in direction `0`. This part needs no plaquette or exterior conditions. -/
theorem existsUnique_smul_eq_on_entryBonds {Λ : Finset (Site S.size)}
    {x₀ : Site (S.cellNum n)} {ℓv : Fin 4 → ℕ} (hℓ : ℓv 0 < S.cellNum n)
    (hbox : (S.cells n hn).pointsIn Λ = Cubes.box x₀ ℓv) (V V' : GField G (S.cellNum n)) :
    ∃! u : S.boxGauges n hn G Λ,
      ∀ b ∈ S.entryBonds n hn Λ, (u • V) b.1 b.2 = V' b.1 b.2 := by
  have hg := V.existsUnique_gauge_eq_on_boxEntry V' x₀ hℓ
  rw [← hbox] at hg
  obtain ⟨u, ⟨hu, hen⟩, huniq⟩ := hg
  have hgu : GaugeTransform.ofFun u ∈ S.boxGauges n hn G Λ :=
    GaugeTransform.mem_trivialOff.2 hu
  refine ⟨⟨GaugeTransform.ofFun u, hgu⟩, eq_on_entryBonds_iff.2 hen, ?_⟩
  intro v hv
  exact Subtype.ext (GaugeTransform.ext fun x ↦ congrFun
    (huniq v.1 ⟨GaugeTransform.mem_trivialOff.1 v.2, eq_on_entryBonds_iff.1 hv⟩) x)

/-- **The entry gauge of the extensions in `prop:free-data`**, Core `lem:box-gauges`(ii).
If two fields agree outside `bondsMeeting` and have small plaquettes in planes `0ν` with a
corner in the box, every box gauge which makes them agree on `entryBonds`
(`existsUnique_smul_eq_on_entryBonds`) brings them within `4ℓ²ε` of each other on
`bondsMeeting`. -/
theorem hsDist_smul_le_of_eq_on_entryBonds {Λ : Finset (Site S.size)}
    {x₀ : Site (S.cellNum n)} {ℓv : Fin 4 → ℕ} {ℓ : ℕ} {ε : ℝ}
    (hℓm : ∀ μ, ℓv μ < S.cellNum n) (hℓ : ∀ μ, ℓv μ ≤ ℓ)
    (hbox : (S.cells n hn).pointsIn Λ = Cubes.box x₀ ℓv)
    {V V' : GField G (S.cellNum n)} (hV : V ∈ GField.extensions (S.bondsMeeting n hn Λ) V')
    (hp : ∀ x ν, 0 < ν → (∃ y ∈ plaqCorners x 0 ν, y ∈ (S.cells n hn).pointsIn Λ) →
      (plaqDev V (x, 0, ν) : ℝ) ≤ ε ∧ (plaqDev V' (x, 0, ν) : ℝ) ≤ ε)
    {u : S.boxGauges n hn G Λ} (hu : ∀ b ∈ S.entryBonds n hn Λ, (u • V) b.1 b.2 = V' b.1 b.2)
    {b : Fin 4 × Site (S.cellNum n)} (h : b ∈ S.bondsMeeting n hn Λ) :
    GaugeGroup.hsDist ((u • V) b.1 b.2) (V' b.1 b.2) ≤ 4 * (ℓ : ℝ) ^ 2 * ε := by
  have hm (x : Site (S.cellNum n)) : (S.cells n hn).centre x ∈ Λ ↔ x ∈ Cubes.box x₀ ℓv := by
    rw [← hbox]
    exact CubeGrid.mem_pointsIn.symm
  have hb (b : Fin 4 × Site (S.cellNum n)) : b ∈ S.bondsMeeting n hn Λ ↔
      b.2 ∈ Cubes.box x₀ ℓv ∨ b.2 + unit _ b.1 ∈ Cubes.box x₀ ℓv :=
    mem_bondsMeeting.trans (or_congr (hm _) (hm _))
  have hoff : ∀ μ x, x ∉ Cubes.box x₀ ℓv → x + unit _ μ ∉ Cubes.box x₀ ℓv →
      V μ x = V' μ x := fun μ x hx hy ↦ hV (μ, x) (mt (hb _).1 (not_or.2 ⟨hx, hy⟩))
  have hgu : ∀ y ∉ (S.cells n hn).pointsIn Λ, u.val y = 1 :=
    GaugeTransform.mem_trivialOff.1 u.2
  have hen := eq_on_entryBonds_iff.1 hu
  rw [hbox] at hp hgu hen
  exact GField.hsDist_gauge_le_four_mul_sq_of_boxEntry hℓm
    (fun μ ↦ Nat.cast_le.mpr (hℓ μ)) hoff hp hgu hen ((hb b).1 h)

end Scales

namespace CubeTestParams

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k}
  {Z Λ : Finset (Site C.size)} {s : ℝ} {V : GField G (C.cellNum n)}

/-- **The entry representative of the critical orbit**, Core `prop:free-data`(i)–(ii).
For any prescribed field `Ve`, exactly one critical small extension agrees with it on
`𝗀_Λ`. By `lem:box-gauges`(ii) the entry bonds fix the gauge taking a given member
of the orbit to the required representative. -/
theorem HasFreeCriticalOrbit.existsUnique_eq_on_entryBonds
    (ho : P.HasFreeCriticalOrbit 𝔱 n hn Z Λ s V) (hR : C.IsFreeDataRegion n hn Z Λ)
    (Ve : GField G (C.cellNum n)) :
    ∃! W, W ∈ P.freeCriticalSet 𝔱 n hn Z Λ s V ∧
      ∀ b ∈ C.entryBonds n hn Λ, W b.1 b.2 = Ve b.1 b.2 := by
  obtain ⟨U, hU⟩ := ho
  obtain ⟨x₀, ℓv, hℓm, -, hbox⟩ := hR.exists_pointsIn_eq_box_le
  rw [hU]
  obtain ⟨u, hu, huniq⟩ := Scales.existsUnique_smul_eq_on_entryBonds (hℓm 0) hbox U Ve
  refine ⟨_, ⟨MulAction.mem_orbit U u, hu⟩, ?_⟩
  rintro W ⟨hW, hw⟩
  obtain ⟨v, rfl⟩ := MulAction.mem_orbit_iff.1 hW
  rw [huniq v hw]

/-- **Core `prop:free-data`(ii)**, “the element of this orbit which agrees with `V^e` on
`𝗀_Λ`”. By `lem:box-gauges`(ii) it is unique among all critical small extensions agreeing
on those bonds, before imposing any bound on the variation `B`. -/
theorem FreeDataProperty.existsUnique_eq_on_entryBonds {Ve : GField G (C.cellNum n)} {ε B₈ : ℝ}
    (H : P.FreeDataProperty 𝔱 n hn Z Λ V Ve ε s B₈) (hR : C.IsFreeDataRegion n hn Z Λ) :
    ∃! W, W ∈ P.freeCriticalSet 𝔱 n hn Z Λ s V ∧
      ∀ b ∈ C.entryBonds n hn Λ, W b.1 b.2 = Ve b.1 b.2 :=
  H.orbit.existsUnique_eq_on_entryBonds hR Ve

end CubeTestParams

end CoreLean.WilsonLoop
