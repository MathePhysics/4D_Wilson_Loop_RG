module

public import CoreLean.WilsonLoop.Lattice.ForestGaugeMatch
public import CoreLean.WilsonLoop.Lattice.ForestGaugeMoveGauge

/-!
# Matching two small complex moves of a gauge field on a forest

For two small complex moves `e^{iX}V`, `e^{iX'}V` of a gauge field `V` the transformation `d` which
matches the first with the second on a forest (`forestMatch`) is near `1`, by the size of the forms
on the forest times the height of the forest.  So the matched field `(e^{iX}V)^d` is a small move of
`e^{iX'}V`.  The size of the forms off the forest enters without a factor of the height: the
Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) needs this in the proof of
`prop:first-configuration` ("the recursion along at most `100M` bonds therefore gives
`‖d^{±1} - 1‖ ≤ 200Mε`").

## Main statements

* `CoreLean.WilsonLoop.RootedForest.exists_forestMatch_moveC_eq`: `d = e^{iZ}`, `Z` small.
* `CoreLean.WilsonLoop.RootedForest.exists_forestMatch_smul_moveC_eq`: the matched field is a small
  move of the second one.

## References

* Core, `prop:first-configuration` (the proof), `def:chain-fields`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.RootedForest

open AverageHolo Complex RelativeAverage

variable {N n : ℕ} [NeZero n] {A : Set (Site n)} {T : Set (Fin 4 × Site n)} (F : RootedForest A T)
  {G : GaugeGroup N} (hG : G.LieInput) (V : GField G n) {X X' : Form1 N n} {g : ℝ} {D : ℕ}

include F hG

/-- **The transformation which matches two small moves of a gauge field on a forest is small**
(Core, the proof of `prop:first-configuration`, the bound of `d`): if the heights of the forest are
less than `D` and the forms of the moves have values in `𝔤^c` and the size `g` on the forest, with
`1024 D g ≤ 1`, the transformation is `e^{iZ}` with values of `Z` in `𝔤^c` and `‖Z‖ ≤ 4 D g`. -/
theorem exists_forestMatch_moveC_eq (hD : ∀ x ∈ A, F.height x < D) (hg : 0 ≤ g)
    (hX : ∀ b ∈ T, X b.1 b.2 ∈ G.lieC ∧ ‖X b.1 b.2‖ ≤ g)
    (hX' : ∀ b ∈ T, X' b.1 b.2 ∈ G.lieC ∧ ‖X' b.1 b.2‖ ≤ g) (hgD : 1024 * D * g ≤ 1) (x : Site n) :
    ∃ Z ∈ G.lieC, ‖Z‖ ≤ 4 * D * g ∧
      forestMatch A T (moveC V.toConfig X) (moveC V.toConfig X') x = expU (I • Z) := by
  -- the gauge of the forest for `V`
  set u := GaugeTransform.map G.carrier.subtype (F.transform V) with hu
  have huG : ∀ x, u x ∈ G.carrier := fun x ↦ (F.transform V x).2
  have hU : ∀ b ∈ T, (F.transform V • V).toConfig b.1 b.2 = 1 := fun b hb ↦
    congrArg Subtype.val (F.smul_transform_apply_eq_one V hb)
  have hw : u ∈ GaugeTransform.trivialOff A := GaugeTransform.mem_trivialOff.2 fun x hx ↦ by
    rw [hu, GaugeTransform.map_apply, F.transform_apply_of_notMem V hx, map_one]
  -- the transformation of one move is the product of a list
  have key {X : Form1 N n} (hX : ∀ b ∈ T, X b.1 b.2 ∈ G.lieC ∧ ‖X b.1 b.2‖ ≤ g) :
      ∃ l : List (Matrix (Fin N) (Fin N) ℂ), l.length ≤ D ∧ (∀ Y ∈ l, Y ∈ G.lieC ∧ ‖Y‖ ≤ g) ∧
        F.transform (moveC V.toConfig X) x = (l.map fun Y ↦ expU (I • Y)).prod * u x := by
    have hmove : moveC (F.transform V • V).toConfig (AdF u X) = u • moveC V.toConfig X := by
      rw [GField.toConfig_smul]
      exact moveC_gauge V.toConfig u X
    obtain ⟨l, hl, hlT, hle⟩ := F.exists_list_transform_moveC (X := AdF u X) hU x D (hD x)
    refine ⟨l, hl, fun Y hY ↦ ?_, ?_⟩
    · obtain ⟨b, hb, rfl | rfl⟩ := hlT Y hY
      · exact ⟨GaugeGroup.Ad_mem_lieC_of_mem (huG _) (hX b hb).1,
          (SmallPlaquettes.norm_Ad_unitary G (huG _) _).trans_le (hX b hb).2⟩
      · exact ⟨lieC_neg (GaugeGroup.Ad_mem_lieC_of_mem (huG _) (hX b hb).1), (norm_neg _).trans_le
          ((SmallPlaquettes.norm_Ad_unitary G (huG _) _).trans_le (hX b hb).2)⟩
    · rw [← hle, hmove, F.transform_smul hw, GaugeTransform.mul_apply, GaugeTransform.inv_apply,
        inv_mul_cancel_right]
  obtain ⟨l, hl, hlX, hle⟩ := key hX
  obtain ⟨l', hl', hlX', hle'⟩ := key hX'
  have hlen : ((l'.reverse.map Neg.neg ++ l).length : ℝ) ≤ 2 * D := by
    rw [List.length_append, List.length_map, List.length_reverse]
    exact_mod_cast (by omega : l'.length + l.length ≤ 2 * D)
  have hmem : ∀ Y ∈ l'.reverse.map Neg.neg ++ l, Y ∈ G.lieC ∧ ‖Y‖ ≤ g := fun Y hY ↦ by
    rcases List.mem_append.1 hY with hY | hY
    · obtain ⟨Y', hY', rfl⟩ := List.mem_map.1 hY
      have h := hlX' Y' (List.mem_reverse.1 hY')
      exact ⟨lieC_neg h.1, (norm_neg _).trans_le h.2⟩
    · exact hlX Y hY
  obtain ⟨Z, hZ, hZe, hZn⟩ := exists_exp_prod_lieC hG (l'.reverse.map Neg.neg ++ l) hg
    (fun Y hY ↦ (hmem Y hY).2) (fun Y hY ↦ (hmem Y hY).1)
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by norm_num)) hg).trans
      (by linarith))
  have hinv : (l'.map fun Y ↦ expU (I • Y)).prod⁻¹ =
      ((l'.reverse.map Neg.neg).map fun Y ↦ expU (I • Y)).prod := by
    rw [List.prod_inv_reverse, List.map_map, List.map_map, List.map_reverse]
    congr 2
    exact List.map_congr_left fun Y _ ↦ by simp [expU_inv]
  have huG' : (u x)⁻¹ ∈ G.carrier := inv_mem (huG x)
  refine ⟨Ad (u x)⁻¹ Z, GaugeGroup.Ad_mem_lieC_of_mem huG' hZ,
    (SmallPlaquettes.norm_Ad_unitary G huG' _).trans_le (hZn.trans ?_), ?_⟩
  · calc 2 * ((l'.reverse.map Neg.neg ++ l).length : ℝ) * g ≤ 2 * (2 * D) * g := by gcongr
      _ = 4 * D * g := by ring
  · rw [forestMatch, forestGauge_eq F, forestGauge_eq F, GaugeTransform.mul_apply,
      GaugeTransform.inv_apply, hle, hle', mul_inv_rev, hinv, ← Ad_smul, expU_Ad, hZe,
      List.map_append, List.prod_append, inv_inv]
    group

/-- **The field matched with a second one on a forest is a small move of it** (Core, the proof of
`prop:first-configuration`, the bound of `E°`): with the hypotheses of `exists_forestMatch_moveC_eq`
and `s ≥ 4 D g`, `2048 s ≤ 1`, at every bond where the forms of the two moves have values in `𝔤^c`
and are at most `s` the transform of `e^{iX}V` is `e^{iE} e^{iX'}V` with `E` in `𝔤^c`, `‖E‖ ≤ 8 s`.
The size `g` on the forest enters times its height, and the size off the forest does not. -/
theorem exists_forestMatch_smul_moveC_eq (hD : ∀ x ∈ A, F.height x < D) (hg : 0 ≤ g)
    (hX : ∀ b ∈ T, X b.1 b.2 ∈ G.lieC ∧ ‖X b.1 b.2‖ ≤ g)
    (hX' : ∀ b ∈ T, X' b.1 b.2 ∈ G.lieC ∧ ‖X' b.1 b.2‖ ≤ g) {s : ℝ} (hgs : 4 * D * g ≤ s)
    (hs : 2048 * s ≤ 1) {μ : Fin 4} {x : Site n} (hXs : X μ x ∈ G.lieC ∧ ‖X μ x‖ ≤ s)
    (hXs' : X' μ x ∈ G.lieC ∧ ‖X' μ x‖ ≤ s) :
    ∃ E ∈ G.lieC, ‖E‖ ≤ 8 * s ∧
      (forestMatch A T (moveC V.toConfig X) (moveC V.toConfig X') • moveC V.toConfig X) μ x =
        expU (I • E) * moveC V.toConfig X' μ x := by
  have hs₀ : 0 ≤ s := (norm_nonneg _).trans hXs.2
  have hgD : 1024 * D * g ≤ 1 := by linarith
  obtain ⟨Z₀, hZ₀, hZ₀s, h₀⟩ := F.exists_forestMatch_moveC_eq hG V hD hg hX hX' hgD x
  obtain ⟨Z₁, hZ₁, hZ₁s, h₁⟩ := F.exists_forestMatch_moveC_eq hG V hD hg hX hX' hgD (x + unit n μ)
  have hVG : V.toConfig μ x ∈ G.carrier := (V μ x).2
  obtain ⟨E, hE, hEe, hEn⟩ := exists_exp_prod_lieC hG
    [Z₀, X μ x, -Ad (V.toConfig μ x) Z₁, -X' μ x] hs₀
    (by simpa using ⟨hZ₀s.trans hgs, hXs.2,
      (SmallPlaquettes.norm_Ad_unitary G hVG Z₁).trans_le (hZ₁s.trans hgs), hXs'.2⟩)
    (by simpa using ⟨hZ₀, hXs.1, lieC_neg (GaugeGroup.Ad_mem_lieC_of_mem hVG hZ₁),
      lieC_neg hXs'.1⟩)
    (by norm_num; linarith)
  refine ⟨E, hE, hEn.trans (by norm_num), ?_⟩
  rw [GaugeTransform.smul_apply, h₀, h₁, hEe]
  simp only [moveC, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, smul_neg,
    ← expU_inv, ← Ad_smul, expU_Ad]
  group

end CoreLean.WilsonLoop.RootedForest
