module

public import CoreLean.WilsonLoop.Proof.OperationSpecies

/-!
# Production on ordinary and operation subfamilies

## Main definitions

`DressedLoopForm.HasEnhancedProductionOn` restricts both the domain estimates and the
enhanced sum of [WL] `cor:production-bound` to a set of groups.

## Main statements

* `DressedLoopForm.production_and_species_le_of_enhanced_weight` gives the total, cross and
  wrapping bounds on the ordinary groups in `S` for any weight satisfying the enhanced bound.
* `HasEnhancedProductionOn.crossProduction_le` and `HasEnhancedProductionOn.wrapProduction_le`
  give the two ordinary contributions to [WL] `eq:species-production`.
* `DressedLoopForm.production_and_species_le_of_partition` adds the operation contribution
  at one traversal or cube, for the total and for both species.

## Implementation notes

The ordinary groups have reserve `7ν/16` per unit of size. On the operation groups we use
the reserve `ν/2` and allow the domain count to be as large as `u★ σ`. Both estimates
are applied at production, before summing over generations.

## References

[WL] `def:dressed-loop`, `eq:production-clause`, `eq:species-production`,
`cor:production-bound`, `lem:cross-wrapping`(i).
Supplement `prop:operation-groups`(iv), `eq:operation-production`.
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {D : ℕ∞} {νx : ℝ}

namespace DressedLoopForm

variable {N : ℕ} {Λ : ℝ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {c : DressedLoopConstants Λ} {F : DressedLoopForm t γ (d := d)}
  {p : (κ × ℕ) ⊕ (C.pi k t.label.ord_le).Idx} {S : Set (TermGroup C γ t.label.ord_le)}
  {B : ℝ}

variable (c F p S B) in
/-- The geometry of [WL] `lem:group-covering` and the enhanced sum of
`cor:production-bound` for the groups made at `p` that belong to `S`. -/
def HasEnhancedProductionOn : Prop :=
  (∀ W ∈ F.groups, W.IsMadeAt p → W ∈ S →
    IsTouchConn W.2.domain ∧ (#W.2.domain : ℝ) ≤ W.2.size) ∧
  ∑' W, {W | W ∈ F.groups ∧ W.IsMadeAt p ∧ W ∈ S}.indicator
    (fun W ↦ ENNReal.ofReal (Real.exp (7 / 16 * c.ν * W.2.size)) * F.productionWeight c W) W ≤
      ENNReal.ofReal B

/-- On all groups this is the unrestricted estimate of [WL] `cor:production-bound`. -/
@[simp] theorem hasEnhancedProductionOn_univ :
    F.HasEnhancedProductionOn c p Set.univ B ↔ F.HasEnhancedProduction c p B := by
  simp [HasEnhancedProductionOn, HasEnhancedProduction]

section

variable {w : TermGroup C γ t.label.ord_le → ℝ≥0∞}
  (hgeom : ∀ W ∈ F.groups, W.IsMadeAt p → W ∈ S →
    IsTouchConn W.2.domain ∧ (#W.2.domain : ℝ) ≤ W.2.size)
  (hsum : ∑' W, {W | W ∈ F.groups ∧ W.IsMadeAt p ∧ W ∈ S}.indicator
    (fun W ↦ ENNReal.ofReal (Real.exp (7 / 16 * c.ν * W.2.size)) * w W) W ≤
      ENNReal.ofReal B)

include hgeom hsum

/-- Spend the extra exponential of [WL] `cor:production-bound` on a subfamily `Q` in `S`.
The geometry of `lem:group-covering`(iv) and the enhanced bound are assumed here on `S`.
The price comparison is needed only for groups in `Q` made at `p` in `S`. -/
theorem tsum_le_of_enhanced_weight
    {Q : TermGroup C γ t.label.ord_le → Prop} {r : ℝ} (hr : 0 ≤ r)
    (hQ : ∀ W, Q W → W ∈ F.groups)
    (hle : ∀ W, Q W → W.IsMadeAt p → W ∈ S → IsTouchConn W.2.domain →
      (#W.2.domain : ℝ) ≤ W.2.size → 1 ≤ r * Real.exp (7 / 16 * c.ν * W.2.size)) :
    ∑' W, {W | Q W ∧ W.IsMadeAt p ∧ W ∈ S}.indicator w W ≤
      ENNReal.ofReal (B * r) := by
  rw [mul_comm B, ENNReal.ofReal_mul hr]
  refine le_trans ?_ (mul_le_mul' (le_refl (ENNReal.ofReal r)) hsum)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun W ↦ ?_
  by_cases hW : Q W ∧ W.IsMadeAt p ∧ W ∈ S
  · have hg := hQ W hW.1
    obtain ⟨hX, hσ⟩ := hgeom W hg hW.2.1 hW.2.2
    have hprice := hle W hW.1 hW.2.1 hW.2.2 hX hσ
    have hmem : W ∈ F.groups ∧ W.IsMadeAt p ∧ W ∈ S := ⟨hg, hW.2⟩
    rw [Set.indicator_of_mem hW, Set.indicator_of_mem hmem, ← mul_assoc, ← ENNReal.ofReal_mul hr]
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 hprice)
  · rw [Set.indicator_of_notMem hW]
    exact zero_le

/-- The cross bound of [WL] `eq:species-production` on `S` for any weight, with separation
in fine bonds. Assume the geometry of `lem:group-covering`(iv) and the enhanced bound of
`cor:production-bound` on `S`. -/
theorem crossProduction_le_of_enhanced_weight
    (hD : ∀ i i', i ≠ i' → ∀ q q', D ≤ dinf ((γ i).get q).site ((γ i').get q').site)
    (hν : νx ≤ 7 / 16 * c.ν) :
    ∑' W, {W | F.IsCrossSpecies W ∧ W.IsMadeAt p ∧ W ∈ S}.indicator w W ≤
      ENNReal.ofReal (B * expDecay (νx / (C.M * (C.L : ℝ) ^ k)) D) := by
  refine tsum_le_of_enhanced_weight hgeom hsum (Q := F.IsCrossSpecies)
    (expDecay_nonneg _ _) (fun _ hW ↦ hW.1) fun W hW hp _ hX hσ ↦ ?_
  have := c.ν_pos
  exact W.one_le_expDecay_mul_exp_of_isCross hp hX hW.2.2 hD (by positivity) one_pos
    (by rwa [one_mul]) (by rwa [div_one])

/-- The wrapping bound of [WL] `eq:species-production` on `S` for any weight. Assume the
geometry of `lem:group-covering`(iv) and the enhanced bound of `cor:production-bound` on `S`. -/
theorem wrapProduction_le_of_enhanced_weight
    (hc : c.catt ≤ c.ν / (16 * boxConstant)) :
    ∑' W, {W | F.IsWrappingSpecies W ∧ W.IsMadeAt p ∧ W ∈ S}.indicator w W ≤
      ENNReal.ofReal (B * Real.exp (-(c.catt * C.cellNum k / C.M))) := by
  refine tsum_le_of_enhanced_weight hgeom hsum (Q := F.IsWrappingSpecies)
    (Real.exp_pos _).le (fun _ hW ↦ hW.1) fun W hW hp _ hX hσ ↦ ?_
  have := c.ν_pos
  refine W.one_le_exp_mul_exp_of_not_embeds hp hX hW.2.2.1 hW.2.2.2 (by positivity)
    one_pos (by rwa [one_mul]) ?_
  exact hc.trans_eq (by ring)

end

/-- The ordinary part of [WL] `lem:cross-wrapping`(i) at one traversal or cube.
For any weight on the groups made at `p` in `S`, the enhanced estimate implies
`eq:production-clause` and both bounds of `eq:species-production` with budget `B`.
The geometry and enhanced estimate are assumed here (expected from `lem:group-covering`(iv)
and `cor:production-bound`). In particular, one can use the size recorded at production
in `FullDressedLoopForm.productionMadeWeight`. -/
theorem production_and_species_le_of_enhanced_weight
    (c : DressedLoopConstants Λ) (F : DressedLoopForm t γ (d := d))
    (p : (κ × ℕ) ⊕ (C.pi k t.label.ord_le).Idx) (S : Set (TermGroup C γ t.label.ord_le))
    (w : TermGroup C γ t.label.ord_le → ℝ≥0∞) {B νx : ℝ} {D : ℕ∞}
    (hD : ∀ i i', i ≠ i' → ∀ q q', D ≤ dinf ((γ i).get q).site ((γ i').get q').site)
    (hν : νx ≤ 7 / 16 * c.ν) (hc : c.catt ≤ c.ν / (16 * boxConstant))
    (hgeom : ∀ W ∈ F.groups, W.IsMadeAt p → W ∈ S →
      IsTouchConn W.2.domain ∧ (#W.2.domain : ℝ) ≤ W.2.size)
    (hsum : ∑' W, {W | W ∈ F.groups ∧ W.IsMadeAt p ∧ W ∈ S}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (7 / 16 * c.ν * W.2.size)) * w W) W ≤
        ENNReal.ofReal B) :
    (∑' W, {W | W ∈ F.groups ∧ W.IsMadeAt p ∧ W ∈ S}.indicator w W) ≤ ENNReal.ofReal B ∧
    (∑' W, {W | F.IsCrossSpecies W ∧ W.IsMadeAt p ∧ W ∈ S}.indicator w W) ≤
      ENNReal.ofReal (B * expDecay (νx / (C.M * (C.L : ℝ) ^ k)) D) ∧
    (∑' W, {W | F.IsWrappingSpecies W ∧ W.IsMadeAt p ∧ W ∈ S}.indicator w W) ≤
      ENNReal.ofReal (B * Real.exp (-(c.catt * C.cellNum k / C.M))) := by
  refine ⟨?_, crossProduction_le_of_enhanced_weight hgeom hsum hD hν,
    wrapProduction_le_of_enhanced_weight hgeom hsum hc⟩
  rw [← mul_one B]
  refine tsum_le_of_enhanced_weight hgeom hsum (Q := fun W ↦ W ∈ F.groups)
    zero_le_one (fun _ h ↦ h) fun W _ _ _ _ _ ↦ ?_
  have := c.ν_pos
  rw [one_mul, Real.one_le_exp_iff]
  exact mul_nonneg (by positivity) W.2.size_nonneg

namespace HasEnhancedProductionOn

/-- Spend the extra exponential of [WL] `cor:production-bound` on any subfamily
specified by `Q` within `S`. Only groups in `S` must satisfy the price comparison. -/
theorem tsum_le (h : F.HasEnhancedProductionOn c p S B)
    {Q : TermGroup C γ t.label.ord_le → Prop} {r : ℝ} (hr : 0 ≤ r)
    (hQ : ∀ W, Q W → W ∈ F.groups)
    (hle : ∀ W, Q W → W.IsMadeAt p → W ∈ S → IsTouchConn W.2.domain →
      (#W.2.domain : ℝ) ≤ W.2.size → 1 ≤ r * Real.exp (7 / 16 * c.ν * W.2.size)) :
    ∑' W, {W | Q W ∧ W.IsMadeAt p ∧ W ∈ S}.indicator (F.productionWeight c) W ≤
      ENNReal.ofReal (B * r) :=
  tsum_le_of_enhanced_weight h.1 h.2 hr hQ hle

/-- The cross contribution in `S` to [WL] `eq:species-production`, with the ordinary
reserve of `cor:production-bound` and separation measured on the fine lattice. -/
theorem crossProduction_le (h : F.HasEnhancedProductionOn c p S B)
    (hD : ∀ i i', i ≠ i' → ∀ q q', D ≤ dinf ((γ i).get q).site ((γ i').get q').site)
    (hν : νx ≤ 7 / 16 * c.ν) :
    ∑' W, {W | F.IsCrossSpecies W ∧ W.IsMadeAt p ∧ W ∈ S}.indicator
      (F.productionWeight c) W ≤
        ENNReal.ofReal (B * expDecay (νx / (C.M * (C.L : ℝ) ^ k)) D) :=
  crossProduction_le_of_enhanced_weight h.1 h.2 hD hν

/-- The wrapping contribution in `S` to [WL] `eq:species-production`, with the ordinary
reserve of `cor:production-bound`. -/
theorem wrapProduction_le (h : F.HasEnhancedProductionOn c p S B)
    (hc : c.catt ≤ c.ν / (16 * boxConstant)) :
    ∑' W, {W | F.IsWrappingSpecies W ∧ W.IsMadeAt p ∧ W ∈ S}.indicator
      (F.productionWeight c) W ≤
        ENNReal.ofReal (B * Real.exp (-(c.catt * C.cellNum k / C.M))) :=
  wrapProduction_le_of_enhanced_weight h.1 h.2 hc

end HasEnhancedProductionOn

/-- [WL] `eq:production-clause` and both bounds of `eq:species-production` at a single
place, by the partition in `lem:cross-wrapping`(i). Take `b = C_{S'} ρ_k` on a term
without large-field regions. The ordinary geometry and enhanced estimate outside `P`
are assumed here (expected from `lem:group-covering` and `cor:production-bound`).
The operation geometry and sum after subtraction on `P` are assumed here (expected
from Supplement `prop:operation-groups`(iv) and smallness in `lem:cross-wrapping`(i)). -/
theorem production_and_species_le_of_partition
    (c : DressedLoopConstants Λ) (F : DressedLoopForm t γ (d := d))
    (p : (κ × ℕ) ⊕ (C.pi k t.label.ord_le).Idx) (P : Set (TermGroup C γ t.label.ord_le))
    (b νx : ℝ) (D : ℕ∞) (hΛ : 1 ≤ Λ) (hb : 0 ≤ b)
    (hν : νx ≤ min (extentRate c.ν Λ) (c.ν / (2 * unitConstant Λ)))
    (hc : c.catt ≤ min (extentRate c.ν Λ / 8) (c.ν / (14 * boxConstant * unitConstant Λ)))
    (hD : ∀ i i', i ≠ i' → ∀ q q', D ≤ dinf ((γ i).get q).site ((γ i').get q').site)
    (hgeom : ∀ W ∈ F.groups, W.IsMadeAt p → W ∉ P →
      IsTouchConn W.2.domain ∧ (#W.2.domain : ℝ) ≤ W.2.size)
    (hord : ∑' W, {W | W ∈ F.groups ∧ W.IsMadeAt p ∧ W ∉ P}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (7 / 16 * c.ν * W.2.size)) * F.productionWeight c W) W ≤
        ENNReal.ofReal (3 / 2 * b))
    (hP : ∀ W ∈ P, W ∈ F.groups ∧ W.IsMadeAt p ∧ IsTouchConn W.2.domain ∧
      (#W.2.domain : ℝ) ≤ unitConstant Λ * W.2.size ∧ F.θ W ≤ c.ν * W.2.size / 16)
    (hop : ∑' W, P.indicator (TermGroup.operationWeight c F.productionSize) W ≤
      ENNReal.ofReal (b / 2)) :
    (∑' W, {W | W ∈ F.groups ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W) ≤
      ENNReal.ofReal (2 * b) ∧
    (∑' W, {W | F.IsCrossSpecies W ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W) ≤
      ENNReal.ofReal (2 * b * expDecay (νx / (C.M * (C.L : ℝ) ^ k)) D) ∧
    (∑' W, {W | F.IsWrappingSpecies W ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W) ≤
      ENNReal.ofReal (2 * b * Real.exp (-(c.catt * C.cellNum k / C.M))) := by
  have hΛ' : 0 < Λ := zero_lt_one.trans_le hΛ
  have hν' := c.ν_pos
  have he : extentRate c.ν Λ ≤ c.ν / (2 * boxConstant) := by
    rw [extentRate, ← div_div]
    exact div_le_self (by positivity) hΛ
  have hx : νx ≤ 7 / 16 * c.ν := by
    refine ((le_min_iff.mp hν).1.trans he).trans ?_
    norm_num [boxConstant]
    linarith
  have hw : c.catt ≤ c.ν / (16 * boxConstant) := by
    refine (le_min_iff.mp hc).1.trans ?_
    exact (div_le_div_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by ring)
  have ho : F.HasEnhancedProductionOn c p Pᶜ (3 / 2 * b) := ⟨hgeom, hord⟩
  refine ⟨?_, speciesProduction_le_of_productionSize c F p P b νx D (b / 2) hΛ' hb le_rfl hν hc hD
    hP hop (ho.crossProduction_le hD hx) (ho.wrapProduction_le hw)⟩
  rw [← mul_one (2 * b)]
  refine speciesProduction_add_le (P := P) (Q := fun W ↦ W ∈ F.groups) hb zero_le_one le_rfl
    (ho.tsum_le zero_le_one (fun _ h ↦ h) ?_) ?_
  · intro W _ _ _ _ _
    rw [one_mul, Real.one_le_exp_iff]
    exact mul_nonneg (by positivity) W.2.size_nonneg
  · refine operationProduction_le hΛ'.le (fun W hW ↦ (hP W hW).2.2.2.2) hop zero_le_one ?_
    intro W _ _
    rw [one_mul, Real.one_le_exp_iff]
    exact div_nonneg (mul_nonneg hν'.le W.2.size_nonneg) (by norm_num)

end DressedLoopForm

end CoreLean.WilsonLoop
