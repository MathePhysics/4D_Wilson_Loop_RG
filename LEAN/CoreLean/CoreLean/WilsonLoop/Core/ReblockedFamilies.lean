module

public import CoreLean.CollarDomain
public import CoreLean.RetainedUnitFormTrivialReblock
public import CoreLean.WilsonLoop.Core.LocalisationFamilies
public import CoreLean.WilsonLoop.Core.StepSettingWalks
public import CoreLean.WilsonLoop.Core.SupportBridge

/-!
# The operators with parameters of a sequence with the block size of the walks

Core `def:parameter-operators`(i) reads a sequence of domains "with the block size `M_w` as well,
with the separation `27M/M_w`", and forms the operators with parameters for the sequence so read.
Here the sequence is `D.reblock w _`, and this file shows that its families exist, for the
parameters of the cubes of any side `L^m a_n` with `M ≤ L^m`.  So the conditions of
`ParameterFamilies` can be met together.  They cannot be met for the sequence itself: its separation
is `27`, the walks need `12 L`, and `L ≥ 28`.

## Main statements

* `LocalisationWalkConstants.estimates_reblock`: the numerical conditions, from Core
  `def:block-size`.
* `LocalisationWalkConstants.SuppliesFamilies.exists_reblock`: the families of `D.reblock w _`, and
  `LocalisationWalkConstants.SuppliesFamiliesWith.exists_reblock` with a further property;
  `LocalisationWalkConstants.SuppliesFamiliesWith.exists_reblock_of_isWide` for any wide Dirichlet
  domain.

## Implementation notes

* **The order of the numbers.**  `M_w = L^w` is any power above a cutoff which depends on `L` and
  `G` only (`exists_localisationWalkConstants_suppliesFamilies`); then the block size `M` of the
  sequence is any power above a number which depends on `w`; and only the side `L^m` of the cubes of
  the parameters depends on `κ`.  This is the order in the Core.
* **Two block sizes.**  The sequences of the chain have the block sizes `M` and `M_c`, and the
  parameters always live on the cubes of side `M a_n`; hence the two exponents `e ≤ m`.

## References

* Core `def:parameter-operators`(i), `def:block-size`, `prop:parameter-field`, `def:chain-fields`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices WalkLocal

variable {N L : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

namespace LocalisationWalkConstants

variable {W : LocalisationWalkConstants L} {S : Scales} {e m n : ℕ} {he : e ≤ S.mT} {κ κ' γ : ℝ}

section

variable (D : DomainSeq S e he 27)

/-- **The separation of a sequence read with the block size of the walks** is at least
the `27(20 + 2R_W)L` of the walks and the `R_sf` of the propagators, if the walk block is at most
`M`. -/
theorem max_le_reblock_R (W : LocalisationWalkConstants L) (hL : S.L = L) (hw : W.w ≤ e)
    (hb : W.walkBlock ≤ L ^ e) :
    27 * max ((20 + 2 * (200 * L)) * L) W.P.size.R_sf ≤ (D.reblock W.w hw).toSeqDom.R := by
  change _ ≤ 27 * S.L ^ (e - W.w)
  rw [hL]
  refine Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right ?_
    (pow_pos (lt_of_lt_of_le (by decide) W.hL) W.w))
  rwa [Nat.pow_sub_mul_pow _ hw]

/-- **The numerical conditions of the operators with parameters** (Core
`def:parameter-operators`(i), `def:block-size`), for a sequence of the block size `M = L^e` and the
separation `27`, read with the block size of the walks, and the cubes of side `L^m a_n`: `M` is a
block size at some `κ' ≥ 1`, and the side of the cubes is one at `κ`. -/
theorem estimates_reblock (W : LocalisationWalkConstants L) (hL : S.L = L) (hw : W.w ≤ e)
    {eMc eMc' : ℕ} (hκ' : 1 ≤ κ') (hb : (W.data eMc).IsBlockSize κ' (L ^ e)) (hem : e ≤ m)
    (hκ : 1 ≤ κ) (hm : (W.data eMc').IsBlockSize κ (L ^ m)) :
    W.Estimates (D.reblock W.w hw).toSeqDom m κ := by
  have h28 := W.hL
  have hb' : W.walkBlock ≤ L ^ e :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (W.walkBlock_mul_le hb)
  refine (W.estimates (m := e) hL rfl ?_ ?_ hκ' hb).of_le W hem ?_
  · exact (le_max_right _ _).trans ((Nat.le_mul_of_pos_left _ (by norm_num)).trans
      (W.max_le_reblock_R D hL hw hb'))
  · change _ ≤ 27 * S.L ^ (e - W.w) * S.L ^ W.w
    rw [DomainSeq.reblock_mul_pow S hw, hL]
  · change _ ≤ W.δ * (S.L : ℝ) ^ m
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have hδ : (W.data eMc').rates.δM ≤ W.δ := by
      refine (min_le_left _ _).trans ?_
      change 2⁻¹ ^ 35 * W.δ ≤ _
      linarith only [W.δ_pos]
    rw [hL, ← Nat.cast_pow]
    exact ((W.data eMc').blockSize_consequences hκ (one_le_pow₀ hL1) hm hδ le_rfl).2.2.1

end

/-- **The operators with parameters of a sequence read with the block size of the walks exist**
(Core `def:parameter-operators`(i), (ii), `prop:parameter-field`): for a sequence `D` with the block
size `M = L^e`, the separation `27` and `Ω_{n+1} = ∅`, and the cubes of side `L^m a_n`, `e ≤ m`,
where `M` is a block size of `def:block-size` for the numbers of the walks at some `κ' ≥ 1`, and
`L^m` is one at `κ`.  The size `γ` of the second entry in the local domains is that of the caller,
as in the Core: any `γ > 0` with `γ ≤ W.γ₀` and `γe^{112κ} ≤ c₁₂`.  The pairs ask it to be large in
comparison with the size of their second entries, which is the `γ₀` of `eq:argument-admissible`:
`16L³γ₀ < γ`.  A further property `Q` of the supplied families is kept, for example that their
terms read the second entry of a quadruple only (`ParameterFamilies.IsPairFunction`).  The Dirichlet
domain `Ω_D` is any wide union of cubes of side `Ma₀`. -/
theorem SuppliesFamiliesWith.exists_reblock_of_isWide [NeZero N]
    {Q : ∀ {T : SeqDom} {m n : ℕ} {κ : ℝ}, ParameterFamilies T hG m n κ → Prop}
    (hf : W.SuppliesFamiliesWith hG Q)
    (D : DomainSeq S e he 27) (hL : S.L = L) (hw : W.w ≤ e) (hΩ : D.Ω (n + 1) = ∅)
    {eMc eMc' : ℕ} (hκ' : 1 ≤ κ') (hb : (W.data eMc).IsBlockSize κ' (L ^ e)) (hem : e ≤ m)
    (hκ : 1 ≤ κ) (hm : (W.data eMc').IsBlockSize κ (L ^ m)) (hmn : m + n ≤ S.mT + S.k)
    (hγ : 0 < γ) (hγ₀ : γ ≤ W.γ₀) (hγκ : γ * Real.exp (112 * κ) ≤ W.c₁₂)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hcells : ΩD = Set.univ ∨ ∃ K : Set (Tor (ellT S.L S.mT)),
      K ⊆ Lat (ellT S.L S.mT) (((S.L ^ e : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ K, cell (((S.L ^ e : ℕ) : ℝ) * sp S.L S.k 0) c)
    (hwide : D.toSeqDom.IsWide ΩD) :
    ∃ E : ParameterFamilies (D.reblock W.w hw).toSeqDom hG m n κ,
      (W.IsSupplied γ E ∧ E.ΩD = ΩD) ∧ Q E := by
  have h28 := W.hL
  have hwM := W.walkBlock_mul_le hb
  have hwe : W.w ≤ e - 1 := W.w_le_sub_one_of_walkBlock_mul_le hwM
  have he1 : 1 ≤ e := by
    by_contra h
    obtain rfl : e = 0 := by omega
    have := Nat.le_mul_of_pos_left L W.walkBlock_pos
    rw [pow_zero] at hwM
    omega
  have hb' : W.walkBlock ≤ L ^ e := (Nat.le_mul_of_pos_right _ (by omega)).trans hwM
  have hΩ' : (D.reblock W.w hw).toSeqDom.Ω (n + 1) = ∅ := by
    change S.toTorus (D.Ω (n + 1)) = ∅
    rw [hΩ, Scales.toTorus_empty]
  have hR := (Nat.mul_le_mul_left _ (le_max_left _ _)).trans (W.max_le_reblock_R D hL hw hb')
  have hM12 : 12 ≤ S.L ^ W.w := hL ▸ W.twelve_le
  have hR12 : 12 * S.L ≤ (D.reblock W.w hw).toSeqDom.R := by
    refine le_trans ?_ hR
    rw [hL, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  exact hf hL rfl hΩ' hR
    (SeqDom.ten_mul_pow_lt_pow_mT_of_lt _ (show 10 < S.L by omega) (show W.w < S.mT by omega))
    (W.estimates_reblock D hL hw hκ' hb hem hκ hm) hmn (zero_le_one.trans hκ) hγ hγ₀ hγκ
    hM12 hR12
    (RetainedUnit.gridDirichlet_reblock D.toSeqDom W.w hw hw le_rfl (retained_base_cells hw)
      hcells hM12 hR12) hwide

/-- **The operators with parameters of a sequence read with the block size of the walks exist, with
the Dirichlet domain near the first domain**: `SuppliesFamiliesWith.exists_reblock_of_isWide` for
the union of the cubes of side `Ma₀` near `Ω₁` (`SeqDom.collarDomain`), as in a step on a support
(Core l. 7578). -/
theorem SuppliesFamiliesWith.exists_reblock [NeZero N]
    {Q : ∀ {T : SeqDom} {m n : ℕ} {κ : ℝ}, ParameterFamilies T hG m n κ → Prop}
    (hf : W.SuppliesFamiliesWith hG Q)
    (D : DomainSeq S e he 27) (hL : S.L = L) (hw : W.w ≤ e) (hΩ : D.Ω (n + 1) = ∅)
    {eMc eMc' : ℕ} (hκ' : 1 ≤ κ') (hb : (W.data eMc).IsBlockSize κ' (L ^ e)) (hem : e ≤ m)
    (hκ : 1 ≤ κ) (hm : (W.data eMc').IsBlockSize κ (L ^ m)) (hmn : m + n ≤ S.mT + S.k)
    (hγ : 0 < γ) (hγ₀ : γ ≤ W.γ₀) (hγκ : γ * Real.exp (112 * κ) ≤ W.c₁₂) :
    ∃ E : ParameterFamilies (D.reblock W.w hw).toSeqDom hG m n κ,
      (W.IsSupplied γ E ∧ E.ΩD = D.toSeqDom.collarDomain) ∧ Q E := by
  have h5 : 5 * S.L ≤ S.L ^ e := by
    have hwe : W.w ≤ e - 1 := W.w_le_sub_one_of_walkBlock_mul_le (W.walkBlock_mul_le hb)
    have h28 := W.hL
    have he1 : 1 ≤ e := by
      by_contra h
      obtain rfl : e = 0 := by omega
      have h1 := W.walkBlock_mul_le hb
      have := Nat.le_mul_of_pos_left L W.walkBlock_pos
      rw [pow_zero] at h1
      omega
    rw [hL]
    exact (Nat.mul_le_mul_right L ((by norm_num : 5 ≤ 12).trans W.twelve_le)).trans
      (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  exact hf.exists_reblock_of_isWide D hL hw hΩ hκ' hb hem hκ hm hmn hγ hγ₀ hγκ
    D.toSeqDom.collarDomain_cells (Lattices.SeqDom.collarDomain_isWide (S := D.toSeqDom) h5)

/-- **The operators with parameters of a sequence read with the block size of the walks exist**:
`SuppliesFamiliesWith.exists_reblock` with no further property. -/
theorem SuppliesFamilies.exists_reblock [NeZero N] (hf : W.SuppliesFamilies hG)
    (D : DomainSeq S e he 27) (hL : S.L = L) (hw : W.w ≤ e) (hΩ : D.Ω (n + 1) = ∅)
    {eMc eMc' : ℕ} (hκ' : 1 ≤ κ') (hb : (W.data eMc).IsBlockSize κ' (L ^ e)) (hem : e ≤ m)
    (hκ : 1 ≤ κ) (hm : (W.data eMc').IsBlockSize κ (L ^ m)) (hmn : m + n ≤ S.mT + S.k)
    (hγ : 0 < γ) (hγ₀ : γ ≤ W.γ₀) (hγκ : γ * Real.exp (112 * κ) ≤ W.c₁₂) :
    ∃ E : ParameterFamilies (D.reblock W.w hw).toSeqDom hG m n κ,
      W.IsSupplied γ E ∧ E.ΩD = D.toSeqDom.collarDomain :=
  (SuppliesFamiliesWith.exists_reblock (suppliesFamiliesWith_true.2 hf) D hL hw hΩ hκ' hb hem hκ hm
    hmn hγ hγ₀ hγκ).imp fun _ ↦ And.left

end LocalisationWalkConstants

end CoreLean.WilsonLoop
