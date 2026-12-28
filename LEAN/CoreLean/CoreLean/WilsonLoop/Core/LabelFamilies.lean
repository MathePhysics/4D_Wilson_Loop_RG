module

public import CoreLean.WilsonLoop.Core.RealBodyFields

/-!
# The families of the sequence of the label admit small arguments

The families of walk terms of the third field of the chain belong to the sequence of the label, read
with the block size `M_w` of the walks (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:chain-fields`).  The pair of this field is given on `𝖻_X^{∼1}`, one cube of the side `Ma_n`
around the cubes of the field, while `lem:argument-admissible`(ii) asks for two cubes of the
sequence to which it is applied.  So the lemma is applied to the sequence of the label read with
the block size `M_c`, `3M_c ≤ M`.  This file states the numerical hypotheses for this block size
and derives them from the numbers of the walks.

## Main definitions

* `ParameterFamilies.cast`: the families of a sequence as families of an equal one.
* `Label.ChainFamilies.AdmitsSmallLabelArguments`: the families of the sequence of the label admit
  the small arguments, for the block size `M_c`.

## Main statements

* `DomainSeq.toSeqDom_reblock_reblock`: reading a sequence with a smaller block size in two steps.
* `DomainSeq.isCubeFieldDefined_cast_iff`: the conditions of a field with parameters do not
  distinguish equal sequences.
* `ArgumentNumbers.exists_admitsSmallLabelArguments`,
  `ArgumentNumbers.exists_chainFamilies_admitsSmallArguments`: there are families of the chain which
  admit the small arguments over all three sequences.

## Implementation notes

* **The cast.**  The sequence of the label read with `M_w` and the same read first with `M_c` have
  the separations `27L^{e-w}` and `27L^{e-c}L^{c-w}`.  These are equal, but not by definition, so
  the families are transported along the equality of the sequences.

## References

* Core `def:sequence`, `def:chain-fields`, `def:parameter-operators`(i), `def:block-size`,
  `lem:argument-admissible`(ii), `lem:glued-admissible`(iii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices WalkFamilies

variable {N : ℕ}

/-! ### Families of equal sequences -/

/-- **The families of a sequence as families of an equal one** (Core
`def:parameter-operators`). -/
def ParameterFamilies.cast [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T T' : SeqDom}
    {m n : ℕ} {κ : ℝ} (h : T = T') (E : ParameterFamilies T hG m n κ) :
    ParameterFamilies T' hG m n κ :=
  h ▸ E

/-- Families with the numbers of the localisation field keep them. -/
theorem LocalisationWalkConstants.IsSupplied.cast [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
    {T T' : SeqDom} {m n L : ℕ} {κ γ : ℝ} {W : LocalisationWalkConstants L}
    {E : ParameterFamilies T hG m n κ} (hE : W.IsSupplied γ E) (h : T = T') :
    W.IsSupplied γ (E.cast h) := by
  subst h
  exact hE

namespace DomainSeq

/-- The separation of a sequence read with a smaller block size in two steps is that in one step. -/
theorem reblock_separation_eq (S : Scales) {e m w : ℕ} (R : ℕ) (hm : m ≤ e) (hw : w ≤ m) :
    R * S.L ^ (e - m) * S.L ^ (m - w) = R * S.L ^ (e - w) := by
  rw [mul_assoc, ← pow_add, show e - m + (m - w) = e - w by omega]

/-- **Reading a sequence with a smaller block size in two steps** (Core, the first remark after
`thm:minimiser`) gives on the torus the same as in one step. -/
theorem toSeqDom_reblock_reblock {S : Scales} {e R m w : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D : DomainSeq S e he R) (hm : m ≤ e) (hw : w ≤ m) :
    ((D.reblock m hm).reblock w hw).toSeqDom = (D.reblock w (hw.trans hm)).toSeqDom := by
  dsimp only [toSeqDom_reblock, WalkLocal.retainedBaseReblock]
  congr 1
  exact reblock_separation_eq S R hm hw

/-- **The conditions of a field with parameters do not distinguish equal sequences** (Core
`prop:parameter-field`): two sequences with the same domains and equal separations. -/
theorem isCubeFieldDefined_cast_iff [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem}
    {e R R' n : ℕ} {he : e ≤ C.mT} [NeZero R] [NeZero R'] {D : DomainSeq C.toScales e he R}
    {D' : DomainSeq C.toScales e he R'} (hR : R = R') (hΩ : D.Ω = D'.Ω)
    (h : D.toSeqDom = D'.toSeqDom) {hn : n ≤ C.k} {κ : ℝ}
    {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ B : Finset (C.pi n hn).Idx}
    {s : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size} :
    D'.IsCubeFieldDefined (E.cast h) A₀ s F B ↔ D.IsCubeFieldDefined E A₀ s F B := by
  subst hR
  obtain rfl : D = D' := DomainSeq.ext hΩ
  rfl

end DomainSeq

/-! ### The families of the label -/

variable [NeZero N] {G : GaugeGroup N}

namespace Label.ChainFamilies

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L}
  {𝔟 : BoundaryParams C G} {κ : ℝ}

/-- **The families of the sequence of the label, read first with the block size `M_c`** (Core
`def:chain-fields`, `eq:layer-condition`): the same families, over an equal sequence. -/
def labelReblock (E : ChainFamilies h𝒳 hL 𝔟 κ) :
    ParameterFamilies
      ((ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).reblock E.eW E.eW_le).toSeqDom 𝔟.hG C.eM n κ :=
  E.label.cast (ℓ.toDomainSeq.toSeqDom_reblock_reblock 𝔟.eMc_le_eM E.eW_le).symm

/-- **The families of the sequence of the label admit the small arguments** (Core
`def:parameter-operators`(i), `lem:argument-admissible`(ii)): the numerical hypotheses hold for the
numbers `K` and for all arguments with `t, α, γ₀ ≤ c`, over the sequence of the label with the block
size `M_c`.  It is for the third field what `Label.ChainFamilies.AdmitsSmallArguments` is for the
first two.  There are families with both properties, by
`ArgumentNumbers.exists_chainFamilies_admitsSmallArguments`. -/
def AdmitsSmallLabelArguments (E : ChainFamilies h𝒳 hL 𝔟 κ) (K : ArgumentNumbers) (c : ℝ) : Prop :=
  ∀ {βd t α γ₀ : ℝ}, 1 / 2 ≤ βd → βd < 1 → 0 ≤ t → t ≤ c → α ≤ c → 0 ≤ γ₀ → γ₀ ≤ c →
    K.AdmitsArguments (ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM) E.labelReblock βd t α γ₀

variable {E : ChainFamilies h𝒳 hL 𝔟 κ} {K : ArgumentNumbers} {c c' : ℝ}

/-- Families which admit the arguments up to `c` admit those up to a smaller number. -/
theorem AdmitsSmallArguments.mono (h : E.AdmitsSmallArguments K c) (hc : c' ≤ c) :
    E.AdmitsSmallArguments K c' :=
  fun hβ hβ₁ ht htc hα hγ hγc ↦ h hβ hβ₁ ht (htc.trans hc) (hα.trans hc) hγ (hγc.trans hc)

/-- Families which admit the arguments up to `c` admit those up to a smaller number. -/
theorem AdmitsSmallLabelArguments.mono (h : E.AdmitsSmallLabelArguments K c) (hc : c' ≤ c) :
    E.AdmitsSmallLabelArguments K c' :=
  fun hβ hβ₁ ht htc hα hγ hγc ↦ h hβ hβ₁ ht (htc.trans hc) (hα.trans hc) hγ (hγc.trans hc)

end Label.ChainFamilies

namespace ArgumentNumbers

/-- **The families of the walks admit small arguments over the sequence of the label** (Core
`def:parameter-operators`(i), `lem:argument-admissible`(ii)): for walk numbers `W` with `w ≥ m₁ + 4`
and a size `γ > 0` of the second entries there is `c > 0`, which depends on `K`, `W` and `γ` only,
such that all families of a chain with these numbers admit the arguments up to `c`, if `M_c` is a
block size of `def:block-size` and `10M_ca_k < ℓ_𝕋`. -/
theorem exists_admitsSmallLabelArguments (K : ArgumentNumbers) {L : ℕ}
    (W : LocalisationWalkConstants L) (hw : K.m₁ + 4 ≤ W.w) {γ : ℝ} (hγ : 0 < γ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L}
      {𝔟 : BoundaryParams C G} {κ : ℝ} {E : Label.ChainFamilies h𝒳 hL 𝔟 κ}, C.L = L →
      (W.data 0).IsBlockSize 1 (L ^ 𝔟.eMc) → 10 * C.L ^ 𝔟.eMc < C.L ^ C.mT → E.IsSupplied W γ →
      E.AdmitsSmallLabelArguments K c := by
  obtain ⟨c, hc, hsm⟩ := K.exists_isSmall (L := L) (by have := W.hL; omega) (200 * L) W.w
    (lt_min W.cE_pos (by norm_num : (0 : ℝ) < 1 / 48)) hγ
  refine ⟨c, hc, fun {C n ℓ P 𝒳 h𝒳 hL 𝔟 κ E} hCL hMc hT hE βd t α γ₀ hβ hβ₁ ht htc hα hγ₀ hγc ↦ ?_⟩
  refine K.admitsArguments_of_isSupplied (hE.label.cast _) (hE.eW_eq ▸ K.isWalkFor W hCL hw hMc
    ℓ.ord_le (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hT) hγ hβ hβ₁ ht hγ₀ ?_
  rw [hE.eW_eq, show C.toScales.L = L from hCL]
  exact hsm _ _ _ htc hα hγc

/-- **There are families of the chain which admit small arguments over all three sequences** (Core
`def:chain-fields`, `def:parameter-operators`(i), `lem:argument-admissible`):
`ArgumentNumbers.exists_chainFamilies_admitsArguments` with the sequence of the label.  The order of
the constants is the same: `c` is chosen after the numbers `W` of the walks and `γ`, and before the
block sizes. -/
theorem exists_chainFamilies_admitsSmallArguments [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (K : ArgumentNumbers) {L : ℕ} (hodd : Odd L)
    (hL₀ : 28 ≤ L) :
    ∃ w₀ : ℕ, ∀ w, w₀ ≤ w → ∃ W : LocalisationWalkConstants L, W.w = w ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ W.γ₀ → ∃ c > (0 : ℝ),
      ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
        (𝔟 : BoundaryParams C G) {κ : ℝ}, C.L = L → 1 ≤ κ →
        (W.data 0).IsBlockSize 1 (L ^ 𝔟.eMc) →
        (W.data 𝔟.eMc).IsBlockSize κ (L ^ C.eM) → γ * Real.exp (112 * κ) ≤ W.c₁₂ →
        10 * C.L ^ C.eM < C.L ^ C.mT →
        ∃ E : Label.ChainFamilies h𝒳 hL 𝔟 κ, E.IsSupplied W γ ∧ E.IsPairFunction ∧
          E.AdmitsSmallArguments K c ∧ E.AdmitsSmallLabelArguments K c := by
  obtain ⟨w₀, h⟩ := K.exists_chainFamilies_admitsArguments hG hodd hL₀
  refine ⟨max w₀ (K.m₁ + 4), fun w hw ↦ ?_⟩
  obtain ⟨W, rfl, H⟩ := h w ((le_max_left _ _).trans hw)
  refine ⟨W, rfl, fun {γ} hγ hγ₀ ↦ ?_⟩
  obtain ⟨c₁, hc₁, H₁⟩ := H hγ hγ₀
  obtain ⟨c₂, hc₂, H₂⟩ := K.exists_admitsSmallLabelArguments (G := G) W
    ((le_max_right _ _).trans hw) hγ
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂,
    fun {C n ℓ P 𝒳} h𝒳 hL 𝔟 {κ} hCL hκ hMc hM hγκ hT ↦ ?_⟩
  obtain ⟨E, hE, hS, hA⟩ := H₁ h𝒳 hL 𝔟 hCL hκ hMc hM hγκ hT
  exact ⟨E, hE, hS, Label.ChainFamilies.AdmitsSmallArguments.mono hA (min_le_left _ _),
    Label.ChainFamilies.AdmitsSmallLabelArguments.mono (H₂ hCL hMc ((Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM)).trans_lt hT) hE) (min_le_right _ _)⟩

end ArgumentNumbers

end CoreLean.WilsonLoop
