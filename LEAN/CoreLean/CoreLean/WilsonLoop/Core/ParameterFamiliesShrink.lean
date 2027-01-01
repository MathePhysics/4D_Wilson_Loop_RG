module

public import CoreLean.LAStepFamilies
public import CoreLean.WilsonLoop.Core.ArgumentAdmissibleOnCubes

/-!
# The families of the fields with parameters on smaller local domains

The families of the operators with parameters are given on local domains with the constants `c_□` and
`c_E` (Core `prop:parameter-field`).  They are families on every smaller domain as well.  Here the
constants are replaced by their minima with `1/256`: for these the domains are open, so that a
quadruple near an admissible one is admissible.

## Main statements

* `ParameterFamilies.shrink`: the families on the smaller domains.  The fields are the same.
* `ArgumentNumbers.admitsArguments_shrink`: they admit arguments which are small for
  `c_Γ = min(c_E, 1/256)`.

## References

* Core `def:walk-expansion`, `prop:parameter-field`, `lem:argument-admissible`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

namespace ParameterFamilies

variable {T : SeqDom} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies T hG m n κ}
  {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))}

/-- **The same families on smaller local domains**: the constants `c_□` and `c_E` of the domains are
replaced by their minima with `1/256`.  The local domains with these constants are open. -/
def shrink (E : ParameterFamilies T hG m n κ) : ParameterFamilies T hG m n κ :=
  have hc : min E.ccube (1 / 256) ≤ E.ccube := min_le_left _ _
  have hE : min E.cE (min E.ccube (1 / 256)) ≤ E.cE := min_le_left _ _
  { E with
    ccube := min E.ccube (1 / 256)
    cE := min E.cE (min E.ccube (1 / 256))
    pf := fun Yc ↦ (E.pf Yc).mono_dom hc hE
    mono := fun Yc ↦ (E.mono Yc).mono_dom hc hE
    splitSrc := fun Yc σ₀ hσ₀ U v hv hs hadm ↦ E.splitSrc Yc σ₀ hσ₀ U v hv hs (admissible_mono_dom hc hE hadm)
    famT := E.famT.mono fun q r ↦ QXT_sub G hc hE le_rfl E.RX E.β q r }

/-- The families on smaller domains have the same field. -/
theorem shrink_field (E : ParameterFamilies T hG m n κ) : E.shrink.field = E.field := rfl

/-- What is admissible for the smaller domains is so for the domains of the families. -/
theorem IsDefinedAt.of_shrink {t : Tor (ellT T.L T.mT) → ℂ} {Ψ : Quad T N}
    (h : E.shrink.IsDefinedAt Yc σ t Ψ) : E.IsDefinedAt Yc σ t Ψ where
  cells := h.cells
  norm_lt := h.norm_lt
  lie := h.lie
  skew := h.skew
  adm := admissible_mono_dom (min_le_left _ _) (min_le_left _ _) h.adm

end ParameterFamilies

/-- The pair of a frame is that of `prop:parameter-field` for the families, if it is so for the smaller
domains. -/
theorem DomainSeq.IsCubeFieldDefined.of_shrink {C : CubeSystem} {e R n : ℕ} {he : e ≤ C.mT} [NeZero R]
    {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
    {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ B : Finset (C.pi n hn).Idx}
    {s : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size} (h : D.IsCubeFieldDefined E.shrink A₀ s F B) :
    D.IsCubeFieldDefined E A₀ s F B where
  parameters := h.parameters
  K_mem := h.K_mem
  ψ_mem := h.ψ_mem
  p_mem := h.p_mem
  skew := h.skew
  adm := admissible_mono_dom (min_le_left _ _) (min_le_left _ _) h.adm

/-- **The families on the smaller domains admit small arguments** (Core
`lem:argument-admissible`(ii)): the statement of `admitsArguments_of_isSupplied` with
`c_Γ = min(c_E, 1/256)`. -/
theorem ArgumentNumbers.admitsArguments_shrink {K : ArgumentNumbers} {L : ℕ}
    {W : LocalisationWalkConstants L} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    {D : DomainSeq S e he R} {w m n : ℕ} {hw : w ≤ e} {κ γ : ℝ}
    {E : ParameterFamilies (D.reblock w hw).toSeqDom hG m n κ} (hE : W.IsSupplied γ E)
    (hS : K.IsWalkFor D n (200 * L) w) (hγ : 0 < γ) {βd t α γ₀ : ℝ} (hβd : 1 / 2 ≤ βd)
    (hβ₁ : βd < 1) (ht : 0 ≤ t) (hγ₀ : 0 ≤ γ₀)
    (hsm : K.IsSmall S.L (200 * L) w (min W.cE (1 / 256)) γ t α γ₀) :
    K.AdmitsArguments D E.shrink βd t α γ₀ where
  isWalkFor := (show E.shrink.RW = 200 * L from hE.RW_eq) ▸ hS
  cE_pos := by
    change 0 < min E.cE (min E.ccube (1 / 256))
    rw [hE.cE_eq, hE.ccube_eq]
    exact lt_min W.cE_pos (lt_min (W.cE_pos.trans_le W.cE_le) (by norm_num))
  cE_le := min_le_right _ _
  γ_pos := (show E.shrink.γ = γ from hE.γ_eq) ▸ hγ
  β_pos := by
    rw [show E.shrink.β = 1 / 2 from hE.β_eq]
    norm_num
  β_le := (show E.shrink.β = 1 / 2 from hE.β_eq) ▸ hβd
  βd_lt_one := hβ₁
  t_nonneg := ht
  γ₀_nonneg := hγ₀
  isSmall := by
    have h : min E.shrink.cE (1 / 48) = min W.cE (1 / 256) := by
      change min (min E.cE (min E.ccube (1 / 256))) (1 / 48) = _
      rw [hE.cE_eq, hE.ccube_eq, ← min_assoc W.cE W.ccube, min_eq_left W.cE_le]
      exact min_eq_left ((min_le_right _ _).trans (by norm_num))
    rw [h, show E.shrink.RW = 200 * L from hE.RW_eq, show E.shrink.γ = γ from hE.γ_eq]
    exact hsm

end CoreLean.WilsonLoop

end
