module

public import CoreLean.WilsonLoop.Core.MinimiserDilation
public import CoreLean.WilsonLoop.Core.StepBlockData
public import CoreLean.WilsonLoop.Core.TorusSequenceDilation
public import CoreLean.WilsonLoop.Proof.HistoryBackgroundUniform
public import CoreLean.WilsonLoop.Proof.HistoryBlockRun

/-!
# The backgrounds of a flat history in the units of their own order

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) reads the background `U_n` of
the term without large-field regions of `ϱ_n` in the units of the scale `n`, in which the fine
lattice has the spacing `ξ = L^{-n}` (`lem:background-gauge`), and estimates an insertion there on a
cube of the mesh `L^n` (`prop:new-deviation`, `eq:local-field-size`).  On the lattices of the torus
of a run the order `n` may be smaller than the last scale `k`: the sequence of domains of the label
is then `𝕋` up to `n` and empty beyond.  This file passes to the reading of the same lattices whose
last scale is `n`, on which the sequence is the torus at every scale, and shows that the background
is critical there.

The background is minimal on the first reading (Core `def:density`(i), `thm:minimiser`(i)), the
minimal fields are invariant under the change of units (`isMinimal_cast_iff`), and `thm:minimiser`
on the second reading makes the transported background critical and puts it in `𝔘_𝕋(B₃ ε)`, for
data regular with the constant `ε`.  Criticality then holds at every cutoff `a ≥ B₃ ε`: the cutoff
is a number of the theorem to which the criticality is applied, and need not be `a^v_0`.

## Main definitions

* `CoreLean.WilsonLoop.Scales.withOrder`: the reading of the lattices of `S` with last scale `n`.

## Main statements

* `CoreLean.WilsonLoop.MinimalOrbit.isCritical_cast_of_isMinimal`: a minimal field of one reading is
  critical in the other, at every cutoff `a ≥ B₃ ε`.
* `CoreLean.WilsonLoop.CoreTerm.HasAxialBackground.isCritical_torus_withOrder` and
  `exists_isCritical_torus_dilation`: the axial background of a term without large-field regions
  is critical on the torus of the reading with last scale `n`.
* `CoreLean.WilsonLoop.PreCouplingConstants.eventually_exists_isCritical_torus_dilation`: the same
  along the runs of the construction, at a fixed cutoff `a > 0` and for all small couplings.

## References

* [WL], `lem:background-averages`, `lem:background-gauge`, `prop:new-deviation`,
  `eq:local-field-size`.
* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:density`(i), `def:minimal`,
  `thm:minimiser`, `prop:history-regular`(i).
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Topology

namespace CoreLean

namespace WilsonLoop

/-! ### The reading with a smaller last scale -/

namespace Scales

/-- **The reading of the lattices of `S` whose last scale is `n ≤ k`**: the same blocking factor and
the same fine lattice, in the units in which the lattice of the scale `n` has spacing `1`
([WL] `lem:background-gauge`, "the units of the scale `k + 1`"). -/
@[simps]
def withOrder (S : Scales) (n : ℕ) : Scales where
  L := S.L
  odd_L := S.odd_L
  three_le_L := S.three_le_L
  k := n
  mT := S.mT + (S.k - n)
  one_le_mT := S.one_le_mT.trans (Nat.le_add_right _ _)

/-- The torus of the reading with last scale `n` is at least as large, in its units. -/
theorem mT_le_mT_withOrder (S : Scales) (n : ℕ) : S.mT ≤ (S.withOrder n).mT :=
  Nat.le_add_right _ _

/-- The reading with last scale `n ≤ k` is a reading of the same lattices. -/
theorem isDilation_withOrder (S : Scales) {n : ℕ} (hn : n ≤ S.k) :
    S.IsDilation (S.withOrder n) where
  L_eq := rfl
  mT_add_k := by simp only [withOrder_mT, withOrder_k]; omega

end Scales

variable {N : ℕ} {G : GaugeGroup N}

/-- **The restriction to the torus commutes with the transport** along an equality of sizes. -/
theorem SupportField.restrict_univ_cast {n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n')
    (U : GField G n) :
    restrict univ (U.cast e) =
      (restrict univ U).cast e (Site.map_castEquiv_univ e).symm := by
  subst e
  rfl

variable [CompactSpace G.carrier]

/-! ### Minimal fields of one reading are critical in the other -/

/-- **A minimal field of one reading is critical in the other, at every cutoff `a ≥ B₃ ε`** (Core
`thm:minimiser`(i), (ii)): let `D'` be the sequence of domains `D` in other units, and let
`thm:minimiser` hold for `D'`.  For data regular with a constant `0 ≤ ε ≤ a^v_1`, the transport of a
field minimal for `D` is critical for `D'` in `𝔘(a) ∩ 𝔙(V)`.  The cutoff `a` is not compared with
`a^v_0`. -/
theorem MinimalOrbit.isCritical_cast_of_isMinimal {S S' : Scales} {δ : S.IsDilation S'}
    {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S'.mT} {R R' : ℕ} [NeZero R] [NeZero R']
    {D : DomainSeq S e he R} {D' : DomainSeq S' e' he' R'} {W : Finset (Site S.size)}
    {W' : Finset (Site S'.size)} {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {a₀v a₁v B₃ ε a : ℝ} (H : MinimalOrbit hr D' W' hG a₀v a₁v B₃) (hD : D.IsDilation δ D')
    (hW : W' = W.map (Site.castEquiv δ.size_eq).toEmbedding) (hε₀ : 0 ≤ ε) (hε : ε ≤ a₁v)
    (ha : B₃ * ε ≤ a) {V : Data G S} (hV : IsRegularData hr D W V ε) {U : SupportField G W}
    (hU : IsMinimal hr D W hG a₀v V U) :
    IsCritical hr D' W' hG a (V.cast δ) (U.cast δ.size_eq hW) := by
  have hV' := (isRegularData_cast_iff hr hD hW V ε).2 hV
  have hU' := (isMinimal_cast_iff hr hD hW hG a₀v V U).2 hU
  exact (H.isCritical_of_isMinimal hε₀ hε hV' hU').of_mem_regularFields
    (regularFields_mono ha (H.mem_regularFields_of_isMinimal hε₀ hε hV' hU'))

variable [NeZero N]

/-! ### The background of a term without large-field regions -/

/-- **The sequences on the reading with last scale `n` fit the numbers of `thm:minimiser`** when
their block size is at least `M_c ≥ R₂ M₁`: the torus of this reading is at least as large. -/
theorem MinimiserConstants.fits_withOrder {r : ℝ} {C : CubeSystem}
    (K : MinimiserConstants G r C.L) {eMc : ℕ} (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) {n e : ℕ}
    {he : e ≤ (C.toScales.withOrder n).mT} {R : ℕ} (hR : 0 < R) (hle : eMc ≤ e)
    (D : DomainSeq (C.toScales.withOrder n) e he R) : K.Fits D where
  L_eq := rfl
  eM₁_le := (K.eM₁_le_of_mul_le hMc).trans hle
  R₂_mul_le := (hMc.trans (Nat.pow_le_pow_right C.L_pos hle)).trans (Nat.le_mul_of_pos_left _ hR)
  ten_mul_lt := K.ten_mul_lt_of_mul_le hMc (hle.trans he)

namespace CoreTerm

variable {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {𝔱 : TransportRule G C.toScales}

/-- **The background of a term without large-field regions is critical in the units of its order**
([WL] `lem:background-averages`, `lem:background-gauge`; Core `def:density`(i), `thm:minimiser`): at
an order `n ≥ 1`, if the numbers of the density have the conclusion of `thm:minimiser` and the data
are regular with a constant `0 ≤ ε ≤ a^v_1` where `χ_n(Ω_n)` does not vanish, then at these fields
of the history set the background is critical in `𝔘_𝕋(a) ∩ 𝔙_𝕋(V)` on the reading with last scale
`n`, for every `a ≥ B₃ ε`.  All the domains of the sequence of this reading are the torus. -/
theorem HasAxialBackground.isCritical_torus_withOrder (h : t.HasAxialBackground c 𝔱)
    (hK : c.minimiser.IsMinimalOrbit c.hr c.hG) (hn : 1 ≤ n) (hZ : t.label.NoLargeFields)
    {ε a : ℝ} (hreg : t.DataRegular c ε) {x : t.Field} (hx : x ∈ t.history)
    (hχ : t.testFunction c x ≠ 0) (hε₀ : 0 ≤ ε) (hε : ε ≤ c.a₁v)
    (ha : c.minimiser.B₃ * ε ≤ a) :
    IsCritical c.hr (DomainSeq.torus (C.toScales.withOrder n) C.eM
        (C.eM_le_mT.trans (C.toScales.mT_le_mT_withOrder n)) 27 n le_rfl) univ c.hG a
      ((t.data x).cast (C.toScales.isDilation_withOrder t.label.ord_le))
      (SupportField.restrict univ
        ((t.backgroundField x).cast (C.toScales.isDilation_withOrder t.label.ord_le).size_eq)) := by
  have hmin := (h.minimalOrbit_and_isMinimal_background hK hn (hreg.mono hε) hx hχ).2
  have hV := hreg x hx hχ
  rw [← t.restrict_backgroundField] at hmin
  rw [hZ.supportPlus_eq_univ, hZ.toDomainSeq_eq_torus] at hmin hV
  rw [SupportField.restrict_univ_cast]
  have hfit := c.minimiser.fits_withOrder c.isOfMinimiser_boundaryParams.R₂_mul_M₁_le
    (by norm_num) c.boundaryParams.eMc_le_eM (DomainSeq.torus (C.toScales.withOrder n) C.eM
      (C.eM_le_mT.trans (C.toScales.mT_le_mT_withOrder n)) 27 n le_rfl)
  exact (hK.minimalOrbit_univ hfit).isCritical_cast_of_isMinimal
    (DomainSeq.isDilation_torus _ _ _ _ _ _ _) _ hε₀ hε ha hV hmin

/-- **The background of a term without large-field regions is critical on a reading whose last scale
is the order of the term** ([WL] `lem:background-averages`, `lem:background-gauge`): the form of
`isCritical_torus_withOrder` in which the reading is any `T` with `T.k = n`. -/
theorem HasAxialBackground.exists_isCritical_torus_dilation (h : t.HasAxialBackground c 𝔱)
    (hK : c.minimiser.IsMinimalOrbit c.hr c.hG) (hn : 1 ≤ n) (hZ : t.label.NoLargeFields)
    {ε a : ℝ} (hreg : t.DataRegular c ε) {x : t.Field} (hx : x ∈ t.history)
    (hχ : t.testFunction c x ≠ 0) (hε₀ : 0 ≤ ε) (hε : ε ≤ c.a₁v)
    (ha : c.minimiser.B₃ * ε ≤ a) :
    ∃ (T : Scales) (δ : C.toScales.IsDilation T) (he : C.eM ≤ T.mT),
      T.k = n ∧ IsCritical c.hr (DomainSeq.torus T C.eM he 27 T.k le_rfl) univ c.hG a
        ((t.data x).cast δ) (SupportField.restrict univ ((t.backgroundField x).cast δ.size_eq)) :=
  ⟨C.toScales.withOrder n, _, _, rfl,
    h.isCritical_torus_withOrder hK hn hZ hreg hx hχ hε₀ hε ha⟩

end CoreTerm

/-! ### Along the runs -/

namespace PreCouplingConstants

variable {L : ℕ} (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L)
  (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants)

/-- **The backgrounds of the flat histories of the runs are critical in the units of their order, at
a fixed cutoff** ([WL] `lem:background-averages`, `lem:background-gauge`, for `prop:new-deviation`):
for `a > 0` and all small `γ`, on every chain run of the construction, at every field of the support
of a term of `ϱ^h_n`, `1 ≤ n ≤ k`, without large-field regions, the background is critical in
`𝔘_𝕋(a) ∩ 𝔙_𝕋(V)` on a reading with last scale `n`.  The bound on `γ` gives `δ̄_n ≤ a^v_1` and
`B₃ δ̄_n ≤ a` for the constant `δ̄_n` of `prop:history-regular`(i), also at `n = k`. -/
theorem eventually_exists_isCritical_torus_dilation {a : ℝ} (ha : 0 < a) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (z : Z.TermField),
      z.term.label.NoLargeFields →
        ∃ (T : Scales) (δ : Z.setting.cubeSystem.toScales.IsDilation T)
          (he : Z.setting.cubeSystem.eM ≤ T.mT),
          T.k = z.n ∧ IsCritical Z.runData.c.hr
            (DomainSeq.torus T Z.setting.cubeSystem.eM he 27 T.k le_rfl) univ Z.runData.c.hG a
            ((z.term.data z.y).cast δ)
            (SupportField.restrict univ ((z.term.backgroundField z.y).cast δ.size_eq)) := by
  filter_upwards [C.eventually_cascadeThreshold_ref ((eventually_le_nhds P.K.a₁v_pos).and
    (eventually_const_mul_le_nhds_zero P.K.B₃ ha))] with γ h hγ Z z hZ
  have hδ := h hγ Z.setting z.n
  rw [← Z.isRunData.δ_eq, ← Z.a₁v_eq, ← Z.hasPreCouplingNumbers.B₃_eq] at hδ
  exact z.hasAxialBackground.exists_isCritical_torus_dilation Z.isMinimalOrbit z.one_le hZ
    z.dataRegular z.mem_history.1 z.mem_history.2 (Z.isRunData.δ_pos z.n).le hδ.1 hδ.2

end PreCouplingConstants

end WilsonLoop

end CoreLean
