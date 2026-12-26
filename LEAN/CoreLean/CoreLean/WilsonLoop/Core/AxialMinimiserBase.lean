module

public import CoreLean.WilsonLoop.Core.DeterminingBlockSites
public import CoreLean.WilsonLoop.Core.MeanChainsRegular
public import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm
public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.Core.SupportFieldRestrict

/-!
# A minimal field in the axial gauge of a base

The fields which the moves of a base give are in the axial gauge *of the base*
(`DomainSeq.IsAxialGaugeOf`), and the members of the chain are in the axial gauge
(`DomainSeq.IsAxialGauge`).  The two are the same at a base in the axial gauge.  At any other base
`U₀` they differ by the transformation `DomainSeq.axialRep U₀` of `lem:axial-representative`, which
puts `U₀` in the axial gauge and is trivial on the determining set.  So a minimal field in the
axial gauge of `U₀`, transformed by it, is the minimiser in the axial gauge.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.MinimiserUniquenessHyp.axialMinimiser_apply_eq_gauge_axialRep`:
  this statement, for any base and any transport rule.
* `CoreLean.WilsonLoop.DomainSeq.IsAxialGauge.axialRep_apply_eq_one`: the transformation is trivial
  at the sites at which the field is in the axial gauge already.
* `CoreLean.WilsonLoop.DomainSeq.isAxialGaugeOf_of_inAxialGauge`: a field which is given by a
  configuration in upstream's axial gauge of a base is in the axial gauge of the base.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:axial-representative`, `def:axial-gauge`,
  `cor:chain-gauged`, `thm:minimiser`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)} {F U₀ : GField G S.size}

omit [NeZero N] [NeZero R] in
/-- Where the transports of the averages of `F` along the chain of a site are trivial, so is the
transformation to the axial gauge (Core, `eq:axial-transformation`). -/
theorem axialRep_apply_eq_one {𝔱 : TransportRule G S} {x : Site S.size}
    (h : ∀ n < D.toDomSeq.sc x, 𝔱.chainStep hr F n x = 1) : D.axialRep 𝔱 hr F x = 1 := by
  rw [axialRep, axialRepTo, GaugeTransform.ofFun_apply,
    axialRepAt_eq_of_forall_lt (fun _ _ ↦ rfl) h (Nat.zero_le _), axialRepAt_of_ge le_rfl]

omit [NeZero N] [NeZero R] in
/-- **The transformation to the axial gauge of a sequence is trivial at the sites at which the field
is in the axial gauge of another one** (Core, the proof of `prop:chain-real`: "the chain of a point
in the smaller block is the beginning of its chain in the larger one"): if `F` is in the axial gauge
of `{Ω'_j}` and `x ∈ Ω_j` implies `x ∈ Ω'_j` for all `j`, then `axialRep F` is `1` at `x`.  This is
`IsAxialGauge.of_Ω_subset` at one site. -/
theorem IsAxialGauge.axialRep_apply_eq_one {𝔱 : TransportRule G S} {e' : ℕ} {he' : e' ≤ S.mT}
    {R' : ℕ} {D' : DomainSeq S e' he' R'} (h : D'.IsAxialGauge 𝔱 hr F) {x : Site S.size}
    (hx : ∀ j, x ∈ D.Ω j → x ∈ D'.Ω j) : D.axialRep 𝔱 hr F x = 1 :=
  DomainSeq.axialRep_apply_eq_one fun n hn ↦ h x n
    (hn.trans_le ((D'.toDomSeq.mem_iff _ _).1 (hx _ ((D.toDomSeq.mem_iff _ _).2 le_rfl))))

/-- **A minimal field in the axial gauge of a base, put in the axial gauge, is the minimiser**
(Core, `lem:axial-representative` with `thm:minimiser`(ii), the argument of `cor:chain-gauged`): if
the restriction of `F` to `W` is minimal for the regular data `V` and `F` is in the axial gauge of
`U₀`, the transform of `F` by `axialRep U₀` is the minimiser in the axial gauge on the bonds of `W`.
Nothing is asked of `U₀`. -/
theorem MinimiserUniquenessHyp.axialMinimiser_apply_eq_gauge_axialRep {a₀v a₁v B₃ : ℝ}
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) {𝔱 : TransportRule G S} {V : Data G S}
    (hV : IsRegularData hr D W V a₁v)
    (hF : IsMinimal hr D W hG a₀v V (SupportField.restrict W F))
    (hax : D.IsAxialGaugeOf 𝔱 hr U₀ F) {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn W) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V ⟨b, hb⟩ = F.gauge ⇑(D.axialRep 𝔱 hr U₀) b.1 b.2 := by
  have ha := D.axialRep_mem_detGauges (𝔱 := 𝔱) (hr := hr) U₀
  have hax' : D.IsAxialGauge 𝔱 hr (F.gauge ⇑(D.axialRep 𝔱 hr U₀)) :=
    (D.isAxialGauge_gauge_axialRep U₀).isAxialGaugeOf_iff.1 (hax.gauge _)
  have hmin : IsMinimal hr D W hG a₀v V
      (SupportField.restrict W (F.gauge ⇑(D.axialRep 𝔱 hr U₀))) := by
    rw [SupportField.restrict_gauge]
    exact hF.gauge_of_mem_detGauges H.two_mul_L_le H.containsLayerBlocks ha
  rw [← H.eq_axialMinimiser 𝔱 hV hmin
    ((isAxialGauge_congr H.containsΩOneBonds.Ω_one_subset fun c hc ↦
      SupportField.extend_of_mem _ _ hc).2 hax')]
  rfl

omit [NeZero N] in
/-- **A field given on a set `W ⊇ Ω₁` by a configuration in upstream's axial gauge of a base is in
the axial gauge of the base** for the mean rule (Core, `def:axial-gauge`): the blocks of the
determining set lie in `Ω₁`, and the averages of the two fields along the chains are defined. -/
theorem isAxialGaugeOf_of_inAxialGauge (hΩ : D.Ω 1 ⊆ W) (h₀ : D.MeanChains hr U₀)
    (hF : D.MeanChains hr F) {M : Config N S.size}
    (hax : InAxialGauge D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0) (M.cast D.size_eq_N0))
    (hFM : ∀ b ∈ bondsIn W, F.toConfig b.1 b.2 = M b.1 b.2) :
    D.IsAxialGaugeOf (TransportRule.mean S hr hG) hr U₀ F := by
  refine (MeanChains.isAxialGaugeOf_iff_inAxialGauge h₀ hF).2 ?_
  rw [inAxialGauge_iff_transportFromParent] at hax ⊢
  intro p j hj x hx
  refine (transportFromParent_congr_on_determining_block D.toSeqDom .mean p
    (fun i hi ↦ (by omega : 4 * SequenceAverages.hS D.toSeqDom + 2 ≤
        4 * SequenceAverages.hS D.toSeqDom + 4).trans
      (RetainedInteriorAveragesStep.level_size _ (hi.trans_le p.property.1)))
    ?_ hj x hx).trans (hax p j hj x hx)
  intro μ y hy hy'
  obtain ⟨y, rfl⟩ := Site.cast_surjective D.size_eq_N0 y
  have hmem : ∀ z : Site S.size, D.toSeqDom.ef (z.cast D.size_eq_N0) ∈ D.toSeqDom.Δy p.val →
      z ∈ W := fun z hz ↦ hΩ (D.Ω_anti (show 1 ≤ D.toDomSeq.sc z by
    rw [(D.sc_eq_and_mem_sites_of_ef_mem_Δy p hz).1]; omega) (D.toDomSeq.mem_sc z))
  rw [Config.cast_apply_cast, Config.cast_apply_cast]
  exact hFM (μ, y) (mem_bondsIn.2 ⟨hmem y hy, hmem _ (by rw [Site.cast_add_unit]; exact hy')⟩)

end CoreLean.WilsonLoop.DomainSeq
