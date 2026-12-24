module

public import CoreLean.LASpaceChoicePush

@[expose] public section

/-! # The transported datum `SpaceChoice`, with its parts

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "`τ_*` of the representative is a representative
of the space of `τ(Z)` ..., and its quadruples `q₁` are the transports of those of the given one". `spaceChoice_push`
states that a datum exists; for the comparison of the potentials the datum is needed with its parts:
`spaceChoice_push_spec` gives a datum of `τ_*q` whose representative is `τ_*(U, A')` and whose forms of the second entry
are the transported forms `τ_*K`, `τ_*ψ`, `τ_*p` (`GridMap.transport` from the fine sites of `X`), with any chart of the
second setting. The proof is that of `spaceChoice_push`.
* `spaceChoice_push_spec`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge SequenceAverages RetainedSmallField SequenceIndex LatticePaths RetainedGauge
  RetainedVariational SequenceOperators RetainedUnit WalkLocal

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N]

/-- **The transported datum with its parts** (see the module documentation). -/
theorem spaceChoice_push_spec {GG : GaugeGroup N} {hG : GG.LieInput} {Q : PairSetting hG G.S} {Q' : PairSetting hG G.S'}
    (hβ : Q'.βd = Q.βd) (hBr : Q'.Br = Q.Br) {h : ℕ} {C : Set (Tor (ellT G.T.L G.T.mT))}
    {C' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T))
    (hC' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T'))
    {X : Set (Tor (ellT G.T.L G.T.mT))} {X' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hXc : X = cubesOf G.T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) C)
    (hXc' : X' = cubesOf G.T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') C')
    (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X')
    (hNj : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T)
    (hNj' : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T')
    (hw' : boxWidth G.S' (G.n + 1) = boxWidth G.S (G.n + 1)) (hwo : Odd (boxWidth G.S (G.n + 1)))
    (hwN' : boxWidth G.S (G.n + 1) ∣ SequenceAverages.N0 G.T')
    (hlat : ∀ y ∈ G.X, (∀ μ, boxWidth G.S (G.n + 1) ∣ (G.τ.map y μ).val) → ∀ μ, boxWidth G.S (G.n + 1) ∣ (y μ).val)
    (hside : ∀ B, boxSide G.S' (G.n + 1) B = boxSide G.S (G.n + 1) B)
    (hmc : Q.mc ≤ G.S.mM) (hmc' : Q'.mc ≤ G.S'.mM) (hRS : 27 ≤ G.S.R) (hRS' : 27 ≤ G.S'.R)
    {Yt : Set (Tor (ellT G.S.L G.S.mT))} {Yt' : Set (Tor (ellT G.S'.L G.S'.mT))} (hYΩ' : Yt' ⊆ G.S'.Ω (G.n + 1))
    {α₀ α₁ : ℝ} (q : PairOn (N := N) G.T X) (c : SpaceChoice hG G.S G.n Q G.hn hmc hRS Yt q α₀ α₁)
    (hder : DerivedBounds G.S' Q'.P Q'.mc Q'.mc_le Q'.m₁_le (G.n + 1) X' α₀
      (supportedConfigValue G.S' (fineSet G.S' X') (pairPush hXX hXX' ((c.Ux, c.A'X) : PairOn (N := N) G.T X)).1)
      (pairConfig G.S' (pairPush hXX hXX' q)))
    (hne' : Nonempty (RetainedSmallField.SupportChart hG
      (localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1) Yt' G.hn' hmc' hRS') Q'.P Q'.m₁_le Yt'
      (restrictSupport (retainedBaseReblock (localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1) Yt' G.hn' hmc'
          hRS') Q'.P.m₁ Q'.m₁_le (retained_base_cells (S := localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1)
            Yt' G.hn' hmc' hRS') Q'.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1) Yt' G.hn' hmc'
          hRS') Q'.P.m₁ Q'.m₁_le (retained_base_cells (S := localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1)
            Yt' G.hn' hmc' hRS') Q'.m₁_le)) ⁻¹' Yt')
        (supportedConfigValue G.S' (fineSet G.S' X') (pairPush hXX hXX' ((c.Ux, c.A'X) : PairOn (N := N) G.T X)).1))
      (restrictSupport (retainedBaseReblock (localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1) Yt' G.hn' hmc'
          hRS') Q'.P.m₁ Q'.m₁_le (retained_base_cells (S := localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1)
            Yt' G.hn' hmc' hRS') Q'.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1) Yt' G.hn' hmc'
          hRS') Q'.P.m₁ Q'.m₁_le (retained_base_cells (S := localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1)
            Yt' G.hn' hmc' hRS') Q'.m₁_le)) ⁻¹' Yt')
        (pairConfig G.S' (pairPush hXX hXX' q))))) :
    ∃ c' : SpaceChoice hG G.S' G.n Q' G.hn' hmc' hRS' Yt' (pairPush hXX hXX' q) α₀ α₁,
      c'.Ux = (pairPush hXX hXX' ((c.Ux, c.A'X) : PairOn (N := N) G.T X)).1 ∧
      c'.A'X = (pairPush hXX hXX' ((c.Ux, c.A'X) : PairOn (N := N) G.T X)).2 ∧
      c'.K = (fun μ ν => G.τ.transport (fineSet G.T X) 0 (c.K (G.τ.σ.symm μ) (G.τ.σ.symm ν))) ∧
      c'.ψ = G.τ.transport (fineSet G.T X) 0 c.ψ ∧ c'.p = (fun μ => G.τ.transport (fineSet G.T X) 0 (c.p (G.τ.σ.symm μ))) := by
  set r : PairOn (N := N) G.T X := (c.Ux, c.A'X) with hr
  have hrU := fun x (hx : x ∈ G.X) μ => pairConfig_push hXX hXX' r hx μ
  have hU : ∀ μ y, y ∈ bondsOf (fineSet G.T X) μ →
      pairConfig G.T' (pairPush hXX hXX' r) (G.τ.σ μ) (G.τ.map y) = pairConfig G.T r μ y := fun μ y hy => hrU y (hXX hy.1) μ
  -- the representative
  have hrep := pairSpaceRep_push hβ hC hC' hXc hXc' hXX hXX' hNj hNj' q r c.rep
    (boxes_push hC hC' hXc hXc' hXX hXX' hw' hwo hwN' hlat hside hU Q.Br Q'.Br α₀ hBr c.rep.real_boxes)
    hder
  -- the gauges of the boxes with forms in `𝔤`
  have hboxesG := boxesG_push hC hC' hXc hXc' hXX hXX' hw' hwo hwN' hlat hside hU Q.Br Q'.Br α₀ hBr
    c.boxesG
  -- the forms of the second entry
  have hdiv := DivergenceFormsOn.map G.τ hG Q.βd G.hL G.hk G.aC_eq hC hC' (hXc ▸ hXX) (hXc ▸ hXc' ▸ hXX') (G.n + 1)
    hNj hNj' α₀ (U := pairConfig G.T r) (U' := pairConfig G.T' (pairPush hXX hXX' r))
    (J := formValue G.T X q.2) (J' := formValue G.T' X' (pairPush hXX hXX' q).2)
    (K := c.K) (ψ := c.ψ) (p := c.p)
    (K' := fun μ ν => G.τ.transport (fineSet G.T X) 0 (c.K (G.τ.σ.symm μ) (G.τ.σ.symm ν))) (ψ' := G.τ.transport (fineSet G.T X) 0 c.ψ)
    (p' := fun μ => G.τ.transport (fineSet G.T X) 0 (c.p (G.τ.σ.symm μ)))
    (fun μ y hy => by subst hXc; exact hU μ y hy)
    (fun μ y hy => by subst hXc hXc'; exact formValue_push hXX hXX' q (hXX hy.1.1) μ)
    (fun μ ν y hy => by
      subst hXc; beta_reduce
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact G.τ.transport_map 0 _ hy (hXX hy))
    (fun y hy => by subst hXc; exact G.τ.transport_map 0 _ hy (hXX hy))
    (fun μ y hy => by
      subst hXc; beta_reduce
      rw [Equiv.symm_apply_apply]; exact G.τ.transport_map 0 _ hy.1.1 (hXX hy.1.1))
    (by subst hXc; exact divForms_toT c.div)
  rw [← hβ, ← hXc'] at hdiv
  obtain ⟨d⟩ := spaceChart_of_univ Q' G.hn' hmc' hRS' hYΩ' _ _ hne'
  exact ⟨⟨(pairPush hXX hXX' r).1, (pairPush hXX hXX' r).2, hrep, hboxesG, _, _, _, divForms_toS' hdiv,
    fun μ ν y => transport_skew G.τ _ c.skew _ _ y, d⟩, rfl, rfl, rfl, rfl, rfl⟩

end WGrid

end GridMaps
end CoreLean
