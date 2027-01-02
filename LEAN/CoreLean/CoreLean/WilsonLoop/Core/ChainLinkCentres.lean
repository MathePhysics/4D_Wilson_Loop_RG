module

public import CoreLean.WilsonLoop.Core.CentredMinimiserCentres
public import CoreLean.WilsonLoop.Core.ChainLocality

/-!
# The configuration of a link depends neither on its centre nor on its continuation

Each configuration of a chain is the minimiser in the axial gauge at the data of its link: the given
data on the inner bonds, and on the outer ones the averages of the gauged move of the configuration
before it.  In two formations of one complex pair the centres of the links differ, and the pairs agree
on the support of the label only, since off it each pair is continued by the gauge field of its own
centre.  By `CentredMinimiserCentres` the minimiser at common data depends neither on the centre nor on
the larger support, so the configurations of the link agree on the smaller support.

## Main statements

* `DomainSeq.linkData_congr`: the data of a link read the given data, the form, and the configuration
  before the link on a union of blocks which contains the support.
* `HasSupportMovedMinimiser.exists_linkMinimiser_eq_of_centres`: the configurations of a link about
  two centres agree on a smaller support on which their arguments agree.

## References

* Core, the remarks on the supports after `def:chain-pair`; the comparison of two formations after
  `prop:membership-operation`; `def:chain-pair`(iii)–(v).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace DomainSeq

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
  {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}

/-- **The data of a link read its arguments on a union of blocks** (Core, `def:chain-pair`(iii)–(v)):
let the sequence `D'` of the configuration have the support `Y'`, and let `Y ⊇ Y'` be a union of blocks
of the sequence `D` of the form.  The data on the bonds of the layers of `D'` in `Y'` read the given
data on `Y'`, and the form and the configuration before the link on `Y`. -/
theorem linkData_congr {Y Y' : Finset (Site S.size)} (hY : D.IsBlockUnion Y)
    (hY' : D'.ContainsLayerBlocks Y') (hYY : Y' ⊆ Y)
    {V V' : ComplexData N S} {H H' : Form1 N S.size} {U U' : Config N S.size}
    (hV : ∀ i hi, ∀ b ∈ S.bondsWithin i hi Y', b ∈ D.layerBonds i hi → V i b.1 b.2 = V' i b.1 b.2)
    (hH : ∀ b ∈ bondsIn Y, H b.1 b.2 = H' b.1 b.2) (hU : EqOnBondsIn Y U U') {i : ℕ} (hi : i ≤ S.k)
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ D'.layerBonds i hi) (hbY : b ∈ S.bondsWithin i hi Y') :
    D.linkData V H U i b.1 b.2 = D.linkData V' H' U' i b.1 b.2 := by
  by_cases hbD : b ∈ D.layerBonds i hi
  · rw [linkData_of_mem hi hbD, linkData_of_mem hi hbD]
    exact hV i hi b hbY hbD
  · have hcells : S.bondCells hi b ⊆ Y :=
      (hY' i hi b hb (Scales.mem_bondsWithin.1 hbY).1 (Scales.mem_bondsWithin.1 hbY).2).trans hYY
    have hmove : EqOnBondsIn Y (D.gaugedMove H U) (D.gaugedMove H' U') := fun c hc ↦
      D.gaugedMove_congr hY hU hH hc
    have h : S.complexAverage i hi (D.gaugedMove H U) b.1 b.2 =
        S.complexAverage i hi (D.gaugedMove H' U') b.1 b.2 :=
      Scales.complexAverage_congr (hn := hi) (hmove.mono hcells)
    rw [linkData_of_notMem hi hbD, linkData_of_notMem hi hbD, h]

end DomainSeq

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
  {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The configuration of a link depends neither on the centre nor on the continuation of its
arguments** (Core, the remarks on the supports after `def:chain-pair`, and the comparison of two
formations after `prop:membership-operation`).  Let `W' ⊆ W` be supports of the sequence, `Z` and `Z'`
the centres at data `V₀` and `V₀'`, regular on `W` with the constant `ε ≤ c`, and let the data of the
two links be moves of `V₀` and of `V₀'` on `W` by at most `η ≤ ε/6`.  If the arguments of the two links
agree on a union `Y` of blocks which contains `W'`, then the configurations agree on the bonds of `W'`. -/
theorem HasSupportMovedMinimiser.exists_linkMinimiser_eq_of_centres [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c ϱ : ℝ, 0 < c ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e e₁ : ℕ} {he : e ≤ S.mT} {he₁ : e₁ ≤ S.mT}
      {R R₁ : ℕ} [NeZero R] [NeZero R₁] {D : DomainSeq S e he R} {D₁ : DomainSeq S e₁ he₁ R₁},
      K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W W' : D.Support K.eM₁ heM₁ K.R₂), W'.sites ⊆ W.sites →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ c → ∀ {V₀ V₀' : Data G S} {Z Z' : MinimiserCentre G S},
      IsRegularData hr D W.sites V₀ ε → D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z →
      IsRegularData hr D W.sites V₀' ε → D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀' Z' →
      ∀ {η : ℝ}, 0 ≤ η → 6 * η ≤ ε →
      ∀ {Y : Finset (Site S.size)}, D₁.IsBlockUnion Y → W'.sites ⊆ Y →
      ∀ {V V' : ComplexData N S} {H H' : Form1 N S.size} {U U' : Config N S.size},
      (∀ i hi, ∀ b ∈ S.bondsWithin i hi W'.sites, b ∈ D₁.layerBonds i hi →
        V i b.1 b.2 = V' i b.1 b.2) →
      (∀ b ∈ bondsIn Y, H b.1 b.2 = H' b.1 b.2) → EqOnBondsIn Y U U' →
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites)
        (V₀.toComplex i) η (D₁.linkData V H U i)) →
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites)
        (V₀'.toComplex i) η (D₁.linkData V' H' U' i)) →
      EqOnBondsIn W'.sites (D₁.linkMinimiser D hG W.sites Z V H U)
        (D₁.linkMinimiser D hG W.sites Z' V' H' U') := by
  obtain ⟨c, ϱ, hc, h⟩ := hS.exists_centredMinimiser_eq_on_support hK
  refine ⟨c, ϱ, hc, fun {S} hmT {e e₁ he he₁ R R₁} _ _ {D D₁} hfit hϱ hMc hR {heM₁} W W' hWW {ε} hε hεc
    {V₀ V₀' Z Z'} hV₀ hZ hV₀' hZ' {η} hη hηε {Y} hY hWY {V V' H H' U U'} hV hH hU hm hm' ↦ ?_⟩
  have heq (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ D.layerBonds i hi)
      (hbW : b ∈ S.bondsWithin i hi W'.sites) :
      D₁.linkData V H U i b.1 b.2 = D₁.linkData V' H' U' i b.1 b.2 :=
    DomainSeq.linkData_congr (D := D₁) (D' := D) hY
      (hK.minimiserHyp hfit W').containsLayerBlocks hWY hV hH hU hi hb hbW
  have hsub (i : ℕ) (hi : i ≤ S.k) : D.layerBonds i hi ∩ S.bondsWithin i hi W'.sites ⊆
      D.layerBonds i hi ∩ S.bondsWithin i hi W.sites :=
    inter_subset_inter_left (Scales.bondsWithin_mono hWW)
  -- the centre at the data `V₀` on the smaller support
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀ : MinimiserCentre G S,
      D.IsCentreAt hr hG W'.sites K.a₀v K.a₁v Kd ε V₀ Z₀ := 
    DomainSeq.exists_isCentreAt D hr hG W'.sites K.a₀v K.a₁v Kd ε V₀
  have hm₀ (i : ℕ) (hi : i ≤ S.k) : G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W'.sites)
      (V₀.toComplex i) η (D₁.linkData V H U i) := (hm i hi).mono (hsub i hi) le_rfl
  have hm₀' (i : ℕ) (hi : i ≤ S.k) : G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W'.sites)
      (V₀.toComplex i) η (D₁.linkData V' H' U' i) := fun b hb ↦ by
    obtain ⟨X, hX, hXη, hXe⟩ := hm₀ i hi b hb
    exact ⟨X, hX, hXη, (heq i hi b (mem_inter.1 hb).1 (mem_inter.1 hb).2).symm.trans hXe⟩
  have h₁ : EqOnBondsIn W'.sites (D.centredMinimiser hG W.sites Z (D₁.linkData V H U))
      (D.centredMinimiser hG W'.sites Z₀ (D₁.linkData V H U)) :=
    h hmT hfit hϱ hMc hR W W' hWW hε hεc hV₀ hZ (hV₀.mono_set hWW) hZ₀ hη hηε hm hm₀
  have h₂ : EqOnBondsIn W'.sites (D.centredMinimiser hG W.sites Z' (D₁.linkData V' H' U'))
      (D.centredMinimiser hG W'.sites Z₀ (D₁.linkData V' H' U')) :=
    h hmT hfit hϱ hMc hR W W' hWW hε hεc hV₀' hZ' (hV₀.mono_set hWW) hZ₀ hη hηε hm' hm₀'
  have h₃ : D.centredMinimiser hG W'.sites Z₀ (D₁.linkData V H U) =
      D.centredMinimiser hG W'.sites Z₀ (D₁.linkData V' H' U') :=
    DomainSeq.centredMinimiser_congr fun i hi b hb hbW ↦ heq i hi b hb hbW
  exact fun b hb ↦ ((h₁ b hb).trans (congrFun₂ h₃ b.1 b.2)).trans (h₂ b hb).symm

end CoreLean.WilsonLoop

end
