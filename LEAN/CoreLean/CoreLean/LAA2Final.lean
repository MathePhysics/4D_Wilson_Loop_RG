import CoreLean.LAA2Three
import CoreLean.LAA2Holo

/-! # The first three terms of the potential at a pair under a grid map, with the analytic inputs discharged

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps, `eq:potentials-transported` for the first three
terms of `eq:potential-pair`, `𝐕_g(Y; A) + 𝐕_J(Y; A) + Σ'_𝔠 f_{𝔠,Y}(A)`, formed at the quadruple `q₁` of the pair and
at `A` (`VpairQ_split`): "So the constituents of the first two kinds and their functions correspond." For a region `Y`
of cells of `π_n` (`YRegion`), quadruples `Φ = q₁`, `Φ' = τ_*q₁` corresponding on `X̂` (`QuadCorr`), and `A`, the three
terms at `(τ(Y), Φ', τ_*A)` and at `(Y, Φ, A)` agree: `𝐕_g` by `VgQ_transport_Y` (its cube terms by `stepTerm_grid`),
`𝐕_J` by `VJQ_transport`, and the sums over the constituents by `sum_consK12_F12` and `K12_sum_transport` (the terms of
a constituent and of its image by `consTerm_F12`). The analytic inputs of the second setting follow from results of
`lem:remainder-local` and of the constituents, and from `lem:walk-locality`:
* `VgQ_transport_Y`: `VgQ_transport` with the holomorphy of the gauge-fixing terms asked only at the sites `y'` whose
  union is `τ(Y)`, the only ones which enter `𝐕'_g(τ(Y))`;
* `cells_image`: `τ` maps the fine sites of the cells of `Y` onto those of the cells of `τ(Y)` (`fineSet_domMap`);
* `QuadCorr.eqOn_sub`: corresponding quadruples agree with the transport on the image of a subset of `X̂`;
* `QuadCorrR.eqOn_sub`, `admissible_cells_pushR`, `VpairQ_three_gridR`: the same with the quadruples corresponding on a
  region `R` about the cells of `Y` only (the comparison reads their forms only there);
* `admissible_cells_push`: the admissibility of the quadruple on the cells of `Y` is carried to the cells of `τ(Y)`
  (`admissible_push` for the corresponding families `𝔔_X`, `𝔔'_X`, `QXT_corr`);
* `consKfP_pair_analyticAt`: the functions of the constituents of the second kind are entire in the field
  (`KAction_analyticAt`);
* `VpairQ_three_grid`: the strengthened theorem. The holomorphy at `0` of the cube terms of `𝐕'_g` is
  `cubeTQ_analyticAt_zero`, and that of its gauge-fixing terms `gaugeYW_analyticAt_zero`, both at the quadruple of the
  second setting, admissible on the cells of `τ(Y)`; the functions of the constituents of the second kind are entire;
  the admissibility in the second setting is carried from the first. The holomorphy of the functions of the
  constituents of the first kind at the fields of the lifts stays a hypothesis (`hKan₁`, `hKan₁'`).
The inputs which stay hypotheses of `VpairQ_three_grid`: those of the settings (the walk locality of the families,
`FamTransport`; the conclusions of `prop:parameter-field` in both settings, `hPF`, `hPF'`; the analytic inputs at the
lifts, `LiftInputs`, and the smallness of the data at the rows, `h𝔟K`, `h𝔟S` and their primes; the correspondence of the
old terms, `hE`, of the data `OD`, `OD'`, `T`, `T'`, `β`, `β'`, and of `cset`, `bset`; the quadruples corresponding on
`X̂`, `hΦ`, admissible on the cells of `Y` in the first setting, `hadmQ`, `hadm𝔔`); the inputs of `lem:remainder-local` in
the second setting (`hlev'`, `hR8'`, `hcO'`, `h𝔔'`, `hloc'`) and `0 < c₁₂`; the holomorphy of the functions of the constituents of the first kind at the fields of the lifts (`hKan₁`, `hKan₁'`),
which `KDirect_fieldQ_analyticAt` (`LAA2FieldQReal`) gives for each constituent from the inputs of the settings at it;
and the arithmetic conditions of the grid and of the constants. The rows near `Y` lie deep in `X̂` with the
configurations agreeing about them by `rowsY_of_region`, with the radius `D = 17h + 4` of the rows.
* `hsm11_of`, `hsm11_of'`: the conditions `2·11L^{m_M+n} < N₀, N₀'` from `10L^{m_M} < L^{m_𝕋}` in each setting.
* `YRegion.deep2`, `rowsY_of_region`: the rows near `Y` are deep in `X̂` and the configurations agree about them
  (`levelPoint_crd`, `base_props`).
* `VgQ_transport_Y`, `cells_image`, `QuadCorr.eqOn_sub`, `admissible_cells_push`, `consKfP_pair_analyticAt`,
  `YRegion.deep2`, `rowsY_of_region`, `hsm11_of`, `hsm11_of'`, `VpairQ_three_grid`, `QuadCorrR.eqOn_sub`,
  `admissible_cells_pushR`, `VpairQ_three_gridR`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices SequenceAverages SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The functions of the constituents of the second kind are entire in the field** (`KAction_analyticAt`). -/
theorem consKfP_pair_analyticAt {S : SeqDom} {n : ℕ} (hG : G.LieInput) (Q : PairSetting hG S)
    (OD : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (qX : ∀ X : Set (Tor (ellT S.L S.mT)), PairOn (N := N) S X) (Uc : Config N (SequenceAverages.N0 S))
    (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
      Form1 N (SequenceAverages.N0 S))
    (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
      Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (j : ℕ) (z : Site (SequenceAverages.N0 S)) (i : GIdx S n) (H : Form1 N (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (consKfP hG Q OD E β cZ qX Uc hc Θc (Sum.inl (OldTerm.pair j z, i))) H :=
  KAction_analyticAt (β j) (OD.φ j) j z i Uc H

end RetainedSmallField

namespace GridMaps

namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **`τ` maps the fine sites of the cells of `Y` onto those of the cells of `τ(Y)`**, for cells of `π_n` deep in
`X̂` (`fineSet_domMap`). -/
lemma cells_image (hmM : G.S'.mM = G.S.mM) (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))
    (hdeep : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hsm : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ)) :
    G.τ.map '' (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) =
      G.T'.ef ⁻¹' (⋃ c ∈ Y.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c) := by
  have hYL' : ((Y : Set (Tor (ellT G.T.L G.T.mT)))) ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) :=
    fun c hc => hYL c hc
  have hF := fineSet_domMap hmn hYL' (fun c hc => hdeep c hc) hsm hsm'
  have hdom : G.domMap G.n (⋃ c ∈ (Y : Set (Tor (ellT G.T.L G.T.mT))), cell (piSide (S := G.T) G.S.mM G.n) c) =
      ⋃ c ∈ Y.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c := by
    unfold domMap
    rw [domCells_cubes hmn hYL', hmM]
    ext y
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨c, hc, h⟩; exact ⟨_, ⟨c, hc, rfl⟩, h⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩; exact ⟨c, hc, h⟩
  ext y
  constructor
  · intro hy
    have hy' : y ∈ G.τ.map '' fineSet G.T
        (⋃ c ∈ (Y : Set (Tor (ellT G.T.L G.T.mT))), cell (piSide (S := G.T) G.S.mM G.n) c) := hy
    rw [hF] at hy'
    have h2 : G.T'.ef y ∈ G.domMap G.n
        (⋃ c ∈ (Y : Set (Tor (ellT G.T.L G.T.mT))), cell (piSide (S := G.T) G.S.mM G.n) c) := hy'
    rw [hdom] at h2
    exact h2
  · intro hy
    have hy' : y ∈ fineSet G.T' (G.domMap G.n
        (⋃ c ∈ (Y : Set (Tor (ellT G.T.L G.T.mT))), cell (piSide (S := G.T) G.S.mM G.n) c)) := by
      show G.T'.ef y ∈ G.domMap G.n
        (⋃ c ∈ (Y : Set (Tor (ellT G.T.L G.T.mT))), cell (piSide (S := G.T) G.S.mM G.n) c)
      rw [hdom]; exact hy
    rw [← hF] at hy'
    exact hy'

omit [NeZero N] in
/-- **Corresponding quadruples agree with the transport on the image of a subset of `X̂`.** -/
lemma QuadCorr.eqOn_sub {Φ : Quad G.T N} {Φ' : Quad G.T' N} (h : G.QuadCorr Φ Φ')
    {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X) :
    Φ'.EqOn (G.τ.transportQuad W Φ) (G.τ.map '' W) := by
  refine ⟨fun y hy => ?_, fun μ y hy _ => ?_, fun μ ν y hy _ _ _ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [(h x (hW hx)).2.2.1, (G.τ.transportQuad_map Φ hx (hW hx)).2.2.1]
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [(h x (hW hx)).1 μ, (h x (hW hx)).2.2.2 μ, (G.τ.transportQuad_map Φ hx (hW hx)).1 μ,
      (G.τ.transportQuad_map Φ hx (hW hx)).2.2.2 μ]
    exact ⟨rfl, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [(h x (hW hx)).2.1 μ ν, (G.τ.transportQuad_map Φ hx (hW hx)).2.1 μ ν]

/-- **The admissibility on the cells of `Y` is carried to the cells of `τ(Y)`** (`lem:walk-locality`: `admissible_push`
for the families `𝔔_X` of the two settings, which correspond by `QXT_corr`). -/
lemma admissible_cells_push (hmM : G.S'.mM = G.S.mM) (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    {RW : ℕ} {ccube cE γ βp : ℝ} {RX : ℕ}
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsmw' : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T')
    {Φ : Quad G.T N} {Φ' : Quad G.T' N} (hΦ : G.QuadCorr Φ Φ')
    (hadm : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) Φ) :
    WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
      (G.T'.ef ⁻¹' (⋃ c ∈ Y.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)) Φ' := by
  have hYX := ySites_X hR.marg11
  have h := G.admissible_push
    (QXT_corr (hM := G.hM) (hR := G.hR) (hM' := G.hM') (hR' := G.hR') G.hL G.hk GG ccube cE RX γ βp)
    hYX hsmw hsmw' hadm (hΦ.eqOn_sub hYX)
  rwa [cells_image hmM hmn hR.lat hR.deepP hsmP hsmP'] at h

omit [NeZero N] in
/-- **Quadruples corresponding on `R` agree with the transport on the image of a subset of `X̂ ∩ R`.** -/
lemma QuadCorrR.eqOn_sub {R : Set (Site (SequenceAverages.N0 G.T))} {Φ : Quad G.T N} {Φ' : Quad G.T' N}
    (h : G.QuadCorrR R Φ Φ') {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X ∩ R) :
    Φ'.EqOn (G.τ.transportQuad W Φ) (G.τ.map '' W) := by
  refine ⟨fun y hy => ?_, fun μ y hy _ => ?_, fun μ ν y hy _ _ _ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [((h x (hW hx).1).2 (hW hx).2).2.1, (G.τ.transportQuad_map Φ hx (hW hx).1).2.2.1]
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [(h x (hW hx).1).1 μ, ((h x (hW hx).1).2 (hW hx).2).2.2 μ, (G.τ.transportQuad_map Φ hx (hW hx).1).1 μ,
      (G.τ.transportQuad_map Φ hx (hW hx).1).2.2.2 μ]
    exact ⟨rfl, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [((h x (hW hx).1).2 (hW hx).2).1 μ ν, (G.τ.transportQuad_map Φ hx (hW hx).1).2.1 μ ν]

/-- **`admissible_cells_push` with the quadruples corresponding on a region `R`** containing the fine sites of the
cells of `Y`. -/
lemma admissible_cells_pushR (hmM : G.S'.mM = G.S.mM) (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    {RW : ℕ} {ccube cE γ βp : ℝ} {RX : ℕ}
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsmw' : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T')
    {R : Set (Site (SequenceAverages.N0 G.T))} {Φ : Quad G.T N} {Φ' : Quad G.T' N} (hΦ : G.QuadCorrR R Φ Φ')
    (hYR : G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆ R)
    (hadm : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) Φ) :
    WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
      (G.T'.ef ⁻¹' (⋃ c ∈ Y.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)) Φ' := by
  have hYX := ySites_X hR.marg11
  have h := G.admissible_push
    (QXT_corr (hM := G.hM) (hR := G.hR) (hM' := G.hM') (hR' := G.hR') G.hL G.hk GG ccube cE RX γ βp)
    hYX hsmw hsmw' hadm (hΦ.eqOn_sub fun x hx => ⟨hYX hx, hYR hx⟩)
  rwa [cells_image hmM hmn hR.lat hR.deepP hsmP hsmP'] at h

/-- **The fine sites within `2L^{m_M+n}` of the fine sites of the cells of the region lie in `X̂`**: such a site is an
offset of the centre of its cell by at most `L^{m_M+n} + 2L^{m_M+n} ⩽ 13L^{m_M+n}`. -/
lemma YRegion.deep2 {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) :
    ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c →
      ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x u ∈ G.X := by
  intro x hx u hu
  obtain ⟨c, hcY, hxc⟩ := Set.mem_iUnion₂.1 hx
  have hxc' : ‖G.T.ef x - G.T.ef (crd G.T 0 c)‖ ≤
      ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    have h := mem_cell.1 hxc
    rw [latPt_spec G.T (hR.lat c hcY)]
    have hs : piSide (S := G.T) G.S.mM G.n = ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
      rw [WalkFamilies.piSide_eq]; rfl
    have hpos : (0 : ℝ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
      have := a0_pos' G.T; positivity
    rw [hs] at h
    linarith only [h, hpos]
  obtain ⟨e, hw⟩ := fine_near G.T hxc'
  generalize hw' : (fun ν => (x ν - crd G.T 0 c ν).valMinAbs) = w at e hw
  rw [e, GridMaps.ofs_ofs]
  refine hR.deep c hcY _ fun ν => ?_
  rw [Pi.add_apply]
  have t := abs_add_le (w ν) (u ν)
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hwν : |w ν| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by rw [← hw']; exact hw ν
  linarith only [t, hwν, hu ν, hP0]

/-- **The rows near `Y` lie deep in `X̂`, and the configurations agree about them** (the hypothesis `hrows` of
`rowsQ_rows_transport` with the radius `D = 17h + 4`): the fine site of the first end `c₋` of a bond of the layer `n` in
the cells of `Y` is `c₋` itself (`levelPoint_crd`), the sites within `2L^{m_M+n}` of it lie in `X̂` (`YRegion.deep2`), and
`base_props` gives the boxes, `(2h + 1)^n(28h + 7) ⩽ 2L^{m_M+n}` bounding their radii. -/
lemma rowsY_of_region {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (hUτ : ∀ x ∈ G.X, ∀ μ, U' μ (G.τ.map x) = U μ x)
    (hDP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((28 * hS G.S + 7 : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    (hsm : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T)
    (hsm' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T') :
    ∀ c : LBond G.T, c.1.2.1 ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c → c.scale = G.n →
      (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ)) →
        upN (hS G.T) G.T.mT G.T.k G.n (ofs (crd G.T G.n c.1.2.1) w) ∈ G.X) ∧
      AgreeOn U U' (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))
        (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))) (radL (hS G.T) G.n (16 * hS G.S + 4)) := by
  have hST : hS G.T = hS G.S := rfl
  set Q : ℤ := (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) with hQ
  set P : ℤ := ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) with hP
  set hT : ℤ := ((hS G.T : ℕ) : ℤ) with hhT
  have hQ0 : 0 ≤ Q := Int.natCast_nonneg _
  have hT0 : 0 ≤ hT := Int.natCast_nonneg _
  have hDP' : Q * (28 * hT + 7) ≤ 2 * P := by
    have : ((28 * hS G.S + 7 : ℕ) : ℤ) = 28 * hT + 7 := by rw [hhT, hST]; push_cast; ring
    rw [← this]; exact hDP
  have hDb : Q * (hT + (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ)) ≤ 2 * P := by
    have e : (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ) = 17 * hT + 4 := by rw [hhT, hST]; push_cast; ring
    rw [e]; exact (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hRb : Q * ((((16 * hS G.S + 4 : ℕ) : ℕ) : ℤ) + 8 * hT + 2) ≤ 2 * P := by
    have e : (((16 * hS G.S + 4 : ℕ) : ℕ) : ℤ) = 16 * hT + 4 := by rw [hhT, hST]; push_cast; ring
    rw [e]; exact (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  intro c hc hsc
  have hTL : c.1.2.1 ∈ G.T.TL G.n := by
    have h := c.2.2.1
    have e : c.1.1 = G.n := hsc
    rw [e] at h; exact h
  have hef : G.T.ef (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1)) = c.1.2.1 := by
    rw [← levelPoint_eq_ef G.T G.n_le_kT, RetainedGauge.levelPoint_crd G.T G.n_le_kT hTL]
  have hd : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1)) w ∈ G.X :=
    hR.deep2 _ (by rw [hef]; exact hc)
  obtain ⟨hz, hA⟩ := base_props hUτ G.hS_pos _ _ hDb hRb hsm hsm' hd 0 fun i => by
    rw [Pi.zero_apply, abs_zero]; exact hT0
  rw [GridMaps.ofs_zero] at hz hA
  exact ⟨hz, hA⟩

/-- **`2·11L^{m_M+n} < N₀`** from `10L^{m_M} < L^{m_𝕋}` and `n < k`. -/
lemma hsm11_of (G : WGrid) (hT : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) :
    2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
  have e : SequenceAverages.N0 G.T = 2 * G.S.L ^ (G.S.mT + G.S.k) := SequenceAverages.N0_eq G.T
  have hL3 := G.S.three_le_L
  have hk : G.S.L ^ (G.n + 1) ≤ G.S.L ^ G.S.k := Nat.pow_le_pow_right G.S.Lpos G.hn
  have h3 : 3 * G.S.L ^ G.n ≤ G.S.L ^ (G.n + 1) := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hL3
  have hQ : 1 ≤ G.S.L ^ G.n := Nat.one_le_pow _ _ G.S.Lpos
  have a1 : G.S.L ^ G.S.mT * (3 * G.S.L ^ G.n) ≤ G.S.L ^ G.S.mT * G.S.L ^ G.S.k :=
    Nat.mul_le_mul_left _ (h3.trans hk)
  have a2 : (10 * G.S.L ^ G.S.mM + 1) * (3 * G.S.L ^ G.n) ≤ G.S.L ^ G.S.mT * (3 * G.S.L ^ G.n) :=
    Nat.mul_le_mul_right _ hT
  have a3 : (10 * G.S.L ^ G.S.mM + 1) * (3 * G.S.L ^ G.n) =
      30 * (G.S.L ^ G.S.mM * G.S.L ^ G.n) + 3 * G.S.L ^ G.n := by ring
  have a4 : G.S.L ^ (G.S.mM + G.n) = G.S.L ^ G.S.mM * G.S.L ^ G.n := pow_add _ _ _
  have a5 : G.S.L ^ (G.S.mT + G.S.k) = G.S.L ^ G.S.mT * G.S.L ^ G.S.k := pow_add _ _ _
  have hN : 2 * (11 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T := by
    rw [e, a5, a4]; omega
  exact_mod_cast hN

/-- **`2·11L^{m_M+n} < N₀'`** from `10L'^{m_M'} < L'^{m_𝕋'}` and `n < k'`. -/
lemma hsm11_of' (G : WGrid) (hmM : G.S'.mM = G.S.mM) (hT' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) :
    2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
  have e : SequenceAverages.N0 G.T' = 2 * G.S'.L ^ (G.S'.mT + G.S'.k) := SequenceAverages.N0_eq G.T'
  rw [G.hL, hmM] at hT'
  rw [G.hL] at e
  have hL3 := G.S.three_le_L
  have hk : G.S.L ^ (G.n + 1) ≤ G.S.L ^ G.S'.k := Nat.pow_le_pow_right G.S.Lpos G.hn'
  have h3 : 3 * G.S.L ^ G.n ≤ G.S.L ^ (G.n + 1) := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hL3
  have hQ : 1 ≤ G.S.L ^ G.n := Nat.one_le_pow _ _ G.S.Lpos
  have a1 : G.S.L ^ G.S'.mT * (3 * G.S.L ^ G.n) ≤ G.S.L ^ G.S'.mT * G.S.L ^ G.S'.k :=
    Nat.mul_le_mul_left _ (h3.trans hk)
  have a2 : (10 * G.S.L ^ G.S.mM + 1) * (3 * G.S.L ^ G.n) ≤ G.S.L ^ G.S'.mT * (3 * G.S.L ^ G.n) :=
    Nat.mul_le_mul_right _ hT'
  have a3 : (10 * G.S.L ^ G.S.mM + 1) * (3 * G.S.L ^ G.n) =
      30 * (G.S.L ^ G.S.mM * G.S.L ^ G.n) + 3 * G.S.L ^ G.n := by ring
  have a4 : G.S.L ^ (G.S.mM + G.n) = G.S.L ^ G.S.mM * G.S.L ^ G.n := pow_add _ _ _
  have a5 : G.S.L ^ (G.S'.mT + G.S'.k) = G.S.L ^ G.S'.mT * G.S.L ^ G.S'.k := pow_add _ _ _
  have hN : 2 * (11 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T' := by
    rw [e, a5, a4]; omega
  exact_mod_cast hN
theorem VgQ_transport_Y (hG : GG.LieInput) {RW : ℕ}
    {IH I0 IT IH' I0' IT' : Type} (ωH : IH → RWalk G.hD RW)
    (KH : IH → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ω0 : I0 → RWalk G.hD RW)
    (K0 : I0 → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωT : IT → RWalk G.hD RW)
    (KT : IT → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωH' : IH' → RWalk G.hD' RW)
    (KH' : IH' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ω0' : I0' → RWalk G.hD' RW)
    (K0' : I0' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ωT' : IT' → RWalk G.hD' RW)
    (KT' : IT' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (a₃ a₅ : ℝ) (hmM : G.S'.mM = G.S.mM)
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hsm : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T)
    (hsm' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T')
    (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
    (Y : Finset (Tor (ellT G.T.L G.T.mT)))
    (hreg : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))
    (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
        (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
          ((μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (h1 : 1 ≤ hS G.T)
    (hDP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((28 * hS G.S + 7 : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    (rM g : ℝ) (Φ : Quad G.T N) (Φ' : Quad G.T' N)
    (hUτ : ∀ x ∈ G.X, ∀ μ, Φ'.U μ (G.τ.map x) = Φ.U μ x)
    {O : Set (Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))} (hO : O ∈ 𝓝 0) {A} (hA : A ∈ O)
    (hstep : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O,
      cubeTQ (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn'
          (stepFwd hmM hvd hdN hdN' Y hY k hk))
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := G.T') G.S'.mM G.n
          (stepCellsW G.S' G.n G.mw G.hmw' G.hC'
            (stepFwd hmM hvd hdN hdN' Y hY k hk) :
              Set (Tor (ellT G.T'.L G.T'.mT))) (finT τ : Set _))
        (Finset.univ : Finset (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn'
          (stepFwd hmM hvd hdN hdN' Y hY k hk))).toList
        (fun σ' A' => cubeFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' a₃ a₅ hG hmn'
          (stepFwd hmM hvd hdN hdN' Y hY k hk) σ'
          cset' bset' rM g Φ' A')
        (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC'
          (stepFwd hmM hvd hdN hdN' Y hY k hk))
        (G.transportNL B) =
      cubeTQ (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k)
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := G.T) G.S.mM G.n
          (stepCellsW G.S G.n G.mw G.hmw G.hC k : Set (Tor (ellT G.T.L G.T.mT))) (finT τ : Set _))
        (Finset.univ : Finset (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k)).toList
        (fun σ' A' => cubeFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g Φ A')
        (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k) B)
    (htan : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), AnalyticAt ℂ (fun A' =>
      cubeTQ (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn'
          (stepFwd hmM hvd hdN hdN' Y hY k hk))
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := G.T') G.S'.mM G.n
          (stepCellsW G.S' G.n G.mw G.hmw' G.hC'
            (stepFwd hmM hvd hdN hdN' Y hY k hk) :
              Set (Tor (ellT G.T'.L G.T'.mT))) (finT τ : Set _))
        (Finset.univ : Finset (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn'
          (stepFwd hmM hvd hdN hdN' Y hY k hk))).toList
        (fun σ' A'' => cubeFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' a₃ a₅ hG hmn'
          (stepFwd hmM hvd hdN hdN' Y hY k hk) σ'
          cset' bset' rM g Φ' A'')
        (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC'
          (stepFwd hmM hvd hdN hdN' Y hY k hk)) A') 0)
    (hGan : ∀ y' : Site (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k (G.n + 1)),
      RetainedGauge.levelPoint G.S' (G.n + 1) y' ∈ G.S'.Γ (G.n + 1) → yUnion G.S' G.n y' = Y.image G.cellMap →
        AnalyticAt ℂ (gaugeYW G.S' G.n cset' bset' rM (Vq (hS G.T') G.T'.mT G.T'.k Φ'.U G.n) g y') 0) :
    VgQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' a₃ a₅ hG hmn' cset' bset' rM g (yUnion G.S' G.n) Φ'
        (Y.image G.cellMap) (G.transportNL A) =
      VgQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion G.S G.n) Φ Y A := by
  have hsm2 : 2 * (2 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T := by omega
  have hsm2' : 2 * (2 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T' := by omega
  have hm : G.n ≤ G.S.k := by have := G.hjk; omega
  have hmn'' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k := by have := hmn'; rw [hmM] at this; exact this
  unfold VgQ
  refine RemainderLocal.Vg_transport G.transportNL (g : ℂ) Y (Y.image G.cellMap) hO hA
    ((filterBridge _ _ _ _ _ fun _ => Iff.rfl).trans ((stepCubesEquiv hmM hm hvd hdN hdN' hsm2 hsm2' Y hY).trans
      (filterBridge _ _ _ _ _ fun _ => Iff.rfl))) (fun k B hB => ?_) (fun k => ?_)
    ((filterBridge₂ _ _ _ _ _ _ _).trans ((ySitesEquiv hmM hmn hmn'' hvd hsm hsm' hO2 Y hreg hYL).trans
      (filterBridge₂ _ _ _ _ _ _ _))) (fun y B hB => ?_) (fun y => ?_)
  · obtain ⟨k, hk⟩ := k
    have hk' := (mem_filter_inst _ hk).2
    exact hstep k hk' B hB
  · obtain ⟨k, hk⟩ := k
    have hk' := (mem_filter_inst _ hk).2
    exact htan k hk'
  · obtain ⟨y, hy⟩ := y
    have h1' := mem_filter_inst _ hy
    have h2 := mem_filter_inst _ h1'.1
    exact gaugeY_term_transport hmM hmn hmn'' hvd hsm hsm' hO2 Y hreg hYL cset bset cset' bset' hbset hcset hRn hRn'
      h1 hDP rM g Φ Φ' hUτ ⟨y, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.2⟩, h1'.2⟩⟩ B
  · exact hGan _ (mem_filter_inst _ ((mem_filter_inst _ (((filterBridge₂ _ _ _ _ _ _ _).trans
      ((ySitesEquiv hmM hmn hmn'' hvd hsm hsm' hO2 Y hreg hYL).trans (filterBridge₂ _ _ _ _ _ _ _))) y).2).1)).2
      (mem_filter_inst _ (((filterBridge₂ _ _ _ _ _ _ _).trans
      ((ySitesEquiv hmM hmn hmn'' hvd hsm hsm' hO2 Y hreg hYL).trans (filterBridge₂ _ _ _ _ _ _ _))) y).2).2


/-- **The first three terms of the potential at a pair are carried by a grid map**, with the analytic inputs of the
second setting discharged (see the module documentation). -/
theorem VpairQ_three_grid (hG : GG.LieInput) (hGc : IsClosed GG.mats) (hN : 1 ≤ N)
    (h28 : 28 ≤ 2 * hS G.S' + 1) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
    (ωH : IH → RWalk G.hD RW)
    (KH : IH → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ω0 : I0 → RWalk G.hD RW)
    (K0 : I0 → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωT : IT → RWalk G.hD RW)
    (KT : IT → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωH' : IH' → RWalk G.hD' RW)
    (KH' : IH' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ω0' : I0' → RWalk G.hD' RW)
    (K0' : I0' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ωT' : IT' → RWalk G.hD' RW)
    (KT' : IT' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    (hFH : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωH KH ωH' KH')
    (hF0 : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω0 K0 ω0' K0')
    (hFT : FamTransport G.τ G.hk (G.transportSrcL G.X) (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      ωT KT ωT' KT')
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hXcell : ∀ x ∈ G.X, ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n),
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c → crd G.T 0 c ∈ G.X)
    (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM) (hTM : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT)
    (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hTM' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
    {c₄ κ κ' Bc a₅ : ℝ} (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' Bc)
    {κp βp Bp δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κp)
    (hPF : ∀ Yc, PFConclusions hG G.S.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (hPF' : ∀ Yc, PFConclusions hG G.S'.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH' KH' ω0' K0' ωT' KT' c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
        (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
          ((μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (rM g : ℝ) (hrM : 0 < rM)
    (hc₁₂ : 0 < c₁₂)
    -- the inputs of `lem:remainder-local`(ii) in the second setting
    (hlev' : ∀ l, 4 * hS G.S' + 4 ≤ MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k l) (hR8' : 8 ≤ G.S'.R)
    (h𝔔' : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆
      QSmall GG (vgHoloConst GG hGc hN (hS G.S') h28 rM hrM) 9 q)
    (hloc' : IsLocalDomains GG (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp))
    (hcO' : ∀ c ∈ cset', c ∈ cO G.S' G.n)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hv : LieCQuad GG v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hv' : LieCQuad GG v') (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    (hΦ : G.QuadCorr (Quad.move U v) (Quad.move U' v'))
    {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
      3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
    (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S)) (T' : Finset (OldTerm G.S')) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (hT' : ∀ τ, τ ∈ T' ↔ τ.Mem OD')
    (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S')
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
    (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)) (hXX : fineSet G.T X ⊆ G.X)
      (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X)) (p : PairOn (N := N) G.T X),
      E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
    (β β' : ℕ → ℝ) (hβ : ∀ j, β' j = β j)
    (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
    (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
    (hc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Form1 N (SequenceAverages.N0 G.S))
    (Θc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Form1 N (SequenceAverages.N0 G.S'))
    (Θc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    {Zq : Set (Tor (ellT G.T.L G.T.mT))} {Zq' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZq : fineSet G.T Zq ⊆ G.X)
    (hZq' : G.τ.map '' fineSet G.T Zq = fineSet G.T' Zq') (q : PairOn (N := N) G.T Zq)
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
    (hDP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((28 * hS G.S + 7 : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    {O : Set (Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))} (hO : O ∈ 𝓝 0) (hA : A ∈ O)
    -- the inputs at the constituents of the first two kinds
    (h𝔟K : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (h𝔟K' : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T')
        (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))))
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL A))) ≤ c₁₂)
    (hKan₁ : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), (∀ j z i, k ≠ Sum.inl (OldTerm.pair j z, i)) →
      ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A p))
    (hKan₁' : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), (∀ j z i, k ≠ Sum.inl (OldTerm.pair j z, i)) →
      ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
          cset' bset' rM g (Quad.move U' v') (G.transportNL A) p))
    (hinK : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), ∀ w ∈ openPoly (Real.exp κp),
      G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
        cset bset rM g (Quad.move U v) (Quad.move U' v') A (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
        (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
        (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
        (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm)))))
    -- the inputs at the cubes of the step, at the functions `B ∈ O`
    (h𝔟S : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) B)) ≤ c₁₂)
    (h𝔟S' : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T')
        (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)))))
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL B))) ≤ c₁₂)
    (hinS : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, ∀ w ∈ openPoly (Real.exp κp),
      G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
        cset bset rM g (Quad.move U v) (Quad.move U' v') B (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))
        (extendParam (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))) (restrLift (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) (extendSig (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) w)))
        (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))))
        (extendParam (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)))) (restrLift (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) (extendSig (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) (w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good k (stepFwd hmM hvd hdN hdN' Y hR.good k hk) hk (stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN' (natLt_of_eleven (by norm_num) (hsm11_of G hTM))
        (natLt_of_eleven (by norm_num) (hsm11_of' G hmM hTM')) Y hR.good k hk)).symm))))) :
    VgQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' cset' bset' rM g (yUnion G.S' G.n)
        (Quad.move U' v') (Y.image G.cellMap) (G.transportNL A) +
      VJQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (rUnion G.S' G.n) (Quad.move U' v') (Y.image G.cellMap)
        (G.transportNL A) +
      ∑ k' ∈ (consK12 OD' T').filter (fun k' => consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k' ⊆ Y.image G.cellMap),
        consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
          (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') cset' bset' rM g (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k')
          (Y.image G.cellMap \ consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') (G.transportNL A) =
    VgQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn cset bset rM g (yUnion G.S G.n)
        (Quad.move U v) Y A +
      VJQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (rUnion G.S G.n) (Quad.move U v) Y A +
      ∑ k ∈ (consK12 OD T).filter (fun k => consCc G.S G.n G.mw G.hmw G.hC hmn k ⊆ Y),
        consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)
          cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k) A := by
  have hsm := hsm11_of G hTM
  have hsm' := hsm11_of' G hmM hTM'
  have hsmw := G.hsm_of hsz hTM
  have hsmw' : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T' := by
    rw [mul_assoc]; exact G.hsm_of' hsz' hTM'
  have hY := hR.good
  have hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k := by rw [← hmM]; exact hmn'
  have h1 : 1 ≤ hS G.T := G.hS_pos
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by linarith only [hsm, hP0]
  have hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hsm', hP0]
  have hadmQ' := admissible_cells_push hmM hmn hR hsmP hsmP' hsmw hsmw' hΦ hadmQ
  have hsm3 : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T := natLt_of_eleven (by norm_num) hsm
  have hsm3' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T' := natLt_of_eleven (by norm_num) hsm'
  have hreg : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X := fun c hc w hw => hR.deep c hc w fun i => by linarith only [hw i, hP0]
  have hUτ : ∀ x ∈ G.X, ∀ μ, (Quad.move U' v').U μ (G.τ.map x) = (Quad.move U v).U μ x :=
    fun x hx μ => (hΦ x hx).1 μ
  have hDP24 : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((24 * hS G.S + 6 : ℕ) : ℤ) ≤
      2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
    have hQ0 : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := Int.natCast_nonneg _
    have hle : ((24 * hS G.S + 6 : ℕ) : ℤ) ≤ ((28 * hS G.S + 7 : ℕ) : ℤ) := by
      have : 24 * hS G.S + 6 ≤ 28 * hS G.S + 7 := by omega
      exact_mod_cast this
    exact (mul_le_mul_of_nonneg_left hle hQ0).trans hDP
  -- the radii of the rows: `D = 17h + 4`, the boxes of `base_props`
  have hST : hS G.T = hS G.S := rfl
  have hQ0 : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := Int.natCast_nonneg _
  have hT0 : (0 : ℤ) ≤ ((hS G.T : ℕ) : ℤ) := Int.natCast_nonneg _
  have hDP' : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (28 * ((hS G.T : ℕ) : ℤ) + 7) ≤
      2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
    have e : ((28 * hS G.S + 7 : ℕ) : ℤ) = 28 * ((hS G.T : ℕ) : ℤ) + 7 := by rw [hST]; push_cast; ring
    rw [← e]; exact hDP
  have h6 : 2 * (3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast hsm3
  have h6' : 2 * (3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by
    exact_mod_cast hsm3'
  have hQh : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) :=
    (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by
    linarith only [hQh, h6, hP0]
  have hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hQh, h6', hP0]
  have hQD : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ) ≤
      2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
    have e : (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ) = 17 * ((hS G.T : ℕ) : ℤ) + 4 := by rw [hST]; push_cast; ring
    rw [e]; exact (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ)) <
      (SequenceAverages.N0 G.T : ℤ) := by linarith only [hQD, h6, hP0]
  have hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ)) <
      (SequenceAverages.N0 G.T' : ℤ) := by linarith only [hQD, h6', hP0]
  have hrowsY := rowsY_of_region hR hUτ hDP hsm3 hsm3'
  -- the inputs of `lem:remainder-local`(ii) in the second setting
  have hcH := Classical.choose_spec (cubeTQ_analyticAt_zero GG hGc hN (hS G.S') h28 rM hrM)
  have hgH := Classical.choose_spec (gaugeYW_analyticAt_zero GG hGc hN (hS G.S') h28 rM hrM)
  have hR2' : 2 * G.S'.L ≤ G.T'.R := by
    have h : 12 * G.S'.L ≤ G.T'.R := G.hR'
    omega
  have hRM' : 2 * (G.S'.L : ℝ) ≤ ((G.T'.R * G.S'.L ^ G.mw : ℕ) : ℝ) := by
    have hp : 1 ≤ G.S'.L ^ G.mw := Nat.one_le_pow _ _ G.S'.Lpos
    have h2 : 2 * G.S'.L ≤ G.T'.R * G.S'.L ^ G.mw := by
      have := Nat.mul_le_mul_left G.T'.R hp
      omega
    exact_mod_cast h2
  have hML' : G.S'.L ^ 3 ≤ G.S'.L ^ G.mw := Nat.pow_le_pow_right G.S'.Lpos (by have := G.hmw4; omega)
  have h22' : 22 * G.S'.L ^ G.mw < G.S'.L ^ G.S'.mM := by
    have h := G.hMw'
    have h1' : G.S'.L ^ G.mw ≤ G.S'.L ^ (G.mw + 1) := Nat.pow_le_pow_right G.S'.Lpos (by omega)
    have h0 : 0 < G.S'.L ^ G.mw := pow_pos G.S'.Lpos _
    omega
  have h𝔔c : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆
      QSmall GG (Classical.choose (cubeTQ_analyticAt_zero GG hGc hN (hS G.S') h28 rM hrM)) 9 q :=
    fun q _ hx => qSmall_mono_c (min_le_left _ _) (h𝔔' q hx)
  have h𝔔g : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆
      QSmall GG (Classical.choose (gaugeYW_analyticAt_zero GG hGc hN (hS G.S') h28 rM hrM)) 9 q :=
    fun q _ hx => qSmall_mono_c (min_le_right _ _) (h𝔔' q hx)
  have htan := fun k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y) =>
    hcH.2 G.S' rfl G.hn' G.mw G.hmw' G.hC' G.hD' hlev' hR2' hRM' hML' hR8' hG h𝔔c hloc' (hPF')
      hκ hc₁₂ hmn' U' v' hv' hs' cset' bset' hcO' g (Y.image G.cellMap) (stepFwd hmM hvd hdN hdN' Y hR.good k hk)
      (by
        unfold stepCellsW
        rw [stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN' (natLt_of_eleven (by norm_num) hsm)
          (natLt_of_eleven (by norm_num) hsm') Y hR.good k hk]
        exact Finset.image_subset_image hk) hadmQ'
  have hGan := fun y' (hy : RetainedGauge.levelPoint G.S' (G.n + 1) y' ∈ G.S'.Γ (G.n + 1))
      (hyY : yUnion G.S' G.n y' = Y.image G.cellMap) =>
    hgH.2 G.S' rfl G.hn' G.mw G.hmw' G.hC' G.hD' hlev' hR2' hRM' hML' hR8' h22' _ h𝔔g U' v' cset' bset' hcO' y' hy
      _ hyY hadmQ' g
  -- the functions of the constituents are holomorphic at the fields
  have hKan : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y),
      ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A p) := by
    intro k hk p hp
    rcases k with ⟨⟨j, X, z⟩ | ⟨j, z⟩, i⟩ | c
    · exact hKan₁ _ hk (fun j' z' i' e => by cases e) p hp
    · exact consKfP_pair_analyticAt hG Q OD E β cZ _ _ hc Θc j z i _
    · exact absurd (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1 (not_inr_mem_consK12 OD T c)
  have hKan' : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y),
      ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
          cset' bset' rM g (Quad.move U' v') (G.transportNL A) p) := by
    intro k hk p hp
    rcases k with ⟨⟨j, X, z⟩ | ⟨j, z⟩, i⟩ | c
    · exact hKan₁' _ hk (fun j' z' i' e => by cases e) p hp
    · exact consKfP_pair_analyticAt hG Q' OD' E' β' cZ' _ _ hc' Θc' j (G.τ.map z) _ _
    · exact absurd (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1 (not_inr_mem_consK12 OD T c)
  -- `𝐕_g`
  have hVg := VgQ_transport_Y hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hmM hmn hmn' hvd hdN hdN' hsm3 hsm3'
    hO2 Y hreg hR.lat hY cset bset cset' bset' hbset hcset hRn hRn' h1 hDP rM g (Quad.move U v) (Quad.move U' v') hUτ
    hO hA (fun k hk B hB => stepTerm_grid hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN'
      hmn hmn' hXcell hsmw ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset hsN hsN' rM g hRn hRn' (17 * hS G.S + 4) le_rfl hsD hsD'
      U v hv hs U' v' hv' hs' hΦ hY hR.deepP hsmP hsmP' hR.marg11 hrowsY hadmQ hadmQ' hadm𝔔 (h3s G.n le_rfl)
      (Nat.le_of_succ_le G.hjk) (natLt_of_eleven (by norm_num) hsm) (natLt_of_eleven (by norm_num) hsm') B k hk
      (h𝔟S k hk B hB) (h𝔟S' k hk B hB) (hinS k hk B hB)) htan hGan
  -- `𝐕_J`
  have hVJ := VJQ_transport hG hmM hmn hab' hvd hsm3 hsm3' Y hreg hR.lat cset bset cset' bset' hbset hcset hRn hRn'
    h1 hDP24 rM g (Quad.move U v) (Quad.move U' v') hUτ A
  -- the constituents of the first two kinds
  have hK₁ := sum_consK12_F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y
    (fun k => consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn
      (consCc G.S G.n G.mw G.hmw G.hC hmn k) cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k)
      (Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k) A) fun k hk =>
    consTQ_zero G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn _ cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k)
      (consKfP_eq_zero hG Q OD E β cZ _ _ hc Θc k hk) _ A
  have hK₂ := sum_consK12_F12 G.S' G.n G.mw G.hmw' G.hC' hmn' OD' T' (Y.image G.cellMap)
    (fun k' => consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
      (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') cset' bset' rM g (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k')
      (Y.image G.cellMap \ consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') (G.transportNL A)) fun k hk =>
    consTQ_zero G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' _ cset' bset' rM g
      (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k) (consKfP_eq_zero hG Q' OD' E' β' cZ' _ _ hc' Θc' k hk) _ (G.transportNL A)
  have hK := K12_sum_transport hmM hvd hdN hdN' hmn hab' hMs hMs' hsm hsm' h3s hmn' hR OD OD' hNt T T' hT hT'
    (fun k σ => consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn
      (consCc G.S G.n G.mw G.hmw G.hC hmn k) cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) σ A)
    (fun k' σ => consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
      (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') cset' bset' rM g (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k') σ (G.transportNL A))
    fun k hk => consTerm_F12 hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN' hmn hmn'
      hXcell hsmw ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset hsN hsN' rM g hRn hRn' (17 * hS G.S + 4) le_rfl hsD hsD' U v hv hs
      U' v' hv' hs' hΦ hR hrowsY hadmQ hadmQ' hadm𝔔 hab' hMs hMs' hsm hsm' h3s OD OD' hNt T T' hT hT' Q Q' E E'
      hE β β' hβ cZ cZ' hc Θc hc' Θc' hZq hZq' q A hk (h𝔟K k hk) (h𝔟K' k hk) (hKan k hk) (hKan' k hk) (hinK k hk)
  rw [hVg, hVJ, hK₂, hK, hK₁]

/-- **`VpairQ_three_grid` with the quadruples corresponding on a region `R`** containing the boxes of the radius
`4` about the fine sites of the cells of `Y` (`hRY`): the comparison reads the forms of the quadruples only there. -/
theorem VpairQ_three_gridR (hG : GG.LieInput) (hGc : IsClosed GG.mats) (hN : 1 ≤ N)
    (h28 : 28 ≤ 2 * hS G.S' + 1) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
    (ωH : IH → RWalk G.hD RW)
    (KH : IH → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ω0 : I0 → RWalk G.hD RW)
    (K0 : I0 → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωT : IT → RWalk G.hD RW)
    (KT : IT → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωH' : IH' → RWalk G.hD' RW)
    (KH' : IH' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ω0' : I0' → RWalk G.hD' RW)
    (K0' : I0' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ωT' : IT' → RWalk G.hD' RW)
    (KT' : IT' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    (hFH : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωH KH ωH' KH')
    (hF0 : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω0 K0 ω0' K0')
    (hFT : FamTransport G.τ G.hk (G.transportSrcL G.X) (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      ωT KT ωT' KT')
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hXcell : ∀ x ∈ G.X, ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n),
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c → crd G.T 0 c ∈ G.X)
    (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM) (hTM : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT)
    (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hTM' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
    {c₄ κ κ' Bc a₅ : ℝ} (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' Bc)
    {κp βp Bp δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κp)
    (hPF : ∀ Yc, PFConclusions hG G.S.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (hPF' : ∀ Yc, PFConclusions hG G.S'.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH' KH' ω0' K0' ωT' KT' c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
        (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
          ((μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (rM g : ℝ) (hrM : 0 < rM)
    (hc₁₂ : 0 < c₁₂)
    -- the inputs of `lem:remainder-local`(ii) in the second setting
    (hlev' : ∀ l, 4 * hS G.S' + 4 ≤ MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k l) (hR8' : 8 ≤ G.S'.R)
    (h𝔔' : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆
      QSmall GG (vgHoloConst GG hGc hN (hS G.S') h28 rM hrM) 9 q)
    (hloc' : IsLocalDomains GG (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp))
    (hcO' : ∀ c ∈ cset', c ∈ cO G.S' G.n)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hv : LieCQuad GG v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hv' : LieCQuad GG v') (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    {R : Set (Site (SequenceAverages.N0 G.T))} (hΦ : G.QuadCorrR R (Quad.move U v) (Quad.move U' v'))
    {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (hRY : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c →
      ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ R)
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
      3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
    (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S)) (T' : Finset (OldTerm G.S')) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (hT' : ∀ τ, τ ∈ T' ↔ τ.Mem OD')
    (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S')
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
    (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)) (hXX : fineSet G.T X ⊆ G.X)
      (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X)) (p : PairOn (N := N) G.T X),
      E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
    (β β' : ℕ → ℝ) (hβ : ∀ j, β' j = β j)
    (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
    (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
    (hc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Form1 N (SequenceAverages.N0 G.S))
    (Θc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Form1 N (SequenceAverages.N0 G.S'))
    (Θc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    {Zq : Set (Tor (ellT G.T.L G.T.mT))} {Zq' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZq : fineSet G.T Zq ⊆ G.X)
    (hZq' : G.τ.map '' fineSet G.T Zq = fineSet G.T' Zq') (q : PairOn (N := N) G.T Zq)
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
    (hDP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((28 * hS G.S + 7 : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    {O : Set (Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))} (hO : O ∈ 𝓝 0) (hA : A ∈ O)
    -- the inputs at the constituents of the first two kinds
    (h𝔟K : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (h𝔟K' : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T')
        (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))))
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL A))) ≤ c₁₂)
    (hKan₁ : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), (∀ j z i, k ≠ Sum.inl (OldTerm.pair j z, i)) →
      ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A p))
    (hKan₁' : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), (∀ j z i, k ≠ Sum.inl (OldTerm.pair j z, i)) →
      ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
          cset' bset' rM g (Quad.move U' v') (G.transportNL A) p))
    (hinK : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), ∀ w ∈ openPoly (Real.exp κp),
      G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
        cset bset rM g (Quad.move U v) (Quad.move U' v') A (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
        (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
        (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
        (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm)))))
    -- the inputs at the cubes of the step, at the functions `B ∈ O`
    (h𝔟S : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) B)) ≤ c₁₂)
    (h𝔟S' : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T')
        (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)))))
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL B))) ≤ c₁₂)
    (hinS : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, ∀ w ∈ openPoly (Real.exp κp),
      G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
        cset bset rM g (Quad.move U v) (Quad.move U' v') B (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))
        (extendParam (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))) (restrLift (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) (extendSig (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) w)))
        (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))))
        (extendParam (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)))) (restrLift (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) (extendSig (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) (w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good k (stepFwd hmM hvd hdN hdN' Y hR.good k hk) hk (stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN' (natLt_of_eleven (by norm_num) (hsm11_of G hTM))
        (natLt_of_eleven (by norm_num) (hsm11_of' G hmM hTM')) Y hR.good k hk)).symm))))) :
    VgQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' cset' bset' rM g (yUnion G.S' G.n)
        (Quad.move U' v') (Y.image G.cellMap) (G.transportNL A) +
      VJQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (rUnion G.S' G.n) (Quad.move U' v') (Y.image G.cellMap)
        (G.transportNL A) +
      ∑ k' ∈ (consK12 OD' T').filter (fun k' => consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k' ⊆ Y.image G.cellMap),
        consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
          (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') cset' bset' rM g (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k')
          (Y.image G.cellMap \ consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') (G.transportNL A) =
    VgQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn cset bset rM g (yUnion G.S G.n)
        (Quad.move U v) Y A +
      VJQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (rUnion G.S G.n) (Quad.move U v) Y A +
      ∑ k ∈ (consK12 OD T).filter (fun k => consCc G.S G.n G.mw G.hmw G.hC hmn k ⊆ Y),
        consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)
          cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k) A := by
  have hsm := hsm11_of G hTM
  have hsm' := hsm11_of' G hmM hTM'
  have hsmw := G.hsm_of hsz hTM
  have hsmw' : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T' := by
    rw [mul_assoc]; exact G.hsm_of' hsz' hTM'
  have hY := hR.good
  have hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k := by rw [← hmM]; exact hmn'
  have h1 : 1 ≤ hS G.T := G.hS_pos
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by linarith only [hsm, hP0]
  have hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hsm', hP0]
  have hYR : G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆ R := fun x hx => by
    have := hRY x hx 0 (fun i => by simp); rwa [ofs_zero] at this
  have hadmQ' := admissible_cells_pushR hmM hmn hR hsmP hsmP' hsmw hsmw' hΦ hYR hadmQ
  have hsm3 : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T := natLt_of_eleven (by norm_num) hsm
  have hsm3' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T' := natLt_of_eleven (by norm_num) hsm'
  have hreg : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X := fun c hc w hw => hR.deep c hc w fun i => by linarith only [hw i, hP0]
  have hUτ : ∀ x ∈ G.X, ∀ μ, (Quad.move U' v').U μ (G.τ.map x) = (Quad.move U v).U μ x :=
    fun x hx μ => (hΦ x hx).1 μ
  have hDP24 : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((24 * hS G.S + 6 : ℕ) : ℤ) ≤
      2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
    have hQ0 : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := Int.natCast_nonneg _
    have hle : ((24 * hS G.S + 6 : ℕ) : ℤ) ≤ ((28 * hS G.S + 7 : ℕ) : ℤ) := by
      have : 24 * hS G.S + 6 ≤ 28 * hS G.S + 7 := by omega
      exact_mod_cast this
    exact (mul_le_mul_of_nonneg_left hle hQ0).trans hDP
  -- the radii of the rows: `D = 17h + 4`, the boxes of `base_props`
  have hST : hS G.T = hS G.S := rfl
  have hQ0 : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := Int.natCast_nonneg _
  have hT0 : (0 : ℤ) ≤ ((hS G.T : ℕ) : ℤ) := Int.natCast_nonneg _
  have hDP' : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (28 * ((hS G.T : ℕ) : ℤ) + 7) ≤
      2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
    have e : ((28 * hS G.S + 7 : ℕ) : ℤ) = 28 * ((hS G.T : ℕ) : ℤ) + 7 := by rw [hST]; push_cast; ring
    rw [← e]; exact hDP
  have h6 : 2 * (3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast hsm3
  have h6' : 2 * (3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by
    exact_mod_cast hsm3'
  have hQh : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) :=
    (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by
    linarith only [hQh, h6, hP0]
  have hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hQh, h6', hP0]
  have hQD : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ) ≤
      2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
    have e : (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ) = 17 * ((hS G.T : ℕ) : ℤ) + 4 := by rw [hST]; push_cast; ring
    rw [e]; exact (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ)) <
      (SequenceAverages.N0 G.T : ℤ) := by linarith only [hQD, h6, hP0]
  have hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ)) <
      (SequenceAverages.N0 G.T' : ℤ) := by linarith only [hQD, h6', hP0]
  have hrowsY := rowsY_of_region hR hUτ hDP hsm3 hsm3'
  -- the inputs of `lem:remainder-local`(ii) in the second setting
  have hcH := Classical.choose_spec (cubeTQ_analyticAt_zero GG hGc hN (hS G.S') h28 rM hrM)
  have hgH := Classical.choose_spec (gaugeYW_analyticAt_zero GG hGc hN (hS G.S') h28 rM hrM)
  have hR2' : 2 * G.S'.L ≤ G.T'.R := by
    have h : 12 * G.S'.L ≤ G.T'.R := G.hR'
    omega
  have hRM' : 2 * (G.S'.L : ℝ) ≤ ((G.T'.R * G.S'.L ^ G.mw : ℕ) : ℝ) := by
    have hp : 1 ≤ G.S'.L ^ G.mw := Nat.one_le_pow _ _ G.S'.Lpos
    have h2 : 2 * G.S'.L ≤ G.T'.R * G.S'.L ^ G.mw := by
      have := Nat.mul_le_mul_left G.T'.R hp
      omega
    exact_mod_cast h2
  have hML' : G.S'.L ^ 3 ≤ G.S'.L ^ G.mw := Nat.pow_le_pow_right G.S'.Lpos (by have := G.hmw4; omega)
  have h22' : 22 * G.S'.L ^ G.mw < G.S'.L ^ G.S'.mM := by
    have h := G.hMw'
    have h1' : G.S'.L ^ G.mw ≤ G.S'.L ^ (G.mw + 1) := Nat.pow_le_pow_right G.S'.Lpos (by omega)
    have h0 : 0 < G.S'.L ^ G.mw := pow_pos G.S'.Lpos _
    omega
  have h𝔔c : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆
      QSmall GG (Classical.choose (cubeTQ_analyticAt_zero GG hGc hN (hS G.S') h28 rM hrM)) 9 q :=
    fun q _ hx => qSmall_mono_c (min_le_left _ _) (h𝔔' q hx)
  have h𝔔g : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆
      QSmall GG (Classical.choose (gaugeYW_analyticAt_zero GG hGc hN (hS G.S') h28 rM hrM)) 9 q :=
    fun q _ hx => qSmall_mono_c (min_le_right _ _) (h𝔔' q hx)
  have htan := fun k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y) =>
    hcH.2 G.S' rfl G.hn' G.mw G.hmw' G.hC' G.hD' hlev' hR2' hRM' hML' hR8' hG h𝔔c hloc' (hPF')
      hκ hc₁₂ hmn' U' v' hv' hs' cset' bset' hcO' g (Y.image G.cellMap) (stepFwd hmM hvd hdN hdN' Y hR.good k hk)
      (by
        unfold stepCellsW
        rw [stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN' (natLt_of_eleven (by norm_num) hsm)
          (natLt_of_eleven (by norm_num) hsm') Y hR.good k hk]
        exact Finset.image_subset_image hk) hadmQ'
  have hGan := fun y' (hy : RetainedGauge.levelPoint G.S' (G.n + 1) y' ∈ G.S'.Γ (G.n + 1))
      (hyY : yUnion G.S' G.n y' = Y.image G.cellMap) =>
    hgH.2 G.S' rfl G.hn' G.mw G.hmw' G.hC' G.hD' hlev' hR2' hRM' hML' hR8' h22' _ h𝔔g U' v' cset' bset' hcO' y' hy
      _ hyY hadmQ' g
  -- the functions of the constituents are holomorphic at the fields
  have hKan : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y),
      ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A p) := by
    intro k hk p hp
    rcases k with ⟨⟨j, X, z⟩ | ⟨j, z⟩, i⟩ | c
    · exact hKan₁ _ hk (fun j' z' i' e => by cases e) p hp
    · exact consKfP_pair_analyticAt hG Q OD E β cZ _ _ hc Θc j z i _
    · exact absurd (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1 (not_inr_mem_consK12 OD T c)
  have hKan' : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y),
      ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
          cset' bset' rM g (Quad.move U' v') (G.transportNL A) p) := by
    intro k hk p hp
    rcases k with ⟨⟨j, X, z⟩ | ⟨j, z⟩, i⟩ | c
    · exact hKan₁' _ hk (fun j' z' i' e => by cases e) p hp
    · exact consKfP_pair_analyticAt hG Q' OD' E' β' cZ' _ _ hc' Θc' j (G.τ.map z) _ _
    · exact absurd (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1 (not_inr_mem_consK12 OD T c)
  -- `𝐕_g`
  have hVg := VgQ_transport_Y hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hmM hmn hmn' hvd hdN hdN' hsm3 hsm3'
    hO2 Y hreg hR.lat hY cset bset cset' bset' hbset hcset hRn hRn' h1 hDP rM g (Quad.move U v) (Quad.move U' v') hUτ
    hO hA (fun k hk B hB => stepTerm_gridR hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN'
      hmn hmn' hXcell hsmw ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset hsN hsN' rM g hRn hRn' (17 * hS G.S + 4) le_rfl hsD hsD'
      U v hv hs U' v' hv' hs' hΦ hY hR.deepP hsmP hsmP' hR.marg11 hrowsY hRY hadmQ hadmQ' hadm𝔔 (h3s G.n le_rfl)
      (Nat.le_of_succ_le G.hjk) (natLt_of_eleven (by norm_num) hsm) (natLt_of_eleven (by norm_num) hsm') B k hk
      (h𝔟S k hk B hB) (h𝔟S' k hk B hB) (hinS k hk B hB)) htan hGan
  -- `𝐕_J`
  have hVJ := VJQ_transport hG hmM hmn hab' hvd hsm3 hsm3' Y hreg hR.lat cset bset cset' bset' hbset hcset hRn hRn'
    h1 hDP24 rM g (Quad.move U v) (Quad.move U' v') hUτ A
  -- the constituents of the first two kinds
  have hK₁ := sum_consK12_F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y
    (fun k => consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn
      (consCc G.S G.n G.mw G.hmw G.hC hmn k) cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k)
      (Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k) A) fun k hk =>
    consTQ_zero G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn _ cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k)
      (consKfP_eq_zero hG Q OD E β cZ _ _ hc Θc k hk) _ A
  have hK₂ := sum_consK12_F12 G.S' G.n G.mw G.hmw' G.hC' hmn' OD' T' (Y.image G.cellMap)
    (fun k' => consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
      (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') cset' bset' rM g (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k')
      (Y.image G.cellMap \ consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') (G.transportNL A)) fun k hk =>
    consTQ_zero G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' _ cset' bset' rM g
      (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k) (consKfP_eq_zero hG Q' OD' E' β' cZ' _ _ hc' Θc' k hk) _ (G.transportNL A)
  have hK := K12_sum_transport hmM hvd hdN hdN' hmn hab' hMs hMs' hsm hsm' h3s hmn' hR OD OD' hNt T T' hT hT'
    (fun k σ => consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn
      (consCc G.S G.n G.mw G.hmw G.hC hmn k) cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) σ A)
    (fun k' σ => consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
      (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') cset' bset' rM g (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k') σ (G.transportNL A))
    fun k hk => consTerm_F12R hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN' hmn hmn'
      hXcell hsmw ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset hsN hsN' rM g hRn hRn' (17 * hS G.S + 4) le_rfl hsD hsD' U v hv hs
      U' v' hv' hs' hΦ hR hrowsY hRY hadmQ hadmQ' hadm𝔔 hab' hMs hMs' hsm hsm' h3s OD OD' hNt T T' hT hT' Q Q' E E'
      hE β β' hβ cZ cZ' hc Θc hc' Θc' hZq hZq' q A hk (h𝔟K k hk) (h𝔟K' k hk) (hKan k hk) (hKan' k hk) (hinK k hk)
  rw [hVg, hVJ, hK₂, hK, hK₁]

end WGrid
end GridMaps
end CoreLean
