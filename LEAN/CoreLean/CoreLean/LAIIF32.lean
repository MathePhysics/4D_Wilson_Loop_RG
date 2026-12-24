module

public import CoreLean.LP4p
public import CoreLean.LACubeStep2
public import CoreLean.LAIIF31

@[expose] public section

/-! # The transports of the charts of corresponding representatives

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "so the critical pair and the transports `T` are
carried". The transports of a chart are `T(x) = w_B(x)⁻¹W(y, x)` with `W(y, x)` the transport of the configuration of the
pair along the chain of the block of `x` in the sequence localised to the support `Y` (`def:layer-pair`(ii)). For the
charts of a representative of `q` and of the transported representative of `τ_*q`, `W'(y', τx) = W(y, x)` at every fine
site `x` of `X̂`:
* at the sites of `Y` the boxes of the radius `R = 4L^{n+2}` about `x` lie in `X̂` (`YRegion.deep2`, `cubeR_le_P`), the
  configurations of the pairs correspond on `X̂` (`pairConfig_push`), and the domains of the minimal sequences of `Y` and
  of `τ(Y)` correspond (`minimal_geometry_centre`), so `blockChainTransport_map` applies;
* off `Y` the block of `x` has the layer `0`, the domains `Ω_j`, `j ⩾ 1`, of the minimal sequence lying in `Y`
  (`Δy_subset_Ω_of_det`), and `W = id`; the same holds at `τx` off `τ(Y)`.
Hence the transports `T_t = w_t⁻¹W'` with `w_t = unitT w_B` satisfy `T_t(τx) = T(x)` on `X̂` (`chartTransport_grid`).
* `blockChainTransport_seq_eq`, `blockChainTransport_eq_one_of_not_mem`, `minimalSeq_Ω_sub`, `ups_of_map`,
  `chartTransport_grid`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `W(y, x)` along an equation of sequences. -/
lemma blockChainTransport_seq_eq {T₁ T₂ : SeqDom} (h : T₁ = T₂) (V₁ : Config N (SequenceAverages.N0 T₁))
    (V₂ : Config N (SequenceAverages.N0 T₂)) (hV : HEq V₁ V₂) (x₁ : Site (SequenceAverages.N0 T₁))
    (x₂ : Site (SequenceAverages.N0 T₂)) (hx : HEq x₁ x₂) :
    blockChainTransport T₁ V₁ x₁ = blockChainTransport T₂ V₂ x₂ := by
  subst h
  subst hV
  subst hx
  rfl

/-- **`W(y, x) = id` off a set containing the domains `Ω_j`, `j ⩾ 1`**: the block of `x` has the layer `0`. -/
lemma blockChainTransport_eq_one_of_not_mem (T : SeqDom) (W : Set (Tor (ellT T.L T.mT)))
    (hW : ∀ j, 1 ≤ j → T.Ω j ⊆ W) (V : Config N (SequenceAverages.N0 T)) (x : Site (SequenceAverages.N0 T))
    (hx : T.ef x ∉ W) : blockChainTransport T V x = 1 := by
  have h0 : (determiningBlockOfFine T x).val.1 = 0 := by
    by_contra hne
    exact hx (hW _ (Nat.pos_of_ne_zero hne) (Δy_subset_Ω_of_det T _ (mem_determiningBlockOfFine T x)))
  have key : ∀ r (hr : 0 + r ≤ T.k), r = 0 →
      RetainedChainTransport.chainTransport T .mean V 0 x r hr = 1 := by
    rintro r hr rfl
    rfl
  exact key _ _ h0

/-- The domains `Ω_j`, `j ⩾ 1`, of the minimal sequence of `X` lie in `X`. -/
lemma minimalSeq_Ω_sub (S : SeqDom) (m₁ mc : ℕ) (X : Set (Tor (ellT S.L S.mT))) (n : ℕ) (hn : n ≤ S.k)
    (hmc : mc ≤ S.mT) : ∀ j, 1 ≤ j → (minimalSeq S m₁ mc X n hn hmc).Ω j ⊆ X := by
  intro j hj y hy
  by_cases hjn : j ≤ n
  · rw [minimalSeq_Ω hn hmc hjn] at hy
    exact minimalDomain_subset_X S m₁ mc X j hj hy
  · rw [minimalSeq_Ω_of_lt hn hmc (by omega)] at hy
    exact absurd hy (Set.notMem_empty _)

namespace WGrid

/-- The correspondence `T'(τx) = T(x)` on `X̂` at the fine sites of the sites of the level `n`. -/
lemma ups_of_map [NeZero N] {G : WGrid} {Tr : Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {Tr' : Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hTr : ∀ x ∈ G.X, Tr' (G.τ.map x) = Tr x) :
    ∀ z, upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
      Tr' (SFCov.ups (hS G.S') G.S'.mT G.S'.k G.n (G.τn z)) = Tr (SFCov.ups (hS G.S) G.S.mT G.S.k G.n z) := by
  intro z hz
  show Tr' (SFCov.ups (hS G.T') G.T'.mT G.T'.k G.n (G.τn z)) = Tr (SFCov.ups (hS G.T) G.T.mT G.T.k G.n z)
  rw [RetainedUnit.ups_eq_upTo, RetainedUnit.ups_eq_upTo, ← upN_eq_upTo, ← upN_eq_upTo, G.upN_τn hz]
  exact hTr _ hz

/-- **The transports of the charts are carried** (see the module documentation): `T_t(τx) = T(x)` at the fine sites `x`
of `X̂`, for `T_t = w_t⁻¹W'`, `w_t = unitT w_B`, `W' = w'_BT'`. -/
theorem chartTransport_grid [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput} {G : WGrid} (Q : PairSetting hG G.S)
    (Q' : PairSetting hG G.S') (hmM : G.S'.mM = G.S.mM) (hmc : Q.mc ≤ G.S.mM) (hmc' : Q'.mc ≤ G.S'.mM)
    (hRS : 27 ≤ G.S.R) (hRS' : 27 ≤ G.S'.R)
    (hQ' : Q' = Q.transport G.S' G.hL hmM (hmc.trans (hmM.symm.le.trans G.S'.mM_le)))
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hYR : YRegion G Y)
    (hYO : centreYc G.S G.n G.mw G.hmw G.hC Y ⊆ G.S.Ω (G.n + 1))
    (hYO' : centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap) ⊆ G.S'.Ω (G.n + 1))
    (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
    (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hSz : GridSizesA G G.S.mM Q.mc (G.n + 1) Q.P.m₁) (hMeshQ : G.S.L * Q.P.R₂ * G.S.L ^ Q.P.m₁ ≤ G.S.L ^ Q.mc)
    (hMQ : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM)
    {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZq : fineSet G.T Z ⊆ G.X)
    (hZq' : G.τ.map '' fineSet G.T Z = fineSet G.T' Z') (q : PairOn (N := N) G.T Z) {α₀ α₁ : ℝ}
    (c : SpaceChoice hG G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) q α₀ α₁)
    (c' : SpaceChoice hG G.S' G.n Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))
      (pairPush hZq hZq' q) α₀ α₁)
    (hgA : G.τ.σ = 1 ∨ AxGood (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc (centreYc G.S G.n G.mw G.hmw G.hC Y) (G.n + 1)
      G.hjk (hmc.trans G.S.mM_le)) Q.P.m₁ Q.m₁_le (retained_base_cells Q.m₁_le)) (pairConfig G.T q)) :
    ∀ x ∈ G.X, G.transT (G.unitT c.chart.wB) (fun y => c'.chart.wB y * RetainedUnit.chartTransport G.S' G.n G.mw G.hmw'
        G.hC' Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart y) (G.τ.map x) =
      RetainedUnit.chartTransport G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart x := by
  subst hQ'
  intro x hxX
  have hYX := ySites_X hYR.marg11
  have hcells := cells_image hmM hmn hYR.lat hYR.deepP hsmP hsmP'
  have hmcM1 : Q.mc + 1 ≤ G.S.mM := by
    by_contra hcon
    have h1 : G.S.L ^ G.S.mM ≤ G.S.L ^ Q.mc := Nat.pow_le_pow_right G.S.Lpos (by omega)
    have h2 : G.S.L ^ Q.mc < 2 * (27 + G.S.L) * G.S.L ^ Q.mc :=
      lt_mul_of_one_lt_left (pow_pos G.S.Lpos _) (by omega)
    exact lt_irrefl _ ((h2.trans_le hMQ).trans_le h1)
  have hm' : G.n + 1 ≤ G.T'.k := by rw [show G.T'.k = G.S'.k from rfl, G.hk]; exact G.hjk
  have hmcT : Q.mc ≤ G.T.mT := hmc.trans G.S.mM_le
  have hmcT' : Q.mc ≤ G.T'.mT := hmc.trans (hmM.symm.le.trans G.S'.mM_le)
  have hgeo := minimal_geometry_centre (m₁ := Q.P.m₁) (R₂ := Q.P.R₂) hmM hmn hYR hsmP hsmP' hvd hdN hdN' G.hjk hm'
    hmcT hmcT' hmcM1 hSz hMeshQ G.S.mM_le (hmM.symm.le.trans G.S'.mM_le)
  -- the sequences localised to `Y`, `τ(Y)` are the minimal sequences of `Y`, `τ(Y)`
  have e : localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS =
      minimalSeq G.T Q.P.m₁ Q.mc (centreYc G.S G.n G.mw G.hmw G.hC Y) (G.n + 1) G.hjk hmcT :=
    ((localisedSeq_of_subset G.S G.n G.hjk Q.P.m₁ Q.mc _ hmc hRS hYO).trans
      (localisedSeq_univ G.S G.n G.hjk Q.P.m₁ Q.mc _ hmc hRS)).trans
      (minimalSeq_walkSeq G.S G.n G.mw G.hmw G.hC Q.P.m₁ Q.mc (G.n + 1) _ G.hjk hmcT).symm
  have e' : localisedSeq G.S' Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) G.hn'
      hmc' hRS' = minimalSeq G.T' Q.P.m₁ Q.mc (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) (G.n + 1) hm'
        hmcT' :=
    ((localisedSeq_of_subset G.S' G.n hm' Q.P.m₁ Q.mc _ hmc' hRS' hYO').trans
      (localisedSeq_univ G.S' G.n hm' Q.P.m₁ Q.mc _ hmc' hRS')).trans
      (minimalSeq_walkSeq G.S' G.n G.mw G.hmw' G.hC' Q.P.m₁ Q.mc (G.n + 1) _ hm' hmcT').symm
  -- `W(y, x)` of the charts: the transports of the configurations of the pairs in the minimal sequences
  have hW : ∀ z, c.chart.wB z * RetainedUnit.chartTransport G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS
      (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart z = blockChainTransport (minimalSeq G.T Q.P.m₁ Q.mc
        (centreYc G.S G.n G.mw G.hmw G.hC Y) (G.n + 1) G.hjk hmcT) (pairConfig G.T q) z := by
    intro z
    refine (mul_inv_cancel_left _ _).trans ((reblock_blockChainTransport _ _ _ _ _).trans ?_)
    refine (blockChainTransport_congr_support (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1)
      (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) (centreYc G.S G.n G.mw G.hmw G.hC Y) ?_ _ (pairConfig G.T q)
      ?_ z).trans (blockChainTransport_seq_eq e (pairConfig G.T q) (pairConfig G.T q) HEq.rfl z z HEq.rfl)
    · intro j hj
      have hΩe : (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS).Ω j =
          (minimalSeq G.T Q.P.m₁ Q.mc (centreYc G.S G.n G.mw G.hmw G.hC Y) (G.n + 1) G.hjk hmcT).Ω j :=
        eq_of_heq (congr_arg_heq (fun T : SeqDom => T.Ω j) e)
      intro y hy
      exact minimalSeq_Ω_sub G.T Q.P.m₁ Q.mc _ (G.n + 1) G.hjk hmcT j hj (hΩe ▸ hy)
    · intro μ y hy hy'
      exact support_config_value_on _ _ _ μ y ⟨hy, hy'⟩
  have hW' : ∀ z, c'.chart.wB z * RetainedUnit.chartTransport G.S' G.n G.mw G.hmw' G.hC' _ G.hn' hmc' hRS'
      (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart z = blockChainTransport (minimalSeq G.T'
        Q.P.m₁ Q.mc (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) (G.n + 1) hm' hmcT')
        (pairConfig G.T' (pairPush hZq hZq' q)) z := by
    intro z
    refine (mul_inv_cancel_left _ _).trans ((reblock_blockChainTransport _ _ _ _ _).trans ?_)
    refine (blockChainTransport_congr_support (localisedSeq G.S' Q.P.m₁ Q.mc (G.n + 1)
      (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) G.hn' hmc' hRS')
      (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) ?_ _ (pairConfig G.T' (pairPush hZq hZq' q)) ?_ z).trans
      (blockChainTransport_seq_eq e' (pairConfig G.T' (pairPush hZq hZq' q)) (pairConfig G.T' (pairPush hZq hZq' q))
        HEq.rfl z z HEq.rfl)
    · intro j hj
      have hΩe : (localisedSeq G.S' Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) G.hn'
          hmc' hRS').Ω j = (minimalSeq G.T' Q.P.m₁ Q.mc (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))
            (G.n + 1) hm' hmcT').Ω j :=
        eq_of_heq (congr_arg_heq (fun T : SeqDom => T.Ω j) e')
      intro y hy
      exact minimalSeq_Ω_sub G.T' Q.P.m₁ Q.mc _ (G.n + 1) hm' hmcT' j hj (hΩe ▸ hy)
    · intro μ y hy hy'
      exact support_config_value_on _ _ _ μ y ⟨hy, hy'⟩
  refine (transT_map c.chart.wB (fun z => c.chart.wB z * RetainedUnit.chartTransport G.S G.n G.mw G.hmw G.hC Q G.hn
    hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart z) _ _ (unitT_map _ hxX) ?_).trans
    (inv_mul_cancel_left _ _)
  rw [hW x, hW' (G.τ.map x)]
  by_cases hxY : G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y
  · -- at the sites of `Y`: the chains of the two settings correspond
    have hRP : (cubeR (SequenceAverages.hS G.T) G.n : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
      have h1 : (cubeR (SequenceAverages.hS G.T) G.n : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
        exact_mod_cast cubeR_le_P (G := G)
      have h0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
      linarith only [h1, h0]
    have hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (cubeR (SequenceAverages.hS G.T) G.n : ℤ)) →
        ofs x w ∈ G.X ∧ ∀ ν, pairConfig G.T' (pairPush hZq hZq' q) (G.τ.σ ν) (G.τ.map (ofs x w)) = pairConfig G.T q ν (ofs x w) :=
      fun w hw => by
        have hwX : ofs x w ∈ G.X := hYR.deep2 x hxY w fun i => (hw i).trans hRP
        exact ⟨hwX, fun ν => pairConfig_push hZq hZq' q hwX ν⟩
    have hRP1 : (cubeR (SequenceAverages.hS G.T) G.n : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
      exact_mod_cast cubeR_le_P (G := G)
    have hRN : 2 * (cubeR (SequenceAverages.hS G.T) G.n : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
      linarith only [hRP1, hsmP]
    have hRN' : 2 * (cubeR (SequenceAverages.hS G.T) G.n : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
      linarith only [hRP1, hsmP']
    exact G.blockChainTransport_map G.hjk hm' hmcT hmcT' _ _ Q.m₁_le hgeo.1 hgeo.2.1 (by omega) (pairConfig G.T q)
      (pairConfig G.T' (pairPush hZq hZq' q)) x (cubeR (SequenceAverages.hS G.T) G.n) hbox
      (by have := cubeR_top (G := G) (G.n + 1) le_rfl
          have := Int.natCast_nonneg (fdRad (SequenceAverages.hS G.T) (G.n + 1) 0); omega)
      cubeR_chain hRN hRN' hgA
  · -- off `Y`: both transports are `id`
    have hxY' : G.T'.ef (G.τ.map x) ∉ centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap) := by
      intro hy
      have hy' : G.τ.map x ∈ G.T'.ef ⁻¹' (⋃ c ∈ Y.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c) := hy
      rw [← hcells] at hy'
      obtain ⟨x₁, hx₁, he⟩ := hy'
      exact hxY ((G.τ.injOn (hYX hx₁) hxX he) ▸ hx₁)
    exact (blockChainTransport_eq_one_of_not_mem _ _ (minimalSeq_Ω_sub _ _ _ _ _ _ _) _ _ hxY').trans
      (blockChainTransport_eq_one_of_not_mem _ _ (minimalSeq_Ω_sub _ _ _ _ _ _ _) _ _ hxY).symm

end WGrid

end GridMaps
end CoreLean
