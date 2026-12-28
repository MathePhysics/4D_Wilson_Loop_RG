module

public import CoreLean.UnitLatticeIVIso
public import CoreLean.LAIII14
public import CoreLean.LAIII39
public import CoreLean.LAIII15
public import CoreLean.LAConsZero

@[expose] public section

/-! # `prop:localised-action`(iii): the constituents of the first kind at a quadruple

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the first two kinds": "Let `i_X` be the
largest index `i` with `X ∩ Ω_i ≠ ∅`. [...] the field `𝓗` satisfies the first three bounds of `eq:direct-field` with
`h ≔ 2η₀ω_M^{max{0, n − i_X − 1}}`", `eq:constituent-direct`, "at most `C_𝒢#(X)` [indices] on `X`", and the sum over
the terms treated directly.

* `topX`: the largest `i ⩽ n` for which a site of `X` lies in `Ω_i` (`0` if there is none), the core's `i_X` within the
  scales `⩽ n` of the walk sequence; `topX_spec`, `le_topX`, `sc_walk_le_topX`: a site of `X` lies in `Ω_{i_X}`, every
  `i ⩽ n` with a site of `X` in `Ω_i` is at most `i_X`, and the scale in the walk sequence of a site of `X` is at most
  `i_X`; `mem_Omega_sc_walk`: a site lies in `Ω_{sc(x)}`, `sc(x) ⩽ n`, for its scale `sc(x)` in the walk sequence.
* `first_terms_le`: the sum over the terms treated directly from bounds of the numbers of their constituents (the
  summation of `first_quad_le`, used at the pairs, where the bounds come from the real part of the representative).
* `first_quad_le`: at the quadruple `Φ = Quad.move U v`, admissible on the sets `Y(Y ∖ X̂)`, for functions `𝖪_{(τ,□)}` of the constituents of the first kind
  which vanish when `ζ_□` vanishes on `X` and are bounded by `F_d η₁ω^{n−i_X−1}e^{−κd_j(X)}` at the fields with the
  bounds `eq:direct-field` on `X` at scale `j` of the size `η₁ω^{n−i_X−1}`, `η₁ ⩾ η₀`, the sum over the terms
  `τ = (j, X, z)` treated directly with `X̂ ⊂ Y` of `Σ_□|f_{(τ,□),Y}|` is at most the bound of `sum_triples_le` with
  `A = C_𝒢F_dη₁`: each `|f_{(τ,□),Y}| ⩽ F_dη₁ω^{n−i_X−1}e^{−κd_j(X)}e^{−(κ_p−1)#(Y∖X̂)}` (`consTQ_bound_field_loc`, the sites
  of `X ⊂ Λ_j ⊂ Ω_j` having scales between `j` and `i_X`), the indices with `ζ_□ = 0` on `X` give `0` (`consTQ_zero`),
  and at most `C_𝒢#(cubes of π_j in X)` indices remain (`sum_index_triple`). -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **`i_X`**: the largest `i ⩽ n` for which a site of `X` lies in `Ω_i`. -/
def topX (X : Set (Tor (ellT S.L S.mT))) : ℕ :=
  Nat.findGreatest (fun i => ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ X ∧ S.ef x ∈ S.Ω i) n

/-- **A site of `X` lies in `Ω_{i_X}`**, when `X` has a site. -/
theorem topX_spec {X : Set (Tor (ellT S.L S.mT))} {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ X) :
    ∃ y : Site (SequenceAverages.N0 S), S.ef y ∈ X ∧ S.ef y ∈ S.Ω (topX S n X) :=
  Nat.findGreatest_spec (P := fun i => ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ X ∧ S.ef x ∈ S.Ω i)
    (Nat.zero_le n) ⟨x, hx, by rw [S.Ω_zero]; trivial⟩

/-- **Every `i ⩽ n` with a site of `X` in `Ω_i` is at most `i_X`.** -/
theorem le_topX {X : Set (Tor (ellT S.L S.mT))} {i : ℕ} (hin : i ≤ n) {x : Site (SequenceAverages.N0 S)}
    (hx : S.ef x ∈ X) (hxi : S.ef x ∈ S.Ω i) : i ≤ topX S n X :=
  Nat.le_findGreatest hin ⟨x, hx, hxi⟩

/-- **A site lies in `Ω_{sc(x)}` of `S`, and its scale in the walk sequence is at most `n`.** -/
theorem mem_Omega_sc_walk (x : Site (SequenceAverages.N0 (TT))) :
    S.ef x ∈ S.Ω (((TT).toDomSeq).sc x) ∧ ((TT).toDomSeq).sc x ≤ n := by
  have h : x ∈ ((TT).toDomSeq).Ω (((TT).toDomSeq).sc x) := Blocks.DomSeq.mem_sc _ x
  rw [SeqDom.mem_toDomSeq_Ω] at h
  have h' : S.ef x ∈ (if ((TT).toDomSeq).sc x ≤ n then S.Ω (((TT).toDomSeq).sc x) else ∅) := h
  split_ifs at h' with hle
  · exact ⟨h', hle⟩
  · exact absurd h' (Set.notMem_empty _)

/-- **The scale in the walk sequence of a site of `X` is at most `i_X`** (`mem_Omega_sc_walk`). -/
theorem sc_walk_le_topX {X : Set (Tor (ellT S.L S.mT))} {x : Site (SequenceAverages.N0 (TT))}
    (hx : x ∈ RetainedSmallField.fineSet (TT) X) : ((TT).toDomSeq).sc x ≤ topX S n X := by
  obtain ⟨h, hle⟩ := mem_Omega_sc_walk S n mw hmw' hC x
  let x' : Site (SequenceAverages.N0 S) := x
  exact le_topX S n hle (x := x') hx h

/-- **The sum over the terms treated directly from the bounds of their constituents**: for numbers
`t_{(τ,□)}` of the constituents of the first kind which vanish when `ζ_□` vanishes on `X` and are at most
`F_dη₁ω^{n−i_X−1}e^{−κd_j(X)}e^{−(κ_p−1)#(Y∖X̂)}`, the sum over the terms `τ = (j, X, z)` treated directly with
`X̂ ⊂ Y` of `Σ_□|t_{(τ,□)}|` is at most the bound of `sum_triples_le` with `A = C_𝒢F_dη₁` (`sum_index_triple`). -/
theorem first_terms_le (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (OD : RetainedSmallField.OldTermData S n) (T : Finset (RetainedSmallField.OldTerm S))
    (hT : ∀ τ ∈ T, τ.Mem OD)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (hYd : RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y))
    (hn : n + 1 ≤ S.k) (hRS : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hML : S.L ^ 2 ≤ S.L ^ S.mM)
    (t : RetainedSmallField.ConsIdx S n → Finset (Tor (ellT (TT).L (TT).mT)) → ℂ)
    (hK0 : ∀ j X z (i : RetainedSmallField.GIdx S n),
      (∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ X → RetainedSmallField.zetaSite i x = 0) →
      t (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i))
        (Y \ consCc S n mw hmw' hC hmn (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i))) = 0)
    {ω η₁ Fd κ κp : ℝ} (hω0 : 0 ≤ ω) (hLω : (S.L : ℝ) ^ 4 * ω ≤ 1 / 2) (hFd : 0 ≤ Fd * η₁)
    (hterm : ∀ j X z, RetainedSmallField.OldTerm.triple j X z ∈ T →
      ¬ RetainedSmallField.TreatedByBox S OD (.triple j X z) → hatCells S n mw hmw' hC hmn X ⊆ Y →
      ∀ i : RetainedSmallField.GIdx S n,
      ‖t (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i))
          (Y \ consCc S n mw hmw' hC hmn (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i)))‖ ≤
        Fd * η₁ * ω ^ (n - topX S n X - 1) * Real.exp (-(κ * RetainedSmallField.linearSize S j X)) *
          Real.exp (-(κp - 1) * ((Y \ hatCells S n mw hmw' hC hmn X).card : ℝ)))
    (hκ : 0 < κ) (hκp : 15 * κ + 1 ≤ κp - 1) (hκ20 : 2 + 2 ^ 8 ≤ κ / 20)
    (hκd : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ / 10) :
    ∑ τ ∈ T.filter (IsDirectIn S n mw hmw' hC hmn OD Y),
        ∑ i, ‖t (Sum.inl (τ, i)) (Y \ consCc S n mw hmw' hC hmn (Sum.inl (τ, i)))‖ ≤
      ((2 * (2 * S.L ^ 2 + 3) ^ 4 + 1 : ℕ) : ℝ) * (Fd * η₁) * ((S.L ^ S.mM + 1) ^ 4 : ℕ) *
        (2 ^ 18 * Real.exp (2 ^ 9)) * Cdom * (16 * (3 * (S.L : ℝ) ^ 4) * ThetaC OD.Nt κ S.L) *
        Real.exp (-(4 / 5 * κ * RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y))) := by
  have hCG : (0 : ℝ) ≤ ((2 * (2 * S.L ^ 2 + 3) ^ 4 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine sum_triples_le S n mw hmw' hC hmn hn hRS OD T hT Y hYL hYd hκ hκp hκ20 hκd hω0 hLω (mul_nonneg hCG hFd)
    (topX S n) (fun j X z hτT => ?_) _ (fun τ => Finset.sum_nonneg fun i _ => norm_nonneg _) ?_
  · -- `j ⩽ i_X ⩽ n`, and a site of `X` in `Ω_{i_X}`
    obtain ⟨hj1, hjn, hzZ, -, hzX, hXΛ⟩ := hT _ hτT
    have hz0 : z ∈ S.TL 0 := RetainedSmallField.SignedPerm.TL_anti S (Nat.zero_le j) (OD.Zs_sub j hzZ).1
    have hzs : S.ef (crd S 0 z) ∈ X := by rw [CoreLean.BlockFormDirichlet.LayerBump.ef_crd0 S hz0]; exact hzX
    have hzΩ : S.ef (crd S 0 z) ∈ S.Ω j := (OD.Λ_sub j hj1 hjn).2 (hXΛ hzs)
    exact ⟨le_topX S n hjn hzs hzΩ, Nat.findGreatest_le n, topX_spec S n hzs⟩
  intro j hjk X z hτT hnot hXY
  have hτ := hT _ hτT
  have hB0 : 0 ≤ Fd * η₁ * ω ^ (n - topX S n X - 1) * Real.exp (-(κ * RetainedSmallField.linearSize S j X)) *
      Real.exp (-(κp - 1) * ((Y \ hatCells S n mw hmw' hC hmn X).card : ℝ)) := by
    have := pow_nonneg hω0 (n - topX S n X - 1)
    positivity
  -- the indices: `C_𝒢` per cube of `π_j` in `X`
  refine (RetainedSmallField.sum_index_triple S hn hRS hΩ hML OD hτ hjk _ hB0 fun i => ?_).trans (le_of_eq ?_)
  · split_ifs with hlive
    · exact hterm j X z hτT hnot hXY i
    · push Not at hlive
      rw [hK0 j X z i hlive, norm_zero]
  · generalize Real.exp (-(κ * RetainedSmallField.linearSize S j X)) = e1
    generalize ((Y \ hatCells S n mw hmw' hC hmn X).card : ℝ) = c
    generalize ω ^ (n - topX S n X - 1) = w
    rw [neg_mul (κp - 1)]
    ring

/-- **The constituents of the first kind at a quadruple** (see the module documentation). -/
theorem first_quad_le {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hc₁₂ : 0 ≤ c₁₂) {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁)
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (h𝔟 : ∀ c, rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A c ∈ G.lieC)
    (OD : RetainedSmallField.OldTermData S n) (T : Finset (RetainedSmallField.OldTerm S))
    (hT : ∀ τ ∈ T, τ.Mem OD)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (hYd : RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y))
    -- the admissibility and the data on the sets `Y(Y ∖ X̂)` of the constituents
    (hadm : ∀ i ∈ RetainedSmallField.consK12 OD T,
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
          ((Y \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) :
            Set (Tor (ellT (TT).L (TT).mT)))) (Quad.move U v))
    (h𝔟s : ∀ i ∈ RetainedSmallField.consK12 OD T,
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm
        (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ((Y \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))))
        (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
            ((Y \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (Kf : RetainedSmallField.ConsIdx S n → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (hgood : ∀ i ∈ RetainedSmallField.consK12 OD T,
      ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move U v) A κ₁
        (consCc S n mw hmw' hC hmn i) (Kf i) (Y \ consCc S n mw hmw' hC hmn i))
    {Ub : Config N (SequenceAverages.N0 (TT))} (hUe : (Quad.move U v).U = Ub)
    -- the transports of the configuration along the short paths of the domains of the terms are at most `2`
    (hAdU : ∀ j X z, RetainedSmallField.OldTerm.triple j X z ∈ T → ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) X ∧ b.plus ∈ RetainedSmallField.fineSet (TT) X) →
      γ'.length ≤ (TT).L ^ j → ∀ Z : Mat, ‖Ad (Ub.hol γ') Z‖ ≤ 2 * ‖Z‖)
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hlayer : ∀ (Z : Set (Tor (ellT (TT).L (TT).mT))) c,
      rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hBb : ∀ i ∈ RetainedSmallField.consK12 OD T, ∀ c,
      c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
        ((Y \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c‖ ≤ Bb)
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ : 0 ≤ β)
    (hN4 : 4 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    (hn : n + 1 ≤ S.k) (hRS : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hML : S.L ^ 2 ≤ S.L ^ S.mM)
    -- the functions of the constituents of the first kind: vanishing and `eq:constituent-direct`
    (hK0 : ∀ j X z (i : RetainedSmallField.GIdx S n),
      (∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ X → RetainedSmallField.zetaSite i x = 0) →
      ∀ H, Kf (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i)) H = 0)
    {η₁ Fd κ : ℝ} (hη₁ : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η₁)
    (hFd : 0 ≤ Fd * η₁)
    (hKB : ∀ j X z, RetainedSmallField.OldTerm.triple j X z ∈ T →
      ¬ RetainedSmallField.TreatedByBox S OD (.triple j X z) → ∀ (i : RetainedSmallField.GIdx S n)
      (H₀ : Form1 N (SequenceAverages.N0 (TT))), (∀ μ x, H₀ μ x ∈ G.lieC) →
      RetainedSmallField.FieldBounds (TT) X j Ub β
        (η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - topX S n X - 1)) H₀ →
      ‖Kf (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i)) H₀‖ ≤
        Fd * η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - topX S n X - 1) *
          Real.exp (-(κ * RetainedSmallField.linearSize S j X)))
    -- the numbers of the sum over the terms
    (hκ : 0 < κ) (hκp : 15 * κ + 1 ≤ κp - 1) (hκ20 : 2 + 2 ^ 8 ≤ κ / 20)
    (hκd : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ / 10)
    (hLω : (S.L : ℝ) ^ 4 * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ≤ 1 / 2) :
    ∑ τ ∈ T.filter (IsDirectIn S n mw hmw' hC hmn OD Y),
        ∑ i, ‖consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn (Sum.inl (τ, i)))
          cset bset rM g (Quad.move U v) (Kf (Sum.inl (τ, i)))
          (Y \ consCc S n mw hmw' hC hmn (Sum.inl (τ, i))) A‖ ≤
      ((2 * (2 * S.L ^ 2 + 3) ^ 4 + 1 : ℕ) : ℝ) * (Fd * η₁) * ((S.L ^ S.mM + 1) ^ 4 : ℕ) *
        (2 ^ 18 * Real.exp (2 ^ 9)) * Cdom * (16 * (3 * (S.L : ℝ) ^ 4) * ThetaC OD.Nt κ S.L) *
        Real.exp (-(4 / 5 * κ * RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y))) := by
  have hω0 : 0 ≤ Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) := (Real.exp_pos _).le
  refine first_terms_le S n mw hmw' hC hmn OD T hT Y hYL hYd hn hRS hΩ hML
    (fun k σ => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn k) cset bset rM g
      (Quad.move U v) (Kf k) σ A)
    (fun j X z i hlive => consTQ_zero S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn _ cset bset rM g _ _
      (hK0 j X z i hlive) _ A) hω0 hLω hFd ?_ hκ hκp hκ20 hκd
  intro j X z hτT hnot hXY i
  obtain ⟨hj1, hjn, -, -, -, hXΛ⟩ := hT _ hτT
  -- the centre lies on the lattice of `π_n`
  have hCL : ((hatCells S n mw hmw' hC hmn X : Finset (Tor (ellT (TT).L (TT).mT))) :
      Set (Tor (ellT (TT).L (TT).mT))) ⊆ Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM n) := fun c hc =>
    (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 (hatCells_sub S n mw hmw' hC hmn _ hc)
  have hN : 4 * (TT).L ^ j < SequenceAverages.N0 (TT) := by
    have h1 : S.L ^ j ≤ S.L ^ n := Nat.pow_le_pow_right S.Lpos hjn
    change 4 * S.L ^ j < SequenceAverages.N0 S
    omega
  -- the scales of the sites of `X ⊂ Λ_j ⊂ Ω_j` lie between `j` and `i_X`
  have hsites : ∀ x ∈ RetainedSmallField.fineSet (TT) X,
      j ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x ∧ ((TT).toDomSeq).sc x ≤ topX S n X := fun x hx => by
    have h := le_sc_walk S n mw hmw' hC hjn ((OD.Λ_sub j hj1 hjn).2 (hXΛ hx))
    exact ⟨h, le_trans hj1 h, sc_walk_le_topX S n mw hmw' hC hx⟩
  have hη : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb *
      Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - topX S n X - 1) ≤
      η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - topX S n X - 1) :=
    mul_le_mul_of_nonneg_right hη₁ (pow_nonneg hω0 _)
  have hmem : Sum.inl (RetainedSmallField.OldTerm.triple j X z, i) ∈ RetainedSmallField.consK12 OD T :=
    Finset.mem_map_of_mem _ (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hτT, hnot⟩, Finset.mem_univ _⟩)
  -- the centre of the constituent is `X̂`
  have hcc : consCc S n mw hmw' hC hmn (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i)) =
      hatCells S n mw hmw' hC hmn X := rfl
  have hadm' := hadm _ hmem
  have h𝔟s' := h𝔟s _ hmem
  have hBb' := hBb _ hmem
  have hgood' := hgood _ hmem
  rw [hcc] at hadm' h𝔟s' hBb' hgood' ⊢
  have h := consTQ_bound_field_loc S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn _ cset bset rM g U v
    (Kf (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i))) A (hPF _) hc₁₂ hκ1 hκ₁ hv hskew h𝔟 _
    (sdiff_sub_centreSigma0 S n mw hmw' hC hmn hYL hCL) hadm' h𝔟s' hgood' hUe hC₁₉ hL h27 hθ hr
    (hlayer _) hBb0 hBb' hc1 hL9 hβ hN _ hsites (hAdU j X z hτT) hη (fun H₀ hH₀ hFB => hKB j X z hτT hnot i H₀ hH₀ hFB)
  exact h

end RetainedUnit
end CoreLean
