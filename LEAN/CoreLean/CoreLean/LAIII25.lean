module

public import CoreLean.LAIII26
public import CoreLean.LAIII39
public import CoreLean.LAIII22
public import CoreLean.LAIII23

@[expose] public section

/-! # `prop:localised-action`(iii): the constituents of the third kind at a quadruple

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the third kind":
`Σ_□ Σ_{Y₀}|f_{□,Y₀}| ⩽ C(κ)K₀^{10}M^{q_K}E₀η₀ #(Y)e^{−(κ+1)#(Y)} Σ_l L^{4(n−l+1)}ω_M^{max{0,n−l−2}} ⩽ … e^{−κd_n(Y)}`.

`third_quad_le`: at a quadruple `q = Quad.move U v` with the hypotheses of `prop:parameter-field` at every centre, for
functions `𝖪_𝔠` of the constituents of a set `K₃ ⊂ consK3` with `ConsGoodAt`, the admissibility and the data on the sets `Y(Y₀ ∖ □̂₀)` which occur, and with the bound `eq:constituent-cube` (for the cubes with `□̂₀ ⊂ Y₀` for one of the `Y₀`) in the form
"`|𝖪_□(H₀)| ⩽ F_c·η₁ω^{(n−m)∸3}` at every field `H₀` with values in `𝔤^c` and the bounds `eq:cube-field` on `□^{∼4}` at
the size `η₁ω^{(n−m)∸3}`" (`m = l − 1`, `η₁ ⩾ η₀ = 20C₁₉c₁e^{112κ₁}B_𝔟`), the fourth term of `VconsQ` at `Y` is at most
`e^{14⁴κ_p}·4⁴·5L^{12}·F_cη₁·e^{−κd}` for `0 ⩽ d ⩽ #(Y)`, if `κ_p − 1 ⩾ 5⁴(κ + 1 + log 2)` and `L⁴ω ⩽ ½`. The steps:
`consTQ_bound_field_loc` for each cube and each `Y₀` with `Y₀^{∼2} = Y`, `□̂₀ ⊂ Y₀` (the data on `Y(Y₀ ∖ □̂₀)`, the transports
of the configuration along the short paths of `□^{∼4}` at most `2`) (`X = □^{∼4}`, `i = m`, the scales of `cube4_scale_walk`), then `third_part_le`. -/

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

/-- **The constituents of the third kind at a quadruple** (see the module documentation). -/
theorem third_quad_le {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (hPF : ∀ C : Finset (Tor (ellT (TT).L (TT).mT)), PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ
      ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hc₁₂ : 0 ≤ c₁₂) {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁)
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    -- the cubes summed over, with the admissibility and the data on the sets `Y(Y₀ ∖ □̂₀)` which occur
    (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (K3 : Finset (RetainedSmallField.ConsIdx S n)) (hK3 : K3 ⊆ RetainedSmallField.consK3 S n)
    (hadm : ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
      (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y), ∀ i ∈ K3, consCc S n mw hmw' hC hmn i ⊆ Y₀ →
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ((Y₀ \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT)))) (Quad.move U v))
    (h𝔟 : ∀ c, rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A c ∈ G.lieC)
    (h𝔟s : ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
      (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y), ∀ i ∈ K3, consCc S n mw hmw' hC hmn i ⊆ Y₀ →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm
        (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ((Y₀ \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT)))) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ((Y₀ \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (Kf : RetainedSmallField.ConsIdx S n → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (hgood : ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
      (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y), ∀ i ∈ K3, consCc S n mw hmw' hC hmn i ⊆ Y₀ →
      ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move U v) A κ₁
        (consCc S n mw hmw' hC hmn i) (Kf i) (Y₀ \ consCc S n mw hmw' hC hmn i))
    {Ub : Config N (SequenceAverages.N0 (TT))} (hUe : (Quad.move U v).U = Ub)
    -- the transports of the configuration along the short paths of the cubes `□^{∼4}` are at most `2`
    (hAdU : ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
      (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y), ∀ (m : Fin (n + 1))
      (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      Sum.inr ⟨m, k⟩ ∈ K3 → consCc S n mw hmw' hC hmn (Sum.inr ⟨m, k⟩) ⊆ Y₀ →
      ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1) ∧
        b.plus ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1)) →
      γ'.length ≤ (TT).L ^ (m : ℕ) → ∀ Z : Mat, ‖Ad (Ub.hol γ') Z‖ ≤ 2 * ‖Z‖)
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hlayer : ∀ (Z : Set (Tor (ellT (TT).L (TT).mT))) c,
      rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hBb : ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
      (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y), ∀ i ∈ K3, consCc S n mw hmw' hC hmn i ⊆ Y₀ → ∀ c,
      c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ((Y₀ \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c‖ ≤ Bb)
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ : 0 ≤ β)
    (hN4 : 4 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    (hn : n + 1 ≤ S.k) (hRS : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    -- the bound `eq:constituent-cube` of the functions of the cubes
    {η₁ Fc : ℝ} (hη₁ : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η₁)
    (hFc : 0 ≤ Fc * η₁)
    (hKB : ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
      (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y), ∀ (m : Fin (n + 1))
      (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      Sum.inr ⟨m, k⟩ ∈ K3 → consCc S n mw hmw' hC hmn (Sum.inr ⟨m, k⟩) ⊆ Y₀ → ∀ H₀ : Form1 N (SequenceAverages.N0 (TT)),
      (∀ μ x, H₀ μ x ∈ G.lieC) →
      RetainedSmallField.FieldBounds (TT) (RetainedSmallField.cube4 S m k.1) m Ub β
        (η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ ((n - m) - 3)) H₀ →
      ‖Kf (Sum.inr ⟨m, k⟩) H₀‖ ≤ Fc * η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ ((n - m) - 3))
    -- the numbers of the sums
    {κ d : ℝ} (hκ : 0 ≤ κ) (hκκ : 5 ^ 4 * (κ + 1 + Real.log 2) ≤ κp - 1)
    (hLω : (S.L : ℝ) ^ 4 * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ≤ 1 / 2)
    (hd0 : 0 ≤ d) (hdY : d ≤ Y.card) :
    ‖∑ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
          (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y),
        ∑ i ∈ K3.filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y₀),
          consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset bset rM g
            (Quad.move U v) (Kf i) (Y₀ \ consCc S n mw hmw' hC hmn i) A‖ ≤
      Real.exp (14 ^ 4 * κp) * (4 ^ 4 * 5 * (S.L : ℝ) ^ 12 * (Fc * η₁)) * Real.exp (-(κ * d)) := by
  set ω := Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) with hωd
  have hω0 : 0 ≤ ω := (Real.exp_pos _).le
  have hnk : n ≤ S.k := by omega
  -- the weights of the cubes
  let F : RetainedSmallField.ConsIdx S n → ℝ :=
    Sum.elim (fun _ => 0) (fun x => Fc * η₁ * ω ^ ((n - (x.1 : ℕ)) - 3))
  refine third_part_le S n mw hmw' hC hmn hnk Y K3 hK3
    (fun i σ => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset bset rM g
      (Quad.move U v) (Kf i) σ A) hκ hκ1 hκκ hFc hω0 hLω hd0 hdY F ?_ ?_ fun m k _ => le_refl _
  · intro i hi
    have hi' := hK3 hi
    unfold RetainedSmallField.consK3 at hi'
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hi'
    show 0 ≤ Fc * η₁ * ω ^ ((n - (x.1 : ℕ)) - 3)
    exact mul_nonneg hFc (pow_nonneg hω0 _)
  intro Y₀ hY₀ i hi hCY
  have hi' := hK3 hi
  unfold RetainedSmallField.consK3 at hi'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hi'
  obtain ⟨hm1, hζ⟩ := (Finset.mem_filter.1 hx).2
  have hmn' : (x.1 : ℕ) ≤ n := Nat.lt_succ_iff.1 x.1.2
  have hN : 4 * (TT).L ^ (x.1 : ℕ) < SequenceAverages.N0 (TT) := by
    have h1 : S.L ^ (x.1 : ℕ) ≤ S.L ^ n := Nat.pow_le_pow_right S.Lpos hmn'
    show 4 * S.L ^ (x.1 : ℕ) < SequenceAverages.N0 S
    omega
  have hj := cube4_scale_walk S n mw hmw' hC hn hRS hΩ x.1 x.2 hm1 (by obtain ⟨y, hy⟩ := hζ; exact ⟨S.ef y, hy⟩)
  have he : n - ((x.1 : ℕ) + 2) - 1 = (n - (x.1 : ℕ)) - 3 := by omega
  have hη : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb * ω ^ (n - ((x.1 : ℕ) + 2) - 1) ≤
      η₁ * ω ^ ((n - (x.1 : ℕ)) - 3) := by
    rw [he]; exact mul_le_mul_of_nonneg_right hη₁ (pow_nonneg hω0 _)
  -- `Y₀ ∖ □̂₀ ⊂ σ₀`
  have hσ0 := sdiff_sub_centreSigma0 S n mw hmw' hC hmn
    (Finset.mem_powerset.1 (Finset.mem_filter.1 hY₀).1) (consCc_lat S n mw hmw' hC hmn (Sum.inr x))
  exact consTQ_bound_field_loc S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn _ cset bset rM g U v (Kf (Sum.inr x)) A
    (hPF _) hc₁₂ hκ1 hκ₁ hv hskew h𝔟 _ hσ0 (hadm Y₀ hY₀ _ hi hCY) (h𝔟s Y₀ hY₀ _ hi hCY)
    (hgood Y₀ hY₀ _ hi hCY) hUe hC₁₉ hL h27 hθ hr (hlayer _) hBb0 (hBb Y₀ hY₀ _ hi hCY) hc1 hL9 hβ hN _ hj
    (hAdU Y₀ hY₀ x.1 x.2 hi hCY) hη
    (fun H₀ hH₀ hFB => hKB Y₀ hY₀ x.1 x.2 hi hCY H₀ hH₀ hFB)


end RetainedUnit
end CoreLean
