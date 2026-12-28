module

public import CoreLean.LAConsTermLocal
public import CoreLean.LAKfCarried
public import CoreLean.LAConsFQCentre
public import CoreLean.LAA2Ops
public import CoreLean.LARowsCubeOK

@[expose] public section

/-! # The terms of a constituent of the first two kinds under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "hence the field `𝓗°(q; s; a)` at the transported
quadruple, parameters, and function is the transport of the field … So the constituents of the first two kinds and
their functions correspond … The expansions `eq:constituent-expansion` are formed from the values of the functions
`f_𝔠(s)`." For a centre `Y_𝔠 = ⋃_{c ∈ C} □_c` with `C ⊆ Y`, the function `f_𝔠(s)` of the lift of `Y ∖ Y_𝔠` at a point `v`
of the polydisc of the radius `e^{κ_p}` and that of the image lift at `v ∘ e⁻¹` (`centreLiftEquiv`) agree
(`consFQ_lift`): `consFQ_centre`, with the operators carried (`paramOps_lift`, the parameters of the two lifts agreeing at
corresponding cells by `extendParam_lift_corr`), the fine sites of `Z(σ)` in `X̂` and carried (`zSigma_X`,
`zSigma_image`), the quadruples agreeing on the boxes (`QuadCorr.qBox4`) and at the cubes near the rows (`rows_cubeOK`),
the data at the rows carried (`rowsQ_rows_transport`), and the analytic inputs of `LiftInputs`. For a constituent
`𝔠 ∈ F12` and its image `consMap 𝔠`, whose centre is the image of the centre (`consMap_fwd`), the functions agree at
carried forms (`consKfP_consMap`), and both functions of the parameters are holomorphic on the polydisc
(`consFQ_analyticAt_s`, at the fields where `𝖪_𝔠` is holomorphic); so the terms `f_{𝔠,Y}` and `f_{consMap 𝔠,τ(Y)}` agree
by `consTerm_transport` (`consTerm_F12`), which is the hypothesis `h₁` of `K12_sum_transport`.
* `YRegion.good`, `YRegion.deepP`, `ySites_X`, `pow_mw_le`, `YRegion.marg11`, `consFQ_lift`, `consTerm_F12`, `consFQ_liftR`,
  `consTerm_F12R` (the quadruples corresponding on a region `R` about the cells of `Y`). -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- The cells of the region are good. -/
lemma YRegion.good {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) :
    ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X := fun c hc =>
  ⟨hR.lat c hc, by
    have := hR.deep c hc 0 fun ν => by
      rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this⟩

/-- The fine sites within `L^{m_M+n}` of the centres of the cells of the region lie in `X̂`. -/
lemma YRegion.deepP {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) :
    ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs (crd G.T 0 c) w ∈ G.X :=
  fun c hc w hw => hR.deep c hc w fun ν => by
    have h0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
    linarith only [hw ν, h0]

/-- The fine sites of the cells of a set whose fine sites have the sites near them in `X̂` lie in `X̂`. -/
lemma ySites_X {W : Set (Tor (ellT G.T.L G.T.mT))}
    (hmarg : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ W → ∀ z : Site (SequenceAverages.N0 G.T),
      (∀ i, |(z i - x i).valMinAbs| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ)) → z ∈ G.X) :
    G.T.ef ⁻¹' W ⊆ G.X := fun x hx =>
  hmarg x hx x fun i => by
    rw [sub_self, ZMod.valMinAbs_zero, abs_zero]; positivity

/-- `L^{m_w+n} ⩽ L^{m_M+n}`. -/
lemma pow_mw_le (G : WGrid) : G.S.L ^ (G.mw + G.n) ≤ G.S.L ^ (G.S.mM + G.n) := by
  have h80 : 80 * G.S.L ^ (G.mw + 1) ≤ G.S.L ^ G.S.mM := G.hMw
  have h3 : G.S.L ^ (G.mw + 1) ≤ G.S.L ^ G.S.mM := le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) h80
  calc G.S.L ^ (G.mw + G.n) ≤ G.S.L ^ (G.mw + 1 + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
    _ = G.S.L ^ (G.mw + 1) * G.S.L ^ G.n := pow_add _ _ _
    _ ≤ G.S.L ^ G.S.mM * G.S.L ^ G.n := Nat.mul_le_mul_right _ h3
    _ = G.S.L ^ (G.S.mM + G.n) := (pow_add _ _ _).symm

/-- **The sites within `11L^{m_w+n}` of the fine sites of the cells of the region lie in `X̂`**: such a site is an offset
of the centre of its cell by at most `L^{m_M+n} + 11L^{m_w+n} ⩽ 13L^{m_M+n}`. -/
lemma YRegion.marg11 {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) :
    ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c →
      ∀ z : Site (SequenceAverages.N0 G.T),
        (∀ i, |(z i - x i).valMinAbs| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ)) → z ∈ G.X := by
  intro x hx z hz
  obtain ⟨c, hcY, hxc⟩ := Set.mem_iUnion₂.1 hx
  have hxc' : ‖G.T.ef x - G.T.ef (crd G.T 0 c)‖ ≤
      ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    have h := mem_cell.1 hxc
    rw [latPt_spec G.T (hR.lat c hcY)]
    have hs : piSide (S := G.T) G.S.mM G.n = ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
      rw [WalkFamilies.piSide_eq]; rfl
    have hpos : (0 : ℝ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
      have := CoreLean.SequenceAverages.a0_pos G.T; positivity
    rw [hs] at h
    linarith only [h, hpos]
  obtain ⟨e, hw⟩ := fine_near G.T hxc'
  have hzx : z = ofs x (fun i => (z i - x i).valMinAbs) := ofs_vma x z
  generalize hu : (fun i => (z i - x i).valMinAbs) = u at hzx
  have hu' : ∀ i, |u i| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := fun i => by rw [← hu]; exact hz i
  generalize hw' : (fun ν => (x ν - crd G.T 0 c ν).valMinAbs) = w at e hw
  have hPP : ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
    exact_mod_cast pow_mw_le G
  rw [hzx, e, GridMaps.ofs_ofs]
  refine hR.deep c hcY _ fun ν => ?_
  rw [Pi.add_apply]
  have t := abs_add_le (w ν) (u ν)
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hwν : |w ν| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by rw [← hw']; exact hw ν
  linarith only [t, hwν, hu' ν, hPP, hP0]

/-- **The functions of the lift of `Y ∖ Y_𝔠` and of its image agree** (see the module documentation). -/
theorem consFQ_lift (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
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
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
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
          ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (rM g : ℝ)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (D : ℕ) (hD : 17 * hS G.S + 4 ≤ D)
    (hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hv : LieCQuad GG v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hv' : LieCQuad GG v') (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hΦ : G.QuadCorr (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) (Quad.move U v) (Quad.move U' v'))
    (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
    (hdeep : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hmarg : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c →
      ∀ z : Site (SequenceAverages.N0 G.T),
        (∀ i, |(z i - x i).valMinAbs| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ)) → z ∈ G.X)
    (hrowsY : ∀ c : LBond G.T, c.1.2.1 ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c → c.scale = G.n →
      (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (D : ℤ)) →
        upN (hS G.T) G.T.mT G.T.k G.n (ofs (crd G.T G.n c.1.2.1) w) ∈ G.X) ∧
      AgreeP G.τ.σ (Quad.move U v).U (Quad.move U' v').U (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))
        (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))) (radL (hS G.T) G.n (16 * hS G.S + 4)))
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadmQ' : WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
      (G.T'.ef ⁻¹' (⋃ c ∈ Y.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)) (Quad.move U' v'))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (C : Finset (Tor (ellT G.T.L G.T.mT))) (hCY : C ⊆ Y)
    (K : Form1 N (SequenceAverages.N0 G.T) → ℂ) (K' : Form1 N (SequenceAverages.N0 G.T') → ℂ)
    (hK : ∀ H H', G.Carried (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C)
      (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)))) H H' → K' H' = K H)
    (w : liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C) → ℂ) (hw : w ∈ openPoly (Real.exp κp))
    (hin : G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ cset bset rM g (Quad.move U v)
      (Quad.move U' v') A (centreYc G.S G.n G.mw G.hmw G.hC C)
      (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)))
      (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)))
        (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C))
          (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) w)))
      (centreYc G.S' G.n G.mw G.hmw' G.hC' (C.image G.cellMap))
      (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
        (Y.image G.cellMap \ C.image G.cellMap)))
      (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
          (Y.image G.cellMap \ C.image G.cellMap)))
        (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
            (Y.image G.cellMap \ C.image G.cellMap))
          (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
              (Y.image G.cellMap \ C.image G.cellMap))
            (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hY C hCY).symm))))) :
    consFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅
        hG hmn' (C.image G.cellMap) cset' bset' rM g (Quad.move U' v') K'
        (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
          (Y.image G.cellMap \ C.image G.cellMap)) (G.transportNL A)
        (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
            (Y.image G.cellMap \ C.image G.cellMap))
          (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hY C hCY).symm)) =
      consFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn C
        cset bset rM g (Quad.move U v) K (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) A
        (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) w) := by
  have hmn'' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k := by rw [← hmM]; exact hmn'
  have hgY : ∀ c ∈ Y, GoodCell (G := G) c := fun c hc => goodCell_of_lat (hY c hc).1 (hY c hc).2
  have hσ := sub_centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C (fun c hc => (hY c (hCY hc)).1) fun c hc => (hY c hc).1
  have hσ' := sub_centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap)
    (fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hY d (hCY hd)).1 (hY d (hCY hd)).2)
    fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hY d hd).1 (hY d hd).2
  have hLY : finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) ⊆ Y := by
    rw [finT_liftF hσ]; exact Finset.sdiff_subset
  have hL' : finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
      (Y.image G.cellMap \ C.image G.cellMap)) =
      (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C))).image G.cellMap := by
    rw [finT_liftF hσ', finT_liftF hσ, image_sdiff_good hgY hCY]
  have hYX := ySites_X hmarg
  have hZX := zSigma_X (G := G) hCY hLY hYX
  have hZZ := zSigma_image hmM hmn hCY hLY hY hdeep hsmP hsmP' hYX (C' := C.image G.cellMap) rfl hL'
  have hZY : ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C)
      ((finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) : Finset _) : Set _) ⊆
        ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c :=
    zSigma_sub_cells G.hD G.S.mM G.n hCY hLY
  have hR0 : (0 : ℝ) < Real.exp κp := Real.exp_pos κp
  have hw' : ∀ i, ‖(w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hY C hCY).symm) i‖ < Real.exp κp :=
    fun i => hw _
  obtain ⟨⟨β, θ, γ', C₇, D₁, D₁', hFP, hFP'⟩, hsH, hs0, hsT, hB₁, hB₀, hf⟩ := hin
  have hσP : ((finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) : Finset _) : Set _) ⊆
      paramCubes (S := G.T) G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) := by
    rw [← centreSigma0_coe G.S G.n G.mw G.hmw G.hC hmn C]
    exact fun c hc => finT_sub _ hc
  have hσP' : ((finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
      (Y.image G.cellMap \ C.image G.cellMap)) : Finset _) : Set _) ⊆
        paramCubes (S := G.T') G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' (C.image G.cellMap)) := by
    rw [← centreSigma0_coe G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap)]
    exact fun c hc => finT_sub _ hc
  have hops := paramOps_lift hG hFH hF0 hFT hmM hvd hdN hdN' hmn hmn'' hXcell hsmw hCY hLY hY hdeep hsmP hsmP' hYX
    (C' := C.image G.cellMap) rfl hL' hZX hZZ (hPF _) (hPF' _) hσP hσP' U v hv hs U' v' hv' hs' hadmQ hadmQ' hadm𝔔
    (hΦ.eqOn_sub hYX subset_rfl) _ _ (norm_restrLift_extendSig_lt _ hR0 hw) (norm_restrLift_extendSig_lt _ hR0 hw')
    (fun c hcL hcX => extendParam_lift_corr hmM hmn hmn' hvd hdN hdN' hY C hCY w hcL hcX) hsH hs0 hsT
  refine consFQ_centre hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ hmn hmn' C (C.image G.cellMap) _ _
    cset bset cset' bset' rM g (Quad.move U v) (Quad.move U' v') K K' A _ _ hZX hZZ hFP hFP' ha₅ h4
    (hΦ.qBox4 hmarg hZY) (rows_cubeOK (zSigma_cubes G.hD G.S.mM G.n hCY hLY) hmarg
      (fun z hz μ _ => (hΦ.1 z hz).1 μ) hΦ.2) hops hB₁ hB₀ hf ?_ hK
  exact rowsQ_rows_transport hG hZX hZZ cset bset cset' bset' hbset hcset hsN hsN' rM g _ _ hRn hRn' D hD hsD hsD'
    (fun c hsc => hrowsY c.val (hZY c.prop) hsc) A

/-- **`consFQ_lift` with the quadruples corresponding on a region `R`** containing the boxes of the radius `4` about
the fine sites of the cells of `Y` (`hRY`). -/
theorem consFQ_liftR (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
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
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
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
          ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (rM g : ℝ)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (D : ℕ) (hD : 17 * hS G.S + 4 ≤ D)
    (hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hv : LieCQuad GG v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hv' : LieCQuad GG v') (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    {R : Set (Site (SequenceAverages.N0 G.T))} (hΦ : G.QuadCorrR (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) R (Quad.move U v) (Quad.move U' v'))
    (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
    (hdeep : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hmarg : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c →
      ∀ z : Site (SequenceAverages.N0 G.T),
        (∀ i, |(z i - x i).valMinAbs| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ)) → z ∈ G.X)
    (hrowsY : ∀ c : LBond G.T, c.1.2.1 ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c → c.scale = G.n →
      (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (D : ℤ)) →
        upN (hS G.T) G.T.mT G.T.k G.n (ofs (crd G.T G.n c.1.2.1) w) ∈ G.X) ∧
      AgreeP G.τ.σ (Quad.move U v).U (Quad.move U' v').U (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))
        (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))) (radL (hS G.T) G.n (16 * hS G.S + 4)))
    (hRY : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c →
      ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ R)
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadmQ' : WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
      (G.T'.ef ⁻¹' (⋃ c ∈ Y.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)) (Quad.move U' v'))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (C : Finset (Tor (ellT G.T.L G.T.mT))) (hCY : C ⊆ Y)
    (K : Form1 N (SequenceAverages.N0 G.T) → ℂ) (K' : Form1 N (SequenceAverages.N0 G.T') → ℂ)
    (hK : ∀ H H', G.Carried (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C)
      (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)))) H H' → K' H' = K H)
    (w : liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C) → ℂ) (hw : w ∈ openPoly (Real.exp κp))
    (hin : G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ cset bset rM g (Quad.move U v)
      (Quad.move U' v') A (centreYc G.S G.n G.mw G.hmw G.hC C)
      (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)))
      (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)))
        (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C))
          (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) w)))
      (centreYc G.S' G.n G.mw G.hmw' G.hC' (C.image G.cellMap))
      (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
        (Y.image G.cellMap \ C.image G.cellMap)))
      (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
          (Y.image G.cellMap \ C.image G.cellMap)))
        (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
            (Y.image G.cellMap \ C.image G.cellMap))
          (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
              (Y.image G.cellMap \ C.image G.cellMap))
            (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hY C hCY).symm))))) :
    consFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅
        hG hmn' (C.image G.cellMap) cset' bset' rM g (Quad.move U' v') K'
        (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
          (Y.image G.cellMap \ C.image G.cellMap)) (G.transportNL A)
        (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
            (Y.image G.cellMap \ C.image G.cellMap))
          (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hY C hCY).symm)) =
      consFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn C
        cset bset rM g (Quad.move U v) K (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) A
        (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) w) := by
  have hmn'' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k := by rw [← hmM]; exact hmn'
  have hgY : ∀ c ∈ Y, GoodCell (G := G) c := fun c hc => goodCell_of_lat (hY c hc).1 (hY c hc).2
  have hσ := sub_centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C (fun c hc => (hY c (hCY hc)).1) fun c hc => (hY c hc).1
  have hσ' := sub_centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap)
    (fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hY d (hCY hd)).1 (hY d (hCY hd)).2)
    fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hY d hd).1 (hY d hd).2
  have hLY : finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) ⊆ Y := by
    rw [finT_liftF hσ]; exact Finset.sdiff_subset
  have hL' : finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
      (Y.image G.cellMap \ C.image G.cellMap)) =
      (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C))).image G.cellMap := by
    rw [finT_liftF hσ', finT_liftF hσ, image_sdiff_good hgY hCY]
  have hYX := ySites_X hmarg
  have hZX := zSigma_X (G := G) hCY hLY hYX
  have hZZ := zSigma_image hmM hmn hCY hLY hY hdeep hsmP hsmP' hYX (C' := C.image G.cellMap) rfl hL'
  have hZY : ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C)
      ((finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) : Finset _) : Set _) ⊆
        ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c :=
    zSigma_sub_cells G.hD G.S.mM G.n hCY hLY
  have hR0 : (0 : ℝ) < Real.exp κp := Real.exp_pos κp
  have hw' : ∀ i, ‖(w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hY C hCY).symm) i‖ < Real.exp κp :=
    fun i => hw _
  obtain ⟨⟨β, θ, γ', C₇, D₁, D₁', hFP, hFP'⟩, hsH, hs0, hsT, hB₁, hB₀, hf⟩ := hin
  have hσP : ((finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) : Finset _) : Set _) ⊆
      paramCubes (S := G.T) G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) := by
    rw [← centreSigma0_coe G.S G.n G.mw G.hmw G.hC hmn C]
    exact fun c hc => finT_sub _ hc
  have hσP' : ((finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
      (Y.image G.cellMap \ C.image G.cellMap)) : Finset _) : Set _) ⊆
        paramCubes (S := G.T') G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' (C.image G.cellMap)) := by
    rw [← centreSigma0_coe G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap)]
    exact fun c hc => finT_sub _ hc
  have hYXR : G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆ G.X ∩ R := fun x hx =>
    ⟨hYX hx, by have := hRY x hx 0 (fun i => by simp); rwa [ofs_zero] at this⟩
  have hops := paramOps_lift hG hFH hF0 hFT hmM hvd hdN hdN' hmn hmn'' hXcell hsmw hCY hLY hY hdeep hsmP hsmP' hYX
    (C' := C.image G.cellMap) rfl hL' hZX hZZ (hPF _) (hPF' _) hσP hσP' U v hv hs U' v' hv' hs' hadmQ hadmQ' hadm𝔔
    (hΦ.eqOn_sub hYXR subset_rfl) _ _ (norm_restrLift_extendSig_lt _ hR0 hw) (norm_restrLift_extendSig_lt _ hR0 hw')
    (fun c hcL hcX => extendParam_lift_corr hmM hmn hmn' hvd hdN hdN' hY C hCY w hcL hcX) hsH hs0 hsT
  refine consFQ_centre hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ hmn hmn' C (C.image G.cellMap) _ _
    cset bset cset' bset' rM g (Quad.move U v) (Quad.move U' v') K K' A _ _ hZX hZZ hFP hFP' ha₅ h4
    (hΦ.qBox4 hmarg hZY (fun x hx w hw => hRY x (hZY hx) w hw)) (rows_cubeOK (zSigma_cubes G.hD G.S.mM G.n hCY hLY) hmarg
      (fun z hz μ _ => (hΦ.1 z hz).1 μ) hΦ.2) hops hB₁ hB₀ hf ?_ hK
  exact rowsQ_rows_transport hG hZX hZZ cset bset cset' bset' hbset hcset hsN hsN' rM g _ _ hRn hRn' D hD hsD hsD'
    (fun c hsc => hrowsY c.val (hZY c.prop) hsc) A

/-- **The terms of a constituent of `F12` and of its image agree** (see the module documentation): the hypothesis `h₁` of
`K12_sum_transport`. -/
theorem consTerm_F12 (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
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
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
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
          ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (rM g : ℝ)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (D : ℕ) (hD : 17 * hS G.S + 4 ≤ D)
    (hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hv : LieCQuad GG v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hv' : LieCQuad GG v') (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hΦ : G.QuadCorr (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) (Quad.move U v) (Quad.move U' v'))
    (hR : YRegion G Y)
    (hrowsY : ∀ c : LBond G.T, c.1.2.1 ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c → c.scale = G.n →
      (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (D : ℤ)) →
        upN (hS G.T) G.T.mT G.T.k G.n (ofs (crd G.T G.n c.1.2.1) w) ∈ G.X) ∧
      AgreeP G.τ.σ (Quad.move U v).U (Quad.move U' v').U (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))
        (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))) (radL (hS G.T) G.n (16 * hS G.S + 4)))
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadmQ' : WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
      (G.T'.ef ⁻¹' (⋃ c ∈ Y.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)) (Quad.move U' v'))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
    (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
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
    {k : ConsIdx G.S G.n} (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y)
    (h𝔟 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
      (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
        (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (h𝔟' : Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T')
      (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))))
        (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL A))) ≤ c₁₂)
    (hKan : ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
        cset bset rM g (Quad.move U v) A p))
    (hKan' : ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
        cset' bset' rM g (Quad.move U' v') (G.transportNL A) p))
    (hin : ∀ w ∈ openPoly (Real.exp κp), G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
      cset bset rM g (Quad.move U v) (Quad.move U' v') A (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
      (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
      (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
      (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm))))) :
    consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
        (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) cset' bset' rM g (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k))
        (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (G.transportNL A) =
      consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k)
        (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)) A := by
  have hCY : (consCc G.S G.n G.mw G.hmw G.hC hmn k) ⊆ Y := (Finset.mem_filter.1 hk).2
  have hY := hR.good
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by linarith only [hsm, hP0]
  have hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hsm', hP0]
  rw [(consMap_fwd hmM hvd hdN hdN' hmn hab' hMs hMs' hsm hsm' h3s hmn' hR OD OD' hNt T T' hT hT' hk).2]
  have hσ := sub_centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (fun c hc => (hY c (hCY hc)).1) fun c hc => (hY c hc).1
  have hσ' := sub_centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)
    (fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hY d (hCY hd)).1 (hY d (hCY hd)).2)
    fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hY d hd).1 (hY d hd).2
  have hLY : finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) ⊆ Y := by
    rw [finT_liftF hσ]; exact Finset.sdiff_subset
  have hL'Y : finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) ⊆ Y.image G.cellMap := by
    rw [finT_liftF hσ']; exact Finset.sdiff_subset
  have hR0 : (0 : ℝ) < Real.exp κp := Real.exp_pos κp
  have hσP : ((finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) : Finset _) : Set _) ⊆ paramCubes (S := G.T) G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) := by
    rw [← centreSigma0_coe G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)]
    exact fun c hc => finT_sub _ hc
  have hσP' : ((finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) : Finset _) : Set _) ⊆ paramCubes (S := G.T') G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) := by
    rw [← centreSigma0_coe G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)]
    exact fun c hc => finT_sub _ hc
  have hadm := admissible_mono hadmQ (ySigma_sub_cells (T := G.T) G.S.mM G.n hCY hLY)
  have hadm' := admissible_mono hadmQ' (ySigma_sub_cells (T := G.T') G.S'.mM G.n
    (Finset.image_subset_image (f := G.cellMap) hCY) hL'Y)
  refine consTerm_transport hmM hmn hmn' hvd hdN hdN' hY (consCc G.S G.n G.mw G.hmw G.hC hmn k) hCY hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT'
    _ a₅ cset bset cset' bset' rM g (Quad.move U v) (Quad.move U' v') ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) A hsmP hsmP'
    (Real.one_lt_exp_iff.2 hκ) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
  · exact (consFQ_analyticAt_s G.S G.n G.mw G.hmw G.hC G.hD hG hPF hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) hσP cset bset rM g U v hv hs hadm A h𝔟
      ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) _ (norm_extendSig_lt (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) hR0 hw) (hKan _ (norm_extendSig_lt (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) hR0 hw))).comp (extendSig_analyticAt (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)
  · exact (consFQ_analyticAt_s G.S' G.n G.mw G.hmw' G.hC' G.hD' hG hPF' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) hσP' cset' bset' rM g U' v' hv' hs'
      hadm' (G.transportNL A) h𝔟' ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) _ (norm_extendSig_lt (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) hR0 hw)
      (hKan' _ (norm_extendSig_lt (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) hR0 hw))).comp (extendSig_analyticAt (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) w)
  · exact consFQ_lift hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN' hmn hmn' hXcell hsmw
      ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset hsN hsN' rM g hRn hRn' D hD hsD hsD' U v hv hs U' v' hv' hs'
      hΦ hY hR.deepP hsmP hsmP' hR.marg11 hrowsY hadmQ hadmQ' hadm𝔔 A (consCc G.S G.n G.mw G.hmw G.hC hmn k) hCY ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k))
      (fun H H' h => consKfP_consMap hmM hvd hdN hdN' hmn hab' hMs hMs' hsm hsm' h3s hG hR OD OD' hNt T hT Q Q' E E' hE
        β β' hβ cZ cZ' hc Θc hc' Θc' hZq hZq' q hk H H' h.1) w hw (hin w hw)

/-- **`consTerm_F12` with the quadruples corresponding on a region `R`** containing the boxes of the radius `4` about
the fine sites of the cells of `Y` (`hRY`). -/
theorem consTerm_F12R (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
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
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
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
          ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (rM g : ℝ)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (D : ℕ) (hD : 17 * hS G.S + 4 ≤ D)
    (hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hv : LieCQuad GG v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hv' : LieCQuad GG v') (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    {R : Set (Site (SequenceAverages.N0 G.T))} (hΦ : G.QuadCorrR (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) R (Quad.move U v) (Quad.move U' v'))
    (hR : YRegion G Y)
    (hrowsY : ∀ c : LBond G.T, c.1.2.1 ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c → c.scale = G.n →
      (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (D : ℤ)) →
        upN (hS G.T) G.T.mT G.T.k G.n (ofs (crd G.T G.n c.1.2.1) w) ∈ G.X) ∧
      AgreeP G.τ.σ (Quad.move U v).U (Quad.move U' v').U (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))
        (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))) (radL (hS G.T) G.n (16 * hS G.S + 4)))
    (hRY : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c →
      ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ R)
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadmQ' : WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
      (G.T'.ef ⁻¹' (⋃ c ∈ Y.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)) (Quad.move U' v'))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
    (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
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
    {k : ConsIdx G.S G.n} (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y)
    (h𝔟 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
      (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
        (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (h𝔟' : Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T')
      (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))))
        (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL A))) ≤ c₁₂)
    (hKan : ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
        cset bset rM g (Quad.move U v) A p))
    (hKan' : ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
        cset' bset' rM g (Quad.move U' v') (G.transportNL A) p))
    (hin : ∀ w ∈ openPoly (Real.exp κp), G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
      cset bset rM g (Quad.move U v) (Quad.move U' v') A (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
      (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
      (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
      (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm))))) :
    consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
        (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) cset' bset' rM g (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k))
        (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (G.transportNL A) =
      consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k)
        (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)) A := by
  have hCY : (consCc G.S G.n G.mw G.hmw G.hC hmn k) ⊆ Y := (Finset.mem_filter.1 hk).2
  have hY := hR.good
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by linarith only [hsm, hP0]
  have hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hsm', hP0]
  rw [(consMap_fwd hmM hvd hdN hdN' hmn hab' hMs hMs' hsm hsm' h3s hmn' hR OD OD' hNt T T' hT hT' hk).2]
  have hσ := sub_centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (fun c hc => (hY c (hCY hc)).1) fun c hc => (hY c hc).1
  have hσ' := sub_centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)
    (fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hY d (hCY hd)).1 (hY d (hCY hd)).2)
    fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hY d hd).1 (hY d hd).2
  have hLY : finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) ⊆ Y := by
    rw [finT_liftF hσ]; exact Finset.sdiff_subset
  have hL'Y : finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) ⊆ Y.image G.cellMap := by
    rw [finT_liftF hσ']; exact Finset.sdiff_subset
  have hR0 : (0 : ℝ) < Real.exp κp := Real.exp_pos κp
  have hσP : ((finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) : Finset _) : Set _) ⊆ paramCubes (S := G.T) G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) := by
    rw [← centreSigma0_coe G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)]
    exact fun c hc => finT_sub _ hc
  have hσP' : ((finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) : Finset _) : Set _) ⊆ paramCubes (S := G.T') G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) := by
    rw [← centreSigma0_coe G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)]
    exact fun c hc => finT_sub _ hc
  have hadm := admissible_mono hadmQ (ySigma_sub_cells (T := G.T) G.S.mM G.n hCY hLY)
  have hadm' := admissible_mono hadmQ' (ySigma_sub_cells (T := G.T') G.S'.mM G.n
    (Finset.image_subset_image (f := G.cellMap) hCY) hL'Y)
  refine consTerm_transport hmM hmn hmn' hvd hdN hdN' hY (consCc G.S G.n G.mw G.hmw G.hC hmn k) hCY hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT'
    _ a₅ cset bset cset' bset' rM g (Quad.move U v) (Quad.move U' v') ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) A hsmP hsmP'
    (Real.one_lt_exp_iff.2 hκ) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
  · exact (consFQ_analyticAt_s G.S G.n G.mw G.hmw G.hC G.hD hG hPF hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) hσP cset bset rM g U v hv hs hadm A h𝔟
      ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) _ (norm_extendSig_lt (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) hR0 hw) (hKan _ (norm_extendSig_lt (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) hR0 hw))).comp (extendSig_analyticAt (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)
  · exact (consFQ_analyticAt_s G.S' G.n G.mw G.hmw' G.hC' G.hD' hG hPF' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) hσP' cset' bset' rM g U' v' hv' hs'
      hadm' (G.transportNL A) h𝔟' ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) _ (norm_extendSig_lt (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) hR0 hw)
      (hKan' _ (norm_extendSig_lt (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) hR0 hw))).comp (extendSig_analyticAt (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) w)
  · exact consFQ_liftR hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN' hmn hmn' hXcell hsmw
      ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset hsN hsN' rM g hRn hRn' D hD hsD hsD' U v hv hs U' v' hv' hs'
      hΦ hY hR.deepP hsmP hsmP' hR.marg11 hrowsY hRY hadmQ hadmQ' hadm𝔔 A (consCc G.S G.n G.mw G.hmw G.hC hmn k) hCY ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k))
      (fun H H' h => consKfP_consMap hmM hvd hdN hdN' hmn hab' hMs hMs' hsm hsm' h3s hG hR OD OD' hNt T hT Q Q' E E' hE
        β β' hβ cZ cZ' hc Θc hc' Θc' hZq hZq' q hk H H' h.1) w hw (hin w hw)

end WGrid
end GridMaps
end CoreLean
