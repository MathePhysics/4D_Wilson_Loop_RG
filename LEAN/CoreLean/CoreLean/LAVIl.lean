module

public import CoreLean.LAVIk
public import CoreLean.LAPairBg
public import CoreLean.LAPairBgCube

@[expose] public section

/-! # The data of the pairs in the layers exist

BALABAN_CORE.tex, `prop:localised-action`(vi): "Then a function `𝐕(Y; (𝐔, 𝐉), A)` [...] is defined by
`eq:potential-pair` [...] with the critical pair of `Y` in the layers and its transports (Definition `def:layer-pair`,
for the new sequence)". The definition needs a chart of `lem:layer-pair` at the restrictions of `U` and `𝐔` to `Y^♯`;
`lem:layer-pair`(i) gives one as soon as `U` is a gauge field, `A'` has its values in `𝔤^c`, and the plaquettes and the
form are bounded by radii `α₀`, `α₁` with `L^M(α₀ + α₁) ⩽ c_dl`. By (a) and (b) these hold with `α₀ = α₁ = c`
(`layer_hyps_vi`, `t, n' ⩽ c`), so every pair with (a)–(c) and `2L^Mc ⩽ c_dl` has a datum `LayerChoice`
(`layerChoice_nonempty`), and `VlayerDef` is `eq:potential-pair` formed with it (`VlayerDef_eq`).

The background: "The restriction of `(U_{n+1}, J(U_{n+1}))` to `Y^∼`, with the forms `A' = 0`, `K = 0`, `ψ = 0`, and
`p = J(U_{n+1})`, satisfies (a)–(c)". A gauge field `U` with the bounds `RetainedBaseFieldBounds` of the radius `t` on
`Y^{♯∼}` (`eq:plaquette-regular` in the layer form) satisfies (a) with `t`; (b) holds for `A' = 0` with every `n'`; and
(c) holds with `K = ψ = 0`, `p = J(U)` and `γ'₀ = L³t` (`baseBounds_argument_regular`, `localSize_of_p`: at an interior
bond whose first site lies one layer above the second the unit of the first site is `L` times that of the layer of the
bond; FINDINGS F608). So the background has a datum as soon as `t + n' + L³t ⩽ c` (`layerChoice_bg`).
* `layerChoice_nonempty`, `layerChoice_bg`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

open RetainedSmallField SequenceOperators in
/-- **Every pair with (a)–(c) has a datum** (see the module documentation). -/
theorem layerChoice_nonempty (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cdl : ℝ, 0 < cdl ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (hRS : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
      (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
      (Y : Finset (Tor (ellT (TT).L (TT).mT))) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
      (c : ℝ) (hc : (S.L : ℝ) ^ S.mM * (c + c) ≤ cdl)
      (q : PairOn (N := N) S (centreYc S n mw hmw' hC Y)) (t n' γ₀ : ℝ) (ht : 0 < t) (hn' : 0 < n') (hγ₀ : 0 < γ₀)
      (hsum : t + n' + γ₀ ≤ c)
      (U : Config N (SequenceAverages.N0 S)) (A' J : Form1 N (SequenceAverages.N0 S))
      (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S))
      (p : Form1 N (SequenceAverages.N0 S))
      (hU : ∀ μ x, U μ x ∈ G.carrier)
      (ha : RetainedBaseFieldBounds (S := S) hG
        (fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y))) U t)
      (hA'l : ∀ μ x, A' μ x ∈ G.lieC)
      (hb : ∀ x ∈ fineSet S (centreYc S n mw hmw' hC Y), vectorBlockSpacing S x * ‖fun μ => A' μ x‖ +
        vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (aC S) U A' q x‖ ≤ n')
      (hKl : ∀ μ ν x, K μ ν x ∈ G.lieC) (hψl : ∀ x, ψ x ∈ G.lieC) (hpl : ∀ μ x, p μ x ∈ G.lieC)
      (skew : ∀ μ ν x, K ν μ x = -K μ ν x)
      (hJ : ∀ μ x, IsInteriorBond S (fineSet S (centreYc S n mw hmw' hC Y)) μ x →
        J μ x = Ds2 (aC S) U K μ x + D0 (aC S) U ψ μ x + p μ x)
      (hcs : LocalSizeAt (tilde S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y)) U Q.βd γ₀ K ψ p)
      (hq1 : ∀ b, q.1 b = expU ((Complex.I * aC S) • A' b.val.1 b.val.2) * U b.val.1 b.val.2)
      (hq2 : ∀ b, q.2 b = J b.val.1 b.val.2),
      ∃ d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS c Y q, d.t = t ∧ d.U = U ∧ d.A' = A' ∧ d.J = J ∧ d.K = K ∧
        d.ψ = ψ ∧ d.p = p := by
  obtain ⟨cdl, _Cdl, hcdl, _hCdl, hLP⟩ := layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀
  refine ⟨cdl, hcdl, ?_⟩
  intro S n mw hmw' hC Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ hmn Y hYL c hc q t n' γ₀ ht hn' hγ₀ hsum U A' J K ψ p hU ha
    hA'l hb hKl hψl hpl skew hJ hcs hq1 hq2
  have hYcube : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) := by
    rw [GridMaps.gridSide_eq_piSide]
    exact ⟨((Y : Set (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT S.L S.mT))),
      fun c hc => (Set.Finite.mem_toFinset _).1 (hYL hc), rfl⟩
  have hc0 : 0 < c := by linarith only [hsum, ht, hn', hγ₀]
  obtain ⟨h1, h2, h3, h4⟩ := layer_hyps_vi S n Q hn hmc hRS (fun _ hx => Or.inl hx) hU ha hA'l hb
  have htc : t ≤ c := by linarith only [hsum, hn', hγ₀]
  have hnc : n' ≤ c := by linarith only [hsum, ht, hγ₀]
  have hV : restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn
        hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells
          (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le))
      (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)
        Q.P.m₁ Q.m₁_le (retained_base_cells
          (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le)) ⁻¹'
        centreYc S n mw hmw' hC Y) (pairConfig S q) =
      supportMove (restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1)
        (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells
          (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)
          Q.P.m₁ Q.m₁_le (retained_base_cells
            (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le)) ⁻¹'
          centreYc S n mw hmw' hC Y) U) (fun b => A' b.val.1 b.val.2) := by
    funext b
    have e1 : pairConfig S q b.val.1 b.val.2 = q.1 ⟨(b.val.1, b.val.2), b.2⟩ := dite_eq_left b.2
    show pairConfig S q b.val.1 b.val.2 = _
    rw [e1, hq1]
    rfl
  have hch := (hLP S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube c c hc0 hc0 hc _ _ _
    h1 h2 hV (fun i hi μ ν x hμν hP => (h3 i hi μ ν x hμν hP).trans (mul_le_mul_of_nonneg_right htc (sq_nonneg _)))
    (fun i hi b hb' => (h4 i hi b hb').trans hnc)).1.1
  obtain ⟨d⟩ := hch
  exact ⟨⟨t, n', γ₀, ht, hn', hγ₀, hsum, U, A', J, K, ψ, p, hU, ha, hA'l, hb, hKl, hψl, hpl, skew, hJ, hcs, hq1, hq2,
    d⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open RetainedSmallField SequenceOperators in
/-- **The background has a datum** (see the module documentation). -/
theorem layerChoice_bg (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cdl : ℝ, 0 < cdl ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (hRS : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
      (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
      (hR2 : 2 ≤ S.R * S.L ^ S.mM)
      (Y : Finset (Tor (ellT (TT).L (TT).mT))) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
      (c : ℝ) (hc : (S.L : ℝ) ^ S.mM * (c + c) ≤ cdl)
      (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.carrier) (t n' : ℝ) (ht : 0 < t) (hn' : 0 < n')
      (hsum : t + n' + (S.L : ℝ) ^ 3 * t ≤ c)
      (hB : RetainedBaseFieldBounds (S := S) hG
        (fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y))) U t)
      (q : PairOn (N := N) S (centreYc S n mw hmw' hC Y)) (hq1 : ∀ b, q.1 b = U b.val.1 b.val.2)
      (hq2 : ∀ b, q.2 b = current (aC S) hG U b.val.1 b.val.2),
      ∃ d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS c Y q, d.t = t ∧ d.U = U ∧ d.A' = 0 ∧
        d.J = current (aC S) hG U ∧ d.K = 0 ∧ d.ψ = 0 ∧ d.p = current (aC S) hG U := by
  obtain ⟨cdl, hcdl, hLC⟩ := layerChoice_nonempty G hG hGc hconn R₀ hR₀ P₀ hP₀
  refine ⟨cdl, hcdl, ?_⟩
  intro S n mw hmw' hC Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ hmn hR2 Y hYL c hc U hU t n' ht hn' hsum hB q hq1 hq2
  have hL3 : 0 < (S.L : ℝ) ^ 3 := by have := S.Lpos; positivity
  have hUc : ∀ μ x, U μ x ∈ G.complexified := fun μ x => AverageHolo.carrier_le_complexified G hGc hconn (hU μ x)
  -- (c): the current at the interior bonds, in the unit of the first site
  have hcur := (WalkFamilies.baseBounds_argument_regular hG S hR2 ht.le hB).2
  have hcs := localSize_of_p (X := tilde S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y)) U Q.βd
    (mul_pos hL3 ht).le (current (aC S) hG U) (fun x _ μ hI => hcur μ x hI)
  refine hLC S n mw hmw' hC Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ hmn Y hYL c hc q t n' ((S.L : ℝ) ^ 3 * t) ht hn'
    (mul_pos hL3 ht) hsum U 0 (current (aC S) hG U) 0 0 (current (aC S) hG U) hU hB (fun _ _ => CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG)
    (fun x _ => ?_) (fun _ _ _ => CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG) (fun _ => CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG)
    (fun μ x => current_mem _ hG hUc μ x) (fun _ _ _ => by simp) (fun μ x _ => ?_) hcs
    (fun b => ?_) hq2
  · -- (b) for `A' = 0`
    have e : (fun q : Fin 4 × Fin 4 => Transports.gradU (aC S) U (0 : Form1 N (SequenceAverages.N0 S)) q x) = 0 := by
      funext q
      simp [Transports.gradU, Dfw, Ad]
    rw [e]
    have e2 : (fun μ => (0 : Form1 N (SequenceAverages.N0 S)) μ x) = 0 := rfl
    rw [e2]
    simp only [norm_zero, mul_zero, add_zero]
    exact hn'.le
  · -- the second entry is `D^*_U0 + D_U0 + J(U)`
    rw [WalkFamilies.Ds2_zero, WalkFamilies.D0_zero]
    simp
  · -- the configuration is `e^{0}U = U`
    rw [hq1]
    simp [expU_zero]

/-- **The potential at a datum whose quadruple and critical pair are those of the background** (see the module
documentation). -/
theorem VlayerDef_bg_of (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∀ cdl₂ Cdl₂ c5' B2' ϱs Cj : ℝ,
    cdl₂ = LAc.cpdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cdl₂ = LAc.cpCdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    c5' = LAc.cpc5 G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    B2' = LAc.cpB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    ϱs = LAc.cpϱs G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cj = LAc.cpCj G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    0 < cdl₂ ∧ 0 < Cdl₂ ∧ 0 < c5' ∧ 0 < B2' ∧ 0 < Cj ∧
    ∀ cG cdl Cdl c₀ a Cct cr Cbr cd Cbd : ℝ,
    cG = LAc.cG G hG hGc hconn R₀ P₀ hP₀ →
    cdl = LAc.cdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cdl = LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    c₀ = LAc.c₀ G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    a = LAc.a G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    Cct = LAc.Cct G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    cr = LAc.cr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    Cbr = LAc.Cbr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    cd = LAc.cd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    Cbd = LAc.Cbd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (hSh : hS S = h) {αl₀ αl₁ : ℝ}
 {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
 (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
 {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
 (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
 (ω0 : I0 → RWalk hD RW)
 (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
 (ωT : IT → RWalk hD RW)
 (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
 Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
 (a₃ a₅ : ℝ) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
 (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
 (g : ℝ) (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (h3L : 3 * S.L ≤ S.L ^ mw)
 (hR8 : 8 ≤ S.R) (hcO : ∀ c ∈ cset, c ∈ cO S n)
 {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κ₁) (hc₁₂ : 0 ≤ c₁₂)
 (hPF : ∀ C : Finset (Tor (ellT (TT).L (TT).mT)), PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT
 KT c₁₂ C₁₉ a₃ a₅)
 (Y : Finset (Tor (ellT (TT).L (TT).mT)))
 (UY : Config N (SequenceAverages.N0 (TT))) (Tr : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
 (A : Form1 N (nn (hS S) S.mT S.k n)) (AT : Form1 N (nn (hS S) S.mT S.k n))
    (hAT : AT = transA S n Tr A)
 (K₁₂ : Finset (RetainedSmallField.ConsIdx S n))


 -- the old terms and the cubes of the step
 (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
 (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
 (hM6 : 6 ≤ S.L ^ S.mM) (hRS : 27 ≤ S.R) (hΩ2 : S.Ω (n + 2) = ∅) (hLS : 15 ≤ S.L) (hmM : 1 ≤ S.mM)
 (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
 (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
 RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
 (hsmc : (S.L : ℝ) ^ S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)) ≤ c₀) (C₁₇ : ℝ)
 (hC₁₇ : 0 ≤ C₁₇) (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)))) ≤ 1)
 (cc : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}), RetainedSmallField.CubeChart Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1)
 (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
 RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁) (RetainedSmallField.baseSite S m k.1))
 (hgw : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U A', (gg m k).w q U A' = (cc m k).w q U)
 (hdec : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U A', RetainedSmallField.CubePairRep Q (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S m k.1) (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁) q U A' →
 ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
 ∀ x ∈ RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1), (gg m k).w q U A' x = wr x * wc x ∧
 ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁))))
 (hb : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U' A', RetainedSmallField.CubePairRep Q (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S m k.1) (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁) q U' A' →
 sp S.L S.k (m + 1) * RetainedSmallField.sup1On S (RetainedSmallField.cube4 S m k.1) ((gg m k).h q U' A') ≤
 C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁)) ∧
 sp S.L S.k (m + 1) ^ (2 : ℕ) * RetainedSmallField.supGradOn S (RetainedSmallField.cube4 S m k.1) (fun _ _ => 1)
 ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁)) ∧
 sp S.L S.k (m + 1) ^ (2 : ℕ) * RetainedSmallField.holderGradOn S (RetainedSmallField.cube4 S m k.1) (m + 1)
 (fun _ _ => 1) Q.βd ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁)) ∧
 landauFieldNorm (S := RetainedSmallField.derivedSeq S hG Q.P Q.mc (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) Q.mc_le (RetainedSmallField.cube0 S m k.1))
 (fun _ _ => 1) (fun _ => 1) ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁)) ∧
 ((∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
 (∀ y : BPt (RetainedSmallField.derivedSeq S hG Q.P Q.mc (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) Q.mc_le (RetainedSmallField.cube0 S m k.1)),
 g' (crd S 0 y.val.2) = 1) ∧
 ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) μ →
 RetainedSmallField.cubeDerived Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 q U' μ x = (RetainedSmallField.pairConfig S q).gauge g' μ x) →
 ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) μ →
 (RetainedSmallField.pairConfig S q).gauge (RetainedSmallField.cubeTheta (gg m k) q U' A') μ x =
 expU ((Complex.I * aC S) • (gg m k).h q U' A' μ x)))
 -- the two charts: real parts, forms, restrictions to the cubes
 (U₀ : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S))
 -- the old terms are regular terms, and the field bounds at the critical quadruple
 {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
 (T : ∀ j : ℕ, RetainedSmallField.RegularTerms (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T j).E)
 (η : ℝ) (hη : 0 < η) (hC1 : Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁))) ≤ 1)
 (hC2 : 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁)
 (hββ : β = Q.βd) (hC₁₉ : 0 ≤ C₁₉) (hLT : 2 ≤ (TT).L) (h27T : 27 ≤ (TT).R) (hθ : 0 < θ)
 (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
 (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ0 : 0 ≤ β)
 (hN : 4 * (TT).L ^ n < SequenceAverages.N0 (TT)) (hN4 : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT))
 (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM)
 (hbO : ∀ b ∈ bset, b ∈ bO S n)
 (hηB : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g AT + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g AT) ^ (2 : ℕ)))) ≤ η)
 (hR2 : 2 * S.L ≤ (TT).R) (hRMr : 2 * (S.L : ℝ) ≤ (((TT).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ (3 : ℕ) ≤ S.L ^ mw)
 (hcc : ccube ≤ min cr cd) 
 (hs1 : 16 * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * gFormNorm S n g (AT)) ≤ a7 (hS S) rM)
 (hs2 : 16 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * gFormNorm S n g (AT)) ^ (2 : ℕ)) ≤ a7 (hS S) rM)
 (hd1 : (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT) ≤ a7 (hS S) rM)

 (hd2 : 16 * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT)) ^ (2 : ℕ)))) ≤ c₁₂)
 (hmc : Q.mc ≤ S.mM),
    let SY := RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' (centreYc S n mw hmw' hC Y)
    ∀ (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    (hMw : Q.layer.Mw = (S.L : ℝ) ^ mw) (hRW : Q.layer.RW = RW) (hϱs : ϱs ≤ (S.L : ℝ) ^ mw)
    (cGam cGam' : ℝ) (hcG0 : 0 < cGam') (hcG1 : cGam' ≤ cGam) (hcG2 : cGam ≤ cE) (hcE : cE ≤ ccube)
    (hc48 : ccube ≤ 1 / 48) (hγ0 : 0 < γ) (hβp : 0 < β) (hβ1 : β < 1)
    (hαl₀ : 0 < αl₀) (hαl₁ : 0 < αl₁) (hsmall : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ min cdl cdl₂)
    (h6 : 6 * Cdl * αl₁ ≤ 1 / 8)
    (c : ℝ) (hcα₀ : c ≤ αl₀) (hcα₁ : c ≤ αl₁)
    (q : RetainedSmallField.PairOn (N := N) S (centreYc S n mw hmw' hC Y))
    (c₁ : LayerChoice S n mw hmw' hC hG Q hn hmc hRS c Y q)
    (hz1 : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ * (αl₀ + αl₁) ≤ c5')
    (hz2 : 16 * (S.L : ℝ) ^ (3 : ℕ) * Cdl₂ * (αl₀ + αl₁) < γ)
    (hz3 : 2 * (S.L : ℝ) ^ (2 : ℕ) * B2' * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ *
      (αl₀ + αl₁) + (S.L : ℝ) ^ (2 : ℕ) * Cdl₂ * αl₁ < cGam')
    (hJγ : Cj * (S.L : ℝ) ^ 3 * (αl₀ + αl₁) < γ)
    (hUYd : UY = chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (hTrd : Tr = chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (hU₀d : U₀ = chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (hFd : F = chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (hAl : ∀ ν z, A ν z ∈ G.lieC) (hsmG : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ cG)
    -- the first three terms (`VpairQ_congr_rep`)
    {𝔔 : DomFamily (S := TT) (hM := hM) (hR := hR) (N := N)}
    (hSEH : GridMaps.SEProper 𝔔 (VOk G) ωH KH) (hSE0 : GridMaps.SEProper 𝔔 (VOk G) ω0 K0)
    (hSET : GridMaps.SEProper 𝔔 (VOk G) ωT KT) (hM3 : 3 ≤ (TT).mM)
    (hqG : ∀ b, q.1 b ∈ G.complexified)
    (hdisj : ∀ i ∈ RetainedSmallField.consK3 S n, i ∉ K₁₂)
    (h𝔔 : 𝔔 = QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    -- the sizes of `layer_hall`: the quadruples of all the data are admissible and their transported fields small
    (hm1 : 6 * S.L * (21 * S.L) * S.L ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀ ≤ S.L ^ mw)
    (hct : (S.L : ℝ) ^ S.mM * (c + c) ≤ LAc.lct G hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hc5c : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀) *
      ((S.L : ℝ) ^ (3 : ℕ) * c) ≤ LAc.vqc5 G hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hcGc : 2 * (S.L : ℝ) ^ (2 : ℕ) * LAc.vqB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw +
      2 * (S.L : ℝ) ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀) * ((S.L : ℝ) ^ (3 : ℕ) * c) + (S.L : ℝ) ^ (2 : ℕ) * c < cGam')
    (hγc : 16 * (S.L : ℝ) ^ (3 : ℕ) * c < γ)
    (hs3 : (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) ≤ a7 (hS S) rM)
    (hs4 : Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) +
      2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) *
        (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) ≤ c₁₂)
    -- the background quadruple `q_b` and the functions `Kf` of the constituents at the background
    (qb : Quad (TT) N) (Kf : RetainedSmallField.ConsIdx S n → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    -- the fourth terms at the critical pair are those at `q_b`
    (hcube : ∀ Y₀ : Finset (Tor (ellT (TT).L (TT).mT)), Y₀ ⊆ (lat_piSide_finite (S := TT) hmn).toFinset →
      enl2Cells S n mw hmw' hC hmn Y₀ = Y → ∀ i ∈ (RetainedSmallField.consK3 S n), i ∉ K₁₂ → (consCc S n mw hmw' hC hmn) i ⊆ Y₀ →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn ((consCc S n mw hmw' hC hmn) i) cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) ((RetainedSmallField.critKf hn Q OD E βo cZ gg UY U₀ F) i) (Y₀ \ (consCc S n mw hmw' hC hmn) i) AT =
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn ((consCc S n mw hmw' hC hmn) i) cset bset rM g qb (Kf i) (Y₀ \ (consCc S n mw hmw' hC hmn) i) A)
    -- the first three terms at the quadruple of `c₁` are those at `q_b`
    (hKs : ∀ μ ν x, qb.K ν μ x = -qb.K μ ν x)
    {W Wa : Set (Site (SequenceAverages.N0 (TT)))}
    (hadmS : WalkFamilies.Admissible hD RW 𝔔 Wa (⟨(repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).U, qb.K, qb.ψ, qb.p⟩ : Quad (TT) N))
    (hadm' : WalkFamilies.Admissible hD RW 𝔔 Wa (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p))
    (hJb : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) W μ x → (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).J μ x = (⟨(repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).U, qb.K, qb.ψ, qb.p⟩ : Quad (TT) N).J μ x)
    (hYW : (TT).ef ⁻¹' centreYc S n mw hmw' hC Y ⊆ W) (hYWa : (TT).ef ⁻¹' centreYc S n mw hmw' hC Y ⊆ Wa)
    (hKf : ∀ i ∈ K₁₂, (consCc S n mw hmw' hC hmn) i ⊆ Y → (RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S (centreYc S n mw hmw' hC Y) X q) (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1)) i = Kf i)
    (hVg : VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (⟨(repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).U, qb.K, qb.ψ, qb.p⟩ : Quad (TT) N) Y A = VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) qb Y A)
    (hVJ : VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) (⟨(repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).U, qb.K, qb.ψ, qb.p⟩ : Quad (TT) N) Y A =
      VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) qb Y A)
    (hcons : ∀ i ∈ K₁₂, (consCc S n mw hmw' hC hmn) i ⊆ Y →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn ((consCc S n mw hmw' hC hmn) i) cset bset rM g (⟨(repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).U, qb.K, qb.ψ, qb.p⟩ : Quad (TT) N) (Kf i) (Y \ (consCc S n mw hmw' hC hmn) i) A =
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn ((consCc S n mw hmw' hC hmn) i) cset bset rM g qb (Kf i) (Y \ (consCc S n mw hmw' hC hmn) i) A),
    VlayerDef S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Q hn hmc hRS OD E βo cZ gg K₁₂ c Y q A =
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) qb Y A + VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) qb Y A +
        VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g qb K₁₂ (RetainedSmallField.consK3 S n) (consCc S n mw hmw' hC hmn) Kf Y A := by
  intro cdl₂ Cdl₂ c5' B2' ϱs Cj e₁ e₂ e₃ e₄ e₅ e₆
  obtain ⟨hcdl₂, hCdl₂, hc5', hB2', hCj, hK⟩ :=
    VlayerDef_eq G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h h28 rM hrM cdl₂ Cdl₂ c5' B2' ϱs Cj e₁ e₂ e₃ e₄ e₅ e₆
  refine ⟨hcdl₂, hCdl₂, hc5', hB2', hCj, ?_⟩
  intro cG cdl Cdl c₀ a Cct cr Cbr cd Cbd hcGE hcdlE hCdlE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  have hK' := hK cG cdl Cdl c₀ a Cct cr Cbr cd Cbd hcGE hcdlE hCdlE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  intro S n mw hmw' hC hSh αl₀ αl₁ hM hR hD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y UY Tr A AT hAT K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ F α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1 hs2 hd1 hd2 hmc SY TY Yf hYL hsz hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 c hcα₀ hcα₁ q c₁ hz1 hz2 hz3 hJγ hUYd hTrd hU₀d hFd hAl hsmG 𝔔 hSEH hSE0 hSET hM3 hqG hdisj h𝔔 hm1 hct hc5c hcGc hγc hs3 hs4 qb Kf hcube hKs W Wa hadmS hadm' hJb hYW hYWa hKf hVg hVJ hcons
  rw [@hK' S n mw hmw' hC hSh αl₀ αl₁ hM hR hD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y UY Tr A AT hAT K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ F α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1 hs2 hd1 hd2 hmc hYL hsz hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 c hcα₀ hcα₁ q c₁ hz1 hz2 hz3 hJγ hUYd hTrd hU₀d hFd hAl hsmG 𝔔 hSEH hSE0 hSET hM3 hqG hdisj h𝔔 hm1 hct hc5c hcGc hγc hs3 hs4]
  exact VpairQ_background S n mw hmw' hC hD hSEH hSE0 hSET hM3 a₃ a₅ hG hmn cset bset rM g _ _ qb K₁₂ (RetainedSmallField.consK3 S n) (RetainedSmallField.consK3 S n) hdisj
    (consCc S n mw hmw' hC hmn) _ _ Kf Y A AT (fun _ _ _ => rfl) hcube ⟨fun μ x => RetainedSmallField.pairConfig_mem S hqG μ x, c₁.skew⟩ hKs
    hadmS hadm' hJb hYW hYWa hKf hVg hVJ hcons

open RetainedSmallField in
/-- **A chart of two equal configurations** has the field `0` and the critical configuration `U₀` (`chart_field_self`,
`chart_critical_self`). -/
theorem chart_facts_of_eq {G : GaugeGroup N} {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L}
    {hm : P.m₁ ≤ Q.mM} {Y : Set (Tor (ellT Q.L Q.mT))}
    {U V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N}
    (d : SupportChart hG Q P hm Y U V) (h : V = U) :
    d.field = 0 ∧ d.critical = supportedConfigValue (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) d.U₀ := by
  subst h
  exact ⟨chart_field_self d, chart_critical_self d⟩

open RetainedSmallField SequenceOperators in
/-- **The chart of a datum at the background** (`lem:layer-pair`(iii); see the module documentation): at a datum whose
gauge field is a regular, critical gauge field `U` in the axial gauge and whose form `A'` vanishes, the chart has the
field `0`, its critical configuration and its real part are `U` on the bonds of `Y^{∼−2}`, and its transports are `id`
at the sites of `Y^{∼−2}`. -/
theorem layerChoice_bg_chart (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cdl : ℝ, 0 < cdl ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (hRS : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
      (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
      (Y : Finset (Tor (ellT (TT).L (TT).mT))) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
      (c : ℝ) (hc : (S.L : ℝ) ^ S.mM * (c + c) ≤ cdl)
      (q : PairOn (N := N) S (centreYc S n mw hmw' hC Y)) (d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS c Y q)
      (U : Config N (SequenceAverages.N0 S)) (hdU : d.U = U) (hdA : d.A' = 0)
      (hreg : RetainedGauge.RegularField S hG U Q.P.aV0) (hcrit : RetainedVariational.CriticalField S hG U)
      (hax : IsAxialGauge S U),
      chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d.chart = 0 ∧
      (∀ μ x, x ∈ (TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) → x + unit _ μ ∈ (TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) →
        chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d.chart μ x = U μ x ∧
        chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d.chart μ x = U μ x) ∧
      ∀ x ∈ (TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)), chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d.chart x = 1 := by
  obtain ⟨cdl, _Cdl, hcdl, _hCdl, hLP⟩ := layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀
  refine ⟨cdl, hcdl, ?_⟩
  intro S n mw hmw' hC Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ hmn Y hYL c hc q d U hdU hdA hreg hcrit hax
  have hYcube : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) := by
    rw [GridMaps.gridSide_eq_piSide]
    exact ⟨((Y : Set (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT S.L S.mT))),
      fun c hc => (Set.Finite.mem_toFinset _).1 (hYL hc), rfl⟩
  have hc0 : 0 < c := by linarith only [d.hsum, d.ht, d.hn', d.hγ₀]
  obtain ⟨h1, h2, h3, h4⟩ := layer_hyps_vi S n Q hn hmc hRS (fun _ hx => Or.inl hx) d.hU d.ha d.hA'l d.hb
  have htc : d.t ≤ c := by linarith only [d.hsum, d.hn', d.hγ₀]
  have hnc : d.n' ≤ c := by linarith only [d.hsum, d.ht, d.hγ₀]
  have hV : restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) ⁻¹' centreYc S n mw hmw' hC Y) (pairConfig S q) =
      supportMove (restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) ⁻¹' centreYc S n mw hmw' hC Y) d.U) (fun b => d.A' b.val.1 b.val.2) := by
    funext b
    have e1 : pairConfig S q b.val.1 b.val.2 = q.1 ⟨(b.val.1, b.val.2), b.2⟩ := dite_eq_left b.2
    show pairConfig S q b.val.1 b.val.2 = _
    rw [e1, d.hq1]
    rfl
  obtain ⟨-, -, hiii, -⟩ := hLP S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube c c hc0 hc0 hc _ _ _
    h1 h2 hV (fun i hi μ ν x hμν hP => (h3 i hi μ ν x hμν hP).trans (mul_le_mul_of_nonneg_right htc (sq_nonneg _)))
    (fun i hi b hb' => (h4 i hi b hb').trans hnc)
  obtain ⟨hcr, htr⟩ := hiii U hreg hcrit hax (by rw [hdU]) (fun b => by rw [hdA]; rfl) d.chart
  have hVU : restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) ⁻¹' centreYc S n mw hmw' hC Y) (pairConfig S q) = restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) ⁻¹' centreYc S n mw hmw' hC Y) d.U := by
    rw [hV, hdA]
    exact supportMove_zero _
  obtain ⟨hF0, hc0'⟩ := chart_facts_of_eq d.chart hVU
  have hW : ∀ x, x ∈ (TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) →
      x ∈ SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 (centreYc S n mw hmw' hC Y) := fun x hx => by
    rw [GridMaps.gridSide_eq_piSide]
    exact hx
  refine ⟨hF0, fun μ x hx hx' => ?_, fun x hx => htr x (hW x hx)⟩
  have e := hcr μ x ⟨hW x hx, hW _ hx'⟩
  refine ⟨e, ?_⟩
  show supportedConfigValue (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) ⁻¹' centreYc S n mw hmw' hC Y) d.chart.U₀ μ x = U μ x
  rw [← hc0']
  exact e

/-- **The potential of `Y` at the background** (`prop:localised-action`(vi), the background; see the module
documentation): at the datum `c₁` of the background `U` (`layerChoice_bg`), `VlayerDef` equals the potential
`eq:potential-background` at a quadruple `q_b` of the background, with the functions `consKf` of the background and the
cubes of all the levels. The fourth terms agree by `hcube_bg`, with the chart of `c₁` given by `layerChoice_bg_chart`;
the first three terms enter through the hypotheses of `VpairQ_background` (`hadmS`, `hadm'`, `hJb`, `hYW`, `hYWa`, `hKf`,
`hVg`, `hVJ`, `hcons`). -/
theorem VlayerDef_background (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∀ cdl₂ Cdl₂ c5' B2' ϱs Cj : ℝ,
    cdl₂ = LAc.cpdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cdl₂ = LAc.cpCdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    c5' = LAc.cpc5 G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    B2' = LAc.cpB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    ϱs = LAc.cpϱs G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cj = LAc.cpCj G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    ∃ cbg : ℝ, 0 < cbg ∧ 0 < cdl₂ ∧ 0 < Cdl₂ ∧ 0 < c5' ∧ 0 < B2' ∧ 0 < Cj ∧
    ∀ cG cdl Cdl c₀ a Cct cr Cbr cd Cbd : ℝ,
    cG = LAc.cG G hG hGc hconn R₀ P₀ hP₀ →
    cdl = LAc.cdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cdl = LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    c₀ = LAc.c₀ G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    a = LAc.a G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    Cct = LAc.Cct G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    cr = LAc.cr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    Cbr = LAc.Cbr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    cd = LAc.cd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    Cbd = LAc.Cbd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (hSh : hS S = h) {αl₀ αl₁ : ℝ}
 {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
 (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
 {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
 (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
 (ω0 : I0 → RWalk hD RW)
 (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
 (ωT : IT → RWalk hD RW)
 (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
 Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
 (a₃ a₅ : ℝ) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
 (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
 (g : ℝ) (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (h3L : 3 * S.L ≤ S.L ^ mw)
 (hR8 : 8 ≤ S.R) (hcO : ∀ c ∈ cset, c ∈ cO S n)
 {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κ₁) (hc₁₂ : 0 ≤ c₁₂)
 (hPF : ∀ C : Finset (Tor (ellT (TT).L (TT).mT)), PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT
 KT c₁₂ C₁₉ a₃ a₅)
 (Y : Finset (Tor (ellT (TT).L (TT).mT)))
 (UY : Config N (SequenceAverages.N0 (TT))) (Tr : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
 (A : Form1 N (nn (hS S) S.mT S.k n)) (AT : Form1 N (nn (hS S) S.mT S.k n))
    (hAT : AT = transA S n Tr A)
 (K₁₂ : Finset (RetainedSmallField.ConsIdx S n))


 -- the old terms and the cubes of the step
 (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
 (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
 (hM6 : 6 ≤ S.L ^ S.mM) (hRS : 27 ≤ S.R) (hΩ2 : S.Ω (n + 2) = ∅) (hLS : 15 ≤ S.L) (hmM : 1 ≤ S.mM)
 (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
 (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
 RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
 (hsmc : (S.L : ℝ) ^ S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)) ≤ c₀) (C₁₇ : ℝ)
 (hC₁₇ : 0 ≤ C₁₇) (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)))) ≤ 1)
 (cc : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}), RetainedSmallField.CubeChart Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1)
 (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
 RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁) (RetainedSmallField.baseSite S m k.1))
 (hgw : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U A', (gg m k).w q U A' = (cc m k).w q U)
 (hdec : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U A', RetainedSmallField.CubePairRep Q (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S m k.1) (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁) q U A' →
 ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
 ∀ x ∈ RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1), (gg m k).w q U A' x = wr x * wc x ∧
 ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁))))
 (hb : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U' A', RetainedSmallField.CubePairRep Q (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S m k.1) (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁) q U' A' →
 sp S.L S.k (m + 1) * RetainedSmallField.sup1On S (RetainedSmallField.cube4 S m k.1) ((gg m k).h q U' A') ≤
 C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁)) ∧
 sp S.L S.k (m + 1) ^ (2 : ℕ) * RetainedSmallField.supGradOn S (RetainedSmallField.cube4 S m k.1) (fun _ _ => 1)
 ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁)) ∧
 sp S.L S.k (m + 1) ^ (2 : ℕ) * RetainedSmallField.holderGradOn S (RetainedSmallField.cube4 S m k.1) (m + 1)
 (fun _ _ => 1) Q.βd ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁)) ∧
 landauFieldNorm (S := RetainedSmallField.derivedSeq S hG Q.P Q.mc (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) Q.mc_le (RetainedSmallField.cube0 S m k.1))
 (fun _ _ => 1) (fun _ => 1) ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁)) ∧
 ((∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
 (∀ y : BPt (RetainedSmallField.derivedSeq S hG Q.P Q.mc (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) Q.mc_le (RetainedSmallField.cube0 S m k.1)),
 g' (crd S 0 y.val.2) = 1) ∧
 ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) μ →
 RetainedSmallField.cubeDerived Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 q U' μ x = (RetainedSmallField.pairConfig S q).gauge g' μ x) →
 ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) μ →
 (RetainedSmallField.pairConfig S q).gauge (RetainedSmallField.cubeTheta (gg m k) q U' A') μ x =
 expU ((Complex.I * aC S) • (gg m k).h q U' A' μ x)))
 -- the two charts: real parts, forms, restrictions to the cubes
 (U₀ : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S))
 -- the old terms are regular terms, and the field bounds at the critical quadruple
 {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
 (T : ∀ j : ℕ, RetainedSmallField.RegularTerms (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T j).E)
 (η : ℝ) (hη : 0 < η) (hC1 : Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁))) ≤ 1)
 (hC2 : 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁)
 (hββ : β = Q.βd) (hC₁₉ : 0 ≤ C₁₉) (hLT : 2 ≤ (TT).L) (h27T : 27 ≤ (TT).R) (hθ : 0 < θ)
 (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
 (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ0 : 0 ≤ β)
 (hN : 4 * (TT).L ^ n < SequenceAverages.N0 (TT)) (hN4 : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT))
 (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM)
 (hbO : ∀ b ∈ bset, b ∈ bO S n)
 (hηB : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g AT + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g AT) ^ (2 : ℕ)))) ≤ η)
 (hR2 : 2 * S.L ≤ (TT).R) (hRMr : 2 * (S.L : ℝ) ≤ (((TT).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ (3 : ℕ) ≤ S.L ^ mw)
 (hcc : ccube ≤ min cr cd) 
 (hs1 : 16 * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * gFormNorm S n g (AT)) ≤ a7 (hS S) rM)
 (hs2 : 16 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * gFormNorm S n g (AT)) ^ (2 : ℕ)) ≤ a7 (hS S) rM)
 (hd1 : (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT) ≤ a7 (hS S) rM)

 (hd2 : 16 * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT)) ^ (2 : ℕ)))) ≤ c₁₂)
 (hmc : Q.mc ≤ S.mM),
    let SY := RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' (centreYc S n mw hmw' hC Y)
    ∀ (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    (hMw : Q.layer.Mw = (S.L : ℝ) ^ mw) (hRW : Q.layer.RW = RW) (hϱs : ϱs ≤ (S.L : ℝ) ^ mw)
    (cGam cGam' : ℝ) (hcG0 : 0 < cGam') (hcG1 : cGam' ≤ cGam) (hcG2 : cGam ≤ cE) (hcE : cE ≤ ccube)
    (hc48 : ccube ≤ 1 / 48) (hγ0 : 0 < γ) (hβp : 0 < β) (hβ1 : β < 1)
    (hαl₀ : 0 < αl₀) (hαl₁ : 0 < αl₁) (hsmall : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ min cdl cdl₂)
    (h6 : 6 * Cdl * αl₁ ≤ 1 / 8)
    (c : ℝ) (hcα₀ : c ≤ αl₀) (hcα₁ : c ≤ αl₁)
    (q : RetainedSmallField.PairOn (N := N) S (centreYc S n mw hmw' hC Y))
    (c₁ : LayerChoice S n mw hmw' hC hG Q hn hmc hRS c Y q)
    (hz1 : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ * (αl₀ + αl₁) ≤ c5')
    (hz2 : 16 * (S.L : ℝ) ^ (3 : ℕ) * Cdl₂ * (αl₀ + αl₁) < γ)
    (hz3 : 2 * (S.L : ℝ) ^ (2 : ℕ) * B2' * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ *
      (αl₀ + αl₁) + (S.L : ℝ) ^ (2 : ℕ) * Cdl₂ * αl₁ < cGam')
    (hJγ : Cj * (S.L : ℝ) ^ 3 * (αl₀ + αl₁) < γ)
    (hUYd : UY = chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (hTrd : Tr = chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (hU₀d : U₀ = chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (hFd : F = chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (hAl : ∀ ν z, A ν z ∈ G.lieC) (hsmG : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ cG)
    -- the first three terms (`VpairQ_congr_rep`)
    (hSEH : GridMaps.SEProper (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (VOk G) ωH KH) (hSE0 : GridMaps.SEProper (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (VOk G) ω0 K0)
    (hSET : GridMaps.SEProper (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (VOk G) ωT KT) (hM3 : 3 ≤ (TT).mM)
    (hqG : ∀ b, q.1 b ∈ G.complexified)
    (hdisj : ∀ i ∈ RetainedSmallField.consK3 S n, i ∉ K₁₂)
    -- the sizes of `layer_hall`: the quadruples of all the data are admissible and their transported fields small
    (hm1 : 6 * S.L * (21 * S.L) * S.L ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀ ≤ S.L ^ mw)
    (hct : (S.L : ℝ) ^ S.mM * (c + c) ≤ LAc.lct G hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hc5c : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀) *
      ((S.L : ℝ) ^ (3 : ℕ) * c) ≤ LAc.vqc5 G hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hcGc : 2 * (S.L : ℝ) ^ (2 : ℕ) * LAc.vqB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw +
      2 * (S.L : ℝ) ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀) * ((S.L : ℝ) ^ (3 : ℕ) * c) + (S.L : ℝ) ^ (2 : ℕ) * c < cGam')
    (hγc : 16 * (S.L : ℝ) ^ (3 : ℕ) * c < γ)
    (hs3 : (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) ≤ a7 (hS S) rM)
    (hs4 : Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) +
      2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) *
        (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) ≤ c₁₂)
    -- the background `U`, the datum `c₁` at it, and a quadruple `q_b` of the background
    (qb : Quad (TT) N) {αb : ℝ}
    (ggb : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 αb αb (RetainedSmallField.baseSite S m k.1))
    (hgJ : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) (q q' : RetainedSmallField.PairOn (N := N) S (RetainedSmallField.cube0 S m k.1))
      U A', q.1 = q'.1 → (gg m k).h q U A' = (gg m k).h q' U A' ∧ (gg m k).w q U A' = (gg m k).w q' U A')
    (hgb : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U A', (gg m k).h q U A' = (ggb m k).h q U A' ∧
      (gg m k).w q U A' = (ggb m k).w q U A')
    (Ub : Config N (SequenceAverages.N0 S)) (hdU : c₁.U = Ub) (hdA : c₁.A' = 0)
    (hreg : RetainedGauge.RegularField S hG Ub Q.P.aV0) (hcrit : RetainedVariational.CriticalField S hG Ub)
    (hax : RetainedSmallField.IsAxialGauge S Ub) (hcbg : (S.L : ℝ) ^ S.mM * (c + c) ≤ cbg)
    (hUYG : ∀ μ x, UY μ x ∈ G.complexified) (hOkb : VOk G qb) (hqbU : qb.U = Ub)
    (hqbJ : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) ((TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))) μ x →
      qb.J μ x = current (aC (TT)) hG Ub μ x)
    (hadmY : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))) (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))))
    (hadmb : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))) qb)
    (hsmb : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)),
      YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ (TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) →
      16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
        (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) AT)) ≤ c₁₂)
    -- the first three terms at the quadruple of `c₁` are those at `q_b`
    {W Wa : Set (Site (SequenceAverages.N0 (TT)))}
    (hadmS : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Wa (⟨(repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).U, qb.K, qb.ψ, qb.p⟩ : Quad (TT) N))
    (hadm' : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Wa (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p))
    (hJb : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) W μ x → (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).J μ x = (⟨(repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).U, qb.K, qb.ψ, qb.p⟩ : Quad (TT) N).J μ x)
    (hYW : (TT).ef ⁻¹' centreYc S n mw hmw' hC Y ⊆ W) (hYWa : (TT).ef ⁻¹' centreYc S n mw hmw' hC Y ⊆ Wa)
    (hKf : ∀ i ∈ K₁₂, (consCc S n mw hmw' hC hmn) i ⊆ Y → (RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S (centreYc S n mw hmw' hC Y) X q) (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1)) i = (RetainedSmallField.consKf hG Q OD E βo cZ Ub (bgHc Q (Nat.succ_le_of_lt hn) ggb Ub) (bgΘc Q (Nat.succ_le_of_lt hn) ggb Ub)) i)
    (hVg : VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (⟨(repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).U, qb.K, qb.ψ, qb.p⟩ : Quad (TT) N) Y A = VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) qb Y A)
    (hVJ : VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) (⟨(repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).U, qb.K, qb.ψ, qb.p⟩ : Quad (TT) N) Y A =
      VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) qb Y A)
    (hcons : ∀ i ∈ K₁₂, (consCc S n mw hmw' hC hmn) i ⊆ Y →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn ((consCc S n mw hmw' hC hmn) i) cset bset rM g (⟨(repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).U, qb.K, qb.ψ, qb.p⟩ : Quad (TT) N) ((RetainedSmallField.consKf hG Q OD E βo cZ Ub (bgHc Q (Nat.succ_le_of_lt hn) ggb Ub) (bgΘc Q (Nat.succ_le_of_lt hn) ggb Ub)) i) (Y \ (consCc S n mw hmw' hC hmn) i) A =
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn ((consCc S n mw hmw' hC hmn) i) cset bset rM g qb ((RetainedSmallField.consKf hG Q OD E βo cZ Ub (bgHc Q (Nat.succ_le_of_lt hn) ggb Ub) (bgΘc Q (Nat.succ_le_of_lt hn) ggb Ub)) i) (Y \ (consCc S n mw hmw' hC hmn) i) A),
    VlayerDef S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Q hn hmc hRS OD E βo cZ gg K₁₂ c Y q A =
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) qb Y A + VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) qb Y A +
        VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g qb K₁₂ (RetainedSmallField.consK3 S n) (consCc S n mw hmw' hC hmn) (RetainedSmallField.consKf hG Q OD E βo cZ Ub (bgHc Q (Nat.succ_le_of_lt hn) ggb Ub) (bgΘc Q (Nat.succ_le_of_lt hn) ggb Ub)) Y A := by
  intro cdl₂ Cdl₂ c5' B2' ϱs Cj e₁ e₂ e₃ e₄ e₅ e₆
  obtain ⟨hcdl₂, hCdl₂, hc5', hB2', hCj, hK⟩ :=
    VlayerDef_bg_of G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h h28 rM hrM cdl₂ Cdl₂ c5' B2' ϱs Cj e₁ e₂ e₃ e₄ e₅ e₆
  obtain ⟨cbg, hcbg0, hBG⟩ := layerChoice_bg_chart G hG hGc hconn R₀ hR₀ P₀ hP₀
  refine ⟨cbg, hcbg0, hcdl₂, hCdl₂, hc5', hB2', hCj, ?_⟩
  intro cG cdl Cdl c₀ a Cct cr Cbr cd Cbd hcGE hcdlE hCdlE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  have hK' := hK cG cdl Cdl c₀ a Cct cr Cbr cd Cbd hcGE hcdlE hCdlE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  intro S n mw hmw' hC hSh αl₀ αl₁ hM hR hD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y UY Tr A AT hAT K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ F α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1 hs2 hd1 hd2 hmc SY TY Yf hYL hsz hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 c hcα₀ hcα₁ q c₁ hz1 hz2 hz3 hJγ hUYd hTrd hU₀d hFd hAl hsmG hSEH hSE0 hSET hM3 hqG hdisj hm1 hct hc5c hcGc hγc hs3 hs4 qb αb ggb hgJ hgb Ub hdU hdA hreg hcrit hax hcbg hUYG hOkb hqbU hqbJ hadmY hadmb hsmb W Wa hadmS hadm' hJb hYW hYWa hKf hVg hVJ hcons
  -- the chart of `c₁` at the background (`lem:layer-pair`(iii))
  obtain ⟨hF0, hcrU, htr⟩ := hBG S n mw hmw' hC Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ hmn Y hYL c hcbg q c₁ Ub hdU hdA
    hreg hcrit hax
  -- `A^T = A` at the points of `Y^{∼−2}`
  have hA' : ∀ μ z, levelPoint S n z ∈ (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) → AT μ z = A μ z := fun μ z hz => by
    have hz' : SFCov.ups (hS S) S.mT S.k n z ∈ (TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) := by
      show S.ef (SFCov.ups (hS S) S.mT S.k n z) ∈ (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
      have e : S.ef (SFCov.ups (hS S) S.mT S.k n z) = levelPoint S n z := levelPoint_ups S hn.le z
      rw [e]
      exact hz
    rw [hAT, hTrd]
    show Ad (chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart (SFCov.ups (hS S) S.mT S.k n z)) (A μ z) = A μ z
    rw [htr _ hz', Ad_one]
  exact @hK' S n mw hmw' hC hSh αl₀ αl₁ hM hR hD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y UY Tr A AT hAT K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ F α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1 hs2 hd1 hd2 hmc hYL hsz hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 c hcα₀ hcα₁ q c₁ hz1 hz2 hz3 hJγ hUYd hTrd hU₀d hFd hAl hsmG (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) hSEH hSE0 hSET hM3 hqG hdisj rfl hm1 hct hc5c hcGc hγc hs3 hs4 qb (RetainedSmallField.consKf hG Q OD E βo cZ Ub (bgHc Q (Nat.succ_le_of_lt hn) ggb Ub) (bgΘc Q (Nat.succ_le_of_lt hn) ggb Ub))
    (hcube_bg S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g hn hlev h3L hR8 hcO hκ hc₁₂ hSEH hSE0 hSET
      hM3 hPF Q hRS hΩ2 hLS OD E βo cZ gg ggb hgJ hgb Y UY U₀ Ub F hUYG
      (fun μ x h1 h2 => by rw [hUYd]; exact (hcrU μ x h1 h2).1) (fun μ x h1 h2 => by rw [hU₀d]; exact (hcrU μ x h1 h2).2)
      (fun μ x _ _ => by rw [hFd, hF0]; rfl) qb hOkb hqbU hqbJ hadmY hadmb A AT hA' hsmb K₁₂)
    hOkb.2 W Wa hadmS hadm' hJb hYW hYWa hKf hVg hVJ hcons

end RetainedUnit
end CoreLean
