module

public import CoreLean.LAPairPotential
public import CoreLean.LACritDefs
public import CoreLean.LAPairKf3
public import CoreLean.LAVconsLocalA

@[expose] public section

/-! # The potential of a pair depends on `A` on the bonds of `Y` only

BALABAN_CORE.tex, `prop:localised-action`: `𝐕(Y; (𝐔, 𝐉), A)` is a function of `A` on the bonds of `𝖻^*(Λ)` in `Y`. The
constituents of the first two kinds read `A` through the quadruple of the representative, those of the third kind read
`A^T` through the quadruple of the critical pair; each term reads its function on the bonds with both ends in its region
(`consTQ_congr_A`), which lies in `Y`. The transports act bond by bond, so `A^T` depends on `A` on the same bonds.
* `consKfP_formP`, `critKf_formP`: the functions of the constituents read the field in the centres.
* `transA_agree`, `VpairQ_congr_A`. -/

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

/-- **The functions of the constituents at a pair read the field in the centres**. -/
theorem consKfP_formP (hG : G.LieInput) (Q : RetainedSmallField.PairSetting hG S) (OD : RetainedSmallField.OldTermData S n)
    (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (β : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    (qX : ∀ X : Set (Tor (ellT S.L S.mT)), RetainedSmallField.PairOn (N := N) S X) (Uc : Config N (SequenceAverages.N0 S))
    (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      Form1 N (SequenceAverages.N0 S))
    (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hn : n + 1 ≤ S.k) (hRS : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hLS : 15 ≤ S.L)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) (i : RetainedSmallField.ConsIdx S n) (X : Form1 N (SequenceAverages.N0 S)) :
    RetainedSmallField.consKfP hG Q OD E β cZ qX Uc hc Θc i
        (formP (S := TT) (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) X) =
      RetainedSmallField.consKfP hG Q OD E β cZ qX Uc hc Θc i X := by
  rcases i with ⟨⟨j, Xs, z⟩ | ⟨j, z⟩, i'⟩ | ⟨m, k⟩
  · exact RetainedSmallField.KDirectP_formP hG (E j) z i' _
      (fun x hx => ef_mem_centreYc_hat S n mw hmw' hC hmn Xs x hx) X
  · exact RetainedSmallField.KAction_formP_sites (β j) (OD.φ j) j z i' Uc
      (fun y hy => ef_mem_centreYc_hat S n mw hmw' hC hmn (RetainedSmallField.actCube S j z) y ⟨y, hy, rfl⟩) X
  · exact RetainedSmallField.KCubeP_formP hn hRS hΩ hLS Q OD E β m k cZ _ _
      (fun y hy => ef_mem_centreYc_hat S n mw hmw' hC hmn _ y
        (RetainedSmallField.cube4_sub_cube0 S (by have := m.2; omega) k.1 hy)) X

/-- **The functions of the constituents of the third kind at a critical pair read the field in the centres**. -/
theorem critKf_formP {hG : G.LieInput} (hj : n < S.k) (Q : RetainedSmallField.PairSetting hG S)
    (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (β : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj) {α₀ α₁ : ℝ}
    (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 α₀ α₁
        (RetainedSmallField.baseSite S m k.1))
    (UY U₀ : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S))
    (hRS : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hLS : 15 ≤ S.L)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) (i : RetainedSmallField.ConsIdx S n) (X : Form1 N (SequenceAverages.N0 S)) :
    RetainedSmallField.critKf hj Q OD E β cZ gg UY U₀ F i
        (formP (S := TT) (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) X) =
      RetainedSmallField.critKf hj Q OD E β cZ gg UY U₀ F i X := by
  rcases i with _ | ⟨m, k⟩
  · rfl
  · exact RetainedSmallField.critK_formP (Nat.succ_le_of_lt hj) hRS hΩ hLS Q OD E β m k cZ (gg m k) UY U₀ F
      (fun y hy => ef_mem_centreYc_hat S n mw hmw' hC hmn _ y
        (RetainedSmallField.cube4_sub_cube0 S (by have := m.2; omega) k.1 hy)) X

omit [NeZero N] in
/-- **`A^T` depends on `A` on the same bonds.** -/
theorem transA_agree (Tr : Site (SequenceAverages.N0 S) → Matˣ) {A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n)}
    {W : Set (Tor (ellT S.L S.mT))}
    (hA : ∀ μ z, levelPoint S n z ∈ W → levelPoint S n (z + unit _ μ) ∈ W → A₁ μ z = A₂ μ z) :
    ∀ μ z, levelPoint S n z ∈ W → levelPoint S n (z + unit _ μ) ∈ W →
      transA S n Tr A₁ μ z = transA S n Tr A₂ μ z := fun μ z h1 h2 => by
  unfold transA RelativeAverage.AdF
  rw [hA μ z h1 h2]

/-- **The potential of a pair depends on `A` on the bonds of `Y` only** (see the module documentation): the data of the
terms are those of `localised_action_iii_pair`. -/
theorem VpairQ_congr_A {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {a₃ a₅ κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hG : G.LieInput) (hn : n < S.k)
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R)
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hκ : 0 < κ₁)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (rM g : ℝ)
    -- the two quadruples
    (Φ : Quad (TT) N) (U UY : Config N (SequenceAverages.N0 (TT)))
    (v vY : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hΦ : Φ = Quad.move U v) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hvY : LieCQuad G vY) (hskewY : ∀ μ ν x, vY.2.1 μ ν x = -vY.2.1 ν μ x)
    {ι : Type*} (K₁₂ K₃ : Finset ι) (hdisj : ∀ i ∈ K₃, i ∉ K₁₂) (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT)))
    (Kf₁ Kf₃ : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (hK₁ : ∀ i ∈ K₁₂, ∀ X, Kf₁ i (formP (centreYc S n mw hmw' hC (Cc i)) X) = Kf₁ i X)
    (hK₃ : ∀ i ∈ K₃, ∀ X, Kf₃ i (formP (centreYc S n mw hmw' hC (Cc i)) X) = Kf₃ i X)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A₁ A₂ AT₁ AT₂ : Form1 N (nn (hS S) S.mT S.k n))
    (hVg : VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) Φ Y A₁ =
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) Φ Y A₂)
    (hVJ : VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) Φ Y A₁ =
      VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) Φ Y A₂)
    (hA : ∀ μ z, levelPoint S n z ∈ centreYc S n mw hmw' hC Y → levelPoint S n (z + unit _ μ) ∈ centreYc S n mw hmw' hC Y →
      A₁ μ z = A₂ μ z)
    (hAT : ∀ μ z, levelPoint S n z ∈ centreYc S n mw hmw' hC Y → levelPoint S n (z + unit _ μ) ∈ centreYc S n mw hmw' hC Y →
      AT₁ μ z = AT₂ μ z)
    -- the data of the terms at the two fields
    (h₁ : ∀ A ∈ ({A₁, A₂} : Set (Form1 N (nn (hS S) S.mT S.k n))), ∀ i ∈ K₁₂.filter (fun i => Cc i ⊆ Y),
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (Cc i)) ((Y \ Cc i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT)))) Φ ∧
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC (Cc i)) ↑(Y \ Cc i)) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (Cc i)) ↑(Y \ Cc i))
          (rowsQ S n mw hmw' hC hG cset bset rM g Φ A)) ≤ c₁₂ ∧
      ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g Φ A κ₁ (Cc i) (Kf₁ i) (Y \ Cc i))
    (h₃ : ∀ A ∈ ({AT₁, AT₂} : Set (Form1 N (nn (hS S) S.mT S.k n))),
      ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y),
      ∀ i ∈ K₃.filter (fun i => Cc i ⊆ Y₀),
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (Cc i)) ((Y₀ \ Cc i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT)))) (Quad.move UY vY) ∧
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC (Cc i)) ↑(Y₀ \ Cc i)) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (Cc i)) ↑(Y₀ \ Cc i))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY vY) A)) ≤ c₁₂ ∧
      ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move UY vY) A κ₁ (Cc i) (Kf₃ i) (Y₀ \ Cc i)) :
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Φ (Quad.move UY vY) K₁₂ K₃ Cc
        Kf₁ Kf₃ Y A₁ AT₁ =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Φ (Quad.move UY vY) K₁₂ K₃ Cc
        Kf₁ Kf₃ Y A₂ AT₂ := by
  subst hΦ
  -- the region of a term lies in `Y`
  have hreg : ∀ (C W : Finset (Tor (ellT (TT).L (TT).mT))), C ⊆ W → W ⊆ Y →
      centreYc S n mw hmw' hC C ∪ (⋃ c ∈ ((W \ C : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))),
        cell (piSide (S := TT) S.mM n) c) ⊆ centreYc S n mw hmw' hC Y := fun C W hCW hWY =>
    Set.union_subset
      (fun x hx => by
        obtain ⟨d, hd, hcd⟩ := Set.mem_iUnion₂.1 hx
        exact Set.mem_iUnion₂.2 ⟨d, Finset.mem_coe.2 (hWY (hCW (Finset.mem_coe.1 hd))), hcd⟩)
      (fun x hx => by
        obtain ⟨d, hd, hcd⟩ := Set.mem_iUnion₂.1 hx
        exact Set.mem_iUnion₂.2 ⟨d, Finset.mem_coe.2 (hWY (Finset.mem_sdiff.1 (Finset.mem_coe.1 hd)).1), hcd⟩)
  unfold VpairQ Vcons
  rw [hVg, hVJ]
  refine congrArg _ (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi₁, hiY⟩ := Finset.mem_filter.1 hi
    simp only [hi₁, ite_true]
    obtain ⟨a1, a2, a3⟩ := h₁ A₁ (Set.mem_insert _ _) i hi
    obtain ⟨-, b2, b3⟩ := h₁ A₂ (Set.mem_insert_of_mem _ rfl) i hi
    exact consTQ_congr_A S n mw hmw' hC hD hG hn hlev h3L hR8 hPF hmn hκ cset bset hcO rM g U v hv hskew (Cc i) _
      (fun _ => a1) (Kf₁ i) (hK₁ i hi₁) A₁ A₂ (fun _ => ⟨a2, a3⟩) (fun _ => ⟨b2, b3⟩)
      (fun μ z hz hz' => hA μ z (hreg _ _ hiY subset_rfl hz) (hreg _ _ hiY subset_rfl hz'))
  · refine Finset.sum_congr rfl fun Y₀ hY₀ => Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi₃, hiY⟩ := Finset.mem_filter.1 hi
    have hi₁ := hdisj i hi₃
    simp only [hi₁, ite_false]
    obtain ⟨a1, a2, a3⟩ := h₃ AT₁ (Set.mem_insert _ _) Y₀ hY₀ i hi
    obtain ⟨-, b2, b3⟩ := h₃ AT₂ (Set.mem_insert_of_mem _ rfl) Y₀ hY₀ i hi
    obtain ⟨hY₀U, hY₀e⟩ := Finset.mem_filter.1 hY₀
    have hY₀Y : Y₀ ⊆ Y := fun c hc => by
      rw [← hY₀e]
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.1 hY₀U hc, ?_⟩
      exact (Set.subset_biUnion_of_mem (u := fun c => cell (piSide (S := TT) S.mM n) c) (Finset.mem_coe.2 hc)).trans
        (RetainedSmallField.tildeIter_mono (TT) (piSide (S := TT) S.mM n) _ (Nat.zero_le 2))
    exact consTQ_congr_A S n mw hmw' hC hD hG hn hlev h3L hR8 hPF hmn hκ cset bset hcO rM g UY vY hvY hskewY (Cc i) _
      (fun _ => a1) (Kf₃ i) (hK₃ i hi₃) AT₁ AT₂ (fun _ => ⟨a2, a3⟩) (fun _ => ⟨b2, b3⟩)
      (fun μ z hz hz' => hAT μ z (hreg _ _ hiY hY₀Y hz) (hreg _ _ hiY hY₀Y hz'))

end RetainedUnit
end CoreLean
