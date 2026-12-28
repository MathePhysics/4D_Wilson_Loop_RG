module

public import CoreLean.GridU17
public import CoreLean.LAIII8
public import CoreLean.LAIII39
public import CoreLean.LAConn6
public import CoreLean.WilsonLoop.Core.CauchyConstituents

/-!
# The potentials of terms with the bound of Cauchy

`prop:cauchy-potentials` (Core, `BALABAN_CORE.tex`), the parts (i) and (iii). The constituents are the pairs
`(τ, □)` of a term `τ` and a function `ζ_□`, with the centre `X̂_τ`, a connected set of cubes of `π_n`, and the
function `f_𝔠(s) = ∫₀¹ (∂/∂τ_□) Φ_τ((t + τ_□ ζ_□) 𝓗°(s)) dt` of the parameters; the potential of `Y` is the sum of
the terms of the parameter expansion of the constituents with `X̂_τ ⊂ Y`. It is the potential `VconsQ` of the
construction of `prop:localised-action`.

* `centreField`: the form `𝓗°(s) = 𝓗_n(s; 𝔟) - 𝓗_n(s; 0)` for a centre and the parameters of a set of cubes.
* `cauchyPotential`: the potential `eq:cauchy-potentials-definition`.
* `linearSize_le_centre_add`: `d_n(Y) ≤ d_n(X̂) + 18 #(Y ∖ X̂)`.
* `sum_cauchyPotential`, `cauchyPotential_eq_zero`: the part (i), and the sets with the potential zero.
* `norm_cauchyPotential_le`: the part (iii).
-/

@[expose] public section

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **`d_n(Y) ≤ d_n(X̂) + 18 #(Y ∖ X̂)`** for a domain `Y` and a domain `X̂ ⊂ Y`, not empty, both given by
their cubes (`lem:contracted-geometry`(ii)). -/
theorem linearSize_le_centre_add (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hnk : n ≤ S.k)
    {C Y : Finset (Tor (ellT (TT).L (TT).mT))} (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (hYd : RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y))
    (hCd : RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC C)) (hCne : C.Nonempty) (hCY : C ⊆ Y) :
    RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y) ≤
      RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC C) + 18 * (Y \ C).card := by
  have hs : 0 < RetainedSmallField.gridSide S (S.L ^ S.mM) n := RetainedSmallField.gridSide_pos S S.mM n
  have : NeZero (RetainedSmallField.scaleCells S n) :=
    ⟨by unfold RetainedSmallField.scaleCells; have := S.Lpos; positivity⟩
  have hne : ∀ D : Finset (Tor (ellT (TT).L (TT).mT)), D.Nonempty → (centreYc S n mw hmw' hC D).Nonempty :=
    fun D ⟨c, hc⟩ => ⟨c, Set.mem_iUnion₂.2 ⟨c, hc, mem_cell.2 (by
      rw [sub_self, norm_zero]
      have := piSide_pos (S := TT) S.mM n
      positivity)⟩⟩
  refine (RetainedSmallField.linearSize_eq_size S hnk _).trans_le (le_of_le_of_eq ?_
    (congrArg (· + 18 * ((Y \ C).card : ℝ)) (RetainedSmallField.linearSize_eq_size S hnk _).symm))
  exact size_le_size_add hs (RetainedSmallField.scale_period S hnk)
    (fun c hc => (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 (hYL hc)) hCY
    (connected_cubesIn hs (RetainedSmallField.scale_period S hnk) hYd (hne Y (hCne.mono hCY)))
    (connected_cubesIn hs (RetainedSmallField.scale_period S hnk) hCd (hne C hCne))

/-- **The form `𝓗°(s)`** of the centre with the cubes `C`, for the parameters `s` of the cubes of `σ`, at a
quadruple `q` and a function `A` (`eq:parameter-step-field`). -/
def centreField {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet (TT) hM hR ΩD) {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (q : Quad (TT) N)
    (C σ : Finset (Tor (ellT (TT).L (TT).mT))) (s : σ → ℂ) (A : Form1 N (nn (hS S) S.mT S.k n)) :
    Form1 N (SequenceAverages.N0 (TT)) :=
  (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ s) q
      (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) (rowsQ S n mw hmw' hC hG cset bset rM g q A))).val -
    (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ s) q
      (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) 0)).val

/-- **The potential `𝐕_𝒯'(Y; q, A)`** (`eq:cauchy-potentials-definition`): the terms `τ ∈ T` with the centres
`Cc τ` and the functions `Φ τ`, the cubes `𝒢 τ` with the functions `ζ`. -/
def cauchyPotential {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (rM g : ℝ) (q : Quad (TT) N) {ι κ : Type*} (T : Finset ι) (𝒢 : ι → Finset κ)
    (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT))) (Φ : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (ζ : κ → Site (SequenceAverages.N0 (TT)) → ℝ) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q (T.sigma fun τ => 𝒢 τ) ∅
    (fun c => Cc c.1) (fun c => cauchyConstituent (Φ c.1) (ζ c.2)) Y A

/-- The potential is the sum over the constituents `(τ, □)` with `X̂_τ ⊂ Y`. -/
theorem cauchyPotential_eq {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (rM g : ℝ) (q : Quad (TT) N) {ι κ : Type*} (T : Finset ι) (𝒢 : ι → Finset κ)
    (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT))) (Φ : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (ζ : κ → Site (SequenceAverages.N0 (TT)) → ℝ) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (A : Form1 N (nn (hS S) S.mT S.k n)) :
    cauchyPotential S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q T 𝒢 Cc Φ ζ Y A =
      ∑ τ ∈ T.filter (fun τ => Cc τ ⊆ Y), ∑ i ∈ 𝒢 τ,
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc τ) cset bset rM g q
          (cauchyConstituent (Φ τ) (ζ i)) (Y \ Cc τ) A := by
  unfold cauchyPotential VconsQ Vcons
  simp only [Finset.filter_empty, Finset.sum_empty, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_filter, Finset.sum_sigma, Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : Cc τ ⊆ Y
  · simp only [h, if_true]
  · simp only [h, if_false]
    exact Finset.sum_const_zero

/-- **The potential vanishes unless `Y` is the set of the cubes of a domain** (`prop:cauchy-potentials`(ii)),
the centres being connected. -/
theorem cauchyPotential_eq_zero {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (rM g : ℝ) (q : Quad (TT) N) {ι κ : Type*} (T : Finset ι) (𝒢 : ι → Finset κ)
    (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT))) (Φ : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (ζ : κ → Site (SequenceAverages.N0 (TT)) → ℝ)
    (hCc : ∀ τ ∈ T, WConn (piSide (S := TT) S.mM n) (Cc τ : Set (Tor (ellT (TT).L (TT).mT))))
    {Y : Finset (Tor (ellT (TT).L (TT).mT))} (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (hY : ¬ RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y)) (A : Form1 N (nn (hS S) S.mT S.k n)) :
    cauchyPotential S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q T 𝒢 Cc Φ ζ Y A = 0 := by
  refine VconsQ_eq_zero_of_not_wconn S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q _ _ _ _
    (fun c hc => ?_) (fun h => hY (isLocDomain_of_wconn S n mw hmw' hC Y (fun c hc =>
      (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 (hYL hc)) h)) A
  exact hCc c.1 (Finset.mem_sigma.1 ((@Finset.mem_union _ (fun a b => Classical.propDecidable (a = b)) _ _ _ |>.1 hc).resolve_right (Finset.notMem_empty c))).1

/-- **The bound `eq:cauchy-potentials`** (`prop:cauchy-potentials`(iii)). The functions `Φ_τ` read the form on
the sites of `CS τ`, they are holomorphic at the forms `t 𝓗°(s)`, `0 ≤ t ≤ 1`, for the parameters `s` of the
cubes of `Y` outside the centre with `|s(Δ)| < e^{κ₁}`, and `B τ` bounds the functions of the constituents there
(`B τ = K_τ/r` by `norm_cauchyConstituent_le`). The quadruple is admissible on `Y` only. -/
theorem norm_cauchyPotential_le {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (A : Form1 N (nn (hS S) S.mT S.k n)) {ι κ : Type*} (T : Finset ι) (𝒢 : ι → Finset κ)
    (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT))) (Φ : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (ζ : κ → Site (SequenceAverages.N0 (TT)) → ℝ)
    {κ₁ β B₀ δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κ₁ β B₀ δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hc₁₂ : 0 ≤ c₁₂) (hκ₁ : 1 < κ₁) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (h𝔟 : ∀ c, rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A c ∈ G.lieC) (hnk : n ≤ S.k)
    {Y : Finset (Tor (ellT (TT).L (TT).mT))} (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (hYd : RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y))
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) (Quad.move U v))
    (h𝔟s : ∀ τ ∈ T, Cc τ ⊆ Y → Real.exp (112 * κ₁) * retainedTripleSetLayerNorm
      (ZSigma hD S.mM n (centreYc S n mw hmw' hC (Cc τ)) (Y \ Cc τ : Finset _)) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (Cc τ)) (Y \ Cc τ : Finset _))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (hCne : ∀ τ ∈ T, (Cc τ).Nonempty)
    (hCd : ∀ τ ∈ T, RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC (Cc τ)))
    (CS : ι → Set (Tor (ellT (TT).L (TT).mT))) (hΦ : ∀ τ ∈ T, ∀ X, Φ τ (formP (S := TT) (CS τ) X) = Φ τ X)
    (hΦa : ∀ τ ∈ T, Cc τ ⊆ Y → ∀ s : (Y \ Cc τ : Finset _) → ℂ, (∀ c, ‖s c‖ < Real.exp κ₁) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ (Φ τ) ((t : ℂ) • formP (S := TT) (CS τ)
        (centreField S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move U v) (Cc τ) (Y \ Cc τ) s A)))
    {B : ι → ℝ} (hB : ∀ τ ∈ T, Cc τ ⊆ Y → ∀ i ∈ 𝒢 τ, ∀ s : (Y \ Cc τ : Finset _) → ℂ,
      (∀ c, ‖s c‖ < Real.exp κ₁) → ‖cauchyConstituent (Φ τ) (ζ i)
        (centreField S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move U v) (Cc τ) (Y \ Cc τ) s A)‖ ≤
          B τ)
    {κ' : ℝ} (hκ' : 0 ≤ κ') (hκκ : 18 * κ' ≤ κ₁ - 1) :
    ‖cauchyPotential S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v) T 𝒢 Cc Φ ζ Y A‖ ≤
      Real.exp (-(κ' * RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y))) *
        ∑ τ ∈ T.filter (fun τ => Cc τ ⊆ Y), ((𝒢 τ).card : ℝ) * B τ *
          Real.exp (κ' * RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC (Cc τ))) := by
  rw [cauchyPotential_eq, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ hτ => ?_)
  obtain ⟨hτT, hCY⟩ := Finset.mem_filter.1 hτ
  set dY := RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y) with hdY
  set dC := RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC (Cc τ)) with hdC
  have hCL : ((Cc τ : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM n) := fun c hc =>
    (Set.Finite.mem_toFinset _).1 (hYL (hCY (Finset.mem_coe.1 hc)))
  have hσ := sdiff_sub_centreSigma0 S n mw hmw' hC hmn hYL hCL
  have hYσ : YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (Cc τ)) ((Y \ Cc τ : Finset _) : Set _) ⊆
      (TT).ef ⁻¹' centreYc S n mw hmw' hC Y := fun x hx => by
    rcases hx with hx | hx
    · obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
      exact Set.mem_iUnion₂.2 ⟨c, hCY hc, hxc⟩
    · obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
      exact Set.mem_iUnion₂.2 ⟨c, (Finset.mem_sdiff.1 (Finset.mem_coe.1 hc)).1, hxc⟩
  -- the bound of one term, for every rate below `κ₁`
  have hterm : ∀ i ∈ 𝒢 τ, ‖consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc τ) cset bset rM g
      (Quad.move U v) (cauchyConstituent (Φ τ) (ζ i)) (Y \ Cc τ) A‖ ≤
        B τ * Real.exp (-(κ₁ - 1) * (Y \ Cc τ).card) := fun i hi => by
    have h1 : ∀ κp ∈ Set.Ioo 1 κ₁, ‖consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc τ) cset bset rM g
        (Quad.move U v) (cauchyConstituent (Φ τ) (ζ i)) (Y \ Cc τ) A‖ ≤
          B τ * Real.exp (-(κp - 1) * (Y \ Cc τ).card) := fun κp hκp =>
      consTQ_bound_loc S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc τ) cset bset rM g U v _ A
        (hPF _) hc₁₂ hκp.1.le hκp.2 hv hskew h𝔟 (Y \ Cc τ) hσ (hadm.mono hYσ) (h𝔟s τ hτT hCY) (CS τ)
        (fun X => cauchyConstituent_formP (S := TT) (hΦ τ hτT) (ζ i) X)
        (fun s hs => by
          rw [← formP_sub]
          exact analyticAt_cauchyConstituent (ζ i) (hΦa τ hτT hCY s hs))
        (fun s hs => hB τ hτT hCY i hi s fun c => (hs c).trans (Real.exp_lt_exp.2 hκp.2))
    have h2 : Tendsto (fun κp : ℝ => B τ * Real.exp (-(κp - 1) * (Y \ Cc τ).card)) (𝓝[<] κ₁)
        (𝓝 (B τ * Real.exp (-(κ₁ - 1) * (Y \ Cc τ).card))) :=
      (Continuous.tendsto (by fun_prop) κ₁).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h2 (Filter.mem_of_superset (Ioo_mem_nhdsLT hκ₁) h1)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [nsmul_eq_mul]
  rcases (𝒢 τ).eq_empty_or_nonempty with h0 | ⟨i, hi⟩
  · simp [h0]
  have hB0 : 0 ≤ B τ := (norm_nonneg _).trans (hB τ hτT hCY i hi (fun _ => 0) fun _ => by
    rw [norm_zero]; exact Real.exp_pos _)
  -- the comparison of the linear sizes
  have hd : dY ≤ dC + 18 * (Y \ Cc τ).card :=
    linearSize_le_centre_add S n mw hmw' hC hmn hnk hYL hYd (hCd τ hτT) (hCne τ hτT) hCY
  have he : -(κ₁ - 1) * ((Y \ Cc τ).card : ℝ) ≤ -(κ' * dY) + κ' * dC := by
    have h1 := mul_le_mul_of_nonneg_left hd hκ'
    have h2 := mul_le_mul_of_nonneg_right hκκ (Nat.cast_nonneg (α := ℝ) (Y \ Cc τ).card)
    linarith only [h1, h2]
  calc ((𝒢 τ).card : ℝ) * (B τ * Real.exp (-(κ₁ - 1) * (Y \ Cc τ).card))
      ≤ ((𝒢 τ).card : ℝ) * (B τ * Real.exp (-(κ' * dY) + κ' * dC)) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

/-- **The part (i) of `prop:cauchy-potentials`**: the potentials of all the sets `Y` have the sum
`Σ_τ (Φ_τ(𝓗°(1, …, 1)) - Φ_τ(0))`, the quadruple being admissible on the torus; the form `𝓗°` of `τ` is that of its
centre with the parameters of all the cubes outside it. -/
theorem sum_cauchyPotential {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (A : Form1 N (nn (hS S) S.mT S.k n)) {ι κ : Type*} (T : Finset ι) (𝒢 : ι → Finset κ)
    (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT))) (Φ : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (ζ : κ → Site (SequenceAverages.N0 (TT)) → ℝ)
    {κ₁ β B₀ δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κ₁ β B₀ δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hLoc : ∀ Yc, PFLocalisation hG S.mM n Yc κ₁ β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
    (hMono : ∀ Yc, PFMono hG S.mM n Yc κ₁ β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
    (hc₁₂ : 0 ≤ c₁₂) (hκ₁ : 1 < κ₁) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ
      (Quad.move U v))
    (h𝔟 : ∀ c, rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A c ∈ G.lieC)
    (h𝔟s : ∀ (Yc : Set (Tor (ellT (TT).L (TT).mT))) (σ : Finset (Tor (ellT (TT).L (TT).mT))),
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n Yc σ) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n Yc σ) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (hCc : ∀ τ, Cc τ ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (CS : ι → Set (Tor (ellT (TT).L (TT).mT))) (hCS : ∀ τ ∈ T, CS τ ⊆ centreYc S n mw hmw' hC (Cc τ))
    (hΦ : ∀ τ ∈ T, ∀ X, Φ τ (formP (S := TT) (CS τ) X) = Φ τ X)
    (hζ : ∀ τ ∈ T, ∀ x, (TT).ef x ∈ CS τ → ∑ i ∈ 𝒢 τ, ζ i x = 1)
    (hΦa : ∀ τ ∈ T, ∀ σ ⊆ centreSigma0 S n mw hmw' hC hmn (Cc τ), ∀ s : σ → ℂ, (∀ c, ‖s c‖ < Real.exp κ₁) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ (Φ τ) ((t : ℂ) • formP (S := TT) (CS τ)
        (centreField S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move U v) (Cc τ) σ s A))) :
    ∑ Y ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset,
        cauchyPotential S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v) T 𝒢 Cc Φ ζ Y A =
      ∑ τ ∈ T, (Φ τ (centreField S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move U v) (Cc τ)
        (centreSigma0 S n mw hmw' hC hmn (Cc τ)) (fun _ => 1) A) - Φ τ 0) := by
  obtain ⟨κp, hκp1, hκp⟩ := exists_between hκ₁
  have hgood : ∀ c ∈ T.sigma fun τ => 𝒢 τ, ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset
      rM g (Quad.move U v) A κ₁ κp (Cc c.1) (cauchyConstituent (Φ c.1) (ζ c.2)) := fun c hc => by
    have hτ := (Finset.mem_sigma.1 hc).1
    exact consGood_of_analytic S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc c.1) cset bset rM g U v _ A
      (hPF _) hc₁₂ hκp1.le hκp hv hskew (hadm.mono (Set.subset_univ _)) h𝔟 (fun σ _ => h𝔟s _ σ) (CS c.1) (hCS _ hτ)
      (fun X => cauchyConstituent_formP (S := TT) (hΦ _ hτ) _ X)
      (fun σ hσ s hs => by
        rw [← formP_sub]
        exact analyticAt_cauchyConstituent _ (hΦa _ hτ σ hσ s hs))
  refine (sum_VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g U v A hPF hLoc hMono hc₁₂
    hκp1.le hκp hv hskew hadm h𝔟 h𝔟s (T.sigma fun τ => 𝒢 τ) ∅ (fun c => Cc c.1) (fun c => hCc c.1) _
    fun c hc => hgood c ((@Finset.mem_union _ (fun a b => Classical.propDecidable (a = b)) _ _ _ |>.1 hc).resolve_right (Finset.notMem_empty c))).trans ?_
  rw [Finset.sum_empty, add_zero, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  set H := centreField S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move U v) (Cc τ)
    (centreSigma0 S n mw hmw' hC hmn (Cc τ)) (fun _ => 1) A with hH
  have h1 : ∀ i ∈ 𝒢 τ, cauchyConstituent (Φ τ) (ζ i) H =
      cauchyConstituent (Φ τ) (ζ i) (formP (S := TT) (CS τ) H) := fun i _ =>
    (cauchyConstituent_formP (S := TT) (hΦ τ hτ) (ζ i) H).symm
  refine (Finset.sum_congr rfl h1).trans ((sum_cauchyConstituent (𝒢 τ) (fun x hx => hζ τ hτ x ?_)
    (hΦa τ hτ _ subset_rfl (fun _ => 1) fun _ => by
      rw [norm_one]; exact Real.one_lt_exp_iff.2 (zero_lt_one.trans hκ₁))).trans ?_)
  · obtain ⟨μ, hμ⟩ := hx
    by_contra hx'
    exact hμ (ite_eq_right hx')
  · rw [hΦ τ hτ]

end CoreLean.WilsonLoop

end
