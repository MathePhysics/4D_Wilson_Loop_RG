module

public import CoreLean.LAPairPotential

@[expose] public section

/-! # The potential at a pair with two sets of constituents of the third kind

BALABAN_CORE.tex, after `eq:potential-pair`: "In the fourth term `□₀ ⊂ Y₀ ⊂ Y^{∼−2}`, and `□ ∈ 𝒢_{n+1}`: the function of a
cube of `𝒢_l` with `l ⩽ n` contains the factor `b_{n+1}`, which vanishes [near] `Λ`". The fourth term of
`eq:potential-pair` sums over the constituents of the third kind with centres in the unions `Y₀` with `Y₀^{∼2} = Y`; two
sets of such constituents with the same members of centre in each such `Y₀` give the same sum (`Vcons_congr_K3`), and so
the same potential (`VpairQ_congr_K3`).
* `Vcons_congr_K3`, `VpairQ_congr_K3`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {α κ M : Type*} [DecidableEq α] [AddCommMonoid M]

/-- **`Vcons` with two sets of constituents of the third kind which agree on every union.** -/
theorem Vcons_congr_K3 (𝒰 : Finset α) (K₁₂ K₃ K₃' : Finset κ) (C : κ → Finset α) (e : Finset α → Finset α)
    (t : κ → Finset α → M) (Y : Finset α)
    (h : ∀ Y₀ ⊆ 𝒰, e Y₀ = Y → K₃.filter (fun k => C k ⊆ Y₀) = K₃'.filter (fun k => C k ⊆ Y₀)) :
    Vcons 𝒰 K₁₂ K₃ C e t Y = Vcons 𝒰 K₁₂ K₃' C e t Y := by
  unfold Vcons
  congr 1
  refine Finset.sum_congr rfl fun Y₀ hY₀ => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hY₀
  rw [h Y₀ (Finset.mem_powerset.1 h1) h2]

end RemainderLocal

namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The potential at a pair with two sets of constituents of the third kind which agree on every union** (see the
module documentation). -/
theorem VpairQ_congr_K3 {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (rM g : ℝ) (q₁ qY : Quad (TT) N) {ι : Type*} (K₁₂ K₃ K₃' : Finset ι)
    (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT))) (Kf₁ Kf₃ : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A AT : Form1 N (nn (hS S) S.mT S.k n))
    (h : ∀ Y₀ ⊆ (lat_piSide_finite (S := TT) hmn).toFinset, enl2Cells S n mw hmw' hC hmn Y₀ = Y →
      K₃.filter (fun k => Cc k ⊆ Y₀) = K₃'.filter (fun k => Cc k ⊆ Y₀)) :
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ qY K₁₂ K₃ Cc Kf₁ Kf₃ Y A AT =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ qY K₁₂ K₃' Cc Kf₁ Kf₃ Y A AT := by
  unfold VpairQ
  rw [Vcons_congr_K3 _ K₁₂ K₃ K₃' Cc _ _ Y h]

end RetainedUnit
end CoreLean
