module

public import CoreLean.RetainedSupportMoved
public import CoreLean.RetainedBackgroundGauge
public import CoreLean.RetainedVariationalSupportedRepresentative

@[expose] public section

/-! Admissible gauge and axial representative of the joined supported move. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal PairConcrete
  BlockFormDirichlet LayerBump LatticePaths SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Rows[" S "]" => LBond S → Mat
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- The principal gauge is the identity at every scale-zero site. -/
theorem retained_support_moved_identity_at_zero_layer (S : SeqDom) (U V : Cfg[S])
    (x : Fine[S]) (hx : x ∉ S.toDomSeq.Ω 1) : principalAdmissibleTransformation S .mean U V x = 1 := by
  let p := determiningBlockOfFine S x
  obtain ⟨y, _, hScale, hCentre⟩ := determiningBlock_fine_centre S p
  have hxScale : S.toDomSeq.sc x = p.val.1 := by
    rw [← sc_bc, hCentre x (mem_determiningBlockOfFine S x), hScale]
  have hZero : p.val.1 = 0 := by
    by_contra! hp
    exact hx ((S.toDomSeq.mem_iff x 1).mpr (hxScale.symm ▸ Nat.pos_of_ne_zero hp))
  exact principalAdmissibleTransformation_scale_zero S U V p hZero x (mem_determiningBlockOfFine S x)

/-- A small joined fluctuation over a supported real base has a
holomorphic principal gauge, with the required real and scale-zero values. -/
theorem retained_support_moved_gauge (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (S : SeqDom), S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set (Fine[S])), SupportCollar S W → ∀ (U₀ : SupportedConfig S W N) (α : ℝ),
    0 ≤ α → (S.L : ℝ)^2 * α ≤ c → SupportedRegularField S hG W U₀ α →
    ∀ (Ω : Set (Torus[S])) (hΩ : S.IsWide Ω) (V₀ : LBond S → Matˣ)
      (D : Forms[S] → retainedLayerBonds S Ω → Mat)
      (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms[S]) (B : Rows[S]),
      let U := supportedConfigValue S W U₀
      let A := retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀
      let V (B : Rows[S]) := AverageHolo.moveC U (aC S • A B)
      let w (B : Rows[S]) := principalAdmissibleTransformation S .mean U (V B)
      AnalyticAt ℂ A B → landauFieldNorm U (fun _ => 1) (A B) ≤ c / 4 →
      (∀ x : Fine[S], AnalyticAt ℂ (fun B => (w B x : Mat)) B) ∧
      IsAdmissibleRepresentative S .mean U (V B) (w B) ∧
      (A B = 0 → w B = fun _ => 1) ∧
      (∀ x ∉ S.toDomSeq.Ω 1, w B x = 1) ∧
      ((∀ i x, A B i x ∈ G.lieC) → ∀ x, w B x ∈ G.complexified) ∧
      ((∀ i x, A B i x ∈ G.lie) → ∀ x, w B x ∈ G.carrier) := by
  obtain ⟨c, hc, hChart⟩ := retained_background_gauge_chart_on_blocks G hGc L hL
  refine ⟨c, hc, ?_⟩
  intro S hSL hRM W hW U₀ α hα hαc hReg Ω hΩ V₀ D F₀ B U A V w hAnalytic hNorm
  have hPla : SupportedChartPlaquettes S W U₀ α := by
    intro j hj i k x _ hx
    have hAt (y : Fine[S]) (hy : y ∈ W ∩ S.ef ⁻¹' S.Ω j) : y ∈ W ∩ S.toDomSeq.Ω j :=
      ⟨hy.1, S.mem_toDomSeq_Ω.mpr hy.2⟩
    exact (hReg.2 j hj).1 i k x ⟨hAt _ hx.1, hAt _ hx.2.1, hAt _ hx.2.2.1, hAt _ hx.2.2.2⟩
  obtain ⟨hGauge, hRep, hZero, hComplex, hReal⟩ := hChart S hSL U α hα hαc
    (supportedConfigValue_isGField S G W U₀ hReg.1) (support_determining_plaquettes S hW hRM U₀ hα hPla)
    (A B) hNorm
  refine ⟨fun x => (hGauge x).comp_of_eq hAnalytic rfl, hRep, hZero, ?_, hComplex, hReal⟩
  exact fun x hx => retained_support_moved_identity_at_zero_layer S U (V B) x hx

end

end CoreLean.RetainedVariational
