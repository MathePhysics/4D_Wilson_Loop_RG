module

public import CoreLean.BlockFormDirichletFromTorus
public import CoreLean.BlockFormWideTorusPositivity
public import CoreLean.WideRealBlockTransports
public import CoreLean.BlockFormSmallDirichlet

@[expose] public section

/-! The Dirichlet block-form inequality at a wide real gauge field. -/

namespace CoreLean.BlockFormDirichlet

open Lattices SeqDom SFBounds SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SequenceIndex BlockHolonomies LayerBump

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
/-- The retained block form at the exact Dirichlet margin in the
wide-field regime. -/
theorem block_form_dirichlet_wide_gauge (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ mW : ℕ, ∃ aW δ : ℝ, 0 < aW ∧ 0 < δ ∧
      ∀ S : SeqDom, S.L = L → mW ≤ S.mM → 21 * S.L ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
          ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
            ∀ α : ℝ, 0 ≤ α → S.toDomSeq.RegWide G S.mM U α Set.univ →
            (S.L : ℝ) ^ S.mM * α ≤ aW →
            ∀ εp : ℝ, 0 ≤ εp → εp ≤ δ →
            (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
              (εp * (a0 S / sp S.L S.k j) ^ 2)) →
            ∀ ΩD : Set (Tor (ellT S.L S.mT)),
              (∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD) →
              ∀ μ : retainedLayerBonds S ΩD → Mat, (∀ c, μ c ∈ G.lie) →
                let v := extendLayerData S μ
                let log := fun W : Matˣ => LogM (W : Mat)
                let C := (2 : ℝ) ^ 10 * 1280 ^ 2 * (1 + 4 * Real.sqrt N * 3 * 1280) ^ 2
                (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (μ c)) / (4 * C) ≤
                  (pairLB S N v (Qseq S (fun _ => True) log U
                    (GsD S hG (fun _ => True) log U 1 (S.ef ⁻¹' ΩD) (aC_ne S)
                      (QseqStar S (fun _ => True) log U v)))).re := by
  obtain ⟨m, a, ha, htorus⟩ := torus_vector_positive_of_wide_gauge G hGc hG hconn L hL
  obtain ⟨c, hc, hw⟩ := Wf_mem_G_of_scaled_plaquettes ((L - 1) / 2) (by omega) G hGc
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨δQ, hδQ, hQ⟩ := Qseq_mem_lie_of_plaquettes_uniform G hGc hG L hL
  let δW := c / (L : ℝ) ^ 2
  let δD := blockFormPlaquetteThresholdFor hG hGc L hL
  refine ⟨max 2 m, a, min (min δW δQ) δD, ha,
    lt_min (lt_min (div_pos hc (pow_pos hLp _)) hδQ)
      (blockFormPlaquetteThresholdFor_pos hG hGc L hL), ?_⟩
  intro S hSL hm hR hT U hU α hα hreg hsmall εp hε hδ hP ΩD hMargin μ hμ
  have hn := hn_of_mM S ((le_max_left _ _).trans hm)
  have hR₄ : 4 * S.L ≤ S.R * S.L ^ S.mM :=
    (show 4 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hR₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * S.L ≤ S.R * S.L ^ S.mM by omega)
  have hεW : εp * (S.L : ℝ) ^ 2 ≤ c := by
    rw [hSL]
    exact (le_div_iff₀ (pow_pos hLp _)).mp
      (hδ.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hS₀ : hS S = (L - 1) / 2 := by simp [hS, hSL]
  have hWG := hw S hS₀ hR₂ hn U hU εp hε hεW hP
  have hW := fun y hy x (_ : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) =>
    G.unitary _ (hWG y hy x)
  have hWc := fun y hy x (_ : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) =>
    AverageHolo.carrier_le_complexified G hGc hconn (hWG y hy x)
  have hQreal := hQ S hSL hR₄ hn U hU hε
    (hδ.trans ((min_le_left _ _).trans (min_le_right _ _))) hP
  obtain ⟨hKT, hPosT⟩ := htorus S hSL ((le_max_right _ _).trans hm) hR hT
    U hU α hα hreg hsmall hW hQreal
  have hδ' : εp ≤ blockFormPlaquetteThreshold S hG hGc := by
    simpa only [blockFormPlaquetteThreshold, hSL] using hδ.trans (min_le_right (min δW δQ) δD)
  exact block_form_dirichlet_of_torus_positivity_at_threshold S hG hGc U hU hW hWc hR₄ hn ΩD
    hMargin hKT (fun f _ hf hf₀ => hPosT f hf hf₀) hε hδ' hP μ hμ

/-- The Dirichlet block form at a gauge field, with one constant for
the torus and every domain satisfying the two-spacing margin. The
plaquette cutoff and both size thresholds are uniform in the sequence,
gauge field and domain. -/
theorem block_form_dirichlet_gauge (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hL : 3 ≤ L) (c_f : ℝ) (hc_f : 0 < c_f) :
    ∃ mW mSf : ℕ, ∃ a c_b γ_b : ℝ,
      0 < a ∧ 0 < c_b ∧ c_b ≤ c_f ∧ 0 < γ_b ∧ γ_b ≤ 1 ∧
      ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R → 4 * S.L ≤ S.R * S.L ^ S.mM →
        ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
          ∀ α : ℝ, 0 ≤ α → S.toDomSeq.RegWide G S.mM U α Set.univ →
            (S.L : ℝ) ^ S.mM * α ≤ a →
          ((mW ≤ S.mM ∧ 10 * S.L ^ S.mM < S.L ^ S.mT) ∨
            (mSf ≤ S.mM ∧ ∃ u : Site (SequenceAverages.N0 S) → Matˣ,
              (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u)) →
          ∀ εp : ℝ, 0 ≤ εp → εp ≤ c_b →
            (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
              (εp * (a0 S / sp S.L S.k j) ^ 2)) →
            ∀ ΩD : Set (Tor (ellT S.L S.mT)),
              (∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD) →
              ∀ μ : retainedLayerBonds S ΩD → Mat, (∀ c, μ c ∈ G.lie) →
                let v := extendLayerData S μ
                let log := fun W : Matˣ => LogM (W : Mat)
                γ_b * (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (μ c)) ≤
                  (pairLB S N v (Qseq S (fun _ => True) log U
                    (GsD S hG (fun _ => True) log U 1 (S.ef ⁻¹' ΩD) (aC_ne S)
                      (QseqStar S (fun _ => True) log U v)))).re := by
  obtain ⟨mW, a, δ, ha, hδ, hwide⟩ := block_form_dirichlet_wide_gauge G hGc hG hconn L hL
  obtain ⟨mSf, hflat⟩ := block_form_dirichlet_trivial_gauge_uniform G hGc hG hconn L hL
  let C := (2 : ℝ) ^ 10 * 1280 ^ 2 * (1 + 4 * Real.sqrt N * 3 * 1280) ^ 2
  have hC₁ : 1 ≤ (1 + 4 * Real.sqrt N * 3 * 1280) ^ 2 := by
    apply one_le_pow₀
    linarith only [Real.sqrt_nonneg (N : ℝ)]
  have hC : 1 ≤ C :=
    one_le_mul_of_one_le_of_one_le (by norm_num) hC₁
  let γ := (4 * C)⁻¹
  have hγ : 0 < γ := inv_pos.mpr (by linarith only [hC])
  have hγ₁ : γ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hC])
  refine ⟨mW, max 2 mSf, a, min δ c_f, γ, ha, lt_min hδ hc_f, min_le_right _ _, hγ, hγ₁, ?_⟩
  intro S hSL hR hRM U hU α hα hreg haU hregime εp hε hεp hP ΩD hMargin μ hμ
  change γ * _ ≤ _
  conv_lhs =>
    rw [show ∀ t : ℝ, γ * t = t / (4 * C) from fun t => by
      simp only [γ, div_eq_mul_inv, mul_comm]]
  rcases hregime with ⟨hmW, hT⟩ | ⟨hmSf, u, hu, hUg⟩
  · exact hwide S hSL hmW hR hT U hU α hα hreg haU εp hε
      (hεp.trans (min_le_left _ _)) hP ΩD hMargin μ hμ
  · have hn := hn_of_mM S ((le_max_left _ _).trans hmSf)
    rw [hUg]
    exact hflat S hSL ((le_max_right _ _).trans hmSf) hR hRM hn ΩD hMargin u hu μ hμ

end CoreLean.BlockFormDirichlet
