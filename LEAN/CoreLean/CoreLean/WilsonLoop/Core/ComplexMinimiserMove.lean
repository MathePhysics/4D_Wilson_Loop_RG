module

public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined
public import CoreLean.WilsonLoop.Core.FormMove

/-!
# The minimiser at a move of its regular data — `eq:moved-minimiser`, `lem:label-data-complex`

Let `U₀` be the minimal configuration of regular data `V₀`, a base of the background field.  At data
`e^{iB}V₀` with a small `B` in `𝔤^c`, the minimiser in the axial gauge is defined and is a gauged
move `(e^{ia₀ℋ}U₀)^w` of `U₀`, with `ℋ` and `w` bounded by `B`.  This is one stage of the proof of
`lem:label-data-complex` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`): there `V₀` are the
data `𝖵^{(m)}_{X,r}` of the real centre and `e^{iB̂_m}V₀` those at the complex pair.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.IsMovedConfig`: `U = (e^{ia₀ℋ}U₀)^w` with bounds of `ℋ` and `w`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_isMovedConfig_complexAxialMinimiser`: the minimiser at a
  move of the data is defined and is such a configuration.

## References

* Core, `eq:moved-minimiser`, `thm:background-field`(ii), `eq:background-bounds`,
  `lem:gauged-bound`, `lem:label-data-complex`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open AverageHolo RetainedVariational SequenceIndex PairConcrete WalkLocal

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- **`U = (e^{ia₀ℋ}U₀)^w` with bounds** (Core, `eq:moved-minimiser`, `lem:label-data-complex`): the
form `ℋ` has values in `𝔤^c` (`IsFormMove`, on the whole lattice), `a_i‖ℋ‖` and
`a_i²‖∇_{U₀}ℋ‖` are at most `t` at the sites of the layer `i` of the sequence, and the gauge
transformation `w` has values in the complexified group and is within `s` of `1`. -/
structure IsMovedConfig (D : DomainSeq S e he R) (U₀ : GField G S.size) (t s : ℝ)
    (U : Config N S.size) : Prop where
  /-- The form `ℋ` and the gauge transformation `w`. -/
  exists_form : ∃ (H : Form1 N S.size) (w : Site S.size → GLN),
    IsFormMove G Finset.univ (S.spacing 0) U₀.toConfig H w U ∧
      (∀ μ x, S.spacing (D.toDomSeq.sc x) * ‖H μ x‖ ≤ t) ∧
      (∀ ν μ x, S.spacing (D.toDomSeq.sc x) ^ 2 *
        ‖Dfw ((S.spacing 0 : ℝ) : ℂ) U₀.toConfig ν (H μ) x‖ ≤ t) ∧
      ∀ x, ‖(w x : Mat) - 1‖ ≤ s

/-- **The minimiser at a move of its regular data** (Core, `eq:moved-minimiser`,
`thm:background-field`(ii), `lem:gauged-bound`; one stage of the proof of `lem:label-data-complex`):
there are `c > 0` and `C ≥ 1`, depending on `G` and `L` only, with the following property.  Let
`(V₀, U₀)` be a base of the background field on `W` with the radius `ρ` and the bound `B₆ ≥ 0`,
`U₀ ∈ 𝔘_W(α)`, `α ≤ c`, and let `V = e^{iB}V₀` on the bonds of the layers, `B` in `𝔤^c` with
`‖B‖_∞ ≤ η`, where `η ≤ ρ`, `η ≤ c` and `B₆ η ≤ c`.  Then the minimiser in the axial gauge is
defined at `V`, and it is `(e^{ia₀ℋ}U₀)^w` with the bounds `B₆ η` of `ℋ` and `C B₆ η` of `w - 1`. -/
theorem exists_isMovedConfig_complexAxialMinimiser [NeZero N] [CompactSpace G.carrier]
    (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ} [NeZero R] (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ (W : Finset (Site S.size)), D.HasCollar W → ∀ (a₀v ρ B₆ : ℝ) (V₀ : Data G S)
      (U₀ : GField G S.size), D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆ → 0 ≤ B₆ →
      ∀ α : ℝ, 0 ≤ α → α ≤ c → SupportField.restrict W U₀ ∈ regularFields D W hG α →
      ∀ (V : ComplexData N S) (η : ℝ), 0 ≤ η → η ≤ ρ → η ≤ c → B₆ * η ≤ c →
      (∀ j (hj : j ≤ S.k), G.IsMoveOn (D.layerBonds j hj) (V₀.toComplex j) η (V j)) →
      D.IsComplexAxialMinimiserDefined hG W a₀v V₀ U₀ ρ B₆ (V.toLayer D) ∧
        D.IsMovedConfig U₀ (B₆ * η) (C * (B₆ * η))
          (D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (V.toLayer D)) := by
  obtain ⟨c₁, C, hc₁, hC, hnear⟩ := exists_complexAxialMinimiser_near (G := G) hG L
  obtain ⟨c₂, hc₂, hdef⟩ := exists_isComplexAxialMinimiserDefined (G := G) hG L
  refine ⟨min (min c₁ c₂) (1 / 2), C, by positivity, hC, ?_⟩
  intro S hS hmT e he R _ D hRM W hW a₀v ρ B₆ V₀ U₀ h hB₆ α hα hαc hU V η hη hηρ hηc hBη hV
  simp only [le_min_iff] at hαc hηc hBη
  have hη₂ : η < Real.log 2 := hηc.2.trans_lt (by linarith [Real.log_two_gt_d9])
  have hrows := ComplexData.layerRows_toLayer_mem_rowPolydiscC hη hη₂ hV
  rw [ComplexData.toLayer_toComplex] at hrows
  have hρ : WilsonLoop.layerRows (V.toLayer D) (V₀.toLayer D) ∈
      rowPolydiscC G (LBond D.toSeqDom) ρ := ⟨hrows.1, hrows.2.trans hηρ⟩
  have ht := mul_le_mul_of_nonneg_left hrows.2 hB₆
  have hone (c) : ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ < 1 := by
    have h := ComplexData.norm_toLayer_mul_inv_sub_one_le hV c
    rw [ComplexData.toLayer_toComplex] at h
    have := (Real.lt_log_iff_exp_lt two_pos).1 hη₂
    linarith
  have hsp (x : Site S.size) : S.spacing (D.toDomSeq.sc x) ≤
      WalkLocal.vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) :=
    D.spacing_le_vectorBlockSpacing (D.toDomSeq.sc_le x) (by
      simpa using D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff x _).2 le_rfl))
  have hnear' := (hnear hS hmT D hRM W hW a₀v ρ B₆ V₀ U₀ h α hα hαc.1.1 hU _ hρ _ ht hBη.1.1).1
  refine ⟨hdef hS D hRM W hW a₀v ρ B₆ V₀ U₀ h α hα hαc.1.2 hU _ hone hρ (ht.trans hBη.1.2),
    ⟨D.complexAxialForm hG W V₀ U₀ ρ B₆ (V.toLayer D), _, ?_, fun μ x ↦ ?_, fun ν μ x ↦ ?_,
      fun x ↦ (hnear' x).2⟩⟩
  · rw [complexAxialMinimiser_eq_gauge]
    exact .self (h.complexAxialForm_mem_lieC hρ) fun x ↦ (hnear' x).1
  · exact h.mul_norm_complexAxialForm_le hρ ht (hsp x) μ
  · exact h.sq_mul_norm_Dfw_complexAxialForm_le hρ ht (S.spacing_pos _).le (hsp x) ν μ

end CoreLean.WilsonLoop.DomainSeq
