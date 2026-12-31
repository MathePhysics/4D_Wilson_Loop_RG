module

public import CoreLean.LP4p
public import CoreLean.WilsonLoop.Core.MoveGaugeBlock

/-!
# The block transport of a configuration on one block

Core, `lem:argument-gauge`, `eq:argument-gauge`: the transport `u_𝐔` of a configuration from the points of the determining set is formed on each block from the bonds of the block only. It is holomorphic in the configuration where this is a small complex move of a gauge field with
small plaquettes, and it has values in `G` at a gauge field with small plaquettes.

* `RetainedVariational.exists_local_blockChainTransport`: this statement, on one determining block.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedSmallField RetainedAdmissiblePair PairConcrete WalkLocal LatticePaths AverageHolo LatticeKappa MultiscaleAverages RelativeAverage WilsonLoop BlockPaths

variable {N : ℕ} [NeZero N]

/-- The induction along the chain of a site: what holds for the transports on the block and is stable under products holds for the block transport. -/
private theorem blockChainTransport_induction (S : SeqDom) {T : Type*} (V : T → Config N (SequenceAverages.N0 S)) (p : BPt S) (P : (T → (Matrix (Fin N) (Fin N) ℂ)ˣ) → Prop) (h₁ : P fun _ ↦ 1) (hm : ∀ f g, P f → P g → P fun e ↦ f e * g e)
    (hb : ∀ j < p.val.1, ∀ y : Site (nn (hS S) S.mT S.k (j + 1)), levelPoint S (j + 1) y ∈ S.Δy p.val → ∀ x : Pts (hS S), P fun e ↦ blockTransport .mean (averaged S (V e) j) (up (hS S) S.mT S.k j y) (hS S) x)
    (x : Site (SequenceAverages.N0 S)) (hx : S.ef x ∈ S.Δy p.val) : P fun e ↦ blockChainTransport S (V e) x := by
  obtain rfl : determiningBlockOfFine S x = p := determiningBlockOfFine_eq S x p hx
  have key : ∀ r (hr : 0 + r ≤ (determiningBlockOfFine S x).val.1), P fun e ↦ RetainedChainTransport.chainTransport S .mean (V e) 0 x r (hr.trans (determiningBlockOfFine S x).property.1) := by
    intro r
    induction r with
    | zero => exact fun _ ↦ h₁
    | succ r ih =>
      intro hr
      have hlt : 0 + r < (determiningBlockOfFine S x).val.1 := hr
      have hz := chainSite_mem_block S (determiningBlockOfFine S x) 0 x hx r hlt.le
      exact hm _ _ (hb (0 + r) hlt _ (parent_mem_determining_block S (determiningBlockOfFine S x) hlt _ hz) _) (ih hlt.le)
  exact key (determiningBlockOfFine S x).val.1 (by rw [Nat.zero_add])

/-- **The block transport on one determining block** (Core, `lem:argument-gauge`): there is `ρ > 0`, depending on `G` and the block size only, with the following property. Let `Δ` be the block of a point of the determining set, of the scale `a_j`, and `U` a gauge field with
`|U(∂p) - 1| ≤ α(a₀/a_j)²`, `α ≤ ρ`, at the plaquettes in `Δ`. Then `u_U` has values in `G` on `Δ`. If a family `W(e)` of configurations is holomorphic at `e₀` on the bonds of `Δ`, and `W(e₀)` is there `e^{ia₀A}U` with `a_j|A| ≤ ρ`, then `u_{W(e)}` is holomorphic at `e₀` on `Δ`. -/
theorem exists_local_blockChainTransport (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ S : SeqDom, hS S = h → ∀ (p : BPt S) (U : Config N (SequenceAverages.N0 S)) (α : ℝ), IsGField G U → 0 ≤ α → α ≤ ρ →
      (∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Δy p.val) μ ν x → hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α * (a0 S / sp S.L S.k p.val.1) ^ 2) →
      (∀ x, S.ef x ∈ S.Δy p.val → blockChainTransport S U x ∈ G.carrier) ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {W : E → Config N (SequenceAverages.N0 S)} {e₀ : E} {A : Form1 N (SequenceAverages.N0 S)}, AnalyticOnDeterminingBlockAt S p 0 W e₀ →
        AgreesOnDeterminingBlock S p 0 (W e₀) (moveC U (aC S • A)) → (∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val → sp S.L S.k p.val.1 * ‖A μ x‖ ≤ ρ) →
        ∀ x, S.ef x ∈ S.Δy p.val → AnalyticAt ℂ (fun e ↦ (blockChainTransport S (W e) x : Matrix (Fin N) (Fin N) ℂ)) e₀ := by
  obtain ⟨r, hr, hreal⟩ := retained_mean_transports_on_group_chart G hGc
  obtain ⟨ρ, C, hρ, -, H⟩ := exists_move_of_move_chart G hGc h hh (r₀ := min r (1 / 4096)) (by positivity)
  refine ⟨ρ, hρ, fun S hSh p U α hU hα hαρ hP ↦ ?_⟩
  have hSize (j : ℕ) (hj : j < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))
  have chart {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val → sp S.L S.k p.val.1 * ‖A μ x‖ ≤ ρ) :
      AdmissibleTransformationGroupChart S .mean U (moveC U (aC S • A)) p (min r (1 / 4096)) := by
    have key := (H S hSh p U 0 A α 0 ρ hU hα hαρ le_rfl hρ.le hρ.le le_rfl hP (fun μ z _ _ ↦ ⟨by simpa using G.lie_subset_lieC G.zero_mem_lie, by simp⟩) hA).1
    rwa [smul_zero, moveC_zero] at key
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have h₀ := admissiblePair_groupChart_mono S p _ _ (min_le_left r (1 / 4096)) (chart (A := 0) fun μ z _ _ ↦ by simpa using hρ.le)
    refine blockChainTransport_induction S (T := Unit) (fun _ ↦ U) p (fun f ↦ f () ∈ G.carrier) G.carrier.one_mem (fun _ _ ↦ G.carrier.mul_mem) (fun j hj y hy x ↦ ?_) x hx
    exact (hreal S U p hU hSize (fun j hj ↦ (h₀ j hj).1) (fun j hj ↦ (h₀ j hj).2.2.2.1) j hj y hy x).1
  · intro E _ _ W e₀ A hW hWA hA x hx
    classical
    have h₀ := admissiblePair_analyticChart_of_groupChart S p _ _ (by positivity) (min_le_right r (1 / 4096)) (chart hA)
    -- the family is continued by the move outside the block
    obtain ⟨M, hM⟩ : ∃ M : Config N (SequenceAverages.N0 S), M = moveC U (aC S • A) := ⟨_, rfl⟩
    obtain ⟨W', hW'⟩ : ∃ W' : E → Config N (SequenceAverages.N0 S), ∀ e μ z, W' e μ z = if S.ef z ∈ S.Δy p.val ∧ S.ef (z + unit _ μ) ∈ S.Δy p.val then W e μ z else M μ z := ⟨_, fun _ _ _ ↦ rfl⟩
    have hin (e : E) : AgreesOnDeterminingBlock S p 0 (W e) (W' e) := fun μ z hz hz' ↦ ((hW' e μ z).trans (ite_eq_left ⟨hz, hz'⟩)).symm
    have h₁ : W' e₀ = moveC U (aC S • A) := by
      funext μ z
      rw [hW', ← hM]
      split_ifs with hz
      · exact (hWA μ z hz.1 hz.2).trans (by rw [hM])
      · rfl
    have hWa : AnalyticOnDeterminingBlockAt S p 0 W' e₀ := fun μ z hz hz' ↦ (hW μ z hz hz').congr (.of_forall fun e ↦ congrArg Units.val (hin e μ z hz hz'))
    have havg := averaged_analyticAt_on_determining_block S p hSize hWa fun j hj ↦ by rw [h₁]; exact (h₀ j hj).2.1
    have key := blockChainTransport_induction S W' p (fun f ↦ AnalyticAt ℂ (fun e ↦ (f e : Matrix (Fin N) (Fin N) ℂ)) e₀) analyticAt_const (fun f g hf hg ↦ by simp only [Units.val_mul]; exact hf.mul hg)
      (fun j hj y hy x ↦ blockTransport_analyticAt_on_determining_block_of_open_chart S .mean p hj (hSize j hj) (havg j hj.le) (by rw [h₁]; exact (h₀ j hj).2.2.2.2.1.toOpenChart) y hy x) x hx
    refine key.congr (.of_forall fun e ↦ congrArg Units.val ?_)
    obtain rfl : determiningBlockOfFine S x = p := determiningBlockOfFine_eq S x p hx
    exact (chainTransport_congr_block S (W e) (W' e) (determiningBlockOfFine S x) (fun _ ↦ hin e) x hx (determiningBlockOfFine S x).val.1 (by rw [Nat.zero_add])).symm

end CoreLean.RetainedVariational

end
